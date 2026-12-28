/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitDepolarizingNoise

/-!
# Propagation of local stochastic circuit noise to syndrome-data noise

arXiv:2308.08648, Supplementary Information, Theorem `thm:circuit-is-local-stochastic`
(Theorem 5.4 of Pattison et al., cited): circuit-level depolarizing noise on a depth-`Δ` syndrome
extraction circuit is local stochastic syndrome-data noise (Definition
`defn:local-stochastic-noise`: `P[F ⊆ supp(e) ∪ supp(x)] ≤ q^{|F|}` for every set `F` of data
qubits and measurement outcomes) at a rate `q` depending only on `Δ` and `p`. The source remarks
that this rests on "bounded error propagation".

## Propagation through light cones

The probabilistic step holds for any circuit in which a fault at a location `l` can only affect
the output coordinates of its forward light cone `L l`. If every light cone has at most `K`
coordinates, every coordinate lies in at most `M` light cones, and the faulty locations are local
stochastic at rate `p ≤ 1`, then the support of the output error is local stochastic at rate
`M p^{1/K}` (`IsLocalStochastic.propagate`): `F ⊆ supp` forces a choice of a faulty location
covering each `f ∈ F`, at most `M^{|F|}` choices, whose image has at least `|F| / K` locations.

## Layered circuits

A depth-`Δ` circuit of gates on at most two wires is a sequence of involutions `π t` of the wires
(`π t q` the partner of `q` in layer `t`, or `q` itself). Pauli errors are elements of an additive
group `G` at each wire (`G = F₂²` for Paulis up to phase), and layer `t` acts by an additive map
`U t` which is local: its output at `q` vanishes when the input vanishes at `q` and `π t q`. The
light cone of a fault injected after `t` layers on at most two wires has at most `2^{Δ+1}`
wires, and each output wire lies in the light cones of at most `c (Δ + 1) 2^Δ` locations when at
most `c` locations act on each wire in each time step. The measured syndrome bit of an ancilla
wire is a function of the final Pauli error on that wire (a measurement flip is a fault injected
on that wire after the last layer), so `supp(e) ∪ supp(x)` is contained in the support of the
final error on all wires.

## Main statements

* `CircuitNoise.IsLocalStochastic.propagate`: the light-cone propagation bound, rate `M p^{1/K}`.
* `CircuitNoise.Layered.supp_prop_subset`, `card_cone_le`, `mem_back_of_mem_cone`: light cones of
  layered circuits.
* `CircuitNoise.Layered.isLocalStochastic_output`: **the propagation theorem for a depth-`Δ`
  circuit**: local stochastic faulty locations at rate `p ≤ 1` give local stochastic output
  error supports at rate `c (Δ + 1) 2^Δ p^{1/2^{Δ+1}}`.
* `CircuitNoise.Layered.isLocalStochastic_output_depolarizing`: the same for circuit-level
  depolarizing noise (Definition `defn:circuit-noise`).
* `CircuitNoise.Bipartite.isLocalStochastic_output`,
  `CircuitNoise.Bipartite.isLocalStochastic_output_depolarizing`,
  `CircuitNoise.Bipartite.isLocalStochastic_cnot_depolarizing`: **linear light-cone propagation
  for bipartite bare-ancilla syndrome extraction** (wires `D ⊕ A`, `CNOT` layers oriented
  `D → A` with `X` flowing `D → A` and `Z` flowing `A → D`): every single- or two-qubit gate
  location touching at most one data and one ancilla wire has forward light cone of size at most
  `2 Δ + 2`, and every output coordinate lies in at most `c (Δ + 1)²` light cones, yielding local
  stochastic syndrome-data noise at rate `c (Δ + 1)² p^{1/(2Δ + 2)}` — matching the exact
  exponent `1/(2Δ + 2)` of Theorem `thm:circuit-is-local-stochastic` (Pattison et al., Thm. 5.4)
  with a polynomial prefactor.

**Rate comparison (`thm:circuit-is-local-stochastic`):** for an arbitrary depth-`Δ` circuit of
one- and two-qubit gates, `Layered.isLocalStochastic_output` gives
`c (Δ + 1) 2^Δ p^{1/2^{Δ+1}}` because general light cones double at each layer. For bipartite
unidirectional `CNOT` syndrome extraction (`Bipartite.isLocalStochastic_cnot_depolarizing`), the
`X` and `Z` sectors each form a depth-1 DAG, recovering the exact printed exponent `1/(2Δ + 2)`
and improving the exponential prefactor `Δ 2^{Δ+1}` to `c (Δ + 1)²`. Recorded in
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`.
-/

open Finset

namespace CircuitNoise

section Propagate

variable {Ω Loc Out : Type*} [Fintype Ω] [Fintype Loc] [DecidableEq Loc] [Fintype Out]
  [DecidableEq Out]

/-- The pushforward of a weight on configurations along a set-valued map. -/
def pushWeight {α : Type*} [DecidableEq α] (w : Ω → ℝ) (S : Ω → α) (A : α) : ℝ :=
  ∑ ω with S ω = A, w ω

omit [Fintype Ω] [DecidableEq Out] in
theorem sum_pushWeight_filter {α : Type*} [Fintype α] [DecidableEq α] (w : Ω → ℝ) (S : Ω → α)
    (P : α → Prop) [DecidablePred P] [Fintype Ω] :
    ∑ A with P A, pushWeight w S A = ∑ ω with P (S ω), w ω := by
  unfold pushWeight
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun ω => P (S ω))
    (t := univ.filter P) (g := S) (fun ω hω => by simpa using hω)]
  refine sum_congr rfl fun A hA => ?_
  rw [Finset.filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro rfl; exact ⟨(mem_filter.1 hA).2, rfl⟩
  · exact fun h => h.2

/-- **Propagation through bounded light cones** (arXiv:2308.08648, SI, Theorem
`thm:circuit-is-local-stochastic`, the probabilistic step; "bounded error propagation"): let the
faulty locations `Φ ω` of a configuration `ω` be local stochastic at rate `p ≤ 1`, and let the
output error support `out ω` be contained in the union of the light cones `L l` of the faulty
locations. If every light cone has at most `K ≥ 1` coordinates and every coordinate lies in at
most `M` light cones, the output error supports are local stochastic at rate `M p^{1/K}`. -/
theorem IsLocalStochastic.propagate (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (Φ : Ω → Finset Loc)
    {p : ℝ} (hw : IsLocalStochastic (pushWeight w Φ) fun _ => p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (L : Loc → Finset Out) {K M : ℕ} (hK0 : 0 < K) (hK : ∀ l, #(L l) ≤ K)
    (hM : ∀ o, #{l | o ∈ L l} ≤ M) (out : Ω → Finset Out)
    (hout : ∀ ω, out ω ⊆ (Φ ω).biUnion L) :
    IsLocalStochastic (pushWeight w out) fun _ => (M : ℝ) * p ^ (1 / (K : ℝ)) := by
  classical
  refine ⟨fun A => sum_nonneg fun ω _ => hw0 ω, ?_, fun F => ?_⟩
  · calc ∑ A, pushWeight w out A = ∑ ω, w ω := Finset.sum_fiberwise _ _ _
      _ = ∑ T, pushWeight w Φ T := (Finset.sum_fiberwise _ _ _).symm
      _ = 1 := hw.sum_eq_one
  rw [sum_pushWeight_filter w out (F ⊆ ·)]
  let G := Fintype.piFinset fun f : F => univ.filter fun l => (f : Out) ∈ L l
  let 𝒮 : Finset (Finset Loc) := G.image fun g => univ.image g
  have hcov : ∀ ω, F ⊆ out ω → ∃ S ∈ 𝒮, S ⊆ Φ ω := by
    intro ω hF
    have : ∀ f : F, ∃ l ∈ Φ ω, (f : Out) ∈ L l := fun f => by
      simpa [mem_biUnion] using hout ω (hF f.property)
    choose g hgΦ hgL using this
    refine ⟨univ.image g, mem_image.2 ⟨g, Fintype.mem_piFinset.2 fun f => by simp [hgL f],
      rfl⟩, ?_⟩
    intro l hl
    obtain ⟨f, -, rfl⟩ := mem_image.1 hl
    exact hgΦ f
  have step1 : ∑ ω with F ⊆ out ω, w ω ≤ ∑ ω with (∃ S ∈ 𝒮, S ⊆ Φ ω), w ω :=
    sum_le_sum_of_subset_of_nonneg (fun ω hω => by
      simp only [mem_filter, mem_univ, true_and] at hω ⊢
      exact hcov ω hω) fun ω _ _ => hw0 ω
  rw [← sum_pushWeight_filter w Φ (fun T => ∃ S ∈ 𝒮, S ⊆ T)] at step1
  have step3 := hw.sum_le_sum_of_exists_subset (fun T => ∃ S ∈ 𝒮, S ⊆ T) 𝒮 (fun T h => h)
  have step4 : ∑ S ∈ 𝒮, ∏ _l ∈ S, p ≤ ∑ g ∈ G, ∏ _l ∈ univ.image g, p :=
    sum_image_le_sum_of_nonneg _ _ (fun S => ∏ _l ∈ S, p) (fun S => prod_nonneg fun _ _ => hp0)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  have step5 : ∀ g ∈ G, ∏ _l ∈ univ.image g, p ≤ p ^ ((#F : ℝ) / K) := by
    intro g hg
    have hgL : ∀ f : F, (f : Out) ∈ L (g f) := fun f => by
      have := Fintype.mem_piFinset.1 hg f
      simpa using this
    have hsub : F ⊆ (univ.image g).biUnion L := by
      intro f hf
      exact mem_biUnion.2 ⟨g ⟨f, hf⟩, mem_image_of_mem _ (mem_univ _), hgL ⟨f, hf⟩⟩
    have hle : #F ≤ K * #(univ.image g) := by
      calc #F ≤ #((univ.image g).biUnion L) := card_le_card hsub
        _ ≤ ∑ l ∈ univ.image g, #(L l) := card_biUnion_le
        _ ≤ ∑ _l ∈ univ.image g, K := sum_le_sum fun l _ => hK l
        _ = K * #(univ.image g) := by rw [sum_const, smul_eq_mul, mul_comm]
    have hcard : (#F : ℝ) / K ≤ (#(univ.image g) : ℕ) := by
      rw [div_le_iff₀ hKr]
      exact_mod_cast (by rw [mul_comm]; exact hle)
    rw [prod_const, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' hp0 hp1 (by positivity) hcard
  have hG : (#G : ℝ) ≤ (M : ℝ) ^ #F := by
    have h1 : #G ≤ M ^ #F := by
      rw [Fintype.card_piFinset]
      calc ∏ f : F, #(univ.filter fun l => (f : Out) ∈ L l) ≤ M ^ #(univ : Finset F) :=
            prod_le_pow_card _ _ _ fun f _ => hM f
        _ = M ^ #F := by rw [card_univ, Fintype.card_coe]
    exact_mod_cast h1
  refine step1.trans ?_
  calc ∑ T with (∃ S ∈ 𝒮, S ⊆ T), pushWeight w Φ T ≤ ∑ S ∈ 𝒮, ∏ _l ∈ S, p := step3
    _ ≤ ∑ g ∈ G, ∏ _l ∈ univ.image g, p := step4
    _ ≤ ∑ _g ∈ G, p ^ ((#F : ℝ) / K) := sum_le_sum step5
    _ = #G * p ^ ((#F : ℝ) / K) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) ^ #F * p ^ ((#F : ℝ) / K) :=
        mul_le_mul_of_nonneg_right hG (Real.rpow_nonneg hp0 _)
    _ = ∏ _o ∈ F, (M : ℝ) * p ^ (1 / (K : ℝ)) := by
        rw [prod_const, mul_pow, ← Real.rpow_natCast (p ^ _), ← Real.rpow_mul hp0]
        congr 2
        ring

end Propagate


namespace Layered

variable {Q : Type*} [Fintype Q] [DecidableEq Q] (π : ℕ → Q → Q)

/-- One layer spreads a set of wires to their partners. -/
def spread (t : ℕ) (A : Finset Q) : Finset Q :=
  A ∪ A.image (π t)

/-- The forward light cone through the `k` layers `t, t + 1, …, t + k - 1`. -/
def cone : ℕ → ℕ → Finset Q → Finset Q
  | _, 0, A => A
  | t, k + 1, A => cone (t + 1) k (spread π t A)

/-- The backward light cone of a wire through the `k` layers `t, …, t + k - 1`. -/
def back : ℕ → ℕ → Q → Finset Q
  | _, 0, o => {o}
  | t, k + 1, o => spread π t (back (t + 1) k o)

omit [Fintype Q] in
theorem card_spread_le (t : ℕ) (A : Finset Q) : #(spread π t A) ≤ 2 * #A := by
  unfold spread
  have := card_union_le A (A.image (π t))
  have := card_image_le (s := A) (f := π t)
  omega

omit [Fintype Q] in
theorem spread_mono (t : ℕ) {A B : Finset Q} (h : A ⊆ B) : spread π t A ⊆ spread π t B :=
  union_subset_union h (image_subset_image h)

omit [Fintype Q] in
/-- A light cone through `k` layers grows by at most a factor `2^k`. -/
theorem card_cone_le (t k : ℕ) (A : Finset Q) : #(cone π t k A) ≤ 2 ^ k * #A := by
  induction k generalizing t A with
  | zero => simp [cone]
  | succ k ih =>
    calc #(cone π t (k + 1) A) = #(cone π (t + 1) k (spread π t A)) := rfl
      _ ≤ 2 ^ k * #(spread π t A) := ih _ _
      _ ≤ 2 ^ k * (2 * #A) := Nat.mul_le_mul_left _ (card_spread_le π t A)
      _ = 2 ^ (k + 1) * #A := by ring

omit [Fintype Q] in
theorem card_back_le (t k : ℕ) (o : Q) : #(back π t k o) ≤ 2 ^ k := by
  induction k generalizing t with
  | zero => simp [back]
  | succ k ih =>
    calc #(back π t (k + 1) o) = #(spread π t (back π (t + 1) k o)) := rfl
      _ ≤ 2 * #(back π (t + 1) k o) := card_spread_le π t _
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left _ (ih _)
      _ = 2 ^ (k + 1) := by ring

omit [Fintype Q] in
theorem cone_mono (t k : ℕ) {A B : Finset Q} (h : A ⊆ B) : cone π t k A ⊆ cone π t k B := by
  induction k generalizing t A B with
  | zero => exact h
  | succ k ih => exact ih _ (spread_mono π t h)

omit [Fintype Q] in
/-- A wire of the forward light cone of `A` has a wire of `A` in its backward light cone, when
every layer is an involution of the wires. -/
theorem mem_back_of_mem_cone (hπ : ∀ t q, π t (π t q) = q) {t k : ℕ} {A : Finset Q} {o : Q}
    (ho : o ∈ cone π t k A) : ∃ a ∈ A, a ∈ back π t k o := by
  induction k generalizing t A with
  | zero => exact ⟨o, ho, by simp [back]⟩
  | succ k ih =>
    obtain ⟨b, hb, hbo⟩ := ih (t := t + 1) (A := spread π t A) ho
    rcases mem_union.1 hb with hb | hb
    · exact ⟨b, hb, mem_union_left _ hbo⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      refine ⟨a, ha, mem_union_right _ (mem_image.2 ⟨π t a, hbo, hπ t a⟩)⟩

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The support of an error on the wires. -/
def supp (e : Q → G) : Finset Q :=
  univ.filter fun q => e q ≠ 0

/-- Propagation of an error through the `k` layers `t, …, t + k - 1`. -/
def prop (U : ℕ → (Q → G) →+ (Q → G)) : ℕ → ℕ → (Q → G) → (Q → G)
  | _, 0, e => e
  | t, k + 1, e => prop U (t + 1) k (U t e)

omit [Fintype Q] [DecidableEq Q] [DecidableEq G] in
theorem prop_add (U : ℕ → (Q → G) →+ (Q → G)) (t k : ℕ) (e e' : Q → G) :
    prop U t k (e + e') = prop U t k e + prop U t k e' := by
  induction k generalizing t e e' with
  | zero => rfl
  | succ k ih => simp only [prop, map_add, ih]

omit [Fintype Q] [DecidableEq Q] [DecidableEq G] in
theorem prop_zero (U : ℕ → (Q → G) →+ (Q → G)) (t k : ℕ) : prop U t k 0 = 0 := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simp only [prop, map_zero, ih]

/-- **Bounded error propagation**: if layer `t` is local for the partner involution `π t`, an
error supported on `A` is supported on the light cone of `A` after `k` layers. -/
theorem supp_prop_subset (hπ : ∀ t q, π t (π t q) = q) (U : ℕ → (Q → G) →+ (Q → G))
    (hU : ∀ t e q, e q = 0 → e (π t q) = 0 → U t e q = 0) (t k : ℕ) (e : Q → G) :
    supp (prop U t k e) ⊆ cone π t k (supp e) := by
  induction k generalizing t e with
  | zero => exact subset_refl _
  | succ k ih =>
    refine (ih (t + 1) (U t e)).trans (cone_mono π _ _ ?_)
    intro q hq
    by_contra hns
    simp only [spread, mem_union, mem_image, not_or, not_exists, not_and] at hns
    simp only [supp, mem_filter, mem_univ, true_and, not_not] at hns hq
    exact hq (hU t e q (hns.1) (by
      by_contra h
      exact hns.2 (π t q) h (hπ t q)))

theorem supp_sum_subset {ι : Type*} (s : Finset ι) (e : ι → Q → G) :
    supp (∑ i ∈ s, e i) ⊆ s.biUnion fun i => supp (e i) := by
  classical
  intro q hq
  simp only [supp, mem_filter, mem_univ, true_and, Finset.sum_apply] at hq
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hq
  exact mem_biUnion.2 ⟨i, hi, by simp [supp, hne]⟩


section Output

variable {Ω Loc : Type*} [Fintype Ω] [Fintype Loc] [DecidableEq Loc]

/-- The final error of a configuration `ω`: the error `E ω l` injected at location `l` after
`τ l` layers, propagated through the remaining `Δ - τ l` layers, summed over the locations. -/
def finalError (U : ℕ → (Q → G) →+ (Q → G)) (Δ : ℕ) (τ : Loc → ℕ) (E : Ω → Loc → Q → G)
    (ω : Ω) : Q → G :=
  ∑ l, prop U (τ l) (Δ - τ l) (E ω l)

/-- **Propagation of local stochastic noise through a depth-`Δ` circuit** (arXiv:2308.08648,
SI, Theorem `thm:circuit-is-local-stochastic`, with the rate of a general depth-`Δ` circuit):
let the layers `U t` be local for involutions `π t` of the wires, let the faults at location `l`
be injected after `τ l ≤ Δ` layers on at most two wires `wires l`, at most `c` locations acting on
each wire at each time, and let the faulty locations be local stochastic at rate `p ∈ [0, 1]`.
Then the supports of the final errors are local stochastic at rate
`c (Δ + 1) 2^Δ p^{1/2^{Δ+1}}`.

**Local fix (rate of `thm:circuit-is-local-stochastic`)**: see the module docstring and
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`. -/
theorem isLocalStochastic_output (hπ : ∀ t q, π t (π t q) = q)
    (U : ℕ → (Q → G) →+ (Q → G)) (hU : ∀ t e q, e q = 0 → e (π t q) = 0 → U t e q = 0)
    (Δ : ℕ) (τ : Loc → ℕ) (hτ : ∀ l, τ l ≤ Δ) (wires : Loc → Finset Q)
    (hwires : ∀ l, #(wires l) ≤ 2) (c : ℕ) (hc : ∀ t q, #{l | τ l = t ∧ q ∈ wires l} ≤ c)
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (Φ : Ω → Finset Loc) {p : ℝ}
    (hw : IsLocalStochastic (pushWeight w Φ) fun _ => p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Ω → Loc → Q → G) (hE : ∀ ω l, supp (E ω l) ⊆ wires l)
    (hEΦ : ∀ ω l, l ∉ Φ ω → E ω l = 0) :
    IsLocalStochastic (pushWeight w fun ω => supp (finalError U Δ τ E ω))
      fun _ => (c * (Δ + 1) * 2 ^ Δ : ℝ) * p ^ (1 / (2 : ℝ) ^ (Δ + 1)) := by
  classical
  let L : Loc → Finset Q := fun l => cone π (τ l) (Δ - τ l) (wires l)
  have hK : ∀ l, #(L l) ≤ 2 ^ (Δ + 1) := by
    intro l
    calc #(L l) ≤ 2 ^ (Δ - τ l) * #(wires l) := card_cone_le π _ _ _
      _ ≤ 2 ^ Δ * 2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
          (hwires l)
      _ = 2 ^ (Δ + 1) := by ring
  have hM : ∀ o, #{l | o ∈ L l} ≤ c * (Δ + 1) * 2 ^ Δ := by
    intro o
    have hsub : univ.filter (fun l => o ∈ L l) ⊆ (range (Δ + 1)).biUnion fun t =>
        (back π t (Δ - t) o).biUnion fun q => univ.filter fun l => τ l = t ∧ q ∈ wires l := by
      intro l hl
      have hl' : o ∈ L l := (mem_filter.1 hl).2
      obtain ⟨q, hq, hqb⟩ := mem_back_of_mem_cone π hπ hl'
      exact mem_biUnion.2 ⟨τ l, mem_range.2 (Nat.lt_succ_of_le (hτ l)),
        mem_biUnion.2 ⟨q, hqb, mem_filter.2 ⟨mem_univ _, rfl, hq⟩⟩⟩
    calc #(univ.filter fun l => o ∈ L l)
        ≤ #((range (Δ + 1)).biUnion fun t => (back π t (Δ - t) o).biUnion fun q =>
            univ.filter fun l => τ l = t ∧ q ∈ wires l) := card_le_card hsub
      _ ≤ ∑ t ∈ range (Δ + 1), #((back π t (Δ - t) o).biUnion fun q =>
            univ.filter fun l => τ l = t ∧ q ∈ wires l) := card_biUnion_le
      _ ≤ ∑ _t ∈ range (Δ + 1), c * 2 ^ Δ := by
          refine sum_le_sum fun t _ => ?_
          calc _ ≤ ∑ q ∈ back π t (Δ - t) o, #(univ.filter fun l => τ l = t ∧ q ∈ wires l) :=
                card_biUnion_le
            _ ≤ ∑ _q ∈ back π t (Δ - t) o, c := sum_le_sum fun q _ => hc t q
            _ = #(back π t (Δ - t) o) * c := by rw [sum_const, smul_eq_mul]
            _ ≤ 2 ^ Δ * c := Nat.mul_le_mul_right _ ((card_back_le π _ _ _).trans
                (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
            _ = c * 2 ^ Δ := mul_comm _ _
      _ = c * (Δ + 1) * 2 ^ Δ := by rw [sum_const, card_range, smul_eq_mul]; ring
  have hout : ∀ ω, supp (finalError U Δ τ E ω) ⊆ (Φ ω).biUnion L := by
    intro ω q hq
    obtain ⟨l, -, hql⟩ := mem_biUnion.1 (supp_sum_subset _ _ hq)
    have hlΦ : l ∈ Φ ω := by
      by_contra hl
      rw [hEΦ ω l hl, prop_zero] at hql
      simp [supp] at hql
    exact mem_biUnion.2 ⟨l, hlΦ, cone_mono π _ _ (hE ω l) (supp_prop_subset π hπ U hU _ _ _ hql)⟩
  have h := IsLocalStochastic.propagate w hw0 Φ hw hp0 hp1 L (K := 2 ^ (Δ + 1))
    (by positivity) hK hM _ hout
  convert h using 2
  push_cast
  rfl

end Output

end Layered

theorem LocType.dist_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (τ : LocType) (x : τ.Err) :
    0 ≤ τ.dist p x := by
  cases τ with
  | gate m hm => exact depolarizing_nonneg hm hp0 hp1 x
  | meas =>
    change 0 ≤ measFlip p x
    unfold measFlip
    split_ifs <;> linarith

namespace Layered

variable {Q : Type*} [Fintype Q] [DecidableEq Q] (π : ℕ → Q → Q)
  {G : Type*} [AddCommGroup G] [DecidableEq G] {Loc : Type*} [Fintype Loc] [DecidableEq Loc]

/-- **Circuit-level depolarizing noise on a depth-`Δ` circuit is local stochastic syndrome-data
noise** (arXiv:2308.08648, SI, Theorem `thm:circuit-is-local-stochastic`, with the rate of a
general depth-`Δ` circuit): under circuit-level depolarizing noise at rate `p ∈ [0, 1]`
(Definition `defn:circuit-noise`), with the Pauli error or measurement flip at location `l`
injected on the wires `wires l` by `inj l` (the trivial error injecting nothing), the supports of
the final errors on the data and ancilla wires are local stochastic at rate
`c (Δ + 1) 2^Δ p^{1/2^{Δ+1}}`.

**Local fix (rate of `thm:circuit-is-local-stochastic`)**: see the module docstring and
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`. -/
theorem isLocalStochastic_output_depolarizing (hπ : ∀ t q, π t (π t q) = q)
    (U : ℕ → (Q → G) →+ (Q → G)) (hU : ∀ t e q, e q = 0 → e (π t q) = 0 → U t e q = 0)
    (Δ : ℕ) (τ : Loc → ℕ) (hτ : ∀ l, τ l ≤ Δ) (wires : Loc → Finset Q)
    (hwires : ∀ l, #(wires l) ≤ 2) (c : ℕ) (hc : ∀ t q, #{l | τ l = t ∧ q ∈ wires l} ≤ c)
    (kind : Loc → LocType) (inj : ∀ l, (kind l).Err → Q → G)
    (hinj0 : ∀ l, inj l (kind l).triv = 0) (hinj : ∀ l x, supp (inj l x) ⊆ wires l)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLocalStochastic (pushWeight (productWeight fun l => (kind l).dist p)
        fun ω => supp (finalError U Δ τ (fun (ω : ∀ l, (kind l).Err) l => inj l (ω l)) ω))
      fun _ => (c * (Δ + 1) * 2 ^ Δ : ℝ) * p ^ (1 / (2 : ℝ) ^ (Δ + 1)) := by
  refine isLocalStochastic_output π hπ U hU Δ τ hτ wires hwires c hc _
    (fun ω => prod_nonneg fun l _ => (kind l).dist_nonneg hp0 hp1 (ω l))
    (faultSet (X := fun l => (kind l).Err) fun l => (kind l).triv)
    (isLocalStochastic_circuitDepolarizing kind hp0 hp1) hp0 hp1 _ (fun ω l => hinj l (ω l)) ?_
  intro ω l hl
  have : ω l = (kind l).triv := by
    by_contra h
    exact hl (by simp [faultSet, h])
  simp only [this, hinj0]

end Layered

/-! ### Linear light cones for bipartite bare-ancilla syndrome extraction -/

namespace Bipartite

variable {D A : Type*} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]

/-- The forward `X`-cone of a wire from step `t` through step `Δ - 1` under unidirectional
`D → A` coupling `π`: data qubit `d` reaches itself and the ancillas it couples to at steps
`s ∈ [t, Δ)`; an ancilla `a` reaches only itself. -/
def coneX (π : ℕ → D ⊕ A → D ⊕ A) (t Δ : ℕ) : D ⊕ A → Finset (D ⊕ A)
  | .inl d => insert (.inl d)
      (((Finset.Ico t Δ).image fun s => π s (.inl d)).filter fun q => q.isRight = true)
  | .inr a => {.inr a}

/-- The forward `Z`-cone of a wire from step `t` through step `Δ - 1` under unidirectional
`D → A` coupling `π`: ancilla `a` reaches itself and the data qubits it couples to at steps
`s ∈ [t, Δ)`; a data qubit `d` reaches only itself. -/
def coneZ (π : ℕ → D ⊕ A → D ⊕ A) (t Δ : ℕ) : D ⊕ A → Finset (D ⊕ A)
  | .inl d => {.inl d}
  | .inr a => insert (.inr a)
      (((Finset.Ico t Δ).image fun s => π s (.inr a)).filter fun q => q.isLeft = true)

/-- Combined `X`- and `Z`-light cone of a set of wires `W` injected after `t` layers. -/
def bipCone (π : ℕ → D ⊕ A → D ⊕ A) (t Δ : ℕ) (W : Finset (D ⊕ A)) : Finset (D ⊕ A) :=
  W.biUnion fun q => coneX π t Δ q ∪ coneZ π t Δ q

omit [Fintype D] [Fintype A] in
theorem card_coneX_inl_le (π : ℕ → D ⊕ A → D ⊕ A) (t Δ : ℕ) (d : D) :
    #(coneX π t Δ (.inl d)) ≤ Δ - t + 1 := by
  unfold coneX
  calc #(insert (.inl d) (((Finset.Ico t Δ).image fun s => π s (.inl d)).filter
          fun q => q.isRight = true))
      ≤ #(((Finset.Ico t Δ).image fun s => π s (.inl d)).filter fun q => q.isRight = true) + 1 :=
        card_insert_le _ _
    _ ≤ #((Finset.Ico t Δ).image fun s => π s (.inl d)) + 1 :=
        Nat.add_le_add_right (card_filter_le _ _) 1
    _ ≤ #(Finset.Ico t Δ) + 1 := Nat.add_le_add_right card_image_le 1
    _ = Δ - t + 1 := by rw [Nat.card_Ico]

omit [Fintype D] [Fintype A] in
theorem card_coneZ_inr_le (π : ℕ → D ⊕ A → D ⊕ A) (t Δ : ℕ) (a : A) :
    #(coneZ π t Δ (.inr a)) ≤ Δ - t + 1 := by
  unfold coneZ
  calc #(insert (.inr a) (((Finset.Ico t Δ).image fun s => π s (.inr a)).filter
          fun q => q.isLeft = true))
      ≤ #(((Finset.Ico t Δ).image fun s => π s (.inr a)).filter fun q => q.isLeft = true) + 1 :=
        card_insert_le _ _
    _ ≤ #((Finset.Ico t Δ).image fun s => π s (.inr a)) + 1 :=
        Nat.add_le_add_right (card_filter_le _ _) 1
    _ ≤ #(Finset.Ico t Δ) + 1 := Nat.add_le_add_right card_image_le 1
    _ = Δ - t + 1 := by rw [Nat.card_Ico]

omit [Fintype D] [Fintype A] in
theorem card_coneX_union_coneZ_le (π : ℕ → D ⊕ A → D ⊕ A) (t Δ : ℕ) (q : D ⊕ A) :
    #(coneX π t Δ q ∪ coneZ π t Δ q) ≤ Δ + 1 := by
  rcases q with d | a
  · have hsub : coneZ π t Δ (.inl d) ⊆ coneX π t Δ (.inl d) := by
      simp [coneX, coneZ]
    rw [union_eq_left.2 hsub]
    exact (card_coneX_inl_le π t Δ d).trans (by omega)
  · have hsub : coneX π t Δ (.inr a) ⊆ coneZ π t Δ (.inr a) := by
      simp [coneX, coneZ]
    rw [union_eq_right.2 hsub]
    exact (card_coneZ_inr_le π t Δ a).trans (by omega)

omit [Fintype D] [Fintype A] in
/-- **Linear light-cone bound (`2Δ + 2`)**: every single- or two-wire fault location in a
depth-`Δ` unidirectional bipartite syndrome-extraction circuit has forward light cone of size at
most `2 Δ + 2`. -/
theorem card_bipCone_le (π : ℕ → D ⊕ A → D ⊕ A) (t Δ : ℕ) {W : Finset (D ⊕ A)} (hW : #W ≤ 2) :
    #(bipCone π t Δ W) ≤ 2 * Δ + 2 := by
  calc #(bipCone π t Δ W) ≤ ∑ q ∈ W, #(coneX π t Δ q ∪ coneZ π t Δ q) := card_biUnion_le
    _ ≤ ∑ _q ∈ W, (Δ + 1) := sum_le_sum fun q _ => card_coneX_union_coneZ_le π t Δ q
    _ = #W * (Δ + 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ 2 * (Δ + 1) := Nat.mul_le_mul_right _ hW
    _ = 2 * Δ + 2 := by ring

omit [Fintype D] [Fintype A] in
/-- **Backward light-cone membership**: if `o ∈ bipCone π t Δ W` under an involution schedule `π`,
then some wire `q ∈ W` is either `o` itself or `π s o` for some layer `s ∈ [t, Δ)`. -/
theorem exists_mem_of_mem_bipCone (π : ℕ → D ⊕ A → D ⊕ A) (hπ : ∀ s q, π s (π s q) = q)
    {t Δ : ℕ} {W : Finset (D ⊕ A)} {o : D ⊕ A} (ho : o ∈ bipCone π t Δ W) :
    ∃ q ∈ W, q = o ∨ ∃ s ∈ Finset.Ico t Δ, q = π s o := by
  obtain ⟨q, hqW, hqo⟩ := mem_biUnion.1 ho
  refine ⟨q, hqW, ?_⟩
  rcases mem_union.1 hqo with hX | hZ
  · rcases q with d | a
    · simp only [coneX, mem_insert, mem_filter, mem_image] at hX
      rcases hX with rfl | ⟨⟨s, hs, hπeq⟩, -⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨s, hs, by rw [← hπeq, hπ]⟩
    · simp only [coneX, mem_singleton] at hX
      exact Or.inl hX.symm
  · rcases q with d | a
    · simp only [coneZ, mem_singleton] at hZ
      exact Or.inl hZ.symm
    · simp only [coneZ, mem_insert, mem_filter, mem_image] at hZ
      rcases hZ with rfl | ⟨⟨s, hs, hπeq⟩, -⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨s, hs, by rw [← hπeq, hπ]⟩

variable {GX GZ : Type*} [AddCommGroup GX] [DecidableEq GX] [AddCommGroup GZ] [DecidableEq GZ]

/-- **Direction-aware locality for a unidirectional `D → A` extraction layer**: `X` errors on data
qubits do not change and flow only `D → A` along `π t`; `Z` errors on ancillas do not change and
flow only `A → D` along `π t`. -/
structure IsBipLayer (π : ℕ → D ⊕ A → D ⊕ A)
    (U : ℕ → (D ⊕ A → GX × GZ) →+ (D ⊕ A → GX × GZ)) : Prop where
  dataX : ∀ t e (d : D), (U t e (.inl d)).1 = (e (.inl d)).1
  ancZ : ∀ t e (a : A), (U t e (.inr a)).2 = (e (.inr a)).2
  ancX : ∀ t e (a : A), (e (.inr a)).1 = 0 →
    (∀ d : D, π t (.inl d) = .inr a → (e (.inl d)).1 = 0) → (U t e (.inr a)).1 = 0
  dataZ : ∀ t e (d : D), (e (.inl d)).2 = 0 →
    (∀ a : A, π t (.inr a) = .inl d → (e (.inr a)).2 = 0) → (U t e (.inl d)).2 = 0

/-- Concrete `CNOT` layer oriented `D → A` along an involution `π t` over any additive error
groups `GX, GZ` (for qubit Paulis, `GX = GZ = ZMod 2`): for each pair `π t (.inl d) = .inr a`,
the `X` error on `d` copies onto `a` and the `Z` error on `a` copies onto `d`. -/
def cnotLayer (π : ℕ → D ⊕ A → D ⊕ A) (t : ℕ) :
    (D ⊕ A → GX × GZ) →+ (D ⊕ A → GX × GZ) where
  toFun e q :=
    match q with
    | .inl d => ((e (.inl d)).1,
        (e (.inl d)).2 + match π t (.inl d) with | .inr a => (e (.inr a)).2 | .inl _ => 0)
    | .inr a => ((e (.inr a)).1 +
        match π t (.inr a) with | .inl d => (e (.inl d)).1 | .inr _ => 0, (e (.inr a)).2)
  map_zero' := by
    ext q
    · cases q with
      | inl _ => rfl
      | inr _ => simp; split <;> rfl
    · cases q with
      | inl _ => simp; split <;> rfl
      | inr _ => rfl
  map_add' e₁ e₂ := by
    ext q
    · cases q with
      | inl d => rfl
      | inr a =>
        simp only [Pi.add_apply, Prod.fst_add]
        cases π t (.inr a)
        · simp only; abel
        · simp
    · cases q with
      | inl d =>
        simp only [Pi.add_apply, Prod.snd_add]
        cases π t (.inl d)
        · simp
        · simp only; abel
      | inr a => rfl

omit [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] [DecidableEq GX] [DecidableEq GZ] in
theorem isBipLayer_cnotLayer (π : ℕ → D ⊕ A → D ⊕ A) (hπ : ∀ t q, π t (π t q) = q) :
    IsBipLayer π (cnotLayer (GX := GX) (GZ := GZ) π) where
  dataX _ _ _ := rfl
  ancZ _ _ _ := rfl
  ancX t e a ha hd := by
    simp only [cnotLayer, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ha, zero_add]
    cases h : π t (.inr a) with
    | inl d => exact hd d (by rw [← h, hπ])
    | inr _ => rfl
  dataZ t e d hd ha := by
    simp only [cnotLayer, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hd, zero_add]
    cases h : π t (.inl d) with
    | inl _ => rfl
    | inr a => exact ha a (by rw [← h, hπ])

omit [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] [DecidableEq GX] [DecidableEq GZ] in
theorem prop_dataX (π : ℕ → D ⊕ A → D ⊕ A)
    (U : ℕ → (D ⊕ A → GX × GZ) →+ (D ⊕ A → GX × GZ)) (hU : IsBipLayer π U)
    (t k : ℕ) (e : D ⊕ A → GX × GZ) (d : D) :
    (Layered.prop U t k e (.inl d)).1 = (e (.inl d)).1 := by
  induction k generalizing t e with
  | zero => rfl
  | succ k ih => rw [Layered.prop, ih, hU.dataX]

omit [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] [DecidableEq GX] [DecidableEq GZ] in
theorem prop_ancZ (π : ℕ → D ⊕ A → D ⊕ A)
    (U : ℕ → (D ⊕ A → GX × GZ) →+ (D ⊕ A → GX × GZ)) (hU : IsBipLayer π U)
    (t k : ℕ) (e : D ⊕ A → GX × GZ) (a : A) :
    (Layered.prop U t k e (.inr a)).2 = (e (.inr a)).2 := by
  induction k generalizing t e with
  | zero => rfl
  | succ k ih => rw [Layered.prop, ih, hU.ancZ]

omit [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] [DecidableEq GX] [DecidableEq GZ] in
theorem prop_ancX_eq_zero (π : ℕ → D ⊕ A → D ⊕ A)
    (U : ℕ → (D ⊕ A → GX × GZ) →+ (D ⊕ A → GX × GZ)) (hU : IsBipLayer π U)
    (t k : ℕ) (e : D ⊕ A → GX × GZ) (a : A)
    (ha : (e (.inr a)).1 = 0)
    (hd : ∀ s, t ≤ s → s < t + k → ∀ d : D, π s (.inl d) = .inr a → (e (.inl d)).1 = 0) :
    (Layered.prop U t k e (.inr a)).1 = 0 := by
  induction k generalizing t e with
  | zero => exact ha
  | succ k ih =>
    rw [Layered.prop]
    refine ih (t + 1) (U t e) ?_ ?_
    · exact hU.ancX t e a ha (hd t le_rfl (by omega))
    · intro s hs1 hs2 d hπd
      rw [hU.dataX]
      exact hd s (by omega) (by omega) d hπd

omit [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] [DecidableEq GX] [DecidableEq GZ] in
theorem prop_dataZ_eq_zero (π : ℕ → D ⊕ A → D ⊕ A)
    (U : ℕ → (D ⊕ A → GX × GZ) →+ (D ⊕ A → GX × GZ)) (hU : IsBipLayer π U)
    (t k : ℕ) (e : D ⊕ A → GX × GZ) (d : D)
    (hd : (e (.inl d)).2 = 0)
    (ha : ∀ s, t ≤ s → s < t + k → ∀ a : A, π s (.inr a) = .inl d → (e (.inr a)).2 = 0) :
    (Layered.prop U t k e (.inl d)).2 = 0 := by
  induction k generalizing t e with
  | zero => exact hd
  | succ k ih =>
    rw [Layered.prop]
    refine ih (t + 1) (U t e) ?_ ?_
    · exact hU.dataZ t e d hd (ha t le_rfl (by omega))
    · intro s hs1 hs2 a hπa
      rw [hU.ancZ]
      exact ha s (by omega) (by omega) a hπa

/-- **Exact bipartite light-cone containment**: propagating an error `e` supported on `W` from
step `t ≤ Δ` to step `Δ` stays inside `bipCone π t Δ W`. -/
theorem supp_prop_subset_bipCone (π : ℕ → D ⊕ A → D ⊕ A)
    (U : ℕ → (D ⊕ A → GX × GZ) →+ (D ⊕ A → GX × GZ)) (hU : IsBipLayer π U)
    {t Δ : ℕ} (ht : t ≤ Δ) {W : Finset (D ⊕ A)} {e : D ⊕ A → GX × GZ}
    (he : Layered.supp e ⊆ W) :
    Layered.supp (Layered.prop U t (Δ - t) e) ⊆ bipCone π t Δ W := by
  intro q hq
  simp only [Layered.supp, mem_filter, mem_univ, true_and] at hq
  have hne : (Layered.prop U t (Δ - t) e q).1 ≠ 0 ∨ (Layered.prop U t (Δ - t) e q).2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hq (Prod.ext h.1 h.2)
  rcases q with d | a
  · rcases hne with h1 | h2
    · rw [prop_dataX π U hU] at h1
      have hdW : (.inl d : D ⊕ A) ∈ W := he (by
        simp only [Layered.supp, mem_filter, mem_univ, true_and]
        intro h0; exact h1 (by simp [h0]))
      exact mem_biUnion.2 ⟨.inl d, hdW, mem_union_left _ (by simp [coneX])⟩
    · by_cases hd0 : (e (.inl d)).2 = 0
      · by_contra hnot
        refine h2 (prop_dataZ_eq_zero π U hU t (Δ - t) e d hd0 fun s hs1 hs2 a hπa => ?_)
        by_contra ha0
        have haW : (.inr a : D ⊕ A) ∈ W := he (by
          simp only [Layered.supp, mem_filter, mem_univ, true_and]
          intro h0; exact ha0 (by simp [h0]))
        refine hnot (mem_biUnion.2 ⟨.inr a, haW, mem_union_right _ ?_⟩)
        simp only [coneZ, mem_insert, mem_filter, mem_image, Sum.isLeft_inl, and_true]
        exact Or.inr ⟨s, Finset.mem_Ico.2 ⟨hs1, by omega⟩, hπa⟩
      · have hdW : (.inl d : D ⊕ A) ∈ W := he (by
          simp only [Layered.supp, mem_filter, mem_univ, true_and]
          intro h0; exact hd0 (by simp [h0]))
        exact mem_biUnion.2 ⟨.inl d, hdW, mem_union_right _ (by simp [coneZ])⟩
  · rcases hne with h1 | h2
    · by_cases ha0 : (e (.inr a)).1 = 0
      · by_contra hnot
        refine h1 (prop_ancX_eq_zero π U hU t (Δ - t) e a ha0 fun s hs1 hs2 d hπd => ?_)
        by_contra hd0
        have hdW : (.inl d : D ⊕ A) ∈ W := he (by
          simp only [Layered.supp, mem_filter, mem_univ, true_and]
          intro h0; exact hd0 (by simp [h0]))
        refine hnot (mem_biUnion.2 ⟨.inl d, hdW, mem_union_left _ ?_⟩)
        simp only [coneX, mem_insert, mem_filter, mem_image, Sum.isRight_inr, and_true]
        exact Or.inr ⟨s, Finset.mem_Ico.2 ⟨hs1, by omega⟩, hπd⟩
      · have haW : (.inr a : D ⊕ A) ∈ W := he (by
          simp only [Layered.supp, mem_filter, mem_univ, true_and]
          intro h0; exact ha0 (by simp [h0]))
        exact mem_biUnion.2 ⟨.inr a, haW, mem_union_left _ (by simp [coneX])⟩
    · rw [prop_ancZ π U hU] at h2
      have haW : (.inr a : D ⊕ A) ∈ W := he (by
        simp only [Layered.supp, mem_filter, mem_univ, true_and]
        intro h0; exact h2 (by simp [h0]))
      exact mem_biUnion.2 ⟨.inr a, haW, mem_union_right _ (by simp [coneZ])⟩

section Output

variable {Ω Loc : Type*} [Fintype Ω] [Fintype Loc] [DecidableEq Loc]

/-- **Linear light-cone propagation for bipartite bare-ancilla syndrome extraction**
(arXiv:2308.08648, SI, Theorem `thm:circuit-is-local-stochastic`; Pattison et al., Theorem 5.4):
for any depth-`Δ` unidirectional bipartite extraction circuit (`IsBipLayer π U`) with faults at
locations `l` acting on at most `2` wires (`#(wires l) ≤ 2`, at most `c` locations per wire and
time step) and faulty locations local stochastic at rate `p ∈ [0, 1]`, the supports of the final
errors on the data and ancilla wires are local stochastic at rate
`c (Δ + 1)² p^{1/(2Δ + 2)}`. -/
theorem isLocalStochastic_output (π : ℕ → D ⊕ A → D ⊕ A) (hπ : ∀ s q, π s (π s q) = q)
    (U : ℕ → (D ⊕ A → GX × GZ) →+ (D ⊕ A → GX × GZ)) (hU : IsBipLayer π U)
    (Δ : ℕ) (τ : Loc → ℕ) (hτ : ∀ l, τ l ≤ Δ) (wires : Loc → Finset (D ⊕ A))
    (hwires : ∀ l, #(wires l) ≤ 2) (c : ℕ) (hc : ∀ t q, #{l | τ l = t ∧ q ∈ wires l} ≤ c)
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (Φ : Ω → Finset Loc) {p : ℝ}
    (hw : IsLocalStochastic (pushWeight w Φ) fun _ => p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Ω → Loc → D ⊕ A → GX × GZ) (hE : ∀ ω l, Layered.supp (E ω l) ⊆ wires l)
    (hEΦ : ∀ ω l, l ∉ Φ ω → E ω l = 0) :
    IsLocalStochastic (pushWeight w fun ω => Layered.supp (Layered.finalError U Δ τ E ω))
      fun _ => (c * (Δ + 1) ^ 2 : ℝ) * p ^ (1 / (2 * (Δ : ℝ) + 2)) := by
  classical
  let L : Loc → Finset (D ⊕ A) := fun l => bipCone π (τ l) Δ (wires l)
  have hK : ∀ l, #(L l) ≤ 2 * Δ + 2 := fun l => card_bipCone_le π (τ l) Δ (hwires l)
  have hM : ∀ o, #{l | o ∈ L l} ≤ c * (Δ + 1) ^ 2 := by
    intro o
    let backSet : Finset (D ⊕ A) := insert o ((range Δ).image fun s => π s o)
    have hback_card : #backSet ≤ Δ + 1 := by
      calc #backSet ≤ #((range Δ).image fun s => π s o) + 1 := card_insert_le _ _
        _ ≤ #(range Δ) + 1 := Nat.add_le_add_right card_image_le 1
        _ = Δ + 1 := by rw [card_range]
    have hsub : univ.filter (fun l => o ∈ L l) ⊆ (range (Δ + 1)).biUnion fun t =>
        backSet.biUnion fun q => univ.filter fun l => τ l = t ∧ q ∈ wires l := by
      intro l hl
      obtain ⟨q, hqW, hqo⟩ := exists_mem_of_mem_bipCone π hπ (mem_filter.1 hl).2
      have hqback : q ∈ backSet := by
        rcases hqo with rfl | ⟨s, hs, rfl⟩
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_image.2 ⟨s, mem_range.2 (Finset.mem_Ico.1 hs).2, rfl⟩)
      exact mem_biUnion.2 ⟨τ l, mem_range.2 (Nat.lt_succ_of_le (hτ l)),
        mem_biUnion.2 ⟨q, hqback, mem_filter.2 ⟨mem_univ _, rfl, hqW⟩⟩⟩
    calc #(univ.filter fun l => o ∈ L l)
        ≤ #((range (Δ + 1)).biUnion fun t => backSet.biUnion fun q =>
            univ.filter fun l => τ l = t ∧ q ∈ wires l) := card_le_card hsub
      _ ≤ ∑ t ∈ range (Δ + 1), #(backSet.biUnion fun q =>
            univ.filter fun l => τ l = t ∧ q ∈ wires l) := card_biUnion_le
      _ ≤ ∑ _t ∈ range (Δ + 1), c * (Δ + 1) := by
          refine sum_le_sum fun t _ => ?_
          calc _ ≤ ∑ q ∈ backSet, #(univ.filter fun l => τ l = t ∧ q ∈ wires l) := card_biUnion_le
            _ ≤ ∑ _q ∈ backSet, c := sum_le_sum fun q _ => hc t q
            _ = #backSet * c := by rw [sum_const, smul_eq_mul]
            _ ≤ (Δ + 1) * c := Nat.mul_le_mul_right _ hback_card
            _ = c * (Δ + 1) := mul_comm _ _
      _ = c * (Δ + 1) ^ 2 := by rw [sum_const, card_range, smul_eq_mul]; ring
  have hout : ∀ ω, Layered.supp (Layered.finalError U Δ τ E ω) ⊆ (Φ ω).biUnion L := by
    intro ω q hq
    obtain ⟨l, -, hql⟩ := mem_biUnion.1 (Layered.supp_sum_subset _ _ hq)
    have hlΦ : l ∈ Φ ω := by
      by_contra hl
      rw [hEΦ ω l hl, Layered.prop_zero] at hql
      simp [Layered.supp] at hql
    exact mem_biUnion.2 ⟨l, hlΦ, supp_prop_subset_bipCone π U hU (hτ l) (hE ω l) hql⟩
  have h := IsLocalStochastic.propagate w hw0 Φ hw hp0 hp1 L (K := 2 * Δ + 2)
    (by omega) hK hM _ hout
  convert h using 2
  push_cast
  rfl

/-- **Circuit-level depolarizing noise on a bipartite bare-ancilla extraction circuit**
(arXiv:2308.08648, SI, Theorem `thm:circuit-is-local-stochastic`; Pattison et al., Theorem 5.4):
exact exponent `1/(2Δ + 2)` and polynomial prefactor `c (Δ + 1)²`. -/
theorem isLocalStochastic_output_depolarizing (π : ℕ → D ⊕ A → D ⊕ A)
    (hπ : ∀ s q, π s (π s q) = q)
    (U : ℕ → (D ⊕ A → GX × GZ) →+ (D ⊕ A → GX × GZ)) (hU : IsBipLayer π U)
    (Δ : ℕ) (τ : Loc → ℕ) (hτ : ∀ l, τ l ≤ Δ) (wires : Loc → Finset (D ⊕ A))
    (hwires : ∀ l, #(wires l) ≤ 2) (c : ℕ) (hc : ∀ t q, #{l | τ l = t ∧ q ∈ wires l} ≤ c)
    (kind : Loc → LocType) (inj : ∀ l, (kind l).Err → D ⊕ A → GX × GZ)
    (hinj0 : ∀ l, inj l (kind l).triv = 0) (hinj : ∀ l x, Layered.supp (inj l x) ⊆ wires l)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLocalStochastic (pushWeight (productWeight fun l => (kind l).dist p)
        fun ω => Layered.supp (Layered.finalError U Δ τ
          (fun (ω : ∀ l, (kind l).Err) l => inj l (ω l)) ω))
      fun _ => (c * (Δ + 1) ^ 2 : ℝ) * p ^ (1 / (2 * (Δ : ℝ) + 2)) := by
  refine isLocalStochastic_output π hπ U hU Δ τ hτ wires hwires c hc _
    (fun ω => prod_nonneg fun l _ => (kind l).dist_nonneg hp0 hp1 (ω l))
    (faultSet (X := fun l => (kind l).Err) fun l => (kind l).triv)
    (isLocalStochastic_circuitDepolarizing kind hp0 hp1) hp0 hp1 _ (fun ω l => hinj l (ω l)) ?_
  intro ω l hl
  have : ω l = (kind l).triv := by
    by_contra h
    exact hl (by simp [faultSet, h])
  simp only [this, hinj0]

/-- Concrete `CNOT`-layer specialization of `isLocalStochastic_output_depolarizing` on
`D ⊕ A → GX × GZ` (for qubit Paulis, `GX = GZ = ZMod 2`): circuit-level depolarizing noise of
rate `p` through a depth-`Δ` unidirectional `D → A` bare-ancilla `CNOT` extraction circuit yields
local stochastic syndrome-data noise at rate `c (Δ + 1)² p^{1/(2Δ + 2)}`. -/
theorem isLocalStochastic_cnot_depolarizing (π : ℕ → D ⊕ A → D ⊕ A)
    (hπ : ∀ s q, π s (π s q) = q)
    (Δ : ℕ) (τ : Loc → ℕ) (hτ : ∀ l, τ l ≤ Δ) (wires : Loc → Finset (D ⊕ A))
    (hwires : ∀ l, #(wires l) ≤ 2) (c : ℕ) (hc : ∀ t q, #{l | τ l = t ∧ q ∈ wires l} ≤ c)
    (kind : Loc → LocType) (inj : ∀ l, (kind l).Err → D ⊕ A → GX × GZ)
    (hinj0 : ∀ l, inj l (kind l).triv = 0) (hinj : ∀ l x, Layered.supp (inj l x) ⊆ wires l)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLocalStochastic (pushWeight (productWeight fun l => (kind l).dist p)
        fun ω => Layered.supp (Layered.finalError (cnotLayer (GX := GX) (GZ := GZ) π) Δ τ
          (fun (ω : ∀ l, (kind l).Err) l => inj l (ω l)) ω))
      fun _ => (c * (Δ + 1) ^ 2 : ℝ) * p ^ (1 / (2 * (Δ : ℝ) + 2)) :=
  isLocalStochastic_output_depolarizing π hπ (cnotLayer π) (isBipLayer_cnotLayer π hπ)
    Δ τ hτ wires hwires c hc kind inj hinj0 hinj hp0 hp1

end Output

end Bipartite

end CircuitNoise
