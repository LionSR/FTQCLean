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

**Local fix (rate of `thm:circuit-is-local-stochastic`):** the rate proved for an arbitrary
depth-`Δ` circuit of one- and two-qubit gates is `c (Δ + 1) 2^Δ p^{1/2^{Δ+1}}` instead of the
cited `Δ 2^{Δ+1} p^{1/(2Δ+2)}`. The exponent `1/(2Δ+2)` needs a light cone of at most `2Δ + 2`
output coordinates, which a general depth-`Δ` circuit does not have (cones double in each layer);
it is a property of the particular single-ancilla extraction circuit and is not proved here. Given
such a cone bound `K` and a coverage bound `M`, `IsLocalStochastic.propagate` gives the rate
`M p^{1/K}`. Recorded in `docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`.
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

end CircuitNoise
