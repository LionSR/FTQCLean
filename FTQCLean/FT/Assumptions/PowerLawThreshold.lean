/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NonMarkovianLevelReduction

/-!
# The Aharonov–Kitaev–Preskill threshold for power-law correlated noise

Aharonov, Kitaev and Preskill (*Fault-tolerant quantum computation with long-range correlated
noise*, Phys. Rev. Lett. 96, 050504 (2006), `arXiv:quant-ph/0510231`) prove a threshold for
noise described by a Hamiltonian whose system-bath terms couple pairs of qubits (through a bath
with arbitrary memory), with strengths decaying as a power `d ^ (-α)` of the distance between the
qubits. The condition is that the total strength of the interactions of a qubit stays bounded
as the computer grows, which in `D` dimensions is `α > D`. Gottesman's Section 15.8.1 treats the
stochastic version (`IsLocalStochastic.pathWeight_pairs`, `PowerLaw.pairRate_le`); this file
treats the Hamiltonian version and puts it in the tower form of
`FTQCLean.FT.Assumptions.NonMarkovianLevelReduction`.

## The model

The evolution of the computer and its bath is an ordered product `M`, contractive in each
factor (ideal gates and bath evolution, interleaved with the interaction factors), applied to the
interaction factors `X j = exp (-i δ H_j)` of the interaction events `j` (a fine time step of
length `δ` of a term `H_j` coupling the qubits `x j` and `y j` and the bath). An event touches
the locations of its two qubits at its time (`pairSupp`). Expanding `X j = 1 + (X j - 1)` gives
`M X = ∑_Ω W_Ω` over the sets `Ω` of faulty locations (`coverWeight`, `sum_coverWeight`), with
`W_Ω` ideal at every event touching a location outside `Ω`
(`piecewise_eq_one_of_not_subset`).

## Results

* `coverSum_split`, `norm_coverSum_le`: **the operator covering bound**. A sum of operators over
  a set of fault paths cannot be bounded by enlarging the set, so the stochastic argument
  (`IsLocalStochastic.sum_cover_le`) does not apply. Instead the set of detailed fault paths
  making the locations of `S` faulty is decomposed exactly, location by location, according to
  the first event covering it; each piece is a multilinear expression bounded by the product of
  the insertion norms. With events touching at most `m` locations and insertion norms summing to
  `R ≤ 1` at every location, the bound is `R ^ ⌈#S / m⌉`.
* `isLocallyBounded_coverWeight`: the fault-path operators are locally bounded with rate `r`
  whenever `R ≤ r ^ m` (for pairs, `r = √R`).
* `sum_str_le`: **the AKP condition**: strengths `λ₀ d ^ (-α)` with at most `c r ^ (D - 1)`
  qubits at distance `r` and `α > D` have row sums at most `λ₀ (1 + c ∑ r ^ (D - 1 - α))`,
  independent of the number of qubits (`PowerLaw.tendsto_pairRate` is the divergence for
  `α ≤ D`).
* `sum_pairSupp_le`, `akp_isLocallyBounded`, `akp_powerLaw_isLocallyBounded`: **the fault-path
  bound**: the norm of the sum of all fault paths in which a given set of `s` locations is faulty
  is at most `akpRate ^ (s / 2)`, `akpRate = 2 N δ e^{δ η} Λ`, with `N` (fine step, qubit) pairs
  per location and `Λ` the bound on the row and column sums of the strengths.
* `akp_tower`, `akpThreshold`, `sqrt_akpRate_lt`, `akp_threshold`: **the threshold** in the
  library's tower form: if every level reduces a locally bounded rate `q` to `c q ^ (t + 1)`
  (Lemma 15.7, `NonMarkovianLevel.strip_step`), and the noise strength per location
  `N δ e^{δ η} λ₀` is below `akpThreshold c t c_D α D > 0`, then the simulated circuit has
  locally bounded fault-path operators with doubly exponentially decreasing rates, and its bad
  part is below any `ε > 0` at a high enough level.

## Remarks

* The rate is `√(akpRate)`, not `akpRate`: one event can make two locations faulty, and the
  bound for `s` faulty locations needs only `⌈s / 2⌉` events. This matches the stochastic pair
  model (Gottesman, p. 305, rate `√P`).
* Events with `x j = y j` are single-qubit terms (local non-Markovian noise); they are counted in
  the row sums through the self-strength `λ₀`.

## Scope

The factors of the fine-grained product are given, as in `FaultPathExpansion`, and the level
reductions of the tower are hypotheses, as in `NonMarkovianLevel.isLocallyBounded_tower`. The bound
for the time-ordered evolution of a continuous Hamiltonian, with terms on any number of qubits, is
`NonMarkovianLimit.isLocallyBounded_collectiveW`, and the threshold theorem for the concatenation of
any stabilizer code is `HilbertMB.StabKit.threshold_powerLaw_prep_gateSet`.

Sources:
* D. Aharonov, A. Kitaev, J. Preskill, *Fault-tolerant quantum computation with long-range
  correlated noise*, Phys. Rev. Lett. 96, 050504 (2006), `arXiv:quant-ph/0510231`;
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section
  15.8.1 (eq. (15.30)), Section 15.8.3 (Lemma 15.6, Lemma 15.7, Theorem 15.5) and Section 16.3;
* B. M. Terhal and G. Burkard, *Fault-tolerant quantum computation for local non-Markovian
  noise*, Phys. Rev. A 71, 012336 (2005).
-/

open Finset

namespace PowerLawThreshold

/-! ## Part 1: interaction events with several locations, the operator covering bound -/

section Cover

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {J Loc : Type*} [Fintype J]
  [LinearOrder J] [DecidableEq Loc]

/-- The sum of the evolution over the detailed fault paths `F` (sets of interaction events at
which the insertion `D` occurs) that contain `P`, avoid `Q` and make every location of `S`
faulty. -/
def coverSum (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A) (supp : J → Finset Loc)
    (D : J → A)
    (P Q : Finset J) (S : Finset Loc) : A :=
  ∑ F with P ⊆ F ∧ Disjoint F Q ∧ S ⊆ eventFaultPath supp F, M (F.piecewise D 1)

/-- The events that can make the location `l` faulty and are not excluded. -/
def coverers (supp : J → Finset Loc) (Q : Finset J) (l : Loc) : Finset J :=
  univ.filter fun j => l ∈ supp j ∧ j ∉ Q

/-- **The first-covering-event decomposition** (the analogue for interaction events of
Gottesman's eq. (15.50)): a location `l ∈ S` not yet covered by `P` is made faulty by a first
event `j` among those that can, and the earlier ones are absent. -/
theorem coverSum_split (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (supp : J → Finset Loc)
    (D : J → A) (P Q : Finset J) (S : Finset Loc) {l : Loc} (hl : l ∈ S) :
    coverSum M supp D P Q S = ∑ j ∈ coverers supp Q l,
      coverSum M supp D (insert j P) (Q ∪ (coverers supp Q l).filter (· < j)) S := by
  unfold coverSum
  set C := coverers supp Q l
  have hpair : (C : Set J).PairwiseDisjoint fun j => univ.filter fun F : Finset J =>
      insert j P ⊆ F ∧ Disjoint F (Q ∪ C.filter (· < j)) ∧ S ⊆ eventFaultPath supp F := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Function.onFun, disjoint_left]
    intro F hF₁ hF₂
    simp only [mem_filter, mem_univ, true_and] at hF₁ hF₂
    have key : ∀ a b : J, a ∈ C → insert a P ⊆ F → Disjoint F (Q ∪ C.filter (· < b)) → a < b →
        False := by
      intro a b ha hins hdis hab
      exact disjoint_left.mp hdis (hins (mem_insert_self a P))
        (mem_union_right _ (mem_filter.mpr ⟨ha, hab⟩))
    rcases lt_or_gt_of_ne hne with h | h
    · exact key j₁ j₂ hj₁ hF₁.1 hF₂.2.1 h
    · exact key j₂ j₁ hj₂ hF₂.1 hF₁.2.1 h
  rw [← sum_biUnion hpair]
  refine sum_congr ?_ fun _ _ => rfl
  ext F
  simp only [mem_filter, mem_univ, true_and, mem_biUnion]
  constructor
  · rintro ⟨hP, hQ, hS⟩
    obtain ⟨j₀, hj₀F, hlj₀⟩ := mem_eventFaultPath.mp (hS hl)
    have hne : (F.filter fun j => l ∈ supp j).Nonempty := ⟨j₀, mem_filter.mpr ⟨hj₀F, hlj₀⟩⟩
    set j := (F.filter fun j => l ∈ supp j).min' hne
    have hjm := mem_filter.mp ((F.filter fun j => l ∈ supp j).min'_mem hne)
    have hjQ : j ∉ Q := fun h => disjoint_left.mp hQ hjm.1 h
    refine ⟨j, mem_filter.mpr ⟨mem_univ _, hjm.2, hjQ⟩, insert_subset hjm.1 hP, ?_, hS⟩
    rw [disjoint_union_right]
    refine ⟨hQ, disjoint_left.mpr fun j' hj'F hj' => ?_⟩
    have hj' := mem_filter.mp hj'
    have hle : j ≤ j' := min'_le _ _ (mem_filter.mpr ⟨hj'F, (mem_filter.mp hj'.1).2.1⟩)
    exact absurd hj'.2 (not_lt.mpr hle)
  · rintro ⟨j, -, hins, hdis, hS⟩
    exact ⟨(subset_insert j P).trans hins, (disjoint_union_right.mp hdis).1, hS⟩

/-- With every location of `S` already covered by `P`, the covering condition is automatic and
the sum is the evolution with `D` on `P`, the identity on `Q` and the full interaction
elsewhere. -/
theorem coverSum_of_subset (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (supp : J → Finset Loc)
    (D : J → A) {P Q : Finset J} (hPQ : Disjoint P Q) {S : Finset Loc}
    (hS : S ⊆ eventFaultPath supp P) :
    coverSum M supp D P Q S =
      M (fun j => if j ∈ P then D j else if j ∈ Q then 1 else D j + 1) := by
  unfold coverSum
  have h := FaultPathExpansion.sum_piecewise_subset_disjoint M D 1 hPQ
  simp only [Pi.one_apply] at h
  rw [← h]
  refine sum_congr (filter_congr fun F _ => ?_) fun _ _ => rfl
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, hS.trans (biUnion_subset_biUnion_of_subset_left _ h1)⟩

omit [Fintype J] in
theorem eventFaultPath_insert (supp : J → Finset Loc) (j : J) (P : Finset J) :
    eventFaultPath supp (insert j P) = supp j ∪ eventFaultPath supp P := by
  simp [eventFaultPath, biUnion_insert]

/-- **The covering bound for operators** (the operator form of `IsLocalStochastic.sum_cover_le`,
for the interaction expansion of Aharonov, Kitaev and Preskill). Let the evolution `M` be
contractive in each factor, every factor `X j` a contraction, every event touch at most `m`
locations, and the insertions `X j - 1` of the events touching any one location have total norm
at most `R ≤ 1`. Then for every `k` with `m k < #(S \ cover P) + m`, the sum over the detailed
fault paths containing `P`, avoiding `Q` and covering `S` has norm at most
`(∏ j ∈ P, ‖X j - 1‖) * R ^ k`. Unlike the stochastic case, the set of fault paths summed over
cannot be enlarged; it is decomposed exactly by `coverSum_split`. -/
theorem norm_coverSum_le [NormOneClass A] (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖) (supp : J → Finset Loc) (X : J → A)
    (hX : ∀ j, ‖X j‖ ≤ 1) {m : ℕ} (hm : ∀ j, #(supp j) ≤ m) {R : ℝ} (hR0 : 0 ≤ R)
    (hR1 : R ≤ 1) (hR : ∀ l, ∑ j with l ∈ supp j, ‖X j - 1‖ ≤ R) (S : Finset Loc) :
    ∀ n (P Q : Finset J), Disjoint P Q → #(S \ eventFaultPath supp P) = n →
      ∀ k, m * k < n + m →
        ‖coverSum M supp (fun j => X j - 1) P Q S‖ ≤ (∏ j ∈ P, ‖X j - 1‖) * R ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P Q hPQ hn k hk
  have hprod0 : 0 ≤ ∏ j ∈ P, ‖X j - 1‖ := prod_nonneg fun j _ => norm_nonneg _
  by_cases h0 : n = 0
  · subst h0
    have hk0 : k = 0 := by
      rcases k with _ | k
      · rfl
      · have := Nat.le_mul_of_pos_right m (show 0 < k + 1 by omega)
        omega
    subst hk0
    have hS : S ⊆ eventFaultPath supp P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hn)
    rw [coverSum_of_subset M supp _ hPQ hS, pow_zero, mul_one]
    refine (hM _).trans ?_
    calc ∏ j, ‖(if j ∈ P then X j - 1 else if j ∈ Q then 1 else X j - 1 + 1)‖
        ≤ ∏ j, (if j ∈ P then ‖X j - 1‖ else 1) := by
          refine prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
          split_ifs
          · exact le_rfl
          · rw [norm_one]
          · rw [sub_add_cancel]
            exact hX j
      _ = ∏ j ∈ P, ‖X j - 1‖ := by rw [prod_ite_mem, univ_inter]
  · obtain ⟨l, hl⟩ := card_pos.mp (by omega : 0 < #(S \ eventFaultPath supp P))
    rw [mem_sdiff] at hl
    rw [coverSum_split M supp _ P Q S hl.1]
    set C := coverers supp Q l
    have hCP : ∀ j ∈ C, j ∉ P := fun j hj hjP =>
      hl.2 (mem_eventFaultPath.mpr ⟨j, hjP, (mem_filter.mp hj).2.1⟩)
    -- the bound for each first covering event
    have hterm : ∀ j ∈ C, ∀ k', m * k' < #(S \ eventFaultPath supp (insert j P)) + m →
        ‖coverSum M supp (fun j => X j - 1) (insert j P) (Q ∪ C.filter (· < j)) S‖ ≤
          ‖X j - 1‖ * ((∏ i ∈ P, ‖X i - 1‖) * R ^ k') := by
      intro j hj k' hk'
      have hlt : #(S \ eventFaultPath supp (insert j P)) < n := by
        rw [← hn]
        refine card_lt_card ⟨sdiff_subset_sdiff subset_rfl ?_, fun h => ?_⟩
        · rw [eventFaultPath_insert]
          exact subset_union_right
        · have hlmem : l ∈ S \ eventFaultPath supp P := mem_sdiff.mpr hl
          have := mem_sdiff.mp (h hlmem)
          refine this.2 ?_
          rw [eventFaultPath_insert]
          exact mem_union_left _ (mem_filter.mp hj).2.1
      have hdisj : Disjoint (insert j P) (Q ∪ C.filter (· < j)) := by
        rw [disjoint_insert_left, disjoint_union_right]
        refine ⟨fun h => ?_, ⟨hPQ, disjoint_left.mpr fun i hiP hi =>
          hCP i (mem_filter.mp hi).1 hiP⟩⟩
        rcases mem_union.mp h with h | h
        · exact (mem_filter.mp hj).2.2 h
        · exact lt_irrefl j (mem_filter.mp h).2
      have h := ih _ hlt (insert j P) _ hdisj rfl k' hk'
      rw [prod_insert (hCP j hj)] at h
      rw [mul_assoc] at h
      exact h
    have hcard : ∀ j ∈ C, n ≤ #(S \ eventFaultPath supp (insert j P)) + m := by
      intro j hj
      rw [← hn]
      calc #(S \ eventFaultPath supp P)
          ≤ #((S \ eventFaultPath supp (insert j P)) ∪ supp j) := by
            refine card_le_card fun i hi => ?_
            rw [mem_sdiff] at hi
            by_cases hij : i ∈ supp j
            · exact mem_union_right _ hij
            · refine mem_union_left _ (mem_sdiff.mpr ⟨hi.1, fun h => ?_⟩)
              rw [eventFaultPath_insert] at h
              rcases mem_union.mp h with h | h
              · exact hij h
              · exact hi.2 h
        _ ≤ #(S \ eventFaultPath supp (insert j P)) + #(supp j) := card_union_le _ _
        _ ≤ #(S \ eventFaultPath supp (insert j P)) + m := Nat.add_le_add_left (hm j) _
    have hsumC : ∑ j ∈ C, ‖X j - 1‖ ≤ R :=
      (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp hj).2.1⟩) fun _ _ _ => norm_nonneg _).trans (hR l)
    refine (norm_sum_le _ _).trans ?_
    rcases k with _ | k
    · -- `k = 0`: every term is bounded with `k' = 0`, and `R ≤ 1`
      calc ∑ j ∈ C, ‖coverSum M supp (fun j => X j - 1) (insert j P) (Q ∪ C.filter (· < j)) S‖
          ≤ ∑ j ∈ C, ‖X j - 1‖ * ((∏ i ∈ P, ‖X i - 1‖) * R ^ 0) :=
            sum_le_sum fun j hj => hterm j hj 0 (by rw [mul_zero]; have := hcard j hj; omega)
        _ = (∑ j ∈ C, ‖X j - 1‖) * (∏ i ∈ P, ‖X i - 1‖) := by rw [← sum_mul]; simp
        _ ≤ R * (∏ i ∈ P, ‖X i - 1‖) := mul_le_mul_of_nonneg_right hsumC hprod0
        _ ≤ (∏ i ∈ P, ‖X i - 1‖) * R ^ 0 := by rw [pow_zero, mul_one]; nlinarith
    · calc ∑ j ∈ C, ‖coverSum M supp (fun j => X j - 1) (insert j P) (Q ∪ C.filter (· < j)) S‖
          ≤ ∑ j ∈ C, ‖X j - 1‖ * ((∏ i ∈ P, ‖X i - 1‖) * R ^ k) := by
            refine sum_le_sum fun j hj => hterm j hj k ?_
            have h1 := hcard j hj
            have h2 : m * (k + 1) = m * k + m := by ring
            omega
        _ = (∑ j ∈ C, ‖X j - 1‖) * ((∏ i ∈ P, ‖X i - 1‖) * R ^ k) := by rw [← sum_mul]
        _ ≤ R * ((∏ i ∈ P, ‖X i - 1‖) * R ^ k) :=
            mul_le_mul_of_nonneg_right hsumC (mul_nonneg hprod0 (pow_nonneg hR0 k))
        _ = (∏ i ∈ P, ‖X i - 1‖) * R ^ (k + 1) := by ring

end Cover


/-! ## Part 2: the fault-path operators of an interaction expansion -/

section Weight

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {J Loc : Type*} [Fintype J]
  [LinearOrder J] [DecidableEq Loc]

/-- The fault-path operator `W_Ω` of an expansion in interaction events: the evolution `M` with
the insertion `X j - 1` at the events of `F` and the identity at the other events, summed over
the detailed fault paths `F` whose events make exactly the locations of `Ω` faulty (Aharonov,
Kitaev and Preskill, Section III; Gottesman, eqs. (15.46)-(15.49) for events on one location). -/
def coverWeight (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A) (supp : J → Finset Loc)
    (X : J → A)
    (Ω : Finset Loc) : A :=
  ∑ F : Finset J with eventFaultPath supp F = Ω, M (F.piecewise (fun j => X j - 1) 1)

/-- The fault-path operators sum to the evolution: `U = ∑ Ω, W_Ω`. -/
theorem sum_coverWeight [Fintype Loc] (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (supp : J → Finset Loc) (X : J → A) : ∑ Ω, coverWeight M supp X Ω = M X := by
  unfold coverWeight
  rw [sum_fiberwise_of_maps_to (g := eventFaultPath supp) (fun _ _ => mem_univ _)]
  conv_rhs => rw [show X = (fun j => X j - 1) + 1 by funext j; simp]
  rw [M.map_add_univ]

omit [Fintype J] [NormedAlgebra ℂ A] in
/-- `W_Ω` performs the fault-free evolution at every event touching a location outside `Ω`. -/
theorem piecewise_eq_one_of_not_subset {supp : J → Finset Loc} {X : J → A} {F : Finset J}
    {Ω : Finset Loc} (hF : eventFaultPath supp F = Ω) {j : J} (hj : ¬ supp j ⊆ Ω) :
    F.piecewise (fun j => X j - 1) 1 j = 1 := by
  have hjF : j ∉ F := fun h => hj (hF ▸ subset_biUnion_of_mem supp h)
  simp [Finset.piecewise, hjF]

/-- The superset sums of the fault-path operators. -/
theorem sum_superset_coverWeight [Fintype Loc]
    (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (supp : J → Finset Loc) (X : J → A) (S : Finset Loc) :
    ∑ Ω with S ⊆ Ω, coverWeight M supp X Ω = coverSum M supp (fun j => X j - 1) ∅ ∅ S := by
  unfold coverWeight coverSum
  symm
  rw [← sum_fiberwise_of_maps_to
    (s := univ.filter fun F : Finset J => ∅ ⊆ F ∧ Disjoint F ∅ ∧ S ⊆ eventFaultPath supp F)
    (t := univ.filter fun Ω : Finset Loc => S ⊆ Ω) (g := eventFaultPath supp)
    (fun F hF => by simp only [mem_filter, mem_univ, true_and] at hF ⊢; exact hF.2.2)]
  refine sum_congr rfl fun Ω hΩ => ?_
  rw [filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext F
  simp only [mem_filter, mem_univ, true_and, empty_subset, disjoint_empty_right]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨h ▸ (mem_filter.mp hΩ).2, h⟩

/-- **Interaction events touching at most `m` locations give locally bounded fault-path
operators** (Aharonov, Kitaev and Preskill, the bound on the sum of the fault paths with
specified faulty locations; the operator form of `IsLocalStochastic.pathWeight`). If the
evolution is contractive in each factor, every interaction factor is a contraction, every event
touches at most `m ≥ 1` locations, and the insertions of the events touching any one location
have total norm at most `R ≤ r ^ m`, `0 ≤ r ≤ 1`, then the operators `W_Ω` are locally bounded
with the rate `r`: `‖∑_{Ω ⊇ S} W_Ω‖ ≤ r ^ #S`. For pair interactions (`m = 2`) the rate is
`√R`. -/
theorem isLocallyBounded_coverWeight [Fintype Loc] [NormOneClass A]
    (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A) (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖)
    (supp : J → Finset Loc) (X : J → A) (hX : ∀ j, ‖X j‖ ≤ 1) {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ j, #(supp j) ≤ m) {R r : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ l, ∑ j with l ∈ supp j, ‖X j - 1‖ ≤ R) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hRr : R ≤ r ^ m) :
    IsLocallyBounded (coverWeight M supp X) fun _ => r := by
  intro S
  rw [sum_superset_coverWeight, prod_const]
  have hR1 : R ≤ 1 := hRr.trans (pow_le_one₀ hr0 hr1)
  set n := #S + m - 1
  have hdm := Nat.div_add_mod n m
  have hmod := Nat.mod_lt n hm0
  generalize n / m = k at hdm
  generalize n % m = k' at hdm hmod
  have hk : m * k < #S + m := by omega
  have hk' : #S ≤ m * k := by omega
  have h := norm_coverSum_le M hM supp X hX hm hR0 hR1 hR S #S ∅ ∅ (disjoint_empty_left _)
    (by simp [eventFaultPath]) k hk
  rw [prod_empty, one_mul] at h
  calc ‖coverSum M supp (fun j => X j - 1) ∅ ∅ S‖ ≤ R ^ k := h
    _ ≤ (r ^ m) ^ k := pow_le_pow_left₀ hR0 hRr k
    _ = r ^ (m * k) := by rw [pow_mul]
    _ ≤ r ^ #S := pow_le_pow_of_le_one hr0 hr1 hk'

end Weight


/-! ## Part 3: pair interactions decaying as a power of the distance -/

section PowerLawSums

/-- **The Aharonov–Kitaev–Preskill summability condition** (quant-ph/0510231, the condition
`α > D`; Gottesman, eq. (15.30)). If the strength of the interaction between qubits `x ≠ y` at
distance `d x y ≥ 1` is at most `λ₀ d ^ (-α)`, a qubit's self-interaction is at most `λ₀`, at most
`c r ^ (D - 1)` qubits lie at distance `r` from any qubit, and `D < α`, then the total strength of
the interactions of a qubit is at most `λ₀ (1 + c ∑ r ^ (D - 1 - α))`, a bound independent of the
number of qubits. -/
theorem sum_str_le {Q : Type*} [Fintype Q] (d : Q → Q → ℕ)
    (hd : ∀ x y, x ≠ y → 1 ≤ d x y) {c lam₀ α D : ℝ} (hD : D < α) (hc : 0 ≤ c)
    (hlam₀ : 0 ≤ lam₀)
    (hcount : ∀ x (r : ℕ), 1 ≤ r → (#(univ.filter fun y => d x y = r) : ℝ) ≤ c * (r : ℝ) ^ (D - 1))
    (str : Q → Q → ℝ) (hstr : ∀ x y, x ≠ y → str x y ≤ lam₀ * (d x y : ℝ) ^ (-α))
    (hself : ∀ x, str x x ≤ lam₀) (x : Q) :
    ∑ y, str x y ≤ lam₀ * (1 + c * ∑' r : ℕ, (r : ℝ) ^ (D - 1 - α)) := by
  classical
  set R := univ.sup (d x)
  have hmaps : ∀ y ∈ univ.erase x, d x y ∈ Icc 1 R := fun y hy =>
    mem_Icc.mpr ⟨hd x y (Ne.symm (ne_of_mem_erase hy)), le_sup (mem_univ y)⟩
  set N : ℕ → ℝ := fun r => (#((univ.erase x).filter fun y => d x y = r) : ℝ)
  have hrest : ∑ y ∈ univ.erase x, str x y ≤ PowerLaw.pairRate N lam₀ α R := by
    calc ∑ y ∈ univ.erase x, str x y
        ≤ ∑ y ∈ univ.erase x, lam₀ * (d x y : ℝ) ^ (-α) :=
          sum_le_sum fun y hy => hstr x y (Ne.symm (ne_of_mem_erase hy))
      _ = ∑ r ∈ Icc 1 R, ∑ y ∈ (univ.erase x).filter fun y => d x y = r,
            lam₀ * (d x y : ℝ) ^ (-α) := (sum_fiberwise_of_maps_to hmaps _).symm
      _ = PowerLaw.pairRate N lam₀ α R := by
          unfold PowerLaw.pairRate
          refine sum_congr rfl fun r _ => ?_
          rw [sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2], sum_const, nsmul_eq_mul]
  have hN : ∀ r : ℕ, 1 ≤ r → N r ≤ c * (r : ℝ) ^ (D - 1) := fun r hr =>
    le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (erase_subset x univ))))
      (hcount x r hr)
  have hpr := PowerLaw.pairRate_le hD hc hlam₀ hN R
  rw [← add_sum_erase _ _ (mem_univ x)]
  calc str x x + ∑ y ∈ univ.erase x, str x y
      ≤ lam₀ + c * lam₀ * ∑' r : ℕ, (r : ℝ) ^ (D - 1 - α) := add_le_add (hself x) (hrest.trans hpr)
    _ = lam₀ * (1 + c * ∑' r : ℕ, (r : ℝ) ^ (D - 1 - α)) := by ring

end PowerLawSums

/-! ## Part 4: the Aharonov–Kitaev–Preskill noise model -/

section AKP

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {J Q Loc : Type*} [Fintype J]
  [LinearOrder J] [Fintype Q] [DecidableEq Q] [DecidableEq Loc]

/-- The locations touched by the interaction event `j`: the locations of its two qubits `x j`
and `y j` at its fine time step `time j` (one location when `x j = y j`, or when both qubits are
in the same gate). -/
def pairSupp (loc : Q → ℕ → Loc) (time : J → ℕ) (x y : J → Q) (j : J) : Finset Loc :=
  {loc (x j) (time j), loc (y j) (time j)}

omit [Fintype J] [LinearOrder J] [Fintype Q] [DecidableEq Q] in
theorem card_pairSupp_le (loc : Q → ℕ → Loc) (time : J → ℕ) (x y : J → Q) (j : J) :
    #(pairSupp loc time x y j) ≤ 2 :=
  card_le_two

omit [LinearOrder J] [DecidableEq Q] in
/-- **The rate of the events touching one location.** If at most one event couples a given
ordered pair of qubits at a given fine step, every location contains at most `N` (fine step,
qubit) pairs, and the insertion of each event is at most `κ` times the strength of its pair,
whose row and column sums are at most `Λ`, then the events touching any one location have total
insertion norm at most `2 N κ Λ`. -/
theorem sum_pairSupp_le (loc : Q → ℕ → Loc) (time : J → ℕ) (x y : J → Q)
    (hinj : Function.Injective fun j => ((time j, x j), y j)) {T : ℕ} (htime : ∀ j, time j < T)
    {N : ℕ} (hN : ∀ l, #((range T ×ˢ univ).filter fun tq : ℕ × Q => loc tq.2 tq.1 = l) ≤ N)
    (b : J → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (str : Q → Q → ℝ) (hstr0 : ∀ u v, 0 ≤ str u v)
    (hb : ∀ j, b j ≤ κ * str (x j) (y j)) (hb0 : ∀ j, 0 ≤ b j) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hrow : ∀ u, ∑ v, str u v ≤ Λ) (hcol : ∀ v, ∑ u, str u v ≤ Λ) (l : Loc) :
    ∑ j with l ∈ pairSupp loc time x y j, b j ≤ 2 * N * κ * Λ := by
  classical
  set U : Finset ((ℕ × Q) × Q) :=
    ((range T ×ˢ univ).filter fun tq : ℕ × Q => loc tq.2 tq.1 = l) ×ˢ univ
  have helper : ∀ (g : J → (ℕ × Q) × Q), Function.Injective g → ∀ (Sj : Finset J),
      (∀ j ∈ Sj, g j ∈ U) → ∀ (f : (ℕ × Q) × Q → ℝ), (∀ z, 0 ≤ f z) →
      (∀ j, b j ≤ κ * f (g j)) → (∀ tq, ∑ v, f (tq, v) ≤ Λ) →
      ∑ j ∈ Sj, b j ≤ N * κ * Λ := by
    intro g hg Sj hSj f hf0 hbf hfΛ
    calc ∑ j ∈ Sj, b j ≤ ∑ j ∈ Sj, κ * f (g j) := sum_le_sum fun j _ => hbf j
      _ = κ * ∑ z ∈ Sj.image g, f z := by rw [sum_image fun a _ b _ h => hg h, mul_sum]
      _ ≤ κ * ∑ z ∈ U, f z := mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hSj) fun z _ _ => hf0 z) hκ
      _ = κ * ∑ tq ∈ (range T ×ˢ univ).filter (fun tq : ℕ × Q => loc tq.2 tq.1 = l),
            ∑ v, f (tq, v) := by rw [sum_product]
      _ ≤ κ * ∑ _tq ∈ (range T ×ˢ univ).filter (fun tq : ℕ × Q => loc tq.2 tq.1 = l), Λ :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun tq _ => hfΛ tq) hκ
      _ ≤ κ * (N * Λ) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hN l) hΛ) hκ
      _ = N * κ * Λ := by ring
  set S₁ := univ.filter fun j => loc (x j) (time j) = l
  set S₂ := univ.filter fun j => loc (y j) (time j) = l
  have hsub : (univ.filter fun j => l ∈ pairSupp loc time x y j) ⊆ S₁ ∪ S₂ := by
    intro j hj
    have := (mem_filter.mp hj).2
    simp only [pairSupp, mem_insert, mem_singleton] at this
    rcases this with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h.symm⟩)
  have h₁ : ∑ j ∈ S₁, b j ≤ N * κ * Λ :=
    helper _ hinj S₁ (fun j hj => mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (htime j), mem_univ _⟩, (mem_filter.mp hj).2⟩, mem_univ _⟩)
      (fun z => str z.1.2 z.2) (fun z => hstr0 _ _) hb (fun tq => hrow tq.2)
  have hinj₂ : Function.Injective fun j => ((time j, y j), x j) := by
    intro j j' h
    simp only [Prod.mk.injEq] at h
    exact hinj (by simp only [h])
  have h₂ : ∑ j ∈ S₂, b j ≤ N * κ * Λ :=
    helper _ hinj₂ S₂ (fun j hj => mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (htime j), mem_univ _⟩, (mem_filter.mp hj).2⟩, mem_univ _⟩)
      (fun z => str z.2 z.1.2) (fun z => hstr0 _ _) hb (fun tq => hcol tq.2)
  calc ∑ j with l ∈ pairSupp loc time x y j, b j ≤ ∑ j ∈ S₁ ∪ S₂, b j :=
        sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hb0 j
    _ ≤ ∑ j ∈ S₁, b j + ∑ j ∈ S₂, b j := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun j _ => hb0 j)
    _ ≤ 2 * N * κ * Λ := by linarith

end AKP


/-! ## Part 5: Hamiltonian interaction steps and the fault-path bound -/

section Hamiltonian

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]
  {J Q Loc : Type*} [Fintype J] [LinearOrder J] [Fintype Q] [Fintype Loc] [DecidableEq Loc]

/-- The interaction factor `exp (-i δ H_j)` of the event `j`, a fine step of length `δ` of the
system-bath interaction term `H_j` coupling the qubits `x j` and `y j` (and the bath). -/
noncomputable def stepFactor (δ : ℝ) (H : J → A) (j : J) : A :=
  NormedSpace.exp ((-(δ : ℂ) * Complex.I) • H j)

omit [Fintype J] [LinearOrder J] in
theorem norm_stepFactor_sub_one_le {δ η : ℝ} (hδ : 0 ≤ δ) {H : J → A} {j : J}
    (hHη : ‖H j‖ ≤ η) : ‖stepFactor δ H j - 1‖ ≤ δ * Real.exp (δ * η) * ‖H j‖ := by
  have hn : ‖(-(δ : ℂ) * Complex.I) • H j‖ = δ * ‖H j‖ := by
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hδ]
  calc ‖stepFactor δ H j - 1‖ ≤ Real.exp ‖(-(δ : ℂ) * Complex.I) • H j‖ - 1 :=
        FaultPathExpansion.norm_exp_sub_one_le _
    _ ≤ ‖(-(δ : ℂ) * Complex.I) • H j‖ * Real.exp ‖(-(δ : ℂ) * Complex.I) • H j‖ :=
        FaultPathExpansion.exp_sub_one_le_mul_exp
    _ = δ * ‖H j‖ * Real.exp (δ * ‖H j‖) := by rw [hn]
    _ ≤ δ * ‖H j‖ * Real.exp (δ * η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hHη hδ))
          (mul_nonneg hδ (norm_nonneg _))
    _ = δ * Real.exp (δ * η) * ‖H j‖ := by ring

/-- The rate `2 N δ e^{δ η} Λ` of the events touching one location: `N` (fine step, qubit) pairs
per location, steps of length `δ`, interaction strengths at most `η`, with row and column sums
at most `Λ`. -/
noncomputable def akpRate (N : ℕ) (δ η Λ : ℝ) : ℝ :=
  2 * N * (δ * Real.exp (δ * η)) * Λ

theorem akpRate_nonneg (N : ℕ) {δ η Λ : ℝ} (hδ : 0 ≤ δ) (hΛ : 0 ≤ Λ) : 0 ≤ akpRate N δ η Λ := by
  unfold akpRate
  positivity

omit [LinearOrder J] [Fintype Loc] in
theorem sum_stepFactor_le (loc : Q → ℕ → Loc) (time : J → ℕ) (x y : J → Q)
    (hinj : Function.Injective fun j => ((time j, x j), y j)) {T : ℕ} (htime : ∀ j, time j < T)
    {N : ℕ} (hN : ∀ l, #((range T ×ˢ univ).filter fun tq : ℕ × Q => loc tq.2 tq.1 = l) ≤ N)
    (H : J → A) {δ η Λ : ℝ} (hδ : 0 ≤ δ) (str : Q → Q → ℝ) (hstr0 : ∀ u v, 0 ≤ str u v)
    (hH : ∀ j, ‖H j‖ ≤ str (x j) (y j)) (hstrη : ∀ j, str (x j) (y j) ≤ η) (hΛ : 0 ≤ Λ)
    (hrow : ∀ u, ∑ v, str u v ≤ Λ) (hcol : ∀ v, ∑ u, str u v ≤ Λ) (l : Loc) :
    ∑ j with l ∈ pairSupp loc time x y j, ‖stepFactor δ H j - 1‖ ≤ akpRate N δ η Λ :=
  sum_pairSupp_le loc time x y hinj htime hN (fun j => ‖stepFactor δ H j - 1‖)
    (mul_nonneg hδ (Real.exp_pos _).le) str hstr0
    (fun j => (norm_stepFactor_sub_one_le hδ ((hH j).trans (hstrη j))).trans
      (mul_le_mul_of_nonneg_left (hH j) (mul_nonneg hδ (Real.exp_pos _).le)))
    (fun _ => norm_nonneg _) hΛ hrow hcol l

/-- **The AKP fault-path bound** (Aharonov, Kitaev and Preskill, quant-ph/0510231, for
Hamiltonians with two-qubit system-bath terms; Gottesman, Section 15.8.1 for the stochastic
form). Let the evolution of the computer and its bath be an ordered product, contractive in each
factor (ideal gates and bath evolution interleaved with the interaction factors), and let every
interaction event `j` be a fine step `exp (-i δ H_j)` (a contraction) of a term coupling the
qubits `x j` and `y j` with `‖H_j‖ ≤ str (x j) (y j)`. If the strengths have row and column sums
at most `Λ` and `akpRate N δ η Λ ≤ 1`, then the fault-path operators of the locations are locally
bounded with the rate `√(akpRate N δ η Λ)`: the norm of the sum of all fault paths in which the
locations of `S` are faulty is at most `akpRate ^ (#S / 2)`. The rate depends on the size of the
computer only through `Λ`. -/
theorem akp_isLocallyBounded (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖) (loc : Q → ℕ → Loc) (time : J → ℕ) (x y : J → Q)
    (hinj : Function.Injective fun j => ((time j, x j), y j)) {T : ℕ} (htime : ∀ j, time j < T)
    {N : ℕ} (hN : ∀ l, #((range T ×ˢ univ).filter fun tq : ℕ × Q => loc tq.2 tq.1 = l) ≤ N)
    (H : J → A) {δ η Λ : ℝ} (hδ : 0 ≤ δ) (hX : ∀ j, ‖stepFactor δ H j‖ ≤ 1)
    (str : Q → Q → ℝ) (hstr0 : ∀ u v, 0 ≤ str u v) (hH : ∀ j, ‖H j‖ ≤ str (x j) (y j))
    (hstrη : ∀ j, str (x j) (y j) ≤ η) (hΛ : 0 ≤ Λ) (hrow : ∀ u, ∑ v, str u v ≤ Λ)
    (hcol : ∀ v, ∑ u, str u v ≤ Λ) (h1 : akpRate N δ η Λ ≤ 1) :
    IsLocallyBounded (coverWeight M (pairSupp loc time x y) (stepFactor δ H))
      fun _ => √(akpRate N δ η Λ) :=
  isLocallyBounded_coverWeight M hM _ _ hX two_pos (card_pairSupp_le loc time x y)
    (akpRate_nonneg N hδ hΛ)
    (sum_stepFactor_le loc time x y hinj htime hN H hδ str hstr0 hH hstrη hΛ hrow hcol)
    (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h1) (Real.sq_sqrt (akpRate_nonneg N hδ hΛ)).ge

/-- The bound on the total strength of a qubit's interactions under the power law. -/
noncomputable def powerLawSum (lam₀ c α D : ℝ) : ℝ :=
  lam₀ * (1 + c * ∑' r : ℕ, (r : ℝ) ^ (D - 1 - α))

theorem powerLawSum_nonneg {lam₀ c α D : ℝ} (hlam₀ : 0 ≤ lam₀) (hc : 0 ≤ c) :
    0 ≤ powerLawSum lam₀ c α D := by
  unfold powerLawSum
  have : 0 ≤ ∑' r : ℕ, (r : ℝ) ^ (D - 1 - α) :=
    tsum_nonneg fun r => Real.rpow_nonneg (Nat.cast_nonneg r) _
  positivity

/-- **The AKP fault-path bound for power-law interactions** (quant-ph/0510231, with the
condition `α > D`). For qubits in a `D`-dimensional arrangement (at most `c r ^ (D - 1)` qubits at
distance `r` from any qubit, distance symmetric), pair interactions of strength at most
`λ₀ d ^ (-α)` and self-interactions at most `λ₀`, with `α > D`, the fault-path operators are
locally bounded with the rate `√(2 N δ e^{δ η} λ₀ (1 + c ∑ r ^ (D - 1 - α)))`, independent of the
number of qubits. -/
theorem akp_powerLaw_isLocallyBounded (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖) (loc : Q → ℕ → Loc) (time : J → ℕ) (x y : J → Q)
    (hinj : Function.Injective fun j => ((time j, x j), y j)) {T : ℕ} (htime : ∀ j, time j < T)
    {N : ℕ} (hN : ∀ l, #((range T ×ˢ univ).filter fun tq : ℕ × Q => loc tq.2 tq.1 = l) ≤ N)
    (H : J → A) {δ η : ℝ} (hδ : 0 ≤ δ) (hX : ∀ j, ‖stepFactor δ H j‖ ≤ 1)
    (d : Q → Q → ℕ) (hdsymm : ∀ u v, d u v = d v u) (hd : ∀ u v, u ≠ v → 1 ≤ d u v)
    {c lam₀ α D : ℝ} (hD : D < α) (hc : 0 ≤ c) (hlam₀ : 0 ≤ lam₀)
    (hcount : ∀ u (r : ℕ), 1 ≤ r → (#(univ.filter fun v => d u v = r) : ℝ) ≤ c * (r : ℝ) ^ (D - 1))
    (str : Q → Q → ℝ) (hstr0 : ∀ u v, 0 ≤ str u v)
    (hstr : ∀ u v, u ≠ v → str u v ≤ lam₀ * (d u v : ℝ) ^ (-α)) (hself : ∀ u, str u u ≤ lam₀)
    (hH : ∀ j, ‖H j‖ ≤ str (x j) (y j)) (hstrη : ∀ j, str (x j) (y j) ≤ η)
    (h1 : akpRate N δ η (powerLawSum lam₀ c α D) ≤ 1) :
    IsLocallyBounded (coverWeight M (pairSupp loc time x y) (stepFactor δ H))
      fun _ => √(akpRate N δ η (powerLawSum lam₀ c α D)) := by
  refine akp_isLocallyBounded M hM loc time x y hinj htime hN H hδ hX str hstr0 hH hstrη
    (powerLawSum_nonneg hlam₀ hc) (fun u => ?_) (fun v => ?_) h1
  · exact sum_str_le d hd hD hc hlam₀ hcount str hstr hself u
  · exact sum_str_le d hd hD hc hlam₀ hcount (fun v u => str u v)
      (fun v u huv => by rw [hdsymm v u]; exact hstr u v (Ne.symm huv)) hself v

end Hamiltonian

/-! ## Part 6: the threshold for power-law correlated noise -/

section Threshold

open NonMarkovianLevel

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]
  {J Q : Type*} [Fintype J] [LinearOrder J] [Fintype Q]
  {Loc : ℕ → Type*} [∀ k, Fintype (Loc k)] [∀ k, DecidableEq (Loc k)]

/-- **The AKP threshold theorem in tower form** (Aharonov, Kitaev and Preskill, quant-ph/0510231,
main theorem; Gottesman, Theorem 15.5 for the tower). Let the physical level `L` of a tower of
level reductions be an AKP model with power-law interactions (`α > D`), and let every level
reduce a locally bounded rate `q ≤ q₀` to `c q ^ (t + 1)` (Lemma 15.7). If the physical rate
`q₀ = √(akpRate N δ η Λ)`, `Λ = λ₀ (1 + c_D ∑ r ^ (D - 1 - α))`, is at most the threshold
`thresholdRate c t`, then the fault-path operators of the simulated circuit are locally bounded
with the rate `p_th (q₀ / p_th) ^ ((t + 1) ^ L)`, and the bad part of its evolution has norm at
most `(1 + p_L) ^ #locations - 1`. -/
theorem akp_tower {c : ℝ} {t : ℕ} (hc : 0 < c) (ht : t ≠ 0) (W : ∀ k, Finset (Loc k) → A)
    (L : ℕ) (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A) (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖)
    (loc : Q → ℕ → Loc L) (time : J → ℕ) (x y : J → Q)
    (hinj : Function.Injective fun j => ((time j, x j), y j)) {T : ℕ} (htime : ∀ j, time j < T)
    {N : ℕ} (hN : ∀ l, #((range T ×ˢ univ).filter fun tq : ℕ × Q => loc tq.2 tq.1 = l) ≤ N)
    (H : J → A) {δ η : ℝ} (hδ : 0 ≤ δ) (hX : ∀ j, ‖stepFactor δ H j‖ ≤ 1)
    (d : Q → Q → ℕ) (hdsymm : ∀ u v, d u v = d v u) (hd : ∀ u v, u ≠ v → 1 ≤ d u v)
    {cD lam₀ α D : ℝ} (hD : D < α) (hcD : 0 ≤ cD) (hlam₀ : 0 ≤ lam₀)
    (hcount : ∀ u (r : ℕ), 1 ≤ r → (#(univ.filter fun v => d u v = r) : ℝ) ≤ cD * (r : ℝ) ^ (D - 1))
    (str : Q → Q → ℝ) (hstr0 : ∀ u v, 0 ≤ str u v)
    (hstr : ∀ u v, u ≠ v → str u v ≤ lam₀ * (d u v : ℝ) ^ (-α)) (hself : ∀ u, str u u ≤ lam₀)
    (hH : ∀ j, ‖H j‖ ≤ str (x j) (y j)) (hstrη : ∀ j, str (x j) (y j) ≤ η)
    (hWL : W L = coverWeight M (pairSupp loc time x y) (stepFactor δ H))
    (hth : √(akpRate N δ η (powerLawSum lam₀ cD α D)) ≤ thresholdRate c t)
    (hstep : ∀ k < L, ∀ q, 0 ≤ q → q ≤ √(akpRate N δ η (powerLawSum lam₀ cD α D)) →
      IsLocallyBounded (W (k + 1)) (fun _ => q) → IsLocallyBounded (W k) fun _ => c * q ^ (t + 1))
    (h1 : akpRate N δ η (powerLawSum lam₀ cD α D) ≤ 1) :
    IsLocallyBounded (W 0)
        (fun _ => towerRate c t (√(akpRate N δ η (powerLawSum lam₀ cD α D))) L) ∧
      ‖∑ Ω with Ω.Nonempty, W 0 Ω‖ ≤
        (1 + towerRate c t (√(akpRate N δ η (powerLawSum lam₀ cD α D))) L) ^
          Fintype.card (Loc 0) - 1 := by
  have hL : IsLocallyBounded (W L) fun _ => √(akpRate N δ η (powerLawSum lam₀ cD α D)) := by
    rw [hWL]
    exact akp_powerLaw_isLocallyBounded M hM loc time x y hinj htime hN H hδ hX d hdsymm hd hD
      hcD hlam₀ hcount str hstr0 hstr hself hH hstrη h1
  exact ⟨isLocallyBounded_tower (E := fun _ => A) hc ht (Real.sqrt_nonneg _) hth W L hL hstep,
    norm_bad_le_tower (E := fun _ => A) hc ht (Real.sqrt_nonneg _) hth W L hL hstep⟩

/-- **The AKP noise-strength threshold**: `thresholdRate c t ^ 2 / (2 (1 + c_D ∑ r ^ (D - 1 - α)))`,
positive whenever `α > D` (the series converges). -/
noncomputable def akpThreshold (c : ℝ) (t : ℕ) (cD α D : ℝ) : ℝ :=
  thresholdRate c t ^ 2 / (2 * (1 + cD * ∑' r : ℕ, (r : ℝ) ^ (D - 1 - α)))

theorem akpThreshold_pos {c : ℝ} (hc : 0 < c) (t : ℕ) {cD α D : ℝ} (hcD : 0 ≤ cD) :
    0 < akpThreshold c t cD α D := by
  unfold akpThreshold
  have h1 := thresholdRate_pos (t := t) hc
  have : 0 ≤ ∑' r : ℕ, (r : ℝ) ^ (D - 1 - α) :=
    tsum_nonneg fun r => Real.rpow_nonneg (Nat.cast_nonneg r) _
  positivity

/-- **Below the AKP threshold the physical rate is below the threshold of the tower**: if the
noise strength per location `N δ e^{δ η} λ₀` (the duration of a location times the strength of
the interactions) is below `akpThreshold c t c_D α D`, then `√(akpRate) < thresholdRate c t`. -/
theorem sqrt_akpRate_lt {c : ℝ} (hc : 0 < c) {t : ℕ} {N : ℕ} {δ η cD lam₀ α D : ℝ}
    (hcD : 0 ≤ cD)
    (hlt : N * (δ * Real.exp (δ * η)) * lam₀ < akpThreshold c t cD α D) :
    √(akpRate N δ η (powerLawSum lam₀ cD α D)) < thresholdRate c t := by
  have hpth := thresholdRate_pos (t := t) hc
  have hS : 0 ≤ ∑' r : ℕ, (r : ℝ) ^ (D - 1 - α) :=
    tsum_nonneg fun r => Real.rpow_nonneg (Nat.cast_nonneg r) _
  have hden : 0 < 2 * (1 + cD * ∑' r : ℕ, (r : ℝ) ^ (D - 1 - α)) := by positivity
  have hrate : akpRate N δ η (powerLawSum lam₀ cD α D) < thresholdRate c t ^ 2 := by
    unfold akpThreshold at hlt
    rw [lt_div_iff₀ hden] at hlt
    unfold akpRate powerLawSum
    linarith
  rw [Real.sqrt_lt' hpth]
  exact hrate

/-- **The AKP threshold**: below the noise-strength threshold, for every number of locations of
the simulated circuit and every accuracy `ε > 0`, all sufficiently high levels of the tower have
a bad part of norm below `ε` (`akp_tower` with `exists_level_tower_lt`): fault-tolerant quantum
computation is possible for power-law correlated noise with `α > D`. -/
theorem akp_threshold {c : ℝ} (hc : 0 < c) {t : ℕ} (ht : t ≠ 0) {N : ℕ} {δ η cD lam₀ α D : ℝ}
    (hcD : 0 ≤ cD)
    (hlt : N * (δ * Real.exp (δ * η)) * lam₀ < akpThreshold c t cD α D) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀,
      (1 + towerRate c t (√(akpRate N δ η (powerLawSum lam₀ cD α D))) L) ^ n - 1 < ε :=
  exists_level_tower_lt hc ht (Real.sqrt_nonneg _) (sqrt_akpRate_lt hc hcD hlt) n hε

end Threshold

end PowerLawThreshold
