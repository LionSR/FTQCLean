/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.Majority
import FTQCLean.FT.Threshold.RecordedRectangleReduction
import FTQCLean.ForMathlib.Probability.StatDist

/-!
# Physical clocks and the choice of the recursion depth

Occurrences of a recursively substituted circuit, suppression of the failure probability below the
threshold, and the number of levels needed for a given accuracy.
-/

open Finset
open scoped BigOperators

/-!
## Physical occurrences, shared boundaries and recursive rectangle flags

Aharonov–Ben-Or, SIAM J. Comput. 38 (2008), §§7.3–7.6, Definition 22 and
Lemma 11. The source partitions the microscopic locations. We also allow
padded trees and overlapping windows. A single physical fault can mark
several different leaves. Its cost is distributed over **all** its uses
before counting certificates. The exponent loss is paid once, at the
leaves, even when there are several levels. Every pushforward retains the
original side record.

There is no assertion here that an arbitrary choice of search windows
implements a quantum circuit. The semantic use of flags is separate.
-/

namespace FTQCLean.AharonovBenOr.PhysicalClock

variable {A B Ω : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype Ω]

/-- Pull a draw back to every use of a physical occurrence. A padding
slot has no physical occurrence and is never marked. -/
def pull (wire : B → Option A) (F : Finset A) : Finset B :=
  univ.filter fun i => (wire i).any (fun a => decide (a ∈ F))

omit [Fintype A] [DecidableEq B] in
theorem mem_pull (wire : B → Option A) (F : Finset A) (i : B) :
    i ∈ pull wire F ↔ ∃ a ∈ F, wire i = some a := by
  cases h : wire i <;> simp [pull, h]

/-- Count actual occurrences of the same address, ignoring padding.
The bound may be zero on a clock that uses no locations. -/
def ReuseLE (wire : B → Option A) (μ : ℕ) : Prop :=
  ∀ a, (univ.filter fun i => wire i = some a).card ≤ μ

omit [Fintype A] [DecidableEq B] in
theorem reuseLE_one (wire : B → Option A)
    (hinj : ∀ i j a, wire i = some a → wire j = some a → i = j) :
    ReuseLE wire 1 := by
  intro a
  exact card_le_one.mpr fun i hi j hj => hinj i j a (mem_filter.mp hi).2 (mem_filter.mp hj).2

/-- The distinct physical requests behind a set of virtual leaves. -/
def requests (wire : B → Option A) (S : Finset B) : Finset A :=
  univ.filter fun a => some a ∈ S.image wire

omit [Fintype B] [DecidableEq B] in
theorem mem_requests (wire : B → Option A) (S : Finset B) (a : A) :
    a ∈ requests wire S ↔ ∃ i ∈ S, wire i = some a := by
  simp [requests]

omit [DecidableEq B] in
theorem requests_subset (wire : B → Option A) {S : Finset B} {F : Finset A}
    (h : S ⊆ pull wire F) : requests wire S ⊆ F := by
  intro a ha
  obtain ⟨i, hi, he⟩ := (mem_requests _ _ _).mp ha
  obtain ⟨b, hb, he'⟩ := (mem_pull _ _ _).mp (h hi)
  rwa [Option.some.inj (he.symm.trans he')]

omit [DecidableEq B] in
theorem card_le_requests (wire : B → Option A) {μ : ℕ} (hm : ReuseLE wire μ)
    {S : Finset B} {F : Finset A} (h : S ⊆ pull wire F) :
    S.card ≤ μ * (requests wire S).card := by
  have hmap : ∀ i ∈ S, wire i ∈ (requests wire S).image some := by
    intro i hi
    obtain ⟨a, _, he⟩ := (mem_pull _ _ _).mp (h hi)
    exact mem_image.mpr ⟨a, (mem_requests _ _ _).mpr ⟨i, hi, he⟩, he.symm⟩
  have hc := card_le_mul_card_image_of_maps_to hmap μ (by
    intro b hb
    obtain ⟨a, _, rfl⟩ := mem_image.mp hb
    exact (card_le_card (filter_subset_filter _ (subset_univ S))).trans (hm a))
  exact hc.trans (Nat.mul_le_mul_left _ card_image_le)

/-- The joint marginal of the pullback is local stochastic at `q` if
each physical rate is at most `q ^ μ`. This does not require independent
copies or independent side information. -/
theorem pull_stochastic (law : FaultRecordLaw A Ω) (wire : B → Option A)
    {μ : ℕ} (hm : ReuseLE wire μ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : ∀ a, law.rates a ≤ q ^ μ) :
    IsLocalStochastic (fun S => ∑ o, law.pushJoint (fun F _ => pull wire F) S o)
      (fun _ => q) where
  nonneg S := sum_nonneg fun o _ => law.pushJoint_nonneg _ S o
  sum_eq_one := by
    rw [sum_comm]
    have he (o : Ω) : (∑ S, law.pushJoint (fun F _ => pull wire F) S o) =
        ∑ F, law.joint F o := by
      unfold FaultRecordLaw.pushJoint
      apply sum_fiberwise
    simp_rw [he]
    rw [sum_comm]
    exact law.stochastic.sum_eq_one
  sum_superset_le S := by
    rw [law.sum_superset_pushJoint, prod_const]
    by_cases h : ∃ F, S ⊆ pull wire F
    · obtain ⟨F, hF⟩ := h
      refine (law.jointEventMass_le_marginal _ (fun G => requests wire S ⊆ G)
        (fun _ _ _ hG => requests_subset wire hG)).trans ?_
      apply ((law.stochastic.mono hr).sum_superset_le (requests wire S)).trans
      rw [prod_const, ← pow_mul]
      exact pow_le_pow_of_le_one hq hq1 (card_le_requests wire hm hF)
    · refine (law.jointEventMass_le_marginal _ (fun _ => False)
        (fun G _ _ hG => h ⟨G, hG⟩)).trans ?_
      simpa using pow_nonneg hq S.card

variable {m r k : ℕ}

/-- Distinct roots have disjoint *virtual* addresses. -/
def slot (m r : ℕ) (i : B) : Address m r ↪ B × Address m r :=
  ⟨Prod.mk i, fun _ _ h => congrArg Prod.snd h⟩

/-- Read one non-sparse flag per root of the physical forest. -/
def classify (k : ℕ) (S : Finset (B × Address m r)) : Finset B :=
  univ.filter fun i => Labels.bad k (Address.faultLabels (slot m r i) S) = true

noncomputable def family (m r k : ℕ) (i : B) : Finset (Finset (B × Address m r)) :=
  (univ : Finset (Certificate m k r)).image fun c => Address.support (slot m r i) c.mask

omit [Fintype B] in
theorem family_disjoint {i j : B} (h : i ≠ j) {s t : Finset (B × Address m r)}
    (hs : s ∈ family m r k i) (ht : t ∈ family m r k j) : Disjoint s t := by
  obtain ⟨c, _, rfl⟩ := mem_image.mp hs
  obtain ⟨d, _, rfl⟩ := mem_image.mp ht
  apply disjoint_left.mpr
  intro l hl hl'
  obtain ⟨x, _, rfl⟩ := mem_map.mp hl
  obtain ⟨y, _, he⟩ := mem_map.mp hl'
  exact h (congrArg Prod.fst he.symm)

/-- The bad rectangles of a fault set have pairwise disjoint certificates in it. -/
theorem classify_witness (k : ℕ) (S : Finset (B × Address m r)) :
    ∃ g : B → Finset (B × Address m r),
      (∀ i ∈ classify k S, g i ∈ family m r k i ∧ g i ⊆ S) ∧
        ∀ i ∈ classify k S, ∀ j ∈ classify k S, i ≠ j → Disjoint (g i) (g j) := by
  classical
  have h (i : B) (hi : i ∈ classify k S) : ∃ s ∈ family m r k i, s ⊆ S := by
    obtain ⟨c, hc⟩ := Certificate.exists_contained (mem_filter.mp hi).2
    exact ⟨_, mem_image.mpr ⟨c, mem_univ _, rfl⟩, (Address.support_subset_iff _ _ _).mpr hc⟩
  choose g hg using h
  let G (i : B) := if hi : i ∈ classify k S then g i hi else ∅
  have hG (i : B) (hi : i ∈ classify k S) : G i ∈ family m r k i ∧ G i ⊆ S := by
    simpa only [G, dite_eq_left hi] using hg i hi
  exact ⟨G, hG, fun i hi j hj hij => family_disjoint hij (hG i hi).1 (hG j hj).1⟩

/-- Without faults no rectangle is bad. -/
theorem classify_empty (m r k : ℕ) : classify k (∅ : Finset (B × Address m r)) = ∅ := by
  refine eq_empty_of_forall_notMem fun i hi => ?_
  obtain ⟨g, hg, -⟩ := classify_witness k (∅ : Finset (B × Address m r))
  obtain ⟨h, he⟩ := hg i hi
  obtain ⟨c, _, hc⟩ := mem_image.mp h
  have h₁ := congrArg card (hc.trans (subset_empty.mp he))
  rw [Address.support_card, Certificate.mask_weight, card_empty] at h₁
  exact absurd h₁ (pow_pos k.succ_pos r).ne'

omit [Fintype B] in
/-- The certificates of one rectangle, weighted by the error rate. -/
theorem family_mass (m r k : ℕ) (i : B) {q : ℝ} (hq : 0 ≤ q) :
    ∑ s ∈ family m r k i, q ^ s.card ≤ bound m k q r := by
  calc
    _ = ∑ _s ∈ family m r k i, q ^ ((k + 1) ^ r) := by
      refine sum_congr rfl fun s hs => ?_
      obtain ⟨c, _, rfl⟩ := mem_image.mp hs
      rw [Address.support_card, Certificate.mask_weight]
    _ ≤ bound m k q r := by
      rw [sum_const, nsmul_eq_mul, bound]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_image_le.trans card_univ.le)) (pow_nonneg hq _)

theorem classify_stochastic (law : FaultRecordLaw (B × Address m r) Ω)
    (k : ℕ) {q : ℝ} (hq : 0 ≤ q) (hr : ∀ l, law.rates l ≤ q) :
    IsLocalStochastic (fun T => ∑ o, law.pushJoint (fun S _ => classify k S) T o)
      (fun _ => bound m k q r) := by
  classical
  apply law.pushJoint_localStochastic _ (fun _ => family m r k)
  · intro T S _ _ hT
    obtain ⟨g, hg, hd⟩ := classify_witness k S
    exact ⟨g, fun i hi => hg i (hT hi), fun i hi j hj => hd i (hT hi) j (hT hj)⟩
  · intro _ i _
    refine (sum_le_sum fun s _ => ?_).trans (family_mass m r k i hq)
    exact (prod_le_prod₀ (fun l _ => law.stochastic.rate_nonneg l) (fun l _ => hr l)).trans_eq
      (prod_const _)

/-- The actual coarse draw. This is a deterministic function of the
one microscopic draw, including every repeated use of a location. -/
def coarse (wire : B × Address m r → Option A) (k : ℕ) (F : Finset A) : Finset B :=
  classify k (pull wire F)

/-- Simultaneous, record-preserving version of the published counting
bound. The conclusion controls every joint inclusion query, not just
the probability of a single bad rectangle. -/
theorem coarse_stochastic (law : FaultRecordLaw A Ω)
    (wire : B × Address m r → Option A) (k : ℕ)
    {μ : ℕ} (hm : ReuseLE wire μ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : ∀ a, law.rates a ≤ q ^ μ) :
    IsLocalStochastic (fun T => ∑ o, law.pushJoint (fun F _ => coarse wire k F) T o)
      (fun _ => bound m k q r) := by
  let h := pull_stochastic law wire hm hq hq1 hr
  let V := law.pushLaw (fun F _ => pull wire F) (fun _ => q) h
  have hc := classify_stochastic V k hq (fun _ => le_rfl)
  simpa only [V, FaultRecordLaw.pushJoint_pushLaw, coarse] using hc

/-- In a partition there is no overlap loss. This form gives the
printed binomial recurrence with correlated microscopic faults. -/
theorem partition_stochastic (law : FaultRecordLaw A Ω)
    (wire : B × Address m r ↪ A) (k : ℕ)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : ∀ a, law.rates a ≤ q) :
    IsLocalStochastic
      (fun T => ∑ o, law.pushJoint (fun F _ => coarse (fun i => some (wire i)) k F) T o)
      (fun _ => bound m k q r) :=
  coarse_stochastic law _ k (reuseLE_one _ fun i j _ hi hj =>
    wire.injective (Option.some.inj (hi.trans hj.symm))) hq hq1 (by simpa)

end FTQCLean.AharonovBenOr.PhysicalClock

namespace FTQCLean.AharonovBenOr

/-!
## Suppression below the Aharonov–Ben-Or probabilistic rate

Published Lemma 11 and Definition 23 (the preprint calls these Lemma 10
and Definition 20). Only the bad-path part is proved here. The physical
good-path invariant is not an implicit premise of the counting bound.
-/

theorem bound_eq_iterate (m k : Nat) (η : ℝ) (r : Nat) :
    bound m k η r = (fun q : ℝ => m.choose (k + 1) * q ^ (k + 1))^[r] η := by
  induction r with
  | zero => simp
  | succ r ih => rw [bound_succ, ih, Function.iterate_succ_apply']

/-- The exact numerical certificate bound reuses FTQCLean's rate
recursion. This normalization does not divide by the number of child
choices, and so also makes sense for the degenerate zero coefficient. -/
theorem bound_eq (m k : Nat) (η : ℝ) (r : Nat) :
    bound m k η r = η * ((m.choose (k + 1) : ℝ) * η ^ k) ^
      (∑ j ∈ range r, (k + 1) ^ j) := by
  rw [bound_eq_iterate, iterate_mul_pow]

theorem normalized_bound (m k : Nat) (η : ℝ) (r : Nat) :
    (m.choose (k + 1) : ℝ) * bound m k η r ^ k =
      ((m.choose (k + 1) : ℝ) * η ^ k) ^ ((k + 1) ^ r) := by
  rw [bound_eq_iterate, mul_iterate_mul_pow_pow]

theorem bound_tendsto_zero {m k : Nat} {η : ℝ} (hη : 0 ≤ η)
    (hsmall : (m.choose (k + 1) : ℝ) * η ^ k < 1) :
    Filter.Tendsto (bound m k η) Filter.atTop (nhds 0) := by
  have hnonneg : 0 ≤ (m.choose (k + 1) : ℝ) * η ^ k :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hη _)
  have ht := (tendsto_pow_sum_range_pow hnonneg hsmall k).const_mul η
  rw [show bound m k η = (fun r => η * ((m.choose (k + 1) : ℝ) * η ^ k) ^
    ∑ j ∈ range r, (k + 1) ^ j) from funext (bound_eq m k η)]
  simpa only [mul_zero] using ht

/-- Uniform in the original fault law and in the circuit locations, provided
the number of top-level rectangles is fixed. It is not a statement about
the quantum behavior of good paths. -/
theorem eventually_badMass_le {m k v : Nat} {η ε : ℝ} (hη : 0 ≤ η)
    (hsmall : (m.choose (k + 1) : ℝ) * η ^ k < 1) (hε : 0 < ε) :
    ∃ r₀ : Nat, ∀ r ≥ r₀, ∀ {L : Type} [Fintype L] [DecidableEq L]
      (loc : Fin v → Address m r ↪ L) {w : Finset L → ℝ}
      (_h : IsLocalStochastic w (fun _ => η)),
      eventMass w (fun φ => ∃ j,
        Labels.bad k (Address.faultLabels (loc j) φ) = true) ≤ ε := by
  have ht := (bound_tendsto_zero hη hsmall).const_mul (v : ℝ)
  rw [mul_zero] at ht
  have he := (tendsto_order.mp ht).2 ε hε
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp he
  refine ⟨r₀, ?_⟩
  intro r hr L _ _ loc w h
  have hb := badMass_of_stochastic (k := k) loc h
  rw [Fintype.card_fin] at hb
  exact hb.trans (hr₀ r hr).le

/-!
## Number of levels and numerical overhead for the probabilistic argument

Published Theorem 12 chooses a level from the bad-path bound. Here we
isolate the choice and its polylogarithmic cost. Width, depth and gate
volume factors must still be justified for an actual simulation.
-/

/-- A safe level has one extra round relative to the logarithm of the
target exponent. That last round allows the top term of the geometric
sum to pay for the target without dividing by the spread budget. -/
noncomputable def targetLevel (k : Nat) (x : ℝ) : Nat :=
  ⌈Real.logb (k + 1 : ℝ) x⌉₊ + 1

theorem exponent_le_geometric {k : Nat} (hk : 0 < k) {x : ℝ} (hx : 1 ≤ x) :
    x ≤ ∑ j ∈ range (targetLevel k x), ((k + 1 : Nat) ^ j : ℝ) := by
  let b : ℝ := k + 1
  let n : Nat := ⌈Real.logb b x⌉₊
  have hb : 1 < b := by dsimp [b]; exact lt_add_of_pos_left 1 (by exact_mod_cast hk)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hpow : x ≤ b ^ n := by
    calc
      x = b ^ Real.logb b x := (Real.rpow_logb hb0 hb.ne' hx0).symm
      _ ≤ b ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hb.le (Nat.le_ceil _)
      _ = b ^ n := Real.rpow_natCast _ _
  calc
    x ≤ b ^ n := hpow
    _ ≤ ∑ j ∈ range (targetLevel k x), ((k + 1 : Nat) ^ j : ℝ) := by
      have hn : n ∈ range (targetLevel k x) := mem_range.mpr (Nat.lt_succ_self _)
      simpa [b] using single_le_sum
        (f := fun j => ((k + 1 : Nat) ^ j : ℝ))
        (fun j _ => pow_nonneg (Nat.cast_nonneg (k + 1)) j) hn

/-- A fixed multiplication factor `B` per level contributes only a power
of the target logarithm. This is a numerical statement about `B^r`, not
an assertion that a recursive circuit achieves any particular `B`. -/
theorem targetLevel_overhead {k : Nat} (hk : 0 < k)
    {B x : ℝ} (hB : 1 ≤ B) (hx : 1 ≤ x) :
    B ^ targetLevel k x ≤ B ^ 2 * x ^ Real.logb (k + 1 : ℝ) B := by
  have hb : (1 : ℝ) < k + 1 := lt_add_of_pos_left 1 (by exact_mod_cast hk)
  rw [targetLevel, pow_succ]
  calc
    _ ≤ (B * x ^ Real.logb (k + 1 : ℝ) B) * B :=
      mul_le_mul_of_nonneg_right (pow_natCeil_logb_le hb hB hx) (zero_le_one.trans hB)
    _ = _ := by ring

/-- An explicit finite-volume error guarantee, under uniform local stochastic bounds on
physical locations and no independence assumption. -/
theorem volume_bound_at_target {m k v : Nat} (hk : 0 < k) {η ε x : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hv : 0 < v) (hx : 1 ≤ x)
    (hθ0 : 0 < (m.choose (k + 1) : ℝ) * η ^ k)
    (hθ1 : (m.choose (k + 1) : ℝ) * η ^ k < 1)
    (htarget : Real.log (ε / ((v : ℝ) * η)) /
        Real.log ((m.choose (k + 1) : ℝ) * η ^ k) ≤ x) :
    (v : ℝ) * bound m k η (targetLevel k x) ≤ ε := by
  let r := targetLevel k x
  let θ : ℝ := (m.choose (k + 1) : ℝ) * η ^ k
  let δ : ℝ := ε / ((v : ℝ) * η)
  have hvη : 0 < (v : ℝ) * η := mul_pos (by exact_mod_cast hv) hη
  have he : Real.log δ / Real.log θ ≤ (∑ j ∈ range r, (k + 1) ^ j : Nat) := by
    calc
      _ ≤ x := htarget
      _ ≤ _ := by simpa only [Nat.cast_sum, Nat.cast_pow] using exponent_le_geometric hk hx
  have hpow := pow_le_of_log_div_log_le hθ0 hθ1 (div_pos hε hvη) he
  rw [bound_eq, ← mul_assoc, ← le_div_iff₀' hvη]
  exact hpow

end FTQCLean.AharonovBenOr

/-!
## One depth for every admissible physical law

SIAM §§7.6–7.7. The choice of depth depends only on the requested
accuracy, the number of roots (including boundary events), and the code.
This makes the order of quantifiers explicit. Rates can be zero, and a
rectangle can have fewer than `k + 1` children. No logarithms of physical
rates are used. The result also applies to a finite joint draw with a
side record observable by the replacement operations.
-/

namespace FTQCLean.AharonovBenOr.PhysicalClock

noncomputable section

/-- Conservative rate with a factor-two margin in the recurrence. -/
def cap (m k : ℕ) : ℝ := 1 / (2 * ((m.choose (k + 1) : ℝ) + 1))

theorem cap_pos (m k : ℕ) : 0 < cap m k := by
  unfold cap
  positivity

theorem cap_le_one (m k : ℕ) : cap m k ≤ 1 := by
  unfold cap
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) (m.choose (k + 1))]

theorem cap_gain (m : ℕ) {k : ℕ} (hk : 0 < k) :
    (m.choose (k + 1) : ℝ) * cap m k ^ k ≤ 1 / 2 := by
  have hp := cap_pos m k
  have he : cap m k ^ k ≤ cap m k := by
    simpa only [pow_one] using pow_le_pow_of_le_one hp.le (cap_le_one m k) hk
  apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
  unfold cap
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

/-- Written with a harmless `+ 1` for the empty computation. -/
def logTarget (v : ℕ) (ε : ℝ) : ℝ :=
  max 1 (Real.log (ε / ((v : ℝ) + 1)) / Real.log (1 / 2))

def depth (k v : ℕ) (ε : ℝ) : ℕ := targetLevel k (logTarget v ε)

theorem logTarget_ge (v : ℕ) (ε : ℝ) : 1 ≤ logTarget v ε := le_max_left _ _

/-- Choose enough levels for a factor-one-half recurrence. This also
supports signed expansions with a different prefactor. -/
theorem geometric_at_depth (v : ℕ) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ((v : ℝ) + 1) * (1 / 2 : ℝ) ^
      (∑ j ∈ range (depth k v ε), (k + 1) ^ j : ℕ) ≤ ε := by
  have hlog : Real.log (ε / ((v : ℝ) + 1)) / Real.log (1 / 2) ≤
      ((∑ j ∈ range (depth k v ε), (k + 1) ^ j : ℕ) : ℝ) := by
    apply (le_max_right (1 : ℝ) _).trans
    simpa only [Nat.cast_sum, Nat.cast_pow, depth, logTarget] using
      exponent_le_geometric hk (logTarget_ge v ε)
  rw [← le_div_iff₀' (by positivity : 0 < (v : ℝ) + 1)]
  exact pow_le_of_log_div_log_le (by norm_num) (by norm_num) (by positivity) hlog

theorem bound_at_depth (m v : ℕ) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    (v : ℝ) * bound m k (cap m k) (depth k v ε) ≤ ε := by
  rw [bound_eq, ← mul_assoc]
  apply le_trans _ (geometric_at_depth v hk hε)
  have hc := cap_pos m k
  exact mul_le_mul
    ((mul_le_of_le_one_right (Nat.cast_nonneg v) (cap_le_one m k)).trans
      (le_add_of_nonneg_right zero_le_one))
    (pow_le_pow_left₀ (by positivity) (cap_gain m hk) _) (by positivity) (by positivity)

/-- The price of a concrete multiplicative circuit count. -/
theorem resource_at_depth (v : ℕ) {k : ℕ} (hk : 0 < k) (ε : ℝ)
    (n b : ℕ) (hb : 1 ≤ b) :
    ((n * b ^ depth k v ε : ℕ) : ℝ) ≤
      n * ((b : ℝ) ^ 2 * logTarget v ε ^ Real.logb (k + 1 : ℝ) b) := by
  rw [Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left
    (targetLevel_overhead hk (by exact_mod_cast hb) (logTarget_ge v ε)) (Nat.cast_nonneg _)

variable {A B Ω O : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype Ω] [Fintype O] {m r k : ℕ}

/-- An event expressed on the physical pairs is exactly the same event
evaluated on the coarse flags, summed with the pushforward weights. -/
theorem sum_pairs (law : FaultRecordLaw A Ω) (mark : Finset A → Finset B)
    (P : Finset B → Prop) [DecidablePred P] :
    (∑ x : Finset A × Ω with P (mark x.1), law.joint x.1 x.2) =
      ∑ S with P S, ∑ o, law.pushJoint (fun F _ => mark F) S o := by
  rw [sum_comm (s := univ.filter P)]
  simp_rw [law.sum_filter_pushJoint]
  simp only [sum_filter]
  rw [Fintype.sum_prod_type, sum_comm]

/-- Joint probability that at least one root fails. The restrictions of
the microscopic law may be correlated across every boundary. -/
theorem bad_mass (law : FaultRecordLaw A Ω) (wire : B × Address m r → Option A)
    (k : ℕ) {μ : ℕ} (hm : ReuseLE wire μ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : ∀ a, law.rates a ≤ q ^ μ) :
    (∑ x : Finset A × Ω with (coarse wire k x.1).Nonempty, law.joint x.1 x.2) ≤
      Fintype.card B * bound m k q r := by
  rw [sum_pairs law (coarse wire k) Finset.Nonempty]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    (coarse_stochastic law wire k hm hq hq1 hr).sum_nonempty_le

/-- Sum over the actual physical pairs, including unsuccessful runs. -/
def mix (law : FaultRecordLaw A Ω) (out : Finset A × Ω → O → ℝ) (o : O) : ℝ :=
  ∑ x, law.joint x.1 x.2 * out x o

theorem mix_isProbDist (law : FaultRecordLaw A Ω) (out : Finset A × Ω → O → ℝ)
    (hout : ∀ x, IsProbDist (out x)) : IsProbDist (mix law out) := by
  constructor
  · intro o
    exact sum_nonneg fun x _ => mul_nonneg (law.joint_nonneg _ _) ((hout x).nonneg o)
  · unfold mix
    rw [sum_comm]
    simp_rw [← mul_sum, (hout _).sum_eq_one, mul_one]
    rw [Fintype.sum_prod_type]
    exact law.stochastic.sum_eq_one

/-- An averaging lemma. The physical good-path theorem must be proved
for the executed program, independently of this inequality. -/
theorem mix_le (law : FaultRecordLaw A Ω) (wire : B × Address m r → Option A)
    (k : ℕ) {μ : ℕ} (hm : ReuseLE wire μ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : ∀ a, law.rates a ≤ q ^ μ) (out : Finset A × Ω → O → ℝ)
    (hout : ∀ x, IsProbDist (out x)) {ideal : O → ℝ} (hi : IsProbDist ideal)
    (he : ∀ x, coarse wire k x.1 = ∅ → out x = ideal) :
    statDist (mix law out) ideal ≤ Fintype.card B * bound m k q r := by
  apply le_trans _ (bad_mass law wire k hm hq hq1 hr)
  exact statDist_mixture_le (fun _ => law.joint_nonneg _ _)
    (by rw [Fintype.sum_prod_type]; exact law.stochastic.sum_eq_one) hout hi
    (fun x => (coarse wire k x.1).Nonempty) (fun x h => he x (not_nonempty_iff_eq_empty.mp h))

end

end FTQCLean.AharonovBenOr.PhysicalClock
