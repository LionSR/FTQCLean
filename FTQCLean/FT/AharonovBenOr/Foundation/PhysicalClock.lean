/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.BasisPartition
import FTQCLean.FT.Threshold.RecordedRectangleReduction

/-!
# Physical occurrences, shared boundaries and recursive rectangle flags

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

open Finset
open scoped BigOperators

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

theorem classify_stochastic (law : FaultRecordLaw (B × Address m r) Ω)
    (k : ℕ) {q : ℝ} (hq : 0 ≤ q) (hr : ∀ l, law.rates l ≤ q) :
    IsLocalStochastic (fun T => ∑ o, law.pushJoint (fun S _ => classify k S) T o)
      (fun _ => bound m k q r) := by
  classical
  apply law.pushJoint_localStochastic _ (fun _ => family m r k)
  · intro T S _ _ hT
    have hex (i : B) (hi : i ∈ T) : ∃ s ∈ family m r k i, s ⊆ S := by
      obtain ⟨c, hc⟩ := Certificate.exists_contained (mem_filter.mp (hT hi)).2
      exact ⟨_, mem_image.mpr ⟨c, mem_univ _, rfl⟩, (Address.support_subset_iff _ _ _).mpr hc⟩
    choose g hg using hex
    let G (i : B) := if hi : i ∈ T then g i hi else ∅
    have hG (i : B) (hi : i ∈ T) : G i ∈ family m r k i ∧ G i ⊆ S := by
      simpa only [G, dite_eq_left hi] using hg i hi
    exact ⟨G, hG, fun i hi j hj hij => family_disjoint hij (hG i hi).1 (hG j hj).1⟩
  · intro _ i _
    calc
      _ ≤ ∑ _s ∈ family m r k i, q ^ ((k + 1) ^ r) := by
        apply sum_le_sum
        intro s hs
        obtain ⟨c, _, rfl⟩ := mem_image.mp hs
        apply (prod_le_prod₀ (fun l _ => law.stochastic.rate_nonneg l) (fun l _ => hr l)).trans
        rw [prod_const, Address.support_card, Certificate.mask_weight]
      _ ≤ bound m k q r := by
        rw [sum_const, nsmul_eq_mul, bound]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_image_le.trans card_univ.le)) (pow_nonneg hq _)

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
