/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Thinning

/-!
# Coupling a loss law to itself with disjoint erasures

A joint distribution with two copies of the original marginal gives
two bounds. Pairwise entropy inequalities average to a converse for
arbitrary encoders. Conditional inclusion probabilities additionally
control supermodular functions such as supported stabilizer rank.
The outcomes may contain more information than the physical loss flags.
-/

open Finset

namespace PatternLoss

variable {ι Ω : Type*} [DecidableEq ι] [Fintype Ω] (loss : Ω → Finset ι) (p : Ω → ℝ)

/-- Marginal probability of losing a site. -/
noncomputable def siteRate (i : ι) : ℝ := ∑ a with i ∈ loss a, p a

theorem sum_siteRate [Fintype ι] :
    ∑ a, p a * (loss a).card = ∑ i, siteRate loss p i := by
  have h (a) : ((loss a).card : ℝ) = ∑ i, if i ∈ loss a then (1 : ℝ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  simp_rw [h, mul_sum]
  rw [sum_comm]
  simp only [siteRate, mul_ite, mul_one, mul_zero, ← sum_filter]

end PatternLoss

/-- A coupling of two copies with disjoint physical erasures. -/
structure ErasurePairing {Ω ι : Type*} [Fintype Ω] (loss : Ω → Finset ι) (p : Ω → ℝ) where
  mass : Ω → Ω → ℝ
  nonneg : ∀ a c, 0 ≤ mass a c
  left : ∀ a, ∑ c, mass a c = p a
  right : ∀ c, ∑ a, mass a c = p c
  disjoint : ∀ a c, mass a c ≠ 0 → Disjoint (loss a) (loss c)

namespace ErasurePairing

variable {ι Ω : Type*} [Fintype Ω] {loss : Ω → Finset ι} {p : Ω → ℝ}
  (Q : ErasurePairing loss p)

/-- A uniform upper bound on the conditional probability of each
individual site being lost, with no division by zero-probability events. -/
def MarginalLE [DecidableEq ι] (η : ℝ) : Prop :=
  ∀ c i, ∑ a with i ∈ loss a, Q.mass a c ≤ η * p c

theorem marginalLE_one [DecidableEq ι] : Q.MarginalLE 1 := by
  intro c i
  rw [one_mul, ← Q.right c]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => Q.nonneg a c)

private theorem sum_pair (f : Ω → ℝ) :
    ∑ a, ∑ c, Q.mass a c * (f a + f c) = 2 * ∑ a, p a * f a := by
  simp_rw [mul_add, sum_add_distrib]
  rw [sum_comm (f := fun a c => Q.mass a c * f c), two_mul]
  simp_rw [← sum_mul, Q.left, Q.right]

include Q in
/-- The common loss probability of either copy cannot exceed one half. -/
theorem siteRate_le_half [DecidableEq ι] (hp : ∑ a, p a = 1) (i : ι) :
    PatternLoss.siteRate loss p i ≤ 1 / 2 := by
  let f (a : Ω) := if i ∈ loss a then (1 : ℝ) else 0
  have h : 2 * ∑ a, p a * f a ≤ 1 := by
    rw [← Q.sum_pair f, ← hp]
    refine sum_le_sum fun a _ => ?_
    rw [← Q.left a]
    refine sum_le_sum fun c _ => ?_
    by_cases h : Q.mass a c = 0
    · simp [h]
    refine mul_le_of_le_one_right (Q.nonneg a c) ?_
    dsimp only [f]
    split_ifs with ha hc
    · exact False.elim (disjoint_left.1 (Q.disjoint a c h) ha hc)
    all_goals norm_num
  simp only [f, mul_ite, mul_one, mul_zero, ← sum_filter] at h
  unfold PatternLoss.siteRate
  linarith

variable [Fintype ι] [DecidableEq ι]

include Q in
/-- Average a two-pattern entropy bound over any disjoint pairing. -/
theorem sum_le (hp : ∑ a, p a = 1) {L : ℝ} (f : Finset ι → ℝ)
    (hf : ∀ H E : Finset ι, E ⊆ H → f E + f (H \ E) ≤ 2 * #Hᶜ * L) :
    ∑ a, p a * f (loss a) ≤
      ((Fintype.card ι : ℝ) - 2 * ∑ a, p a * (loss a).card) * L := by
  let g (a : Ω) := ((Fintype.card ι : ℝ) - 2 * (loss a).card) * L
  have h (a c) (hne : Q.mass a c ≠ 0) :
      f (loss a) + f (loss c) ≤ g a + g c := by
    have hd := Q.disjoint a c hne
    have he : (loss a ∪ loss c) \ loss a = loss c := by
      ext i
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left h.2, fun hi =>
        ⟨Or.inr hi, disjoint_right.1 hd hi⟩⟩
    have hv := hf _ _ (subset_union_left (s₁ := loss a) (s₂ := loss c))
    rw [he, card_compl, Nat.cast_sub (card_le_univ _), card_union_of_disjoint hd,
      Nat.cast_add] at hv
    refine hv.trans_eq ?_
    unfold g
    ring
  have ht : 2 * (∑ a, p a * f (loss a)) ≤ 2 * (∑ a, p a * g a) := by
    rw [← Q.sum_pair (fun a => f (loss a)), ← Q.sum_pair g]
    refine sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
    by_cases he : Q.mass a c = 0
    · simp [he]
    exact mul_le_mul_of_nonneg_left (h a c he) (Q.nonneg a c)
  refine (le_of_mul_le_mul_left ht (by norm_num : (0 : ℝ) < 2)).trans_eq ?_
  rw [mul_sum, ← show (∑ a, p a * (Fintype.card ι : ℝ)) = Fintype.card ι by
    rw [← sum_mul, hp, one_mul], ← sum_sub_distrib, sum_mul]
  exact sum_congr rfl fun a _ => by unfold g; ring

/-- The conditional probabilities suffice to compare the rank on a loss
set to the rank on its complement, even for overlapping triggers. -/
theorem sum_supermodular_le {η : ℝ} (ht : Q.MarginalLE η)
    {f : Finset ι → ℝ} (hz : f ∅ = 0) (hm : Monotone f)
    (hs : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B)) :
    ∑ a, p a * f (loss a) ≤ η * ∑ c, p c * f (loss c)ᶜ := by
  have he : ∑ a, p a * f (loss a) = ∑ c, ∑ a, Q.mass a c * f ((loss c)ᶜ ∩ loss a) := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← Q.left, sum_mul]
    refine sum_congr rfl fun c _ => ?_
    by_cases h : Q.mass a c = 0
    · simp [h]
    have hv : loss a ⊆ (loss c)ᶜ := fun _ hi => mem_compl.2
      (disjoint_left.1 (Q.disjoint a c h) hi)
    rw [inter_eq_right.2 hv]
  rw [he, mul_sum]
  refine sum_le_sum fun c _ => ?_
  simpa only [hz, mul_zero, zero_add, mul_assoc] using
    sum_inter_supermodular_le hm hs loss (fun a => Q.nonneg a c) (loss c)ᶜ
      (fun i _ => ht c i)

end ErasurePairing
