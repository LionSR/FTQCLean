/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Thinning
import FTQCLean.Stabilizer.ErasureRank

/-!
# Independent group loss

A map `b : ι → β` assigns each physical qubit to one loss group. The erased qubits
are the inverse image of the faulty groups. Thus `b = id` models independent erasures,
a projection from pairs models common pair loss, and a row index models common row loss.
All sites of a group are lost together and the groups are independent. This is a static,
flagged erasure model.
-/

open Finset

namespace GroupLoss

variable {ι β : Type*} [Fintype ι] [DecidableEq β] (b : ι → β)

/-- Physical sites in the selected groups. -/
def sites (E : Finset β) : Finset ι := univ.filter fun i => b i ∈ E

@[simp] theorem mem_sites {i : ι} {E : Finset β} : i ∈ sites b E ↔ b i ∈ E := by
  simp [sites]

@[simp] theorem sites_empty : sites b ∅ = ∅ := by ext; simp

@[simp] theorem sites_id (E : Finset β) [Fintype β] : sites id E = E := by ext; simp

theorem sites_mono : Monotone (sites b) :=
  fun _ _ h _ hi => (mem_sites b).2 (h ((mem_sites b).1 hi))

variable [Fintype β]

/-- The expected number of lost qubits counts the rate of each group once per qubit. -/
theorem expected_card (r : β → ℝ) :
    ∑ E, faultWeight r E * ((sites b E).card : ℝ) = ∑ i, r (b i) := by
  have h (E : Finset β) : ((sites b E).card : ℝ) = ∑ i, if b i ∈ E then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp_rw [h, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_ite, mul_one, mul_zero, ← sum_filter]
  simpa only [singleton_subset_iff, prod_singleton] using sum_faultWeight_superset r {b i}

variable [DecidableEq ι]

@[simp] theorem sites_compl (E : Finset β) : sites b Eᶜ = (sites b E)ᶜ := by ext; simp

omit [Fintype β] in
theorem sites_union (E F : Finset β) : sites b (E ∪ F) = sites b E ∪ sites b F := by ext; simp

omit [Fintype β] in
theorem sites_inter (E F : Finset β) : sites b (E ∩ F) = sites b E ∩ sites b F := by ext; simp

variable (S : StabCode ι)

/-- Mean number of logical Pauli bits accessible on the erased groups. -/
noncomputable def meanLogical (r : β → ℝ) : ℝ :=
  ∑ E, faultWeight r E * S.logicalCount (sites b E)

/-- Mean rank of surviving stabilizers, including products of generators. -/
noncomputable def meanSurviving (r : β → ℝ) : ℝ :=
  ∑ E, faultWeight r E * S.stabilizerCount (sites b E)ᶜ

/-- The mean loss is an affine function of the difference between surviving and
erased check ranks. -/
theorem meanLogical_eq (r : β → ℝ) :
    meanLogical b S r = S.numLogical - (Fintype.card ι : ℝ) + 2 * (∑ i, r (b i)) +
      meanSurviving b S r - ∑ E, faultWeight r E * S.stabilizerCount (sites b E) := by
  have hpoint (E : Finset β) :
      (S.logicalCount (sites b E) : ℝ) + S.rank + S.stabilizerCount (sites b E) =
        2 * (sites b E).card + (S.stabilizerCount (sites b E)ᶜ : ℝ) := by
    exact_mod_cast S.logicalCount_add_rank_add_stabilizerCount (sites b E)
  have hk : (S.rank : ℝ) + S.numLogical = Fintype.card ι := by
    exact_mod_cast S.rank_add_numLogical
  have h := sum_congr (s₁ := univ) rfl fun E _ => congrArg (faultWeight r E * ·) (hpoint E)
  simp only [mul_add, sum_add_distrib] at h
  rw [← sum_mul, sum_faultWeight, one_mul] at h
  have hc : ∑ E, faultWeight r E * (2 * (sites b E).card) = 2 * ∑ i, r (b i) := by
    rw [← expected_card b r, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hc] at h
  unfold meanLogical meanSurviving
  linarith

/-- **Grouped erasure rank converse.** Under independent group erasures of rates at most
`p ≤ 1/2` the rank difference costs at least `(1 - 2p)/(1 - p)` times the mean surviving
rank. The singleton, uniform-rate comparison is the secant inequality in Delfosse–Zémor
(arXiv:1205.7036), Theorem 3.8. Here it follows from one thinning of the survivors. -/
theorem meanLogical_ge {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) {p : ℝ} (hp : p ≤ 1 / 2)
    (hr' : ∀ j, r j ≤ p) :
    S.numLogical - (Fintype.card ι : ℝ) + 2 * (∑ i, r (b i)) +
      (1 - 2 * p) / (1 - p) * meanSurviving b S r ≤ meanLogical b S r := by
  let f (E : Finset β) : ℝ := S.stabilizerCount (sites b E)
  have hz : f ∅ = 0 := by simp [f]
  have hm : Monotone f :=
    fun _ _ h => Nat.cast_le.2 (S.stabilizerCount_mono (sites_mono b h))
  have hs (E F : Finset β) : f E + f F ≤ f (E ∪ F) + f (E ∩ F) := by
    simp only [f, sites_union, sites_inter]
    exact_mod_cast S.stabilizerCount_supermodular (sites b E) (sites b F)
  have h := sum_faultWeight_supermodular_le_compl hz hm hs hr hp hr'
  simp only [f, sites_compl] at h
  have ha : (1 - 2 * p) / (1 - p) = 1 - p / (1 - p) := by
    rw [eq_sub_iff_add_eq, ← add_div, show 1 - 2 * p + p = 1 - p by ring,
      div_self (by linarith : 1 - p ≠ 0)]
  rw [meanLogical_eq, ha]
  unfold meanSurviving
  linarith

/-- Equal rates, in a form suitable for a code rate bound. -/
theorem meanLogical_ge_uniform {p : ℝ} (hp₀ : 0 ≤ p) (hp : p ≤ 1 / 2) :
    S.numLogical - (1 - 2 * p) * (Fintype.card ι : ℝ) +
      (1 - 2 * p) / (1 - p) * meanSurviving b S (fun _ => p) ≤
        meanLogical b S (fun _ => p) := by
  have h := meanLogical_ge b S (fun _ => hp₀) hp (fun _ => le_rfl)
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  linarith

end GroupLoss
