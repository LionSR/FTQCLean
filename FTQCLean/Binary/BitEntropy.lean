/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.ForMathlib.Analysis.BinaryPinsker
import FTQCLean.ForMathlib.Coding.Hamming

/-!
# Sharp entropy bound on the weights of a binary family

For the uniform law on a set of distinct binary words, sum the
coordinate entropies. The proof compares the family to the product
of its empirical marginals. The marginals need not be interior.
It also controls the aggregate squared distance of these marginals
from an arbitrary reference parameter.
-/

open Finset Real

noncomputable section

namespace F2

variable {κ : Type*} {T : Finset (κ → F2)} {p : ℝ}

/-- Proportion of the words whose `j`th bit is set. -/
def frequency (T : Finset (κ → F2)) (j : κ) : ℝ :=
  #({x ∈ T | x j ≠ 0}) / (#T : ℝ)

theorem frequency_mem (T : Finset (κ → F2)) (j : κ) : frequency T j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold frequency; positivity, div_le_one_of_le₀
    (by exact_mod_cast card_filter_le T (fun x => x j ≠ 0)) (by positivity)⟩

private def marginal (T : Finset (κ → F2)) (j : κ) (z : F2) :=
  if z = 0 then 1 - frequency T j else frequency T j

private theorem marginal_nonneg (T : Finset (κ → F2)) (j : κ) (z : F2) :
    0 ≤ marginal T j z := by
  unfold marginal
  split
  · exact sub_nonneg.mpr (frequency_mem T j).2
  exact (frequency_mem T j).1

private theorem marginal_pos {x : κ → F2} (hx : x ∈ T) (j : κ) : 0 < marginal T j (x j) := by
  have ht : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr ⟨x, hx⟩
  unfold marginal frequency
  split
  next he =>
    have hh : #({y ∈ T | y j ≠ 0}) < #T :=
      card_lt_card ⟨filter_subset _ _, fun h => (mem_filter.mp (h hx)).2 he⟩
    exact sub_pos.mpr ((div_lt_one ht).mpr (by exact_mod_cast hh))
  next he =>
    apply div_pos _ ht
    exact_mod_cast card_pos.mpr (show {y ∈ T | y j ≠ 0}.Nonempty from
      ⟨x, mem_filter.mpr ⟨hx, he⟩⟩)

private theorem marginal_log (hT : T.Nonempty) (j : κ) :
    (∑ x ∈ T, log (marginal T j (x j))) = -(#T : ℝ) * binEntropy (frequency T j) := by
  let a := frequency T j
  have ht : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr hT
  have ha : (#T : ℝ) * a = #({x ∈ T | x j ≠ 0}) := mul_div_cancel₀ _ ht.ne'
  have hi (x : κ → F2) : log (marginal T j (x j)) =
      log (1 - a) + (if x j ≠ 0 then log a - log (1 - a) else 0) := by
    by_cases h : x j = 0 <;> simp [marginal, h, a]
  rw [sum_congr rfl fun x _ => hi x, sum_add_distrib, sum_const, ← sum_filter, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, ← ha, binEntropy, log_inv, log_inv]
  unfold a
  ring

variable [Fintype κ]

/-- Subadditivity of entropy for a uniform binary family. -/
theorem log_card_le_sum_entropy (hT : T.Nonempty) :
    log #T ≤ ∑ j, binEntropy (frequency T j) := by
  classical
  let q := fun x : κ → F2 => ∏ j, marginal T j (x j)
  have ht : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr hT
  have hq (x : κ → F2) (hx : x ∈ T) : 0 < q x := prod_pos fun j _ => marginal_pos hx j
  have h₀ : ∑ x ∈ T, q x ≤ 1 := by
    refine (sum_le_univ_sum_of_nonneg (s := T) fun x =>
      prod_nonneg fun j _ => marginal_nonneg T j (x j)).trans_eq ?_
    rw [← Fintype.prod_sum (fun j z => marginal T j z)]
    exact prod_eq_one fun j _ => by rw [sum_eq]; simp [marginal]
  have h₁ : (∑ x ∈ T, log (#T * q x)) ≤ 0 := by
    refine (sum_le_sum fun x hx => log_le_sub_one_of_pos (mul_pos ht (hq x hx))).trans ?_
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    exact sub_nonpos.mpr (mul_le_of_le_one_right ht.le h₀)
  have he (x : κ → F2) (hx : x ∈ T) : log (#T * q x) =
      log #T + ∑ j, log (marginal T j (x j)) := by
    rw [log_mul ht.ne' (hq x hx).ne']
    exact congrArg _ (log_prod fun j _ => (marginal_pos hx j).ne')
  rw [sum_congr rfl he, sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm] at h₁
  simp_rw [marginal_log hT] at h₁
  rw [← mul_sum] at h₁
  apply le_of_mul_le_mul_left _ ht
  linarith

theorem frequency_sum (T : Finset (κ → F2)) :
    (∑ j, frequency T j) = ((∑ x ∈ T, hammingNorm x : ℕ) : ℝ) / #T := by
  unfold frequency
  simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
  congr 2
  simp only [hammingNorm, card_filter]
  rw [sum_comm]

/-- **Entropy with quantitative stability.** If the mean weight is
near the optimum at density `p`, the individual frequencies must
be close to `p` in mean square. -/
theorem entropy_stability (hT : T.Nonempty) (hp : 0 < p) (hp' : p < 1) :
    log #T + 2 * ∑ j, (frequency T j - p) ^ 2 ≤
      Fintype.card κ * binEntropy p +
        (((∑ x ∈ T, hammingNorm x : ℕ) : ℝ) / #T - Fintype.card κ * p) *
          (log (1 - p) - log p) := by
  have hh := sum_le_sum (s := univ) fun j _ => BernoulliShift.entropy_tangent hp hp'
    (frequency_mem T j).1 (frequency_mem T j).2
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, ← sum_mul, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, frequency_sum] at hh
  exact (add_le_add_left (log_card_le_sum_entropy hT) _).trans hh

end F2
