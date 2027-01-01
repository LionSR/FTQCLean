/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Tiling
import FTQCLean.FT.Erasure.Line.Capacity

/-!
# A finite certificate for a sparse rate on a line

Any one sufficiently good stabilizer seed gives a bound on weight and
degree, with a failure exponent proportional to the square root of the
whole array length. In the paired regime the bare channel is already
such a seed. All constants are independent of the final array length.
-/

open Finset PatternLoss Real

namespace PatternLoss

/-- A decoder certified for a larger pattern has the same failure bound
on a smaller one. This statement uses optimal erasure decoding. -/
theorem SparseRate.of_subset {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    {L E : ∀ n, Ω n → Finset (Fin n)} {μ : ∀ n, Ω n → ℝ} {W : ℕ}
    {x : ℕ → ℝ} {R : ℝ} (h : SparseRate L μ W x R) (hμ : ∀ n a, 0 ≤ μ n a)
    (he : ∀ n a, E n a ⊆ L n a) :
    SparseRate E μ W x R := by
  classical
  obtain ⟨c, hc, hs⟩ := h
  refine ⟨c, hc, hs.mono fun n hn => ?_⟩
  obtain ⟨S, hw, hk, hd, hf⟩ := hn
  refine ⟨S, hw, hk, hd, le_trans ?_ hf⟩
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hμ n a)
  exact fun a ha => mem_filter.mpr ⟨mem_univ _, fun ht =>
    (mem_filter.mp ha).2 (LocalCode.correctsErasure_of_subset (he n a) ht)⟩

end PatternLoss

namespace HazardLoss.Line

variable {m w r : ℕ} {p R δ : ℝ}

/-- The optimized finite stabilizer net logical count per site. -/
noncomputable def score (m w : ℕ) (p : ℝ) : ℝ :=
  stabilizerOptimum (lost (window m w)) (faultWeight fun _ => p) / m

theorem score_nonneg (m w : ℕ) (p : ℝ) : 0 ≤ score m w p :=
  div_nonneg (stabilizerOptimum_nonneg _ _) (Nat.cast_nonneg _)

theorem score_le (m w : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) : score m w p ≤ 1 :=
  optimumRate_le (loss := fun n => lost (window n w))
    (w := fun _ => faultWeight fun _ => p)
    (fun _ => faultWeight_nonneg (fun _ => hp) (fun _ => hp')) m

/-- The bare channel pays no boundary cost in the lower bound on score. -/
theorem bare_le_score (hm : 0 < m) (w : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    2 * (1 - p) ^ w - 1 ≤ score m w p := by
  rw [score, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (le_stabilizerOptimum _ _ (⊥ : StabCode (Fin m)))
  have he := (boundary m w hp hp').2
  rw [← expected_card] at he
  simp only [netLogical, meanLogical, StabCode.numLogical, StabCode.rank_bot, Nat.sub_zero,
    Fintype.card_fin, StabCode.logicalCount_bot, Nat.cast_mul, Nat.cast_ofNat,
    mul_left_comm _ (2 : ℝ), ← mul_sum]
  linarith only [he]

private theorem error_budget (hm : 0 < m) (hw : 0 < w)
    (h : 9 * w * log (2 / blockBudget r) ≤ 4 * δ ^ 2 * m) :
    2 * exp (-(4 * (δ * m) ^ 2) / (9 * (m * (w : ℝ)))) ≤ blockBudget r := by
  have hb := blockBudget_pos r
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  apply (Real.le_log_iff_exp_le (by positivity : 0 < blockBudget r / 2)).mp
  rw [show blockBudget r / 2 = (2 / blockBudget r)⁻¹ by rw [inv_div], log_inv,
    div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg m)]

/-- **A single finite sample suffices.** Only the final hypothesis
involves a code optimization. A certified lower bound on the sample score
can be substituted. The conclusion tolerates both
ends of the physical array being erased. -/
theorem sparse_of_sample (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 14 ≤ r) (hm : 0 < m) (hR : 0 ≤ R) (hδ : 0 < δ) (hrδ : 28 < δ * r)
    (hedge : 1 + 4 * ((w - 1 : ℕ) : ℝ) ≤ δ * m)
    (herr : 9 * w * log (2 / blockBudget r) ≤ 4 * δ ^ 2 * m)
    (hs : R + 3 * δ ≤ score m w p) :
    SparseRate (fun n => buffered n w) (fun _ => faultWeight fun _ => p)
      (2 * r * m) (fun n => √n) R := by
  obtain ⟨S, he⟩ := exists_optimum (lost (window m w)) (faultWeight fun _ => p)
  rw [score, le_div_iff₀ (by positivity), ← he] at hs
  obtain ⟨T, hk, hf⟩ := reliable_inner hw hp hp' hR hδ (S := S) (by
    linarith only [hedge, hs])
  exact sparse_of_inner hw hp hp' hr hm hrδ hk (hf.trans (error_budget hm hw herr))

/-- **Explicit check budget below the bare rate.** In particular, for
2wp ≤ 1 this applies at every interior rate of the full quantum channel. -/
theorem sparse_bare (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 14 ≤ r) (hm : 0 < m) (hR : 0 ≤ R) (hδ : 0 < δ) (hrδ : 28 < δ * r)
    (hedge : 1 + 4 * ((w - 1 : ℕ) : ℝ) ≤ δ * m)
    (herr : 9 * w * log (2 / blockBudget r) ≤ 4 * δ ^ 2 * m)
    (hs : R + 3 * δ ≤ 2 * (1 - p) ^ w - 1) :
    SparseRate (fun n => lost (window n w)) (fun _ => faultWeight fun _ => p)
      (2 * r * m) (fun n => √n) R :=
  (sparse_of_sample hw hp hp' hr hm hR hδ hrδ hedge herr
    (hs.trans (bare_le_score hm w hp hp'))).of_subset
      (fun _ => faultWeight_nonneg (fun _ => hp) (fun _ => hp')) (fun _ _ => subset_union_left)

end HazardLoss.Line
