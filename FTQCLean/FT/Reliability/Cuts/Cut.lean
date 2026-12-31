/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Cuts.Interpolation

/-!
# Finite cut inequalities for two local measurements

For an outcome z, each observer supplies a marginal probability q and a
non-normalised trace r. The sum of the r's is the dimension d at the cut.
The proof uses the two separate lists of weights. The exponent of d in the
overlap estimate is exactly the same as the absolute exponent of the number
of labels.
-/

namespace Reliability

open Finset Real

/-- Two lists of estimates, one from each side of the final readout. -/
structure Readout (Z : Type*) [Fintype Z] (d : ℝ) where
  q : Z → ℝ
  r : Z → ℝ
  e : Z → ℝ
  q_nonneg : ∀ z, 0 ≤ q z
  r_nonneg : ∀ z, 0 ≤ r z
  e_nonneg : ∀ z, 0 ≤ e z
  total : ∑ z, q z = 1
  trace : ∑ z, r z = d

namespace Readout

variable {Z : Type*} [Fintype Z] {d δ : ℝ} (A B : Readout Z d) (P : Z → ℝ)

/-- The single-observer bound on the squared norm of the terminal pullback. -/
def Rare (δ : ℝ) : Prop := ∀ z, A.e z ≤ A.q z * A.r z ^ δ

/-- Multiplication of the two single-observer estimates. The last-layer
factorisation and Cauchy--Schwarz enter through the hypothesis on P. -/
theorem rectangle (hδ : 0 ≤ δ) (hA : A.Rare δ) (hB : B.Rare δ)
    (hP : ∀ z, P z ^ 2 ≤ A.e z * B.e z) (z : Z) :
    P z ≤ (A.q z + B.q z) / 2 * ((A.r z + B.r z) / 2) ^ δ := by
  have ha := A.q_nonneg z
  have hb := B.q_nonneg z
  have hr := A.r_nonneg z
  have hs := B.r_nonneg z
  have hqr : A.q z * B.q z ≤ ((A.q z + B.q z) / 2) ^ 2 := by
    nlinarith [sq_nonneg (A.q z - B.q z)]
  have hrs : A.r z * B.r z ≤ ((A.r z + B.r z) / 2) ^ 2 := by
    nlinarith [sq_nonneg (A.r z - B.r z)]
  apply le_of_sq_le_sq _ (by positivity)
  have he := (hP z).trans (mul_le_mul (hA z) (hB z) (B.e_nonneg z) (by positivity))
  rw [mul_mul_mul_comm, ← mul_rpow hr hs] at he
  refine he.trans ?_
  rw [mul_pow]
  apply mul_le_mul hqr _ (by positivity) (sq_nonneg _)
  convert rpow_le_rpow (mul_nonneg hr hs) hrs hδ using 1
  rw [← rpow_natCast_mul (by positivity), mul_comm, rpow_mul_natCast (by positivity)]

private theorem weighted {p a b : ℝ} (hδ : 0 ≤ δ) (hd : 0 < d)
    (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : p ≤ a * b ^ δ) :
    p ^ (1 / (1 + δ)) ≤ d ^ (δ / (1 + δ)) *
      (1 / (1 + δ) * a + δ / (1 + δ) * (b / d)) := by
  have hx : 0 ≤ 1 / (1 + δ) := by positivity
  have hy : 0 ≤ δ / (1 + δ) := by positivity
  have hxy : 1 / (1 + δ) + δ / (1 + δ) = 1 := by
    rw [← add_div, div_self (by positivity)]
  have hgm := geom_mean_le_arith_mean2_weighted hx hy ha (div_nonneg hb hd.le) hxy
  apply (rpow_le_rpow hp h hx).trans
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hgm (by positivity))
  rw [mul_rpow ha (by positivity), ← rpow_mul hb, mul_one_div, div_rpow hb hd.le]
  have hpos := rpow_pos_of_pos hd (δ / (1 + δ))
  field_simp

/-- The diagonal moment at a cut of dimension d. -/
theorem diagonal (hδ : 0 ≤ δ) (hd : 0 < d) (hA : A.Rare δ) (hB : B.Rare δ)
    (hp : ∀ z, 0 ≤ P z) (hP : ∀ z, P z ^ 2 ≤ A.e z * B.e z) :
    ∑ z, P z ^ (1 / (1 + δ)) ≤ d ^ (δ / (1 + δ)) := by
  let a := fun z ↦ (A.q z + B.q z) / 2
  let b := fun z ↦ (A.r z + B.r z) / 2
  have ha : ∑ z, a z = 1 := by
    unfold a
    rw [← sum_div, sum_add_distrib, A.total, B.total]
    norm_num
  have hb : ∑ z, b z / d = 1 := by
    unfold b
    rw [← sum_div, ← sum_div, sum_add_distrib, A.trace, B.trace, ← two_mul]
    field_simp
  have h (z : Z) : P z ^ (1 / (1 + δ)) ≤ d ^ (δ / (1 + δ)) *
      (1 / (1 + δ) * a z + δ / (1 + δ) * (b z / d)) :=
    weighted hδ hd (hp z) (div_nonneg (add_nonneg (A.q_nonneg z) (B.q_nonneg z)) (by norm_num))
      (div_nonneg (add_nonneg (A.r_nonneg z) (B.r_nonneg z)) (by norm_num))
      (rectangle A B P hδ hA hB hP z)
  refine (sum_le_sum (s := univ) (fun z _ ↦ h z)).trans_eq ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ha, hb, mul_one, mul_one, ← add_div,
    div_self (by positivity), mul_one]

/-- Overlap with the ideal uniform diagonal of mass 1/M at each label.
Only the diagonal probabilities are needed. -/
theorem overlap (hδ : 0 ≤ δ) (hd : 0 < d) (hA : A.Rare δ) (hB : B.Rare δ)
    (hp : ∀ z, 0 ≤ P z) (hP : ∀ z, P z ^ 2 ≤ A.e z * B.e z)
    {M : ℝ} (hM : 0 < M) :
    (∑ z, min (P z) (1 / M)) ≤ (d / M) ^ (δ / (1 + δ)) := by
  let x := 1 / (1 + δ)
  let y := δ / (1 + δ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hxy : x + y = 1 := by
    unfold x y
    rw [← add_div, div_self (by positivity)]
  have h (z : Z) : min (P z) (1 / M) ≤ P z ^ x * (1 / M) ^ y := by
    let a := min (P z) (1 / M)
    have ha : 0 ≤ a := le_min (hp z) (by positivity)
    have he : a = a ^ x * a ^ y := by rw [← rpow_add_of_nonneg ha hx hy, hxy, rpow_one]
    exact he.trans_le (mul_le_mul (rpow_le_rpow ha (min_le_left _ _) hx)
      (rpow_le_rpow ha (min_le_right _ _) hy) (by positivity) (rpow_nonneg (hp z) _))
  refine (sum_le_sum (s := univ) (fun z _ ↦ h z)).trans ?_
  rw [← sum_mul]
  have hu := diagonal A B P hδ hd hA hB hp hP
  refine (mul_le_mul_of_nonneg_right hu (rpow_nonneg (by positivity : 0 ≤ 1 / M) y)).trans_eq ?_
  rw [← mul_rpow hd.le (by positivity), mul_one_div]

end Readout

end Reliability
