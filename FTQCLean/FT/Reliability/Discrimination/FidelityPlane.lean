/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.FidelityProduct

/-!
# An equatorial test of minimum root fidelity

A Hermitian contraction of the complementary output induces a rank-one
test when a scalar multiple of the identity is added. Two scalar
inequalities suffice to compare its cost with the input masses.
-/

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Reliability.Bath

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

theorem trace_environment [DecidableEq A] {K : KrausFamily A B} (ht : K.IsTP) (X : Matrix A A ℂ) :
    (env K X).trace = X.trace := by
  classical
  rw [← KrausFamily.trace_map ht X]
  simp only [Matrix.trace, diag_apply, env, LinearMap.coe_mk, AddHom.coe_mk, of_apply,
    KrausFamily.map_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- Expectation normalized by the trace, zero if the trace vanishes. -/
def meanTest (H X : Matrix A A ℂ) : ℝ := (H * X).trace.re / X.trace.re

theorem meanTest_bounds [DecidableEq A] {H R : Matrix A A ℂ}
    (hp : (1 + H).PosSemidef) (hn : (1 - H).PosSemidef) (hr : R.PosSemidef) :
    -1 ≤ meanTest H R ∧ meanTest H R ≤ 1 ∧ meanTest H R * R.trace.re = (H * R).trace.re := by
  have ha := hp.re_trace_mul_nonneg hr
  have hb := hn.re_trace_mul_nonneg hr
  rw [add_mul, one_mul, trace_add, Complex.add_re] at ha
  rw [sub_mul, one_mul, trace_sub, Complex.sub_re] at hb
  unfold meanTest
  rcases (Complex.nonneg_iff.mp hr.trace_nonneg).1.eq_or_lt with hz | hz
  · rw [← hz, div_zero, mul_zero]
    exact ⟨by norm_num, by norm_num, by linarith⟩
  exact ⟨(le_div_iff₀ hz).mpr (by linarith), (div_le_iff₀ hz).mpr (by linarith),
    div_mul_cancel₀ _ hz.ne'⟩

omit [Fintype A] in
private theorem realize_weights [DecidableEq A] {H : Matrix A A ℂ}
    (hp : (1 + H).PosSemidef) (hn : (1 - H).PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    ∃ T U : Matrix A A ℂ, T.PosSemidef ∧ U.PosSemidef ∧
      T - U = (t : ℂ) • (1 : Matrix A A ℂ) + H ∧
      T + U = 1 + (t : ℂ) • H := by
  let a := (1 + t) / 2
  let b := (1 - t) / 2
  have ha : 0 ≤ (a : ℂ) := Complex.nonneg_iff.mpr ⟨by simp [a]; linarith, by simp⟩
  have hb : 0 ≤ (b : ℂ) := Complex.nonneg_iff.mpr ⟨by simp [b]; linarith, by simp⟩
  refine ⟨_, _, hp.smul ha, hn.smul hb, ?_, ?_⟩
  · ext i j
    simp only [a, b, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  · ext i j
    simp only [a, b, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring

private theorem compare_mass [DecidableEq A] [DecidableEq B] {D P : Matrix A A ℂ}
    {H R : Matrix B B ℂ} (ht : (1 + H).PosSemidef) (hu : (1 - H).PosSemidef)
    (hp : 0 < P.trace.re) (hr : R.PosSemidef)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (hc : t * meanTest H R ≤ meanTest D P) :
    0 < ((1 + D) * P).trace.re ∧
    ((1 + (t : ℂ) • H) * R).trace.re * P.trace.re ≤ R.trace.re * ((1 + D) * P).trace.re := by
  obtain ⟨ha, _, he⟩ := meanTest_bounds ht hu hr
  have he' : meanTest D P * P.trace.re = (D * P).trace.re := div_mul_cancel₀ _ hp.ne'
  have hj : 0 < 1 + meanTest D P := by
    linarith [mul_le_mul_of_nonneg_left ha ht₀]
  simp only [add_mul, one_mul, trace_add, Complex.add_re, smul_mul_assoc, trace_smul,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← he', ← he]
  constructor
  · linarith [mul_pos hj hp]
  · have hb := mul_le_mul_of_nonneg_right hc (mul_nonneg
      (Complex.nonneg_iff.mp hr.trace_nonneg).1 hp.le)
    linarith

/-- A sufficient criterion for a one-site test. The four matrices need
not be normalized or invertible. -/
theorem reaches_of_observables [DecidableEq A] {K : KrausFamily A B}
    [DecidableEq K.Index] (hk : K.IsTP) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (test : ∀ (P Q₁ : Matrix A A ℂ) (R S : Matrix K.Index K.Index ℂ),
        ∃ (H : Matrix K.Index K.Index ℂ) (D : Matrix A A ℂ) (w : A → ℂ),
          (1 + H).PosSemidef ∧ (1 - H).PosSemidef ∧ 1 + D = dyad w w ∧
          (∀ X, (H * env K X).trace = (t : ℂ) * (D * X).trace) ∧
          t * meanTest H R ≤ meanTest D P ∧ t * meanTest H S ≤ meanTest D Q₁) :
    Reaches K t := by
  intro P Q₁ R S _ _ hr hs hp hq
  obtain ⟨H, D, w, h₁, h₂, hw, he, hx, hy⟩ := test P Q₁ R S
  obtain ⟨T, U, ha, hb, h₃, h₄⟩ := realize_weights h₁ h₂ ht ht'
  obtain ⟨hx₁, hx₂⟩ := compare_mass h₁ h₂ hp hr ht ht' hx
  obtain ⟨hy₁, hy₂⟩ := compare_mass h₁ h₂ hq hs ht ht' hy
  refine ⟨T, U, w, ha, hb, ?_⟩
  rw [← hw, h₃, h₄]
  refine ⟨fun X ↦ ?_, hx₁, hy₁, hx₂, hy₂⟩
  rw [add_mul, smul_mul_assoc, one_mul, trace_add, trace_smul, smul_eq_mul, he,
    trace_environment hk, add_mul, one_mul, trace_add, mul_add]

/-- Every pair of homogeneous real linear conditions in two real variables
has a common unit vector on which both are nonnegative. -/
theorem simultaneous (a b c d : ℝ) :
    ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ 0 ≤ a * x + b * y ∧ 0 ≤ c * x + d * y := by
  suffices ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ a * x + b * y = 0 by
    obtain ⟨x, y, hu, he⟩ := this
    rcases le_total 0 (c*x + d*y) with h | h
    · exact ⟨x, y, hu, he.ge, h⟩
    exact ⟨-x, -y, by simpa using hu, by linarith, by linarith⟩
  rcases (add_nonneg (sq_nonneg a) (sq_nonneg b)).eq_or_lt with h | h
  · exact ⟨1, 0, by norm_num, by simp; nlinarith [sq_nonneg b]⟩
  let r := √(a ^ 2 + b ^ 2)
  have he : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt h.le
  refine ⟨b / r, -a / r, ?_, by ring⟩
  rw [div_pow, div_pow, neg_sq, ← add_div, add_comm, he, div_self h.ne']

end

end Reliability.Bath
