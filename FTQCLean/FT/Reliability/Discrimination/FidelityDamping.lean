/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.FidelityPlane
import FTQCLean.Quantum.Channel.Noise

/-!
# The equatorial test for amplitude damping

The decay probability is the parameter of Gottesman's Definition 1.5.
For the channel in FTQCLean, the complementary map multiplies each
off-diagonal coefficient by the square root of the decay probability.
This supplies both observables in the product criterion.
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

namespace Reliability.Bath

noncomputable section

/-- The Kraus family in FTQCLean, using the definitional equality of
`ZMod 2` and `Fin 2`. -/
abbrev damping (p : ℝ) : KrausFamily Q Q := amplitudeDampingChannel p

theorem damping_tp {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : (damping p).IsTP :=
  isTP_amplitudeDampingChannel hp hp'

private theorem op_zero (p : ℝ) : (damping p).op (0 : Q) = !![1, 0; 0, (√(1 - p) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem op_one (p : ℝ) : (damping p).op (1 : Q) = !![0, (√p : ℂ); 0, 0] := by
  ext i j
  change (√p : ℂ) * (Matrix.single (0 : ZMod 2) 1 (1 : ℂ)) i j = _
  fin_cases i <;> fin_cases j
  · exact mul_zero _
  · exact mul_one _
  · exact mul_zero _
  · exact mul_zero _

private def axis (x y : ℝ) : Matrix Q Q ℂ :=
  let z := (x : ℂ) + y * Complex.I
  !![0, conj z; z, 0]

private theorem axis_mass {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    1 + axis x y = dyad ![1, (x : ℂ) + y * Complex.I] ![1, (x : ℂ) + y * Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [axis, dyad, vecMulVec_apply] <;> nlinarith

private theorem axis_expectation (x y : ℝ) (M : Matrix Q Q ℂ) :
    meanTest (axis x y) M = meanTest (axis 1 0) M * x + meanTest (axis 0 1) M * y := by
  simp only [meanTest, Matrix.trace, Matrix.mul_apply, diag_apply, Fin.sum_univ_two]
  simp [axis]
  ring

private theorem axis_trace (x y : ℝ) (M : Matrix Q Q ℂ) :
    (axis x y * M).trace = conj ((x : ℂ) + y * Complex.I) * M 1 0 +
      ((x : ℂ) + y * Complex.I) * M 0 1 := by
  simp only [Matrix.trace, Matrix.mul_apply, diag_apply, Fin.sum_univ_two]
  simp [axis]

private theorem axis_environment (x y p : ℝ) (M : Matrix Q Q ℂ) :
    (axis x y * (show Matrix Q Q ℂ from env (damping p) M)).trace =
      (√p : ℂ) * (axis x y * M).trace := by
  rw [axis_trace, axis_trace]
  change _ * ((damping p).op (1 : Q) * M * ((damping p).op (0 : Q))ᴴ).trace +
    _ * ((damping p).op (0 : Q) * M * ((damping p).op (1 : Q))ᴴ).trace = _
  rw [op_zero, op_one]
  simp only [Matrix.trace, Matrix.mul_apply, diag_apply, Fin.sum_univ_two]
  simp
  ring


/-- The complementary equator realizes a one-site comparison at √p. -/
theorem damping_reaches {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    Reaches (damping p) (√p) := by
  let : DecidableEq (damping p).Index := inferInstanceAs (DecidableEq Q)
  refine reaches_of_observables (damping_tp hp hp'.le) (Real.sqrt_nonneg _)
    (Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hp')) ?_
  intro P Q₁ R S
  let d (A B : Matrix Q Q ℂ) (x y : ℝ) :=
    meanTest (axis x y) A - √p * meanTest (axis x y) B
  obtain ⟨x, y, hu, he, hf⟩ :=
    simultaneous (d P R 1 0) (d P R 0 1) (d Q₁ S 1 0) (d Q₁ S 0 1)
  have heq : 1 - axis x y = 1 + axis (-x) (-y) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axis] <;> ring
  have ha : (1 + axis x y).PosSemidef := by
    rw [axis_mass hu]
    exact dyad_pos _
  have hb : (1 - axis x y).PosSemidef := by
    rw [heq, axis_mass (by simpa using hu)]
    exact dyad_pos _
  have hc (A B : Matrix Q Q ℂ) (h : 0 ≤ d A B 1 0 * x + d A B 0 1 * y) :
      √p * meanTest (axis x y) B ≤ meanTest (axis x y) A := by
    rw [axis_expectation, axis_expectation x y A]
    unfold d at h
    linarith
  exact ⟨axis x y, axis x y, _, ha, hb, axis_mass hu, axis_environment x y p,
    hc P R he, hc Q₁ S hf⟩


/-- Multiplication of squared fidelity bounds by the decay probability,
allowing an arbitrary second channel. -/
theorem damping_prod {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    {A B : Type} [Fintype A] [Fintype B] {K : KrausFamily A B}
    {a : ℝ} (ha : Fidelity K a) : Fidelity ((damping p).prod K) (p * a) := by
  simpa only [Real.sq_sqrt hp] using (damping_reaches hp hp').prod ha

/-- The factorization estimate for independent qubit losses, with no
restriction on the input. -/
theorem damping_power {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (n : ℕ) :
    Fidelity (noise (damping p) n) (p ^ n) := by
  induction n with
  | zero =>
    simpa only [pow_zero] using (noise_separates (damping_tp hp hp'.le) 0).fidelity
  | succ n ih =>
    rw [pow_succ']
    exact damping_prod hp hp' ih

end

end Reliability.Bath
