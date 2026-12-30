/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.LogicalCoherence
import FTQCLean.Quantum.Code.Subsystem.PauliPair

/-!
# Moment matching for a subsystem code

Compare the Pauli coefficients of the full code projection with
those of one off-diagonal matrix unit. Squaring the moduli gives
two measures. After division by their respective masses, the two
measures have the same moments below the distance. The latter is
supported on high weights and the former has an atom at zero.
-/

open Matrix Pauli Finset
open QuditPauli (weight_moments)
open scoped Kronecker Polynomial

namespace Reliability.Logical

open Harper PauliPair

variable {ι A G : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  [Fintype G] [DecidableEq G] {d : ℕ}
  {W : Matrix (Word ι) (A × G) ℂ} {E : Matrix (Word ι) (Word ι) ℂ} {B : Matrix G G ℂ}

omit [DecidableEq G] in
private theorem projection_pair (h : Wᴴ * E * W = (1 : Matrix A A ℂ) ⊗ₖ B) :
    (E * (W * Wᴴ)ᴴ * E * (W * Wᴴ)).trace =
      (Fintype.card A : ℂ) * (B * B).trace := by
  have he : (E * (W * Wᴴ)ᴴ * E * (W * Wᴴ)).trace =
      (Wᴴ * E * W * (Wᴴ * E * W)).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc _ W Wᴴ,
      ← Matrix.mul_assoc _ W Wᴴ, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [he, h, ← mul_kronecker_mul, Matrix.one_mul, trace_kronecker, trace_one]

omit [Fintype A] [DecidableEq G] in
private theorem unit_pair (h : Wᴴ * E * W = (1 : Matrix A A ℂ) ⊗ₖ B) (a b : A) :
    (E * (unit W a b)ᴴ * E * unit W a b).trace = (B * B).trace := by
  have he : (E * (unit W a b)ᴴ * E * unit W a b).trace =
      ((slice W b)ᴴ * E * slice W b * ((slice W a)ᴴ * E * slice W a)).trace := by
    rw [unit, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc _ (slice W a) (slice W b)ᴴ, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [he, block h, block h, ite_eq_left rfl, ite_eq_left rfl]

/-- Comparison for each low-weight Fourier coefficient. -/
theorem fourier (hw : SubsystemDistance W d) (a b : A) (v : Symp ι F2)
    (hv : Symp.weight v < d) :
    QuditPauli.weylFourier (pair (W * Wᴴ) (W * Wᴴ)) v =
      QuditPauli.weylFourier
        (fun u ↦ (Fintype.card A : ℝ) * pair (unit W a b) (unit W a b) u) v := by
  obtain ⟨B, he⟩ := hw.2 (herm v) (by rwa [GenPauli.weight_def, toSymp_herm])
  change Wᴴ * sigma v * W = _ at he
  have hs : ∀ f : Symp ι F2 → ℝ,
      QuditPauli.weylFourier (fun u ↦ (Fintype.card A : ℝ) * f u) v =
        (Fintype.card A : ℝ) * QuditPauli.weylFourier f v := by
    intro f
    simp only [QuditPauli.weylFourier, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hs, transform, transform, unit_pair he, projection_pair he,
    ← Complex.ofReal_natCast, Complex.re_ofReal_mul, mul_left_comm]

/-- The probability measures on the two sides integrate polynomials
of degree below the distance equally. The common mass has been cleared. -/
theorem moments (hw : SubsystemDistance W d) (a b : A) {p : ℝ[X]} (hp : p.natDegree < d) :
    ∑ u, p.eval (Symp.weight u : ℝ) * pair (W * Wᴴ) (W * Wᴴ) u =
      (Fintype.card A : ℝ) *
        ∑ u, p.eval (Symp.weight u : ℝ) * pair (unit W a b) (unit W a b) u := by
  rw [weight_moments (by decide : 1 < 2)
    (fun v hv ↦ fourier hw a b v (lt_of_le_of_lt hv hp)) (le_refl p.natDegree), mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- The mass at zero is the square of the code dimension. -/
theorem origin (hw : Wᴴ * W = 1) :
    pair (W * Wᴴ) (W * Wᴴ) 0 = ((Fintype.card A : ℝ) * Fintype.card G) ^ 2 := by
  rw [self, sigma_zero, Matrix.one_mul, trace_mul_comm, hw, trace_one, Fintype.card_prod]
  simp

end Reliability.Logical
