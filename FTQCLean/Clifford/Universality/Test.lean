import FTQCLean.Clifford.Hierarchy
import QICLean.Analysis.Real.EulerAngles

open Matrix

def e2 : F2 ≃ Fin 2 := Equiv.refl _

noncomputable def toFin2 : Matrix F2 F2 ℂ ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ e2

theorem toFin2_eq (M : Matrix F2 F2 ℂ) : toFin2 M = !![M 0 0, M 0 1; M 1 0, M 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

example (θ : ℝ) : toFin2 (Qubit.rot θ) =
    !![Complex.exp (-(θ:ℂ) * Complex.I), 0; 0, Complex.exp (θ * Complex.I)] := by
  rw [toFin2_eq]; simp [Qubit.rot]

example : toFin2 Qubit.hadamard =
    !![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹;
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹] := by
  rw [toFin2_eq]; simp [Qubit.hadamard, show (1 : F2).val = 1 from rfl]
