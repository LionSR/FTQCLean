/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.FlaggedCoupling
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialFourierDual

/-!
# The conditional phase-check branch

The flag bank remains a quantum register. Both data and candidate undergo
the weighted Fourier rotation, followed by the conditional coupling, and
the inverse rotation acts on the data alone. A raw target slice identifies
the unnormalized branch without discarding the flags or reference.
-/

open Matrix QuantumCircuit
open FTQCLean.ReversibleArithmetic
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FlaggedCoupling

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

/-- Reference, flag word, and controlled data word. -/
abbrev Joint (R I : Type) (p : ℕ) := (R × Word I p) × Word I p

def jointOffset (g : Word I p) (a : Joint R I p) : Word I p := offset p g a.1.2 a.2

private def layout (a : Joint R I p × Word I p) : R × Grid I p :=
  (a.1.1.1, pack p a.1.1.2 a.1.2 a.2)

omit [Fintype I] [DecidableEq I] [Fact p.Prime] in
private theorem pack_eq (f x y f' x' y' : Word I p) :
    pack p f x y = pack p f' x' y' ↔ f = f' ∧ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (i, .reject),
      funext fun i => congrFun h (i, .data), funext fun i => congrFun h (i, .target)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Regroup the actual native layer into the joint and target basis. -/
noncomputable def withReference (R : Type) [DecidableEq R] (g : Word I p) :
    Matrix (Joint R I p × Word I p) (Joint R I p × Word I p) ℂ :=
  ((1 : Matrix R R ℂ) ⊗ₖ (circuit p g).op).submatrix (layout p) (layout p)

/-- Conditional field addition of the actual native layer, with neither
the auxiliary flag word nor the live reference projected or traced. -/
theorem withReference_eq (g : Word I p) :
    withReference p R g = forwardMatrix (controlledAdd (jointOffset (R := R) p g)) := by
  ext ⟨⟨⟨r, f⟩, y⟩, v⟩ ⟨⟨⟨s, h⟩, x⟩, u⟩
  rw [withReference, Matrix.submatrix_apply, Matrix.kronecker_apply, coherent_entry]
  change (1 : Matrix R R ℂ) r s *
    (if pack p f y v = pack p h x (u + offset p g h x) then 1 else 0) = _
  simp only [Matrix.one_apply, pack_eq, forwardMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    Equiv.symm_apply_eq, controlledAdd_apply, Prod.mk.injEq, jointOffset]
  by_cases hr : r = s <;> simp [hr, and_assoc]

section Branch

variable [Fintype R]

/-- The target is supplied in the dual basis as an unnormalized ket.
The summed unitary step keeps the target coherent. -/
noncomputable def nativeCoherent (R : Type) [Fintype R] [DecidableEq R] (g : Word I p)
    (φ : Word I p → ℂ) : Matrix (Joint R I p × Word I p) (Joint R I p) ℂ :=
  withReference p R g * (KrausFamily.attach (Joint R I p) (fun _ : Unit => φ)).op ()

noncomputable def dualBranch (R : Type) [Fintype R] [DecidableEq R] (g : Word I p)
    (φ : Word I p → ℂ) (r : Word I p) : Matrix (Joint R I p) (Joint R I p) ℂ :=
  (KrausFamily.traceRight (Joint R I p) (Word I p)).op r * nativeCoherent p R g φ

theorem dualBranch_eq (g : Word I p) (φ : Word I p → ℂ) (r : Word I p) :
    dualBranch p R g φ r = Matrix.diagonal (fun a => φ (r - jointOffset p g a)) := by
  ext a b
  rw [dualBranch, nativeCoherent, withReference_eq, KrausFamily.traceRight_op,
    Matrix.conjTranspose_basisInclusion_mul_apply, Matrix.diagonal_apply]
  change ((forwardMatrix (controlledAdd (jointOffset p g))) *ᵥ
    (fun x => (KrausFamily.attach (Joint R I p) (fun _ : Unit => φ)).op () x b)) (a, r) = _
  rw [forwardMatrix_mulVec]
  rfl

/-- Rotate both input words to their dual bases, conditionally couple them,
then rotate only the data back. The branch fixes the inspection word of the
rotated candidate; the flag bank and reference stay live. -/
noncomputable def phaseBranch (R : Type) [Fintype R] [DecidableEq R]
    (c : I → (ZMod p)ˣ) (g : Word I p) (ψ : Word I p → ℂ) (r : Word I p) :
    Matrix (Joint R I p) (Joint R I p) ℂ :=
  let U := referenceWeightedFourier (R := R × Word I p) c
  (KrausFamily.traceRight (Joint R I p) (Word I p)).op r *
    ((referenceWeightedInverseFourier (R := R × Word I p) c ⊗ₖ
        (1 : Matrix (Word I p) (Word I p) ℂ)) *
      nativeCoherent p R g ((weightedFourierCircuit p c).op *ᵥ ψ) * U)

theorem phaseBranch_eq (c : I → (ZMod p)ˣ) (g : Word I p) (ψ : Word I p → ℂ)
    (r : Word I p) :
    phaseBranch p R c g ψ r =
      let U := referenceWeightedFourier (R := R × Word I p) c
      let φ := (weightedFourierCircuit p c).op *ᵥ ψ
      Uᴴ * Matrix.diagonal (fun a => φ (r - jointOffset p g a)) * U := by
  unfold phaseBranch
  dsimp only
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, recordSlice_mul_kronecker_one,
    Matrix.mul_assoc _ _ (nativeCoherent p R g _),
    ← dualBranch, dualBranch_eq, referenceWeightedFourier_adjoint]

/-- In the dual basis the joint matrix keeps both input coherences and
physical raw amplitudes, even between different flag words. -/
theorem dualBranch_map_apply (g : Word I p) (φ : Word I p → ℂ) (r : Word I p)
    (ρ : Matrix (Joint R I p) (Joint R I p) ℂ) (a b : Joint R I p) :
    (KrausFamily.single (dualBranch p R g φ r)).map ρ a b =
      φ (r - jointOffset p g a) * ρ a b * star (φ (r - jointOffset p g b)) := by
  rw [KrausFamily.map_single, dualBranch_eq, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]

/-- The unit-gain instance consumed by the published phase check with a
supplied degree-`d` zero-label candidate. The interpolation weights live
in the Fourier layers and the supplied target rotates to the degree-`2d` code state. -/
theorem published_phaseBranch (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (r : Word I p) :
    phaseBranch p R (polynomialFourierWeights p α hα hα₀) 1
        (polynomialLabelKet α hα₀ d 0) r =
      let c := polynomialFourierWeights p α hα hα₀
      let U := referenceWeightedFourier (R := R × Word I p) c
      Uᴴ * syndromeBranch (jointOffset p 1) (reedSolomon α (2 * d + 1)).toAddSubgroup r * U := by
  rw [phaseBranch_eq]
  dsimp only
  rw [polynomialFourier_zeroLabel_eq_twiceDegree_target α hα hα₀ hm]
  congr 2
  ext a b
  rw [Matrix.diagonal_apply, syndromeBranch_apply]

/-- Exact unnormalized channel branch in the original data basis, with a
supplied target state and the actual weighted Fourier coefficients. -/
theorem phaseBranch_map (c : I → (ZMod p)ˣ) (g : Word I p) (ψ : Word I p → ℂ) (r : Word I p)
    (ρ : Matrix (Joint R I p) (Joint R I p) ℂ) :
    (KrausFamily.single (phaseBranch p R c g ψ r)).map ρ =
      let U := referenceWeightedFourier (R := R × Word I p) c
      let φ := (weightedFourierCircuit p c).op *ᵥ ψ
      let K := Uᴴ * Matrix.diagonal (fun a => φ (r - jointOffset p g a)) * U
      K * ρ * Kᴴ := by
  rw [KrausFamily.map_single, phaseBranch_eq]

end Branch
end FTQCLean.AharonovBenOr.FlaggedCoupling
