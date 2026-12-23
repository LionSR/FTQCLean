/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ParityAncilla
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialSyndromeCircuit

/-!
# Applying an accepted cat to data

The order is candidate error, coordinate Fourier, data-controlled SUM,
then target readout. A dit error in the original cat frame feeds back
as a data phase. An original cat phase translates the syndrome report.
-/

open Matrix QuantumCircuit
open FTQCLean.ReversibleArithmetic
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.Cat.Coupling

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable (p : ℕ) [Fact p.Prime]

/-- The residual candidate ket in the original cat frame, with shift
word `u` applied after the phase of total exponent `z`. -/
noncomputable def residualCat (u : Word I p) (z : ZMod p) : Word I p → ℂ :=
  fun y => shiftedCat p none z (y - u)

/-- The field-valued pairing of two words. -/
def pairing (x y : Word I p) : ZMod p := ∑ i, x i * y i

theorem fourier_residualCat (u : Word I p) (z : ZMod p) (y : Word I p) :
    ((parityFourier p).op *ᵥ residualCat p u z) y =
      QuditPauli.phaseChar p (pairing p y u) *
        (if parity p y = -z then amplitude p ^ Fintype.card I else 0) := by
  rw [← fourier_shiftedCat p none z y]
  change (∑ x : Word I p, (parityFourier p).op y x * residualCat p u z x) =
    QuditPauli.phaseChar p (pairing p y u) *
      ∑ x : Word I p, (parityFourier p).op y x * shiftedCat p none z x
  rw [← Equiv.sum_comp (Equiv.addRight u), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (parityFourier p).op y (x + u) * shiftedCat p none z (x + u - u) = _
  rw [add_sub_cancel_right, parityFourier_entry, parityFourier_entry]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, pairing, AddChar.map_add_eq_mul]
  ring

/-- A fixed raw target-word branch for a supplied candidate ket. The
candidate first goes through the physical coordinate Fourier layer. -/
noncomputable def branch (word : A → Word I p) (φ : Word I p → ℂ) (r : Word I p) :
    Matrix A A ℂ :=
  (KrausFamily.traceRight A (Word I p)).op r *
    forwardMatrix (controlledAdd word) *
      (KrausFamily.attach A (fun _ : Unit => (parityFourier p).op *ᵥ φ)).op ()

theorem branch_apply (word : A → Word I p) (φ : Word I p → ℂ) (r : Word I p) (a b : A) :
    branch p word φ r a b =
      if a = b then ((parityFourier p).op *ᵥ φ) (r - word a) else 0 := by
  rw [branch, Matrix.mul_assoc, KrausFamily.traceRight_op,
    Matrix.conjTranspose_basisInclusion_mul_apply]
  change ((forwardMatrix (controlledAdd word)) *ᵥ
      (fun s => (KrausFamily.attach A (fun _ : Unit => (parityFourier p).op *ᵥ φ)).op ()
        s b)) (a, r) = _
  rw [forwardMatrix_mulVec]
  rfl

/-- Fixed raw branch of the existing native parallel data-to-target SUM
layer. `R` accompanies the data throughout the calculation. -/
noncomputable def nativeBranch (R : Type) [Fintype R] [DecidableEq R]
    (φ : Word I p → ℂ) (r : Word I p) :
    Matrix (R × Word I p) (R × Word I p) ℂ :=
  (KrausFamily.traceRight (R × Word I p) (Word I p)).op r *
    syndromeSumWithReference p R *
      (KrausFamily.attach (R × Word I p)
        (fun _ : Unit => (parityFourier p).op *ᵥ φ)).op ()

theorem nativeBranch_eq (R : Type) [Fintype R] [DecidableEq R]
    (φ : Word I p → ℂ) (r : Word I p) :
    nativeBranch p R φ r = branch p (Prod.snd : R × Word I p → Word I p) φ r := by
  rw [nativeBranch, syndromeSumWithReference_eq]
  rfl

/-- A diagonal phase on data, with each term using the error on
the corresponding candidate coordinate. -/
noncomputable def dataPhase (word : A → Word I p) (u : Word I p) : Matrix A A ℂ :=
  Matrix.diagonal fun a => QuditPauli.phaseChar p (-(pairing p (word a) u))

/-- Change the root of a record to represent its shifted scalar
syndrome. The choice of root has no effect on the ideal branch. -/
def adjusted (r : Word I p) (z : ZMod p) : Word I p :=
  Function.update r none (r none + z)

theorem parity_adjusted (r : Word I p) (z : ZMod p) :
    parity p (adjusted p r z) = parity p r + z := by
  simp only [parity, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fintype.sum_option,
    adjusted, Function.update_self, Function.update_of_ne (Option.some_ne_none _)]
  ring

/-- The same ideal syndrome projector, at the shifted report, with
a known global phase and a phase back-action on the data. -/
theorem residual_branch (word : A → Word I p) (u : Word I p) (z : ZMod p) (r : Word I p) :
    branch p word (residualCat p u z) r =
      QuditPauli.phaseChar p (pairing p r u) •
        (dataPhase p word u * syndromeBranch word (parityCode p) (adjusted p r z)) := by
  ext a b
  rw [branch_apply, fourier_residualCat, Matrix.smul_apply, dataPhase,
    Matrix.diagonal_mul, syndromeBranch_apply, smul_eq_mul]
  by_cases hab : a = b
  · have hz : parity p (r - word a) = -z ↔
        parity p (adjusted p r z - word a) = 0 := by
      simp only [map_sub, parity_adjusted]
      rw [add_sub_right_comm, add_eq_zero_iff_eq_neg]
    have hc : QuditPauli.phaseChar p (pairing p (r - word a) u) =
        QuditPauli.phaseChar p (pairing p r u) *
          QuditPauli.phaseChar p (-(pairing p (word a) u)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      simp only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [sub_eq_add_neg]
    have ht (y : Word I p) : syndromeTarget (parityCode p) y =
        if parity p y = 0 then amplitude p ^ Fintype.card I else 0 := by
      rw [← fourier_catKet, ← shiftedCat_zero p (none : Site I), fourier_shiftedCat, neg_zero]
    rw [ite_eq_left hab, ite_eq_left hab, hc, ht, mul_assoc]
    by_cases h : parity p (r - word a) = -z
    · rw [ite_eq_left h, ite_eq_left (hz.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hz.mpr h)]
  · simp [hab]

/-- Exact unnormalized raw native branch, including the reference.
The scalar phase cancels in the joint Kraus action. -/
theorem native_residual_map (R : Type) [Fintype R] [DecidableEq R]
    (u : Word I p) (z : ZMod p) (r : Word I p)
    (ρ : Matrix (R × Word I p) (R × Word I p) ℂ) :
    (KrausFamily.single (nativeBranch p R (residualCat p u z) r)).map ρ =
      let word : R × Word I p → Word I p := Prod.snd
      let B := dataPhase p word u * syndromeBranch word (parityCode p) (adjusted p r z)
      B * ρ * Bᴴ := by
  rw [nativeBranch_eq, residual_branch, KrausFamily.map_single]
  let c := QuditPauli.phaseChar p (pairing p r u)
  have hc : c * star c = 1 := by
    simp only [c, GenPauli.star_addChar, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    smul_smul, mul_comm (star c) c, hc, one_smul]

omit [DecidableEq I] [Fintype A] in
/-- A pure phase in the original cat frame only translates the syndrome. -/
theorem dataPhase_zero (word : A → Word I p) : dataPhase p word 0 = 1 := by
  rw [dataPhase, ← Matrix.diagonal_one]
  congr 1
  funext a
  simp [pairing]

end FTQCLean.AharonovBenOr.Cat.Coupling
