/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.FlaggedFourierBranch

/-!
# One-coordinate target faults in the conditional phase check

An incoming original-basis dit shift becomes a dual-basis clock. A target
clock feeds back only onto the data and flag at its coordinate. A target
dit shift only changes the raw target word. These identities are at the
conditional coupling boundary with a supplied flag word or flag state.
-/

open Matrix
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.FlaggedCoupling

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

/-- The positive weighted Fourier turns an original-basis dit shift
into a clock whose exponent is multiplied by the Fourier weight. -/
theorem weightedFourier_ditShift (c : I → (ZMod p)ˣ) (e : Word I p) :
    (weightedFourierCircuit p c).op * forwardMatrix (Equiv.addRight e) =
      syndromePhaseError p (fun i => (c i : ZMod p) * e i) *
        (weightedFourierCircuit p c).op := by
  ext y x
  have he (u : Word I p) :
      forwardMatrix (Equiv.addRight e) u x = if u = x + e then 1 else 0 := by
    simp [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      ← sub_eq_add_neg, sub_eq_iff_eq_add]
  rw [Matrix.mul_apply, syndromePhaseError, Matrix.diagonal_mul]
  simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [weightedFourierCircuit_op, weightedFourierCircuit_op, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  let w : ℂ := ((Real.sqrt p : ℝ) : ℂ)⁻¹
  let u : ZMod p := (c i : ZMod p) * e i * y i
  let v : ZMod p := y i * ((c i : ZMod p) * x i)
  change w * QuditPauli.phaseChar p (y i * ((c i : ZMod p) * (x i + e i))) =
    QuditPauli.phaseChar p u * (w * QuditPauli.phaseChar p v)
  rw [mul_left_comm (QuditPauli.phaseChar p u) w, ← AddChar.map_add_eq_mul]
  congr 2
  dsimp only [u, v]
  ring

/-- After the data/candidate Fourier rotation, a target Weyl fault
acts by local shift followed by local clock. -/
noncomputable def targetWeyl (i : I) (z b : ZMod p)
    (φ : Word I p → ℂ) (y : Word I p) : ℂ :=
  QuditPauli.phaseChar p (z * y i) * φ (y - Pi.single i b)

/-- An original-basis target shift on one coordinate produces precisely
the local rotated-basis clock consumed by the conditional branch theorem. -/
theorem weightedFourier_coordinateShift (c : I → (ZMod p)ˣ) (i : I) (e : ZMod p)
    (ψ : Word I p → ℂ) :
    (weightedFourierCircuit p c).op *ᵥ
      (forwardMatrix (Equiv.addRight (Pi.single i e : Word I p)) *ᵥ ψ) =
      targetWeyl p i ((c i : ZMod p) * e) 0 ((weightedFourierCircuit p c).op *ᵥ ψ) := by
  rw [Matrix.mulVec_mulVec, weightedFourier_ditShift, ← Matrix.mulVec_mulVec]
  funext y
  rw [syndromePhaseError, Matrix.mulVec_diagonal]
  have h : (∏ j, QuditPauli.phaseChar p (((c j : ZMod p) * (Pi.single i e : Word I p) j) * y j)) =
      QuditPauli.phaseChar p (((c i : ZMod p) * e) * y i) := by
    rw [Fintype.prod_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j hj
      simp [Pi.single_eq_of_ne hj]
  rw [h]
  simp [targetWeyl]

/-- Local phase back-action on the live flag and data at the addressed
coordinate. A rejecting flag at that site cancels the back-action. -/
noncomputable def backPhase (R : Type) [DecidableEq R] (g : Word I p) (i : I) (z : ZMod p) :
    Matrix (Joint R I p) (Joint R I p) ℂ :=
  Matrix.diagonal fun a => QuditPauli.phaseChar p (-(z * jointOffset p g a i))

omit [DecidableEq I] [Fintype R] in
theorem backPhase_rejected (g : Word I p) (i : I) (z : ZMod p) (a : Joint R I p)
    (h : a.1.2 i = 1) : backPhase p R g i z a a = 1 := by
  rw [backPhase, Matrix.diagonal_apply_eq]
  simp [jointOffset, offset, increment, h]

/-- A local target Weyl changes a single raw dit and induces a phase
depending only on the two controls in the same cell. The factor on the
record is a global branch phase, including for coherent flags. -/
theorem dualBranch_targetWeyl (g : Word I p) (i : I) (z b : ZMod p)
    (φ : Word I p → ℂ) (r : Word I p) :
    dualBranch p R g (targetWeyl p i z b φ) r =
      QuditPauli.phaseChar p (z * r i) •
        (backPhase p R g i z * dualBranch p R g φ (r - Pi.single i b)) := by
  rw [dualBranch_eq, dualBranch_eq, backPhase]
  ext a a'
  rw [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.diagonal_apply,
    smul_eq_mul]
  by_cases h : a = a'
  · simp only [h, eq_self, ite_true, targetWeyl]
    have hr : r - jointOffset p g a' - Pi.single i b =
        r - Pi.single i b - jointOffset p g a' := by abel
    rw [hr, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    change z * (r i - jointOffset p g a' i) = z * r i + -(z * jointOffset p g a' i)
    ring
  · simp [h]

end FTQCLean.AharonovBenOr.FlaggedCoupling
