/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.DataCoupling
/-!
# An accepted internal comparison fault spoofs the syndrome

One physical comparison on a two-qutrit cat uses inverse SUM from the
root and SUM from its leaf. The fault is immediately after the inverse
SUM. It acts on both outputs. Its two candidate phases survive the
zero comparison report and shift the next raw syndrome.
-/

open Matrix QuantumCircuit
open FTQCLean.AharonovBenOr
open Cat.Coupling

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev J := Fin 1
private abbrev W := Cat.Word J 3
private abbrev Checks := Fin 1
private abbrev Error := Cat.Equality.Error (Cat.Site J) Checks 3
private abbrev PacketSite := Cat.Equality.Site (Cat.Site J) Checks

private def addresses := Cat.Equality.adjacent 1
private def cut : Checks × Bool := (0, false)
private def tailGate : Checks × Bool := (0, true)

private def internal : Error :=
  ⟨0, fun
    | .inl none => 2
    | .inl (some _) => 0
    | .inr _ => 1, 0⟩

private def propagated : Error := Cat.Equality.evolve 3 addresses tailGate internal

private theorem fault_owned : ∀ s : PacketSite, s ∉ Cat.Equality.pair addresses cut →
    internal.x s = 0 ∧ internal.z s = 0 := by decide

private theorem propagated_phase_pair :
    propagated.z (.inl none) = 2 ∧ propagated.z (.inl (some 0)) = 2 := by decide

private theorem propagated_parameters :
    Cat.Equality.candidateX 3 propagated = 0 ∧ Cat.Equality.candidateZ 3 propagated = 1 ∧
      Cat.Equality.verifierX 3 propagated = 0 ∧ propagated.phase = 0 := by decide

private theorem tail_conjugation :
    (Cat.Equality.steps 3 addresses (Cat.Equality.afterInteraction cut [])).op * internal.toMatrix =
      propagated.toMatrix *
        (Cat.Equality.steps 3 addresses (Cat.Equality.afterInteraction cut [])).op := by
  change (Cat.Equality.steps 3 addresses [tailGate]).op * internal.toMatrix =
    propagated.toMatrix * (Cat.Equality.steps 3 addresses [tailGate]).op
  simp only [Cat.Equality.steps, UnitaryCircuit.op_comp, UnitaryCircuit.op_id, Matrix.one_mul]
  exact Cat.Equality.stepGate_mul_error 3 addresses tailGate internal

private noncomputable def passed : W → ℂ :=
  Cat.Equality.faultyCandidateBranch 3 addresses [] [] cut internal 0 *ᵥ Cat.catKet 3

private theorem passed_eq : passed = residualCat 3 0 1 := by
  have h := Cat.Equality.faultyCandidate_of_output 3 addresses [] [] cut internal propagated
    tail_conjugation (by decide) (by decide) 0
  obtain ⟨hx, hz, hr, hc⟩ := propagated_parameters
  simpa only [passed, hx, hz, hr, hc, eq_self, ite_true, AddChar.map_zero_eq_one,
    one_smul] using h

private def badWord : W := fun s => if s = none then 2 else 0

private theorem badWord_parity : Cat.parity 3 badWord = -(1 : ZMod 3) := by decide

private theorem amp_ne_zero : quditAmplitude 3 ≠ 0 := by
  apply inv_ne_zero
  have h : Real.sqrt (3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  exact_mod_cast h

-- Without the fault the same report has zero amplitude on the zero data word.
example : nativeBranch 3 Bool passed badWord (false, 0) (false, 0) = quditAmplitude 3 ∧
    nativeBranch 3 Bool (Cat.catKet 3) badWord (false, 0) (false, 0) = 0 ∧
    quditAmplitude 3 ≠ 0 := by
  refine ⟨?_, ?_, amp_ne_zero⟩
  · rw [passed_eq, nativeBranch_eq, branch_apply, ite_eq_left rfl]
    change ((Cat.parityFourier 3).op *ᵥ residualCat 3 0 1) (badWord - 0) = _
    rw [sub_zero, fourier_residualCat, badWord_parity, ite_eq_left rfl]
    simp [pairing]
  · rw [nativeBranch_eq, branch_apply, ite_eq_left rfl]
    change ((Cat.parityFourier 3).op *ᵥ Cat.catKet 3) (badWord - 0) = _
    rw [sub_zero, ← Cat.shiftedCat_zero 3 (none : Cat.Site J), Cat.fourier_shiftedCat]
    simp only [badWord_parity, neg_zero, ite_eq_right (by decide : -(1 : ZMod 3) ≠ 0)]

-- Data/reference coherences inside the true syndrome are retained, even
-- though the apparent syndrome is wrong.
example (ρ : Matrix (Bool × W) (Bool × W) ℂ)
    (hρ : ∀ a b, ρ a b ≠ 0 → Cat.parity 3 a.2 = 0 ∧ Cat.parity 3 b.2 = 0) :
    (KrausFamily.single (nativeBranch 3 Bool passed badWord)).map ρ = (3 : ℂ)⁻¹ • ρ := by
  rw [passed_eq, purePhase_on_coset 3 Bool 0 badWord 1 ρ
    (by simpa only [map_zero] using hρ)]
  simp only [map_zero, zero_sub, badWord_parity, eq_self, ite_true, Cat.parityCode_card,
    Fintype.card_fin, pow_one, Nat.cast_ofNat]

example : FTQCLean.Classical.StoredControl.vote (2 : ZMod 3) 0 0 = 0 := by decide

private def terminalShift : Error :=
  ⟨fun s => if s = .inl (some 0) then 1 else 0, 0, 0⟩

private theorem terminalShift_owned :
    ∀ s : PacketSite, s ∉ Cat.Equality.pair addresses tailGate →
      terminalShift.x s = 0 ∧ terminalShift.z s = 0 := by decide

private noncomputable def passedShift : W → ℂ :=
  Cat.Equality.faultyCandidateBranch 3 addresses [] [] tailGate terminalShift 0 *ᵥ Cat.catKet 3

private theorem passedShift_eq :
    passedShift = residualCat 3 (Cat.Equality.candidateX 3 terminalShift) 0 := by
  have h := Cat.Equality.faultyCandidate_of_output 3 addresses [] [] tailGate
    terminalShift terminalShift (by
      change (Cat.Equality.steps 3 addresses []).op * terminalShift.toMatrix =
        terminalShift.toMatrix * (Cat.Equality.steps 3 addresses []).op
      simp [Cat.Equality.steps]) (by decide) (by decide) 0
  have hz : Cat.Equality.candidateZ 3 terminalShift = 0 := by decide
  have hr : Cat.Equality.verifierX 3 terminalShift = 0 := by decide
  have hp : terminalShift.phase = 0 := rfl
  simpa only [passedShift, hz, hr, hp, eq_self, ite_true, AddChar.map_zero_eq_one,
    one_smul] using h


private def witnessData : W := fun s => if s = none then 2 else 1

private theorem witness_phase :
    pairing 3 (0 - witnessData) (Cat.Equality.candidateX 3 terminalShift) = -1 := by decide

private theorem witness_syndrome : Cat.parity 3 (0 - witnessData) = 0 := by decide

-- A shift on the last candidate output can survive. It produces a
-- nontrivial single-site data phase while leaving the syndrome at zero.
example : nativeBranch 3 Bool passedShift 0 (false, witnessData) (false, witnessData) =
    QuditPauli.phaseChar 3 (-1) * quditAmplitude 3 := by
  rw [passedShift_eq, nativeBranch_eq, branch_apply, ite_eq_left rfl]
  change ((Cat.parityFourier 3).op *ᵥ residualCat 3 (Cat.Equality.candidateX 3 terminalShift) 0)
      (0 - witnessData) = _
  rw [fourier_residualCat, witness_phase, witness_syndrome, neg_zero, ite_eq_left rfl]
  simp
