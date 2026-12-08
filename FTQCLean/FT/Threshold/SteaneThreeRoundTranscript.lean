/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneThreeRoundEC

/-!
# An agreeing middle report that leaves a data error

An X fault hits data wire zero during the second round's phase-factory wait, after
that round has already measured the bit syndrome. Both early reports are zero.
The third bit report detects the new error, but the prescribed frame still uses
the agreed earlier reports. The surviving output really carries the physical X.
-/

open Matrix Steane713.Ancilla Steane713.Syndrome.HadamardRect

namespace Steane713.Syndrome.Layout.ThreeRound

def dataBitFlip : Matrix F2 F2 ℂ := Matrix.of fun a b => if a = b + 1 then 1 else 0

theorem onWire_flip (i : Wire) :
    (onWire i dataBitFlip).val = Pauli.toMatrix (Pauli.X i) := by
  ext t s
  change Qubit.onSite i dataBitFlip t s = _
  rw [Qubit.onSite_eq_piKronecker, Matrix.piKronecker_update_apply, Pauli.toMatrix_X_apply]
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_compl,
    Finset.mem_singleton, mul_ite, mul_one, mul_zero, dataBitFlip, Matrix.of_apply]
  have h : t = s + Pi.single i 1 ↔ (∀ j ≠ i, t j = s j) ∧ t i = s i + 1 := by
    constructor
    · rintro rfl
      exact ⟨fun j hj => by simp [Pi.single_eq_of_ne hj], by simp⟩
    · rintro ⟨ho, hi⟩
      ext j
      by_cases hj : j = i
      · simpa [hj] using hi
      · simp [Pi.single_eq_of_ne hj, ho j hj]
  simp only [h]
  split_ifs <;> simp_all

private def changed : Log := { zeroLog with bit.raw := Pi.single 0 1 }

private def lateX := RoundFault.phase (.factoryWait 0 0) dataBitFlip

private theorem lateX_zero {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    lateX.run zeroLog ψ = scalar zeroLog • act (Pauli.X 0) ψ := by
  have hb := report_eigen .bit 0 0 (1 : Pauli Wire) hψ
  have hz := report_eigen .phase 0 0 (Pauli.X 0) hψ
  simp only [act, map_one, Matrix.one_mulVec, GenPauli.one_x, component,
    ↓reduceIte] at hb
  simp only [GenPauli.X_z, component, ↓reduceIte] at hz
  rw [RoundFault.refines]
  change RoundFault.ideal.coeff zeroLog •
    (idealCheck .phase 0 0 ((onWire 0 dataBitFlip).val *ᵥ idealCheck .bit 0 0 ψ)) = _
  rw [hb, Matrix.mulVec_smul, map_smul, onWire_flip]
  change _ • (_ • idealCheck .phase 0 0 (act (Pauli.X 0) ψ)) = _
  rw [hz, smul_smul, smul_smul, mul_assoc]
  rfl

/-- The data dataBitFlip is charged to clock zero of the middle phase factory and both
resident attempts execute. The old and new bit syndrome differ on a nonzero branch. -/
theorem agreeing_late_flip :
    ∃ (r s t : Log) (a : ℂ), sector r = sector s ∧ sector s ≠ sector t ∧
      chosen r s t = sector r ∧ a ≠ 0 ∧
      ∀ ψ ∈ code.codeSpace,
        (Circuit.fault .middle .phase (.factoryWait 0 0) dataBitFlip).run r s t ψ =
          a • act (Pauli.X 0) ψ := by
  have h0 : representative (sector zeroLog) = 1 := by decide
  have hX : representative (sector changed) = Pauli.X 0 := by decide
  have hn : scalar zeroLog ≠ 0 := by
    simp [scalar, RoundFault.coeff, RoundFault.phaseEvent, RoundFault.bitEvent, Event.coeff,
      Event.spectator, idealBranch_eq, zeroLog, Record.spare, amplitude, Log.selected,
      Record.used, zeroKet_apply, scale_ne_zero]
  have ha : scalar changed = scalar zeroLog := rfl
  refine ⟨zeroLog, zeroLog, changed, scalar zeroLog * (scalar zeroLog * scalar changed),
    rfl, by decide, by simp [chosen], ?_, ?_⟩
  · rw [ha]; exact mul_ne_zero hn (mul_ne_zero hn hn)
  intro ψ hψ
  have hfirst := ideal_repeat zeroLog (sector zeroLog) hψ
  simp only [h0, act, map_one, Matrix.one_mulVec, ↓reduceIte] at hfirst
  have hlast := ideal_repeat changed (sector changed) hψ
  simp only [hX, ↓reduceIte] at hlast
  change frame (chosen zeroLog zeroLog changed)
    (RoundFault.ideal.run changed (lateX.run zeroLog (RoundFault.ideal.run zeroLog ψ))) = _
  rw [hfirst, run_smul, lateX_zero hψ, run_smul, run_smul, hlast]
  simp only [chosen, ↓reduceIte, map_smul, smul_smul]
  change _ • act (representative (sector zeroLog))⁻¹ (act (Pauli.X 0) ψ) = _
  simp [h0, act]

/-- The same late X in round one produces disagreement. Both later ideal rounds
see the shifted sector, so the third frame restores the clean logical input. -/
theorem differing_early_flip :
    ∃ (r s t : Log) (a : ℂ), sector r ≠ sector s ∧ chosen r s t = sector t ∧ a ≠ 0 ∧
      ∀ ψ ∈ code.codeSpace,
        (Circuit.fault .first .phase (.factoryWait 0 0) dataBitFlip).run r s t ψ = a • ψ := by
  have he : sector zeroLog ≠ sector changed := by decide
  have hX : representative (sector changed) = Pauli.X 0 := by decide
  have hn : scalar changed ≠ 0 := by
    change scalar zeroLog ≠ 0
    simp [scalar, RoundFault.coeff, RoundFault.phaseEvent, RoundFault.bitEvent, Event.coeff,
      Event.spectator, idealBranch_eq, zeroLog, Record.spare, amplitude, Log.selected,
      Record.used, zeroKet_apply, scale_ne_zero]
  refine ⟨zeroLog, changed, changed, scalar zeroLog * (scalar changed * scalar changed),
    he, by simp [chosen, he], mul_ne_zero hn (mul_ne_zero hn hn), ?_⟩
  intro ψ hψ
  have hh := ideal_repeat changed (sector changed) hψ
  simp only [hX, ↓reduceIte] at hh
  change frame (chosen zeroLog changed changed)
    (RoundFault.ideal.run changed (RoundFault.ideal.run changed (lateX.run zeroLog ψ))) = _
  rw [lateX_zero hψ, run_smul, hh, run_smul, run_smul, hh]
  simp only [chosen, he, ↓reduceIte, map_smul, smul_smul]
  change _ • act (representative (sector changed))⁻¹ (act (Pauli.X 0) ψ) = _
  rw [hX, ← act_mul, inv_mul_cancel, act, map_one, Matrix.one_mulVec]

end Steane713.Syndrome.Layout.ThreeRound
