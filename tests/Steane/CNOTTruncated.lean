/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.CNOT.Mask
import FTQCLean.FT.Threshold.Steane.CNOT.Transcript
/-!
# Fixed-record regressions for the four physical CNOT masks
-/

open Matrix Steane713 Steane713.Ancilla Steane713.Syndrome
open Steane713.Syndrome.CNOT
open Steane713.Syndrome.Layout.ThreeRound
open Steane713.Syndrome.HadamardRect (zeroLog)
open GateTeleportation (tensorBlock)

namespace SteaneCNOTMaskRegression

private def suffix (keep : Bool → Bool) := Suffix.select keep (bothBanks flipLog)

private noncomputable def hit (keep : Bool → Bool) : (suffix keep).AllowedPath :=
  ⟨.fault (.inr (.inl 0)) bothFlip, trivial⟩

private def outputPauli (keep : Bool) : Pauli Wire := if keep then 1 else Pauli.X 0
private noncomputable def factor (keep : Bool) : ℂ := if keep then scalar zeroLog ^ 3 else 1

private theorem bank_flip (keep : Bool) (x : Ket) (hx : x ∈ code.codeSpace) :
    Suffix.bank (if keep then some (repeated flipLog) else none) .ideal (act (Pauli.X 0) x) =
      factor keep • act (outputPauli keep) x := by
  cases keep
  · simp [Suffix.bank, factor, outputPauli]
  · simpa [Suffix.bank, factor, outputPauli, act] using repeat_flip x hx

/-- A single physical X⊗X fault produces the correct residual on each of the
four choices of records, with three round amplitudes for each retained bank. -/
theorem pair_fault_all_masks (keep : Bool → Bool) (d : State) (hd : d ∈ Encoded) :
    (suffix keep).branch (bothBanks zeroLog) (hit keep) d =
      (scalar zeroLog ^ 6 * (factor (keep false) * factor (keep true))) •
        errorOp (outputPauli (keep false)) (outputPauli (keep true)) (U *ᵥ d) := by
  have pre := blocks_scalar_on_code ((repeated zeroLog).branch .ideal)
    ((repeated zeroLog).branch .ideal) LinearMap.id LinearMap.id LinearMap.id _ _
    (fun _ _ => rfl) repeat_zero repeat_zero d hd
  change (bothBanks zeroLog).ideal d = _ at pre
  let L := errorOp (Pauli.X 0) (Pauli.X 0)
  let R := errorOp (outputPauli (keep false)) (outputPauli (keep true))
  have post := encoded_ext (((suffix keep).run .ideal .ideal).comp L)
    ((factor (keep false) * factor (keep true)) • R) (fun x hx y hy => by
      simp only [L, R, LinearMap.comp_apply, LinearMap.smul_apply, error_product, Suffix.run,
        blocks_product, suffix, Suffix.select, bothBanks, bank_flip _ _ hx, bank_flip _ _ hy]
      funext s
      simp only [tensorBlock, Pi.smul_apply, smul_eq_mul]
      ring) (logical_encoded hd)
  change (suffix keep).run .ideal .ideal ((Gate.fault 0 bothFlip).matrix *ᵥ
    (bothBanks zeroLog).ideal d) = _
  change (suffix keep).run .ideal .ideal (errorOp (Pauli.X 0) (Pauli.X 0) (U *ᵥ d)) = _ at post
  rw [pre, mulVec_smul, map_smul, Gate.fault_apply, both_flip_action, post]
  rw [LinearMap.smul_apply, smul_smul]
  congr 1
  ring

/-- Keep only the control. The target still carries the physical X, and only
nine round amplitudes have occurred so far. -/
example (d : State) (hd : d ∈ Encoded) :
    scalar zeroLog ^ 9 ≠ 0 ∧
      (suffix (!·)).branch (bothBanks zeroLog) (hit (!·)) d =
        scalar zeroLog ^ 9 • errorOp 1 (Pauli.X 0) (U *ᵥ d) := by
  refine ⟨pow_ne_zero _ zero_record_nonzero, ?_⟩
  rw [pair_fault_all_masks _ _ hd]
  simp only [Bool.not_false, Bool.not_true, factor, outputPauli, ite_true, Bool.false_eq_true,
    ite_false, mul_one, ← pow_add]

/-- No fault at a target-bank output address can be charged to the partial
predecessor when only its control is retained. The same control address remains live. -/
example (a : Address) :
    (suffix (!·)).accepts (.inr (.inr (false, a))) ∧
      ¬ (suffix (!·)).accepts (.inr (.inr (true, a))) := by
  simp [suffix, Suffix.accepts, Suffix.record, Suffix.select]

/-- Run the missing target EC at the successor and recover the twelve-round
full transcript, including its amplitude, for any encoded two-block input. -/
example (d : State) (hd : d ∈ Encoded) :
    (Suffix.select (fun b => !(!b)) (bothBanks flipLog)).run .ideal .ideal
      ((suffix (!·)).branch (bothBanks zeroLog) (hit (!·)) d) = scalar zeroLog ^ 12 • (U *ᵥ d) := by
  have h := LinearMap.congr_fun (Suffix.complete (!·) (bothBanks flipLog) (bothBanks zeroLog)
    (hit (!·))) d
  exact h.trans (both_flip_transcript.2.2 d hd)

end SteaneCNOTMaskRegression
