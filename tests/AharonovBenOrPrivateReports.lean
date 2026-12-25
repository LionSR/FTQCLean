import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PrivateReports

open FTQCLean.AharonovBenOr FTQCLean.AharonovBenOr.PrivateReports
open FTQCLean.AharonovBenOr.FeedbackGate

namespace AharonovBenOrPrivateReportsTests

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev W := PrivateReports.Word (Fin 3) 5
private def nodes (i : Fin 3) : ZMod 5 := i.val + 1
private theorem nodes_injective : Function.Injective nodes := by decide
private noncomputable def C := reedSolomon nodes 1
private def err : W := Pi.single 0 1

private theorem err_weight : hammingNorm err = 1 :=
  hammingNorm_single 0 one_ne_zero

private theorem leader_err : correctionLeader C err = err := by
  apply correctionLeader_eq_error C err err (by simp)
  apply reedSolomon_correctable_radius nodes nodes_injective (k := 1) (by decide) (by decide)
  rw [err_weight]
  decide

private theorem leader_zero : correctionLeader C 0 = 0 := by
  apply correctionLeader_eq_error C 0 0 (by simp)
  apply reedSolomon_correctable_radius nodes nodes_injective (k := 1) (by decide) (by decide)
  simp

private def order : List (Fin 3) := [0, 1, 2]
private theorem order_nodup : order.Nodup := by decide
private theorem all_order (i : Fin 3) : i ∈ order := by fin_cases i <;> decide

private def reports : Raw (Fin 3) 5 := fun j => if j = 0 then err else 0
private def dataWord : W := fun _ => 2
private def reserveWord : W := fun _ => 4
private def input : Payload (Fin 3) 5 := ((dataWord, reserveWord), reports)

/- Independent outputs on the actual rejection control wires, with
the same physical data and reserve layout for each report. -/
example :
    let y := schedulePerm (reportSchedule C 0 order) (prepared input)
    y (recoverySites (0, .reject)) = 1 ∧ y (recoverySites (1, .reject)) = 0 ∧
      y (recoverySites (0, .correction)) = -1 := by
  dsimp only
  rw [reportSchedule_prepared C 0 order order_nodup all_order]
  change (if 0 < hammingNorm (correctionLeader C err) then 1 else (0 : ZMod 5)) = 1 ∧
    (if 0 < hammingNorm (correctionLeader C 0) then 1 else (0 : ZMod 5)) = 0 ∧
    -correctionLeader C err 0 = -1
  have h : err 0 = 1 := Pi.single_eq_same 0 1
  simp [leader_err, leader_zero, err_weight, h]

private def extracted : RepeatedExtraction.Basis (Fin 3) (Fin 3) 5 :=
  RepeatedExtraction.wordBasis.symm (dataWord, reports)

/- The reports feed the actual terminal gates at those same ports.
The rejecting lane uses its resident replacement and its neighbor
keeps its incoming data. -/
example :
    let y := schedulePerm (reportAndUse C 0 order) (prepared input)
    y (recoverySites (0, .data)) = 4 ∧ y (recoverySites (1, .data)) = 2 := by
  dsimp only
  have hv := reportAndUse_terminal C 0 order order_nodup all_order extracted reserveWord
  have hx : ((fun i => extracted (none, i), reserveWord),
      fun j i => extracted (some j, i)) = input := rfl
  rw [hx] at hv
  let z := RepeatedExtraction.coordinateInputs C 0 extracted reserveWord
  have h0 := congrFun hv ((0 : Fin 3), CoordinateRecovery.Port.data)
  have h1 := congrFun hv ((1 : Fin 3), CoordinateRecovery.Port.data)
  simp only [Function.comp_apply] at h0 h1
  rw [h0, h1, CoordinateRecovery.recoverySchedule_apply order order_nodup 0 (all_order 0),
    CoordinateRecovery.recoverySchedule_apply order order_nodup 1 (all_order 1)]
  have hr0 : z (0, .reject) = 1 := by
    change (if 0 < hammingNorm (correctionLeader C err) then 1 else (0 : ZMod 5)) = 1
    rw [leader_err, err_weight]
    decide
  have hr1 : z (1, .reject) = 0 := by
    change (if 0 < hammingNorm (correctionLeader C 0) then 1 else (0 : ZMod 5)) = 0
    simp [leader_zero]
  rw [CoordinateRecovery.laneSchedule_reject 0 z hr0 rfl,
    CoordinateRecovery.laneSchedule_accept 1 z hr1 rfl]
  simp only [Function.update_self, Function.update_of_ne (by decide :
    ((0 : Fin 3), CoordinateRecovery.Port.data) ≠ (0, .replacement))]
  change (4 : ZMod 5) = 4 ∧ 2 + -correctionLeader C 0 1 = 2
  simp [leader_zero]

private noncomputable def amp (z : Bool × Payload (Fin 3) 5) : ℂ :=
  if z.1 then Complex.I else 0

/- The matching branch keeps complex amplitude relative to the
reference. Its other reference branch keeps amplitude zero. -/
example :
    (withReference Bool (reportSchedule C 0 order)).mulVec (preparedKet amp)
      (true, reported C 0 input) = Complex.I ∧
    (withReference Bool (reportSchedule C 0 order)).mulVec (preparedKet amp)
      (false, reported C 0 input) = 0 := by
  rw [report_branch_match C 0 order order_nodup all_order,
    report_branch_match C 0 order order_nodup all_order]
  exact ⟨rfl, rfl⟩

private noncomputable def rawSign (r : Raw (Fin 3) 5) : ℂ :=
  if r 0 0 = 1 then -1 else 1

/- A phase on one resident raw dit disappears when the actual raw
register is discarded, even with the reference retained. -/
example :
    discardRawKet ((withReference Bool (reportAndUse C 0 order)).mulVec
      (preparedKet (fun z => rawSign z.2.2 * amp z))) =
    discardRawKet ((withReference Bool (reportAndUse C 0 order)).mulVec (preparedKet amp)) := by
  apply reportAndUse_raw_phase_discard C 0 order order_nodup all_order
  intro a
  by_cases h : a 0 0 = 1 <;> simp [rawSign, h]

end AharonovBenOrPrivateReportsTests
