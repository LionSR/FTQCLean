/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CompiledFaults

/-! # Exact stored-control regressions on seven F₁₁ coordinates -/

namespace FTQCLean.AharonovBenOr.RecoveryStoredReports

open FeedbackGate

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private abbrev I := Fin 7
private abbrev W := I → ZMod 11

private def nodes (i : I) : ZMod 11 := (i.val + 1 : ℕ)

private def wordFrom (i : I) : W := Pi.single i 7

-- This is the actual complementary RS dimension and radius at d = 2.
-- The history really contains a zero raw word, but the one stored
-- entry is changed to 7 before its lane reads it. It is not a data fault.
example :
    schedulePerm (PrivateReports.reportAndUse (reedSolomon nodes 5) 1 (List.finRange 7))
      (Function.update (PrivateReports.prepared (((fun _ : I => 1), (0 : W)), fun _ => 0))
        (PrivateReports.rawSite 2 2) 7)
      (PrivateReports.recoverySites (2, CoordinateRecovery.Port.data)) = (5 : ZMod 11) := by
  rw [← prepared_rawDit_update]
  rw [compiled_lane_output _ _ _ (List.nodup_finRange _) List.mem_finRange]
  rw [Function.update_self]
  have hw : Function.update (0 : W) 2 7 = wordFrom 2 := by
    funext j
    by_cases h : j = 2
    · subst j
      simp [wordFrom]
    · simp [wordFrom, Function.update_of_ne h, Pi.single_eq_of_ne h]
  rw [hw]
  have hwgt : hammingNorm (wordFrom 2) = 1 :=
    hammingNorm_single 2 (show (7 : ZMod 11) ≠ 0 by decide)
  have hc : correctionLeader (reedSolomon nodes 5) (wordFrom 2) = wordFrom 2 :=
    correctionLeader_eq_error _ _ _ (by simp)
      (reedSolomon_correctable_radius nodes (show Function.Injective nodes by decide)
        (k := 5) (by decide) (by decide)
        (by rw [hwgt]; decide))
  rw [hc, hwgt]
  decide

private def init : CoordinateRecovery.Basis I 11
  | (_, .data) => 1
  | (_, _) => 0

-- One corrupted *broadcast guard*, rather than one private row,
-- changes all seven outputs from the old word to the reserve.
example :
    hammingNorm ((fun j => schedulePerm (CoordinateRecovery.recoverySchedule (List.finRange 7))
        (withGuards init (fun _ => false)) (j, .data)) -
      (fun j => schedulePerm (CoordinateRecovery.recoverySchedule (List.finRange 7))
        (withGuards init (fun _ => true)) (j, .data))) = 7 := by
  obtain ⟨h0, h1⟩ := shared_guard_broadcast (List.finRange 7) (List.nodup_finRange _)
    List.mem_finRange init (fun _ => rfl) (fun _ => rfl)
  rw [h0, h1]
  decide

end FTQCLean.AharonovBenOr.RecoveryStoredReports
