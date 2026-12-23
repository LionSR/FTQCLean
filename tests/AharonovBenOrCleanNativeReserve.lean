/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanNativeReserve

open FTQCLean.AharonovBenOr
open FeedbackGate

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev W := Fin 1 → ZMod 3
private abbrev C : LinearCode (ZMod 3) (Fin 1) := ⊥
private def dataWord : W := fun _ => 2
private def order : List (Fin 1) := [0]

private theorem order_unique : order.Nodup := by decide
private theorem order_all : ∀ i, i ∈ order := by decide

private theorem leader_exact : correctionLeader C dataWord = dataWord := by
  have h := correctionLeader_same_coset C dataWord
  have hzero : dataWord - correctionLeader C dataWord = 0 := by simpa [C] using h
  exact (sub_eq_zero.mp hzero).symm

private theorem raw_coset (_j : Fin 1) : dataWord - dataWord ∈ C := by
  rw [sub_self]
  exact C.zero_mem

-- An exact instance of the addressed physical schedule, not an ideal RESET:
-- with q=0 a nonzero raw syndrome swaps both terminal words.
example :
    CleanNativeReserve.terminalWords
      (schedulePerm (PrivateReports.reportAndUse C 0 order)
        (PrivateReports.prepared ((dataWord, 0), fun _ => dataWord))) = (0, dataWord) := by
  rw [CleanNativeReserve.native_common_wireAction C 0 order order_unique order_all _ _
    (fun _ => dataWord) raw_coset, leader_exact]
  have h : 0 < hammingNorm dataWord := by decide
  rw [decide_eq_true h, CleanReserveOutput.wireAction_reject]

-- With q=1 the same physical syndrome is accepted and drives a data shift.
example :
    CleanNativeReserve.terminalWords
      (schedulePerm (PrivateReports.reportAndUse C 1 order)
        (PrivateReports.prepared ((dataWord, 0), fun _ => dataWord))) = (0, 0) := by
  rw [CleanNativeReserve.native_common_wireAction C 1 order order_unique order_all _ _
    (fun _ => dataWord) raw_coset, leader_exact]
  have h : ¬ 1 < hammingNorm dataWord := by decide
  rw [decide_eq_false h, CleanReserveOutput.wireAction_accept, sub_self]
