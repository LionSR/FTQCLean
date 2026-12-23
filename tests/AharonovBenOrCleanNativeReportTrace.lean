/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanNativeReportTrace

open FTQCLean.AharonovBenOr CleanNativeReportTrace CleanReserveOutput CleanRawSyndromeInstrument

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev W := Fin 1 → ZMod 3
private abbrev C : LinearCode (ZMod 3) (Fin 1) := ⊥
private def dataWord : W := fun _ => 2
private def order : List (Fin 1) := [0]
private def raw : Fin 1 → W := fun _ => dataWord
private def check : W →+ W := AddMonoidHom.id W

private theorem check_ker (w : W) : check w = 0 ↔ w ∈ C := by
  simp [check, C]

private theorem leader_exact : correctionLeader C dataWord = dataWord := by
  have h := correctionLeader_same_coset C dataWord
  have hzero : dataWord - correctionLeader C dataWord = 0 := by simpa [C] using h
  exact (sub_eq_zero.mp hzero).symm

private def reserve (w : W) : ℂ := if w = 0 then 1 else 0

private theorem reserve_norm : ∑ w, reserve w * star (reserve w) = 1 := by
  classical
  calc
    _ = ∑ w : W, if w = 0 then (1 : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = 0 <;> simp [reserve, h]
    _ = _ := by simp

private def input : Matrix (W × Bool) (W × Bool) ℂ :=
  fun i j => if i.1 = dataWord ∧ j.1 = dataWord then 1 else 0

private noncomputable def physical (q : ℕ) : Matrix (W × Bool) (W × Bool) ℂ :=
  physicalBranch check C q order 1 raw reserve input

private theorem physical_eq (q : ℕ) :
    physical q = output (decide (q < hammingNorm dataWord)) dataWord reserve
      (branch check 1 raw input) := by
  unfold physical
  rw [native_report_trace check C check_ker q order (by decide) (by decide) 1 raw 0]
  change output (decide (q < hammingNorm (correctionLeader C dataWord)))
    (correctionLeader C dataWord) reserve _ = _
  rw [leader_exact]

private theorem raw_branch (i j : W × Bool) : branch check 1 raw input i j = input i j := by
  classical
  by_cases h : i.1 = dataWord ∧ j.1 = dataWord
  · simp [branch, input, h, rawMultiplier_eq, raw]
  · simp [branch, input, h]

-- Compiled acceptance retains an off-diagonal reference entry after every
-- actual report/work wire and the old reserve output are discarded.
example : physical 1 (0, false) (0, true) = 1 := by
  rw [physical_eq, decide_eq_false (by decide : ¬ 1 < hammingNorm dataWord),
    output_accept _ _ _ reserve_norm, raw_branch]
  simp [input]

-- Rejection retains the same off-diagonal reference entry, now beside
-- the freshly supplied reserve.
example : physical 0 (0, false) (0, true) = 1 := by
  rw [physical_eq, decide_eq_true (by decide : 0 < hammingNorm dataWord), output_reject]
  simp [referenceMarginal, raw_branch, input, reserveDensity, reserve]

-- Rejection does not leave original data in the kept port.
example : physical 0 (dataWord, false) (dataWord, true) = 0 := by
  rw [physical_eq, decide_eq_true (by decide : 0 < hammingNorm dataWord), output_reject]
  simp [reserveDensity, reserve, show dataWord ≠ 0 by decide]
