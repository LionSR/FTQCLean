/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanLogicalPreservation

/-! Physical recovery regressions for a nonzero clean correctable coset. -/

open FTQCLean.AharonovBenOr CleanNativeReportTrace CleanLogicalPreservation
open CleanRawSyndromeInstrument CleanPhaseRange

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev W := Fin 1 → ZMod 3
private abbrev C : LinearCode (ZMod 3) (Fin 1) := ⊥
private def e : W := fun _ => 2
private def order : List (Fin 1) := [0]
private def check : W →+ W := AddMonoidHom.id W
private def reserve (w : W) : ℂ := if w = 0 then 1 else 0

private theorem check_ker (w : W) : check w = 0 ↔ w ∈ C := by
  simp [check, C]

private theorem code_distance : (3 : ℕ∞) ≤ ClassicalCode.minDist (C : Set W) := by
  apply (ClassicalCode.natCast_le_minDist_addSubgroup_iff C.toAddSubgroup).mpr
  intro w hw hn
  exfalso
  exact hn (by simpa [C] using hw)

private theorem reserve_norm : ∑ w, reserve w * star (reserve w) = 1 := by
  classical
  calc
    _ = ∑ w : W, if w = 0 then (1 : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = 0 <;> simp [reserve, h]
    _ = _ := by simp

private theorem target_norm : ∑ w, target check 1 w * star (target check 1 w) = 1 := by
  classical
  have h : target check 1 = reserve := by
    funext w
    by_cases hw : w = 0 <;> simp [reserve, target, check, hw]
  rw [h]
  exact reserve_norm

private def input : Matrix (W × Bool) (W × Bool) ℂ :=
  fun i j => if i.1 = e ∧ j.1 = e then 1 else 0

private theorem input_coset : Supported {x | check x = check e} input := by
  intro u v h
  rcases h with hu | hv
  · have hn : u.1 ≠ e := by simpa [check] using hu
    simp [input, hn]
  · have hn : v.1 ≠ e := by simpa [check] using hv
    simp [input, hn]

-- The physical report sum corrects the actual nonzero translation and
-- retains off-diagonal entries of the spectator reference.
example : (∑ raw : Fin 1 → W, physicalBranch check C 1 order 1 raw reserve input)
    (0, false) (0, true) = 1 := by
  rw [sum_physicalBranch_correctable check C check_ker 1 order (by decide)
    (by decide) 1 0 reserve reserve_norm code_distance (by decide : hammingNorm e ≤ 1)
    (by decide : hammingNorm e + 1 < 3) target_norm input input_coset]
  simp [shiftBack, input]

-- An incompatible raw tuple has zero operator, rather than a replacement
-- branch of nonzero weight. In contrast the preceding sum keeps all weight.
example : physicalBranch check C 1 order 1 (fun _ => 0) reserve input = 0 := by
  rw [physicalBranch_correctable check C check_ker 1 order (by decide) (by decide)
    1 0 reserve reserve_norm code_distance (by decide : hammingNorm e ≤ 1)
    (by decide : hammingNorm e + 1 < 3) _ input input_coset]
  simp [rawMultiplier_eq, check, show (0 : W) ≠ e by decide]
