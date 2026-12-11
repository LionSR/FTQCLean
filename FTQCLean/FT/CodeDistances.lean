/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagColorCode31
import FTQCLean.FT.FlagColorCode37
import FTQCLean.FT.FlagGolay
import FTQCLean.Stabilizer.SyndromeSearch

/-!
# The distances of the `[[31, 1, 7]]`, `[[37, 1, 7]]` color codes and `[[23, 1, 7]]` Golay code

The lower bounds come from the pruned search `SyndromeSearch.search` over the codes of the
error parts (syndrome and parity) used for flag error correction: no part of weight at most six
has the code of the logical operator. The search visits about `1.2 · 10⁴`, `1.6 · 10⁴` and
`2.2 · 10⁴` nodes. The upper bounds are logical operators of weight seven.

## Main statements

* `PauliFrame.Tri31Flag.distance_eq`: `ColorCode2D.tri31` has distance `7`.
* `PauliFrame.Tri37Flag.distance_eq`: `ColorCode2D.tri37` has distance `7`.
* `PauliFrame.GolayFlag.distance_eq`: the quantum Golay code has distance `7`.
-/

open Finset ColorCode2D

namespace PauliFrame

/-! ### The `[[31, 1, 7]]` color code -/

namespace Tri31Flag

/-- **No logical operator of weight below 7.** -/
theorem xDistGE : tri31.toCSSCode.XDistGE 7 :=
  SyndromeSearch.xDistGE_of_search _ code_add
    (fun u hu hX => List.mem_singleton.2 (not_not.1 (mt (mem_of_code_ne u hu) hX)))
    searchList_eq searchList_valid search_6

/-- A logical operator of weight 7. -/
def lightWord : Fin 31 → F2 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1]

theorem lightWord_mem_dual : lightWord ∈ tri31.toCSSCode.C_Z.dual := by
  rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide +kernel

theorem lightWord_notMem_C_X : lightWord ∉ tri31.toCSSCode.C_X := by
  intro hmem
  have heven := tri31.even_hammingNorm_C_X hmem
  have hw : hammingNorm lightWord = 7 := by decide
  rw [hw] at heven
  omega

/-- **The `X`-distance is 7.** -/
theorem xDistance_eq : tri31.toCSSCode.xDistance = 7 := by
  refine le_antisymm ?_ ?_
  · have hle := iInf_le
      (fun x : {x : Fin 31 → F2 // x ∈ tri31.toCSSCode.C_Z.dual ∧ x ∉ tri31.toCSSCode.C_X} =>
        (hammingNorm x.val : ℕ∞))
      ⟨lightWord, lightWord_mem_dual, lightWord_notMem_C_X⟩
    have hw : hammingNorm lightWord = 7 := by decide
    simpa [CSSCode.xDistance, hw] using hle
  · rw [show (7 : ℕ∞) = ((7 : ℕ) : ℕ∞) from rfl, CSSCode.le_xDistance_iff]
    exact xDistGE

/-- **The distance is 7.** -/
theorem distance_eq : tri31.toStabCode.distance = 7 := by
  rw [ColorComplex2D.toStabCode, tri31.isSelfDual.distance_toStabCode, xDistance_eq]

end Tri31Flag

/-! ### The `[[37, 1, 7]]` color code -/

namespace Tri37Flag

/-- **No logical operator of weight below 7.** -/
theorem xDistGE : tri37.toCSSCode.XDistGE 7 :=
  SyndromeSearch.xDistGE_of_search _ code_add
    (fun u hu hX => List.mem_singleton.2 (not_not.1 (mt (mem_of_code_ne u hu) hX)))
    searchList_eq searchList_valid search_6

/-- A logical operator of weight 7. -/
def lightWord : Fin 37 → F2 :=
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    1, 0, 1, 0, 1]

theorem lightWord_mem_dual : lightWord ∈ tri37.toCSSCode.C_Z.dual := by
  rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide +kernel

theorem lightWord_notMem_C_X : lightWord ∉ tri37.toCSSCode.C_X := by
  intro hmem
  have heven := tri37.even_hammingNorm_C_X hmem
  have hw : hammingNorm lightWord = 7 := by decide
  rw [hw] at heven
  omega

/-- **The `X`-distance is 7.** -/
theorem xDistance_eq : tri37.toCSSCode.xDistance = 7 := by
  refine le_antisymm ?_ ?_
  · have hle := iInf_le
      (fun x : {x : Fin 37 → F2 // x ∈ tri37.toCSSCode.C_Z.dual ∧ x ∉ tri37.toCSSCode.C_X} =>
        (hammingNorm x.val : ℕ∞))
      ⟨lightWord, lightWord_mem_dual, lightWord_notMem_C_X⟩
    have hw : hammingNorm lightWord = 7 := by decide
    simpa [CSSCode.xDistance, hw] using hle
  · rw [show (7 : ℕ∞) = ((7 : ℕ) : ℕ∞) from rfl, CSSCode.le_xDistance_iff]
    exact xDistGE

/-- **The distance is 7.** -/
theorem distance_eq : tri37.toStabCode.distance = 7 := by
  rw [ColorComplex2D.toStabCode, tri37.isSelfDual.distance_toStabCode, xDistance_eq]

end Tri37Flag

/-! ### The `[[23, 1, 7]]` quantum Golay code -/

namespace GolayFlag

/-- **No logical operator of weight below 7.** -/
theorem xDistGE : css.XDistGE 7 :=
  SyndromeSearch.xDistGE_of_search _ code_add
    (fun u hu hX => List.mem_singleton.2 (not_not.1 (mt (mem_of_code_ne u hu) hX)))
    searchList_eq searchList_valid search_6

/-- A logical operator of weight 7. -/
def lightWord : Fin 23 → F2 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1]

theorem lightWord_mem_dual : lightWord ∈ css.C_Z.dual := by
  rw [show css.C_Z = LinearCode.ofGenerator checkMatrix from rfl, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  decide +kernel

theorem lightWord_notMem_C_X : lightWord ∉ css.C_X := by
  intro hmem
  have heven := even_hammingNorm hmem
  have hw : hammingNorm lightWord = 7 := by decide
  rw [hw] at heven
  omega

/-- **The `X`-distance is 7.** -/
theorem xDistance_eq : css.xDistance = 7 := by
  refine le_antisymm ?_ ?_
  · have hle := iInf_le
      (fun x : {x : Fin 23 → F2 // x ∈ css.C_Z.dual ∧ x ∉ css.C_X} =>
        (hammingNorm x.val : ℕ∞))
      ⟨lightWord, lightWord_mem_dual, lightWord_notMem_C_X⟩
    have hw : hammingNorm lightWord = 7 := by decide
    simpa [CSSCode.xDistance, hw] using hle
  · rw [show (7 : ℕ∞) = ((7 : ℕ) : ℕ∞) from rfl, CSSCode.le_xDistance_iff]
    exact xDistGE

/-- **The distance is 7.** -/
theorem distance_eq : css.toStabCode.distance = 7 := by
  rw [(show css.IsSelfDual from rfl).distance_toStabCode, xDistance_eq]

end GolayFlag

end PauliFrame
