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

/-- The masks of the search: the checks whose qubits all come before the qubit. -/
def searchMasks : Fin 31 → ℕ :=
  ![0, 0, 0, 0, 1, 0, 0, 0, 64, 0, 2, 0, 4, 0, 128, 0, 256, 0, 0, 0, 8, 0, 16, 0, 32, 0, 4096, 512,
    8192, 1024, 16384]

/-- The qubits of the search: masks and codes. -/
def searchList : List (ℕ × ℕ) :=
  [(0, 32769), (0, 32833), (0, 33025), (0, 33089), (1, 32898), (0, 33026), (0, 33092), (0, 32836),
    (64, 33410), (0, 33538), (2, 34052), (0, 33796), (4, 32904), (0, 33416), (128, 33552),
    (0, 34064), (256, 33824), (0, 34848), (0, 36872), (0, 37384), (8, 41488), (0, 42000),
    (16, 50208), (0, 51232), (32, 36864), (0, 37376), (4096, 41472), (512, 41984), (8192, 50176),
    (1024, 51200), (16384, 34816)]

theorem searchList_eq :
    searchList = List.ofFn fun i => (searchMasks i, code (Pi.single i 1)) := by
  simp only [code_single]
  decide +kernel

theorem searchList_valid : SyndromeSearch.Valid searchList = true := by decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search over the parts of weight at most 6.
theorem search_6 : SyndromeSearch.search searchList 0 6 [32768] = true := by
  rw [← SyndromeSearch.searchOne_eq]
  decide +kernel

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
        (hammingNorm x.1 : ℕ∞))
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

/-- The masks of the search: the checks whose qubits all come before the qubit. -/
def searchMasks : Fin 37 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 8, 0, 16, 0, 32, 0, 64, 0, 128, 256, 0, 512, 0, 1024,
    2048, 0, 4096, 0, 8192, 16384, 0, 32768, 65536]

/-- The qubits of the search: masks and codes. -/
def searchList : List (ℕ × ℕ) :=
  [(0, 262152), (0, 262153), (0, 262161), (0, 262162), (0, 262178), (0, 262180), (0, 262148),
    (0, 262217), (0, 262225), (1, 262290), (0, 262306), (2, 262436), (0, 262404), (4, 262216),
    (8, 262736), (0, 262800), (16, 263328), (0, 263456), (32, 264256), (0, 264768), (64, 266880),
    (0, 267392), (128, 263424), (256, 272896), (0, 274944), (512, 283648), (0, 279552),
    (1024, 272384), (2048, 307200), (0, 315392), (4096, 335872), (0, 368640), (8192, 311296),
    (16384, 491520), (0, 425984), (32768, 458752), (65536, 393216)]

theorem searchList_eq :
    searchList = List.ofFn fun i => (searchMasks i, code (Pi.single i 1)) := by
  simp only [code_single]
  decide +kernel

theorem searchList_valid : SyndromeSearch.Valid searchList = true := by decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search over the parts of weight at most 6.
theorem search_6 : SyndromeSearch.search searchList 0 6 [262144] = true := by
  rw [← SyndromeSearch.searchOne_eq]
  decide +kernel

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
        (hammingNorm x.1 : ℕ∞))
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

/-- The masks of the search: the checks whose qubits all come before the qubit. -/
def searchMasks : Fin 23 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512]

/-- The qubits of the search: masks and codes. -/
def searchList : List (ℕ × ℕ) :=
  [(0, 2049), (0, 2051), (0, 2055), (0, 2063), (0, 2079), (0, 2110), (0, 2172), (0, 2297),
    (0, 2546), (0, 3044), (0, 4041), (0, 3986), (0, 3877), (1, 3658), (2, 3220), (4, 2344),
    (8, 2640), (16, 3232), (32, 2368), (64, 2688), (128, 3328), (256, 2560), (512, 3072)]

theorem searchList_eq :
    searchList = List.ofFn fun i => (searchMasks i, code (Pi.single i 1)) := by
  simp only [code_single]
  decide +kernel

theorem searchList_valid : SyndromeSearch.Valid searchList = true := by decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search over the parts of weight at most 6.
theorem search_6 : SyndromeSearch.search searchList 0 6 [2048] = true := by
  rw [← SyndromeSearch.searchOne_eq]
  decide +kernel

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
        (hammingNorm x.1 : ℕ∞))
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
