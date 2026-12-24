/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagColorCode31
import FTQCLean.Cert.FastDecide

/-!
# Flag fault-tolerant error correction of the `[[31, 1, 7]]` color code: the circuits

The circuits, their flagged errors and the protocol for `ColorCode2D.tri31`; the code, its
lists and the finite conditions are in `FTQCLean.FT.FlagColorCode31`. The octagons are measured
with four flags (`PauliFrame.fourFlagEight`), the faces of weight four with one flag. The
flagged patterns of the octagon circuit for at most one and at most two faults are tabulated
and checked with `FlagSchedule.tableN`.

The gates of every face follow the boundary of the face.

## Main statements

* `PauliFrame.Tri31Flag.flagDistinguishable`: flag distinguishability for three faults.
* `PauliFrame.Tri31Flag.flagShorEC_isFTEC`: flag FT error correction for three faults.
-/

open Finset

namespace PauliFrame

namespace Tri31Flag

open ColorCode2D Matrix FlagSchedule FourFlagEight
open scoped FastDecide

/-! ### The circuits -/

/-- The octagons. -/
def isOct : ℕ → Bool
  | 8 | 9 | 10 => true
  | _ => false

/-- The qubits of the octagons, in the order of the gates. -/
def octPos : ℕ → Fin 8 → Fin 31
  | 8 => ![2, 5, 9, 14, 15, 10, 6, 3]
  | 9 => ![8, 13, 19, 25, 26, 20, 14, 9]
  | _ => ![10, 15, 21, 27, 28, 22, 16, 11]

/-- The qubits of the faces of weight four, in the order of the gates. -/
def sqPos : ℕ → Fin 4 → Fin 31
  | 0 => ![0, 2, 3, 1]
  | 1 => ![4, 8, 9, 5]
  | 2 => ![6, 10, 11, 7]
  | 3 => ![12, 18, 19, 13]
  | 4 => ![14, 20, 21, 15]
  | 5 => ![16, 22, 23, 17]
  | 6 => ![1, 3, 6, 7]
  | 7 => ![12, 13, 8, 4]
  | 11 => ![17, 23, 29, 30]
  | 12 => ![18, 24, 25, 19]
  | 13 => ![20, 26, 27, 21]
  | _ => ![22, 28, 29, 23]

theorem octPos_injective (f : ℕ) : Function.Injective (octPos f) := by
  unfold octPos
  split <;> decide

theorem sqPos_injective (f : ℕ) : Function.Injective (sqPos f) := by
  unfold sqPos
  split <;> decide

/-- The measurement circuit data of octagon `f`. -/
def octCirc (f : ℕ) (isX : Bool) : FlagCircuit (Fin 31) 8 :=
  ⟨octPos f, octPos_injective f, Tri19Flag.ctrlOf 8 isX⟩

/-- The measurement circuit data of face `f` of weight four. -/
def sqCirc (f : ℕ) (isX : Bool) : FlagCircuit (Fin 31) 4 :=
  ⟨sqPos f, sqPos_injective f, Tri19Flag.ctrlOf 4 isX⟩

/-- The flag of a face of weight four among four flags. -/
def emb4 (b : F2) : Fin 4 → F2 := ![b, 0, 0, 0]

theorem emb4_eq_zero (b : F2) : emb4 b = 0 ↔ b = 0 := by
  constructor
  · intro h
    simpa [emb4] using congrFun h 0
  · rintro rfl
    funext i
    fin_cases i <;> rfl

theorem encW_emb4_one : encW (emb4 1) = 1 := by decide

/-! ### The tables of codes -/

/-- The codes of the parts of the flagged errors of one fault of the circuit of face `f`
that carry its hook, for flags `c` (in binary). -/
def hookTab1 : ℕ → ℕ → List ℕ
  | 0, 1 => [0, 256, 32769, 32833]
  | 1, 1 => [0, 512, 32898, 33026]
  | 2, 1 => [0, 1088, 32836, 33092]
  | 3, 1 => [0, 4224, 32904, 33416]
  | 4, 1 => [0, 8448, 33552, 34064]
  | 5, 1 => [0, 16384, 33824, 34848]
  | 6, 1 => [0, 256, 32833, 32836]
  | 7, 1 => [0, 512, 32898, 32904]
  | 8, 1 => [0, 33025]
  | 8, 2 => [0]
  | 8, 3 => [3, 33025]
  | 8, 4 => [0]
  | 8, 7 => [3, 33537]
  | 8, 8 => [0, 5, 33089]
  | 8, 10 => [5, 34049]
  | 8, 14 => [17, 33537, 34049]
  | 8, 15 => [33537]
  | 9, 1 => [0, 33410]
  | 9, 2 => [0]
  | 9, 3 => [10, 33410]
  | 9, 4 => [0]
  | 9, 7 => [10, 37378]
  | 9, 8 => [0, 18, 33538]
  | 9, 10 => [18, 41474]
  | 9, 14 => [2, 37378, 41474]
  | 9, 15 => [37378]
  | 10, 1 => [0, 34052]
  | 10, 2 => [0]
  | 10, 3 => [20, 34052]
  | 10, 4 => [0]
  | 10, 7 => [20, 41988]
  | 10, 8 => [0, 36, 33796]
  | 10, 10 => [36, 50180]
  | 10, 14 => [4, 41988, 50180]
  | 10, 15 => [41988]
  | 11, 1 => [0, 16384, 34816, 34848]
  | 12, 1 => [0, 8, 36872, 37384]
  | 13, 1 => [0, 16, 41488, 42000]
  | 14, 1 => [0, 32, 50208, 51232]
  | _, _ => []

/-- The codes of the parts of the flagged errors of one fault of the circuit of face `f`
that carry only data faults, for flags `c` (in binary). -/
def dataTab1 : ℕ → ℕ → List ℕ
  | 0, 1 => [0, 33025, 33089]
  | 1, 1 => [0, 33410, 33538]
  | 2, 1 => [0, 33796, 34052]
  | 3, 1 => [0, 36872, 37384]
  | 4, 1 => [0, 41488, 42000]
  | 5, 1 => [0, 50208, 51232]
  | 6, 1 => [0, 33089, 33092]
  | 7, 1 => [0, 33410, 33416]
  | 8, 1 => [0]
  | 8, 2 => [0]
  | 8, 3 => [0, 33026]
  | 8, 4 => [0]
  | 8, 7 => [0, 33538]
  | 8, 8 => [0, 33092]
  | 8, 10 => [0, 34052]
  | 8, 14 => [0, 33552, 34064]
  | 8, 15 => [0]
  | 9, 1 => [0]
  | 9, 2 => [0]
  | 9, 3 => [0, 33416]
  | 9, 4 => [0]
  | 9, 7 => [0, 37384]
  | 9, 8 => [0, 33552]
  | 9, 10 => [0, 41488]
  | 9, 14 => [0, 37376, 41472]
  | 9, 15 => [0]
  | 10, 1 => [0]
  | 10, 2 => [0]
  | 10, 3 => [0, 34064]
  | 10, 4 => [0]
  | 10, 7 => [0, 42000]
  | 10, 8 => [0, 33824]
  | 10, 10 => [0, 50208]
  | 10, 14 => [0, 41984, 50176]
  | 10, 15 => [0]
  | 11, 1 => [0, 51200, 51232]
  | 12, 1 => [0, 36864, 37376]
  | 13, 1 => [0, 41472, 41984]
  | 14, 1 => [0, 50176, 51200]
  | _, _ => []

/-- The codes of the parts of the flagged errors of at most two faults of the circuit of face
`f` that carry its hook, for flags `c` (in binary). -/
def hookTab2 : ℕ → ℕ → List ℕ
  | 0, 1 => [0, 64, 256, 320, 32769, 32833, 33025, 33089]
  | 1, 1 => [0, 384, 512, 896, 32898, 33026, 33410, 33538]
  | 2, 1 => [0, 256, 1088, 1344, 32836, 33092, 33796, 34052]
  | 3, 1 => [0, 512, 4224, 4736, 32904, 33416, 36872, 37384]
  | 4, 1 => [0, 1536, 8448, 9984, 33552, 34064, 41488, 42000]
  | 5, 1 => [0, 3072, 16384, 19456, 33824, 34848, 50208, 51232]
  | 6, 1 => [0, 5, 256, 261, 32833, 32836, 33089, 33092]
  | 7, 1 => [0, 10, 512, 522, 32898, 32904, 33410, 33416]
  | 8, 1 => [0, 3, 64, 69, 515, 529, 1029, 1041, 1536, 33025, 33026, 33089, 33092, 33538, 33552,
    34052, 34064]
  | 8, 2 => [0, 3, 5, 1088, 33025, 33026, 33089, 33092, 33538, 33552, 34049, 34052, 34064]
  | 8, 3 => [0, 3, 64, 69, 515, 529, 1029, 1041, 33025, 33026, 33090, 33095, 33537, 33555, 34055,
    34067]
  | 8, 4 => [0, 20, 512, 1536, 33025, 33026, 33089, 33092, 33538, 33540, 33552, 34052, 34064]
  | 8, 5 => [0, 3, 1536, 33025, 33537, 33540]
  | 8, 6 => [0, 3, 17, 20, 512, 576, 1088, 33026, 33104, 33537, 33540, 34049, 34052]
  | 8, 7 => [3, 17, 512, 515, 576, 581, 1541, 1553, 33025, 33026, 33090, 33095, 33537, 33540, 33555,
    34055, 34067]
  | 8, 8 => [0, 5, 64, 67, 579, 593, 1093, 1105, 33025, 33026, 33028, 33031, 33089, 33092, 33538,
    33543, 33552, 33557, 34049, 34052, 34064, 34069]
  | 8, 9 => [0, 5, 6, 18, 64, 1024, 1536, 33025, 33028, 33089, 33538, 33552, 34050]
  | 8, 10 => [0, 5, 17, 1024, 1027, 1088, 1093, 1539, 1553, 33028, 33031, 33089, 33092, 33537,
    33543, 33557, 34049, 34069]
  | 8, 11 => [3, 5, 6, 64, 1024, 33025, 33028, 33090, 33537, 34049]
  | 8, 12 => [0, 5, 17, 512, 33089, 33537, 33538, 34049]
  | 8, 13 => [6, 18, 512, 1024, 1536, 33040, 33537, 33538, 33540, 34050]
  | 8, 14 => [3, 5, 17, 512, 515, 576, 581, 1024, 1027, 1088, 1093, 1539, 1541, 1553, 33040, 33043,
    33104, 33109, 33537, 33555, 34049, 34069]
  | 8, 15 => [3, 6, 17, 512, 515, 576, 581, 1024, 1541, 1553, 33040, 33090, 33537, 33540, 34049]
  | 9, 1 => [0, 10, 384, 402, 4226, 4234, 8322, 8338, 12288, 33410, 33416, 33538, 33552, 37376,
    37384, 41472, 41488]
  | 9, 2 => [0, 10, 18, 8448, 33410, 33416, 33538, 33552, 37376, 37384, 41472, 41474, 41488]
  | 9, 3 => [0, 10, 384, 402, 4226, 4234, 8322, 8338, 33410, 33416, 33544, 33562, 37378, 37386,
    41482, 41498]
  | 9, 4 => [0, 16, 4224, 12288, 33410, 33416, 33538, 33552, 37376, 37384, 37392, 41472, 41488]
  | 9, 5 => [0, 10, 12288, 33410, 37378, 37392]
  | 9, 6 => [0, 2, 10, 16, 4224, 4352, 8448, 33416, 33536, 37378, 37392, 41474, 41488]
  | 9, 7 => [2, 10, 4224, 4234, 4352, 4370, 12290, 12306, 33410, 33416, 33544, 33562, 37378, 37386,
    37392, 41482, 41498]
  | 9, 8 => [0, 18, 384, 394, 4354, 4362, 8450, 8466, 33410, 33416, 33424, 33434, 33538, 33552,
    37376, 37384, 37394, 37402, 41472, 41474, 41488, 41490]
  | 9, 9 => [0, 8, 18, 24, 384, 8320, 12288, 33410, 33424, 33538, 37376, 37384, 41480]
  | 9, 10 => [0, 2, 18, 8320, 8330, 8448, 8466, 12290, 12298, 33424, 33434, 33538, 33552, 37378,
    37394, 37402, 41474, 41490]
  | 9, 11 => [10, 18, 24, 384, 8320, 33410, 33424, 33544, 37378, 41474]
  | 9, 12 => [0, 2, 18, 4224, 33538, 37378, 37384, 41474]
  | 9, 13 => [8, 24, 4224, 8320, 12288, 33408, 37378, 37384, 37392, 41480]
  | 9, 14 => [2, 10, 18, 4224, 4234, 4352, 4370, 8320, 8330, 8448, 8466, 12290, 12298, 12306, 33408,
    33418, 33536, 33554, 37378, 37386, 41474, 41490]
  | 9, 15 => [2, 10, 24, 4224, 4234, 4352, 4370, 8320, 12290, 12306, 33408, 33544, 37378, 37392,
    41474]
  | 10, 1 => [0, 20, 256, 292, 8452, 8468, 16644, 16676, 24576, 33796, 33824, 34052, 34064, 41984,
    42000, 50176, 50208]
  | 10, 2 => [0, 20, 36, 16384, 33796, 33824, 34052, 34064, 41984, 42000, 50176, 50180, 50208]
  | 10, 3 => [0, 20, 256, 292, 8452, 8468, 16644, 16676, 33808, 33844, 34052, 34064, 41988, 42004,
    50196, 50228]
  | 10, 4 => [0, 32, 8448, 24576, 33796, 33824, 34052, 34064, 41984, 42000, 42016, 50176, 50208]
  | 10, 5 => [0, 20, 24576, 34052, 41988, 42016]
  | 10, 6 => [0, 4, 20, 32, 8192, 8448, 16384, 33792, 34064, 41988, 42016, 50180, 50208]
  | 10, 7 => [4, 20, 8192, 8228, 8448, 8468, 24580, 24612, 33808, 33844, 34052, 34064, 41988, 42004,
    42016, 50196, 50228]
  | 10, 8 => [0, 36, 256, 276, 8196, 8212, 16388, 16420, 33796, 33824, 34052, 34064, 34080, 34100,
    41984, 42000, 42020, 42036, 50176, 50180, 50208, 50212]
  | 10, 9 => [0, 16, 36, 48, 256, 16640, 24576, 33796, 34052, 34080, 41984, 42000, 50192]
  | 10, 10 => [0, 4, 36, 16384, 16420, 16640, 16660, 24580, 24596, 33796, 33824, 34080, 34100,
    41988, 42020, 42036, 50180, 50212]
  | 10, 11 => [20, 36, 48, 256, 16640, 33808, 34052, 34080, 41988, 50180]
  | 10, 12 => [0, 4, 36, 8448, 33796, 41988, 42000, 50180]
  | 10, 13 => [16, 48, 8448, 16640, 24576, 34048, 41988, 42000, 42016, 50192]
  | 10, 14 => [4, 20, 36, 8192, 8228, 8448, 8468, 16384, 16420, 16640, 16660, 24580, 24596, 24612,
    33792, 33828, 34048, 34068, 41988, 42004, 50180, 50212]
  | 10, 15 => [4, 20, 48, 8192, 8228, 8448, 8468, 16640, 24580, 24612, 33808, 34048, 41988, 42016,
    50180]
  | 11, 1 => [0, 32, 16384, 16416, 34816, 34848, 51200, 51232]
  | 12, 1 => [0, 8, 512, 520, 36864, 36872, 37376, 37384]
  | 13, 1 => [0, 16, 1536, 1552, 41472, 41488, 41984, 42000]
  | 14, 1 => [0, 32, 3072, 3104, 50176, 50208, 51200, 51232]
  | _, _ => []

/-- The codes of the parts of the flagged errors of at most two faults of the circuit of face
`f` that carry only data faults, for flags `c` (in binary). -/
def dataTab2 : ℕ → ℕ → List ℕ
  | 0, 1 => [0, 64, 256, 320, 32769, 32833, 33025, 33089]
  | 1, 1 => [0, 384, 512, 896, 32898, 33026, 33410, 33538]
  | 2, 1 => [0, 256, 1088, 1344, 32836, 33092, 33796, 34052]
  | 3, 1 => [0, 512, 4224, 4736, 32904, 33416, 36872, 37384]
  | 4, 1 => [0, 1536, 8448, 9984, 33552, 34064, 41488, 42000]
  | 5, 1 => [0, 3072, 16384, 19456, 33824, 34848, 50208, 51232]
  | 6, 1 => [0, 5, 256, 261, 32833, 32836, 33089, 33092]
  | 7, 1 => [0, 10, 512, 522, 32898, 32904, 33410, 33416]
  | 8, 1 => [0, 33025, 33026, 33089, 33092, 33538, 33552, 34052, 34064]
  | 8, 2 => [0, 1088, 33025, 33026, 33089, 33092, 33538, 33552, 34052, 34064]
  | 8, 3 => [0, 3, 67, 70, 512, 530, 1030, 1042, 33025, 33026, 33089, 33092, 33538, 33552, 34052,
    34064]
  | 8, 4 => [0, 20, 512, 1556, 33025, 33026, 33089, 33092, 33538, 33552, 34052, 34064]
  | 8, 5 => [0, 33538, 34052]
  | 8, 6 => [0, 596, 1108, 33092, 33538, 33552, 34064]
  | 8, 7 => [0, 18, 512, 515, 579, 582, 1542, 1554, 33025, 33026, 33089, 33092, 33538, 33552, 34052,
    34064]
  | 8, 8 => [0, 5, 69, 70, 582, 596, 1088, 1108, 33025, 33026, 33089, 33092, 33538, 33552, 34052,
    34064]
  | 8, 9 => [0, 18, 1030, 1554, 33026, 33092, 33538, 33552, 34052, 34064]
  | 8, 10 => [0, 20, 1029, 1030, 1088, 1093, 1542, 1556, 33025, 33026, 33089, 33092, 33538, 33552,
    34052, 34064]
  | 8, 11 => [0, 70, 33026, 33092, 34052]
  | 8, 12 => [0, 33026, 33092, 33552, 34064]
  | 8, 13 => [0, 530, 1042, 1542, 33026, 33538, 33552, 34052, 34064]
  | 8, 14 => [0, 18, 20, 529, 530, 593, 596, 1041, 1042, 1105, 1108, 1536, 1554, 1556, 33025, 33026,
    33089, 33092, 33538, 33552, 34052, 34064]
  | 8, 15 => [0, 582, 33025, 33026, 33089, 33092, 33538, 33552, 34052, 34064]
  | 9, 1 => [0, 33410, 33416, 33538, 33552, 37376, 37384, 41472, 41488]
  | 9, 2 => [0, 8448, 33410, 33416, 33538, 33552, 37376, 37384, 41472, 41488]
  | 9, 3 => [0, 10, 394, 408, 4224, 4232, 8328, 8344, 33410, 33416, 33538, 33552, 37376, 37384,
    41472, 41488]
  | 9, 4 => [0, 16, 4224, 12304, 33410, 33416, 33538, 33552, 37376, 37384, 41472, 41488]
  | 9, 5 => [0, 37384, 41488]
  | 9, 6 => [0, 4368, 8464, 33552, 37376, 37384, 41472]
  | 9, 7 => [0, 8, 4224, 4234, 4362, 4376, 12296, 12312, 33410, 33416, 33538, 33552, 37376, 37384,
    41472, 41488]
  | 9, 8 => [0, 18, 402, 408, 4368, 4376, 8448, 8464, 33410, 33416, 33538, 33552, 37376, 37384,
    41472, 41488]
  | 9, 9 => [0, 8, 8344, 12296, 33416, 33552, 37376, 37384, 41472, 41488]
  | 9, 10 => [0, 16, 8338, 8344, 8448, 8466, 12304, 12312, 33410, 33416, 33538, 33552, 37376, 37384,
    41472, 41488]
  | 9, 11 => [0, 408, 33416, 33552, 41488]
  | 9, 12 => [0, 33416, 33552, 37376, 41472]
  | 9, 13 => [0, 4232, 8328, 12312, 33416, 37376, 37384, 41472, 41488]
  | 9, 14 => [0, 8, 16, 4226, 4232, 4354, 4368, 8322, 8328, 8450, 8464, 12288, 12296, 12304, 33410,
    33416, 33538, 33552, 37376, 37384, 41472, 41488]
  | 9, 15 => [0, 4376, 33410, 33416, 33538, 33552, 37376, 37384, 41472, 41488]
  | 10, 1 => [0, 33796, 33824, 34052, 34064, 41984, 42000, 50176, 50208]
  | 10, 2 => [0, 16384, 33796, 33824, 34052, 34064, 41984, 42000, 50176, 50208]
  | 10, 3 => [0, 20, 276, 304, 8448, 8464, 16656, 16688, 33796, 33824, 34052, 34064, 41984, 42000,
    50176, 50208]
  | 10, 4 => [0, 32, 8448, 24608, 33796, 33824, 34052, 34064, 41984, 42000, 50176, 50208]
  | 10, 5 => [0, 42000, 50208]
  | 10, 6 => [0, 8224, 16416, 33824, 41984, 42000, 50176]
  | 10, 7 => [0, 16, 8212, 8240, 8448, 8468, 24592, 24624, 33796, 33824, 34052, 34064, 41984, 42000,
    50176, 50208]
  | 10, 8 => [0, 36, 292, 304, 8224, 8240, 16384, 16416, 33796, 33824, 34052, 34064, 41984, 42000,
    50176, 50208]
  | 10, 9 => [0, 16, 16688, 24592, 33824, 34064, 41984, 42000, 50176, 50208]
  | 10, 10 => [0, 32, 16384, 16420, 16676, 16688, 24608, 24624, 33796, 33824, 34052, 34064, 41984,
    42000, 50176, 50208]
  | 10, 11 => [0, 304, 33824, 34064, 50208]
  | 10, 12 => [0, 33824, 34064, 41984, 50176]
  | 10, 13 => [0, 8464, 16656, 24624, 34064, 41984, 42000, 50176, 50208]
  | 10, 14 => [0, 16, 32, 8196, 8224, 8452, 8464, 16388, 16416, 16644, 16656, 24576, 24592, 24608,
    33796, 33824, 34052, 34064, 41984, 42000, 50176, 50208]
  | 10, 15 => [0, 8240, 33796, 33824, 34052, 34064, 41984, 42000, 50176, 50208]
  | 11, 1 => [0, 32, 16384, 16416, 34816, 34848, 51200, 51232]
  | 12, 1 => [0, 8, 512, 520, 36864, 36872, 37376, 37384]
  | 13, 1 => [0, 16, 1536, 1552, 41472, 41488, 41984, 42000]
  | 14, 1 => [0, 32, 3072, 3104, 50176, 50208, 51200, 51232]
  | _, _ => []

/-! ### Fast checks of the tables -/

/-- A list of numbers as the set bits of one number, for fast membership tests. -/
private def bitsOf (l : List ℕ) : ℕ := List.rec 0 (fun a _ r => Nat.lor (Nat.pow 2 a) r) l

private theorem testBit_bitsOf (l : List ℕ) (x : ℕ) : (bitsOf l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [bitsOf]
  | cons a l ih =>
    change (2 ^ a ||| bitsOf l).testBit x = true ↔ _
    rw [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, ih, List.mem_cons,
      decide_eq_true_iff, eq_comm]

/-- The members of `L` are members of `M`, tested on bits. -/
private def subCheck (L M : List ℕ) : Bool := Nat.beq (Nat.lor (bitsOf L) (bitsOf M)) (bitsOf M)

private theorem mem_of_subCheck {L M : List ℕ} (h : subCheck L M = true) {x : ℕ} (hx : x ∈ L) :
    x ∈ M := by
  rw [← testBit_bitsOf, ← Nat.eq_of_beq_eq_true h]
  change Nat.testBit (_ ||| _) _ = true
  rw [Nat.testBit_lor, (testBit_bitsOf L x).2 hx, Bool.true_or]

/-- `List.all` by the recursor, which the kernel evaluates faster. -/
private def allR {α : Type} (l : List α) (p : α → Bool) : Bool :=
  List.rec true (fun a _ r => p a && r) l

private theorem of_allR {α : Type} {l : List α} {p : α → Bool} (h : allR l p = true) :
    ∀ a ∈ l, p a = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (p a && allR l p) = true at h
    rw [Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [h.1, ih h.2 x hx]

/-- The bit `x` of `C` is not set, written with operations the kernel evaluates directly. -/
private def bitOff (C x : ℕ) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight C x)) 0

private theorem bitOff_eq (C x : ℕ) : bitOff C x = !C.testBit x := by
  change Nat.beq (Nat.land 1 (Nat.shiftRight C x)) 0 = !(Nat.land 1 (Nat.shiftRight C x) != 0)
  cases Nat.land 1 (Nat.shiftRight C x) <;> rfl

/-- The set bits of `m` below `w`, by the recursor. -/
private def setBits (m w : ℕ) : List ℕ :=
  Nat.rec [] (fun k r => cond (bitOff m k) r (k :: r)) w

private theorem mem_setBits {m n w : ℕ} (hn : n < w) (h : m.testBit n = true) :
    n ∈ setBits m w := by
  induction w with
  | zero => omega
  | succ w ih =>
    change n ∈ cond (bitOff m w) (setBits m w) (w :: setBits m w)
    rw [bitOff_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
    · cases m.testBit w <;> simp [ih hn]
    · simp [h]

/-- `xorOver` by the recursor, which the kernel evaluates faster. -/
private def xorR (m : ℕ) (g : ℕ → ℕ) (w : ℕ) : ℕ :=
  Nat.rec 0 (fun k r => r ^^^ if m.testBit k then g k else 0) w

private theorem xorOver_eq_xorR (m : ℕ) (g : ℕ → ℕ) (w : ℕ) : xorOver m g w = xorR m g w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [xorOver, ih]; rfl

private theorem xorOver_congr {m w : ℕ} {g g' : ℕ → ℕ} (h : ∀ k < w, g k = g' k) :
    xorOver m g w = xorOver m g' w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [xorOver, xorOver, ih fun k hk => h k (by omega), h w (by omega)]

/-- `patCode` with the codes of the qubits of face `f` read from row `f` of a table. -/
private def patCodeT (tab : List (List ℕ)) (w f n : ℕ) : ℕ :=
  xorR n (fun k => (tab.getD f []).getD k 0) w

private theorem patCode_eq {w : ℕ} {pos : Fin w → Fin 31} {tab : List (List ℕ)} {f : ℕ}
    (h : ∀ k : Fin w, (tab.getD f []).getD k 0 = colCode (pos k)) (n : ℕ) :
    patCode pos n = patCodeT tab w f n := by
  rw [patCode, patCodeT, ← xorOver_eq_xorR]
  refine xorOver_congr fun k hk => ?_
  rw [gt, dite_eq_left hk]
  exact (h ⟨k, hk⟩).symm

/-- The codes of the qubits of the octagons. -/
private def octTab : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [33025, 33026, 33538, 33552, 34064, 34052, 33092, 33089],
    [33410, 33416, 37384, 37376, 41472, 41488, 33552, 33538],
    [34052, 34064, 42000, 41984, 50176, 50208, 33824, 33796]]

private theorem octTab_eq : ∀ f : Fin 15, isOct f = true → ∀ k : Fin 8,
    (octTab.getD f []).getD k 0 = colCode (octPos f k) := by
  decide +kernel

/-- The codes of the qubits of the faces of weight four. -/
private def sqTab : List (List ℕ) :=
  [[32769, 33025, 33089, 32833], [32898, 33410, 33538, 33026], [33092, 34052, 33796, 32836],
    [32904, 36872, 37384, 33416], [33552, 41488, 42000, 34064], [33824, 50208, 51232, 34848],
    [32833, 33089, 33092, 32836], [32904, 33416, 33410, 32898], [50208, 50176, 51200, 51232],
    [50208, 50176, 51200, 51232], [50208, 50176, 51200, 51232], [34848, 51232, 51200, 34816],
    [36872, 36864, 37376, 37384], [41488, 41472, 41984, 42000], [50208, 50176, 51200, 51232]]

private theorem sqTab_eq : ∀ f : Fin 15, ∀ k : Fin 4,
    (sqTab.getD f []).getD k 0 = colCode (sqPos f k) := by
  decide +kernel

private theorem isOct_mem : ∀ f : Fin 15, isOct f = true → (f : ℕ) ∈ [8, 9, 10] := by
  decide +kernel

/-- The codes of the patterns `n` of the mask `mask fc` on octagon `f` lie in `tab f fc`. -/
private def octCheck (mask : ℕ → ℕ) (tab : ℕ → ℕ → List ℕ) : Bool :=
  allR [8, 9, 10] fun f => allR (List.range 16) fun fc =>
    subCheck ((setBits (mask fc) 256).map (patCodeT octTab 8 f)) (tab f fc)

private theorem of_octCheck {mask : ℕ → ℕ} {tab : ℕ → ℕ → List ℕ}
    (h : octCheck mask tab = true) : ∀ f : Fin 15, isOct f = true → ∀ fc : Fin 16,
      ∀ n : Fin 256, (mask fc).testBit n = true → patCode (octPos f) n ∈ tab f fc := by
  intro f hf fc n hn
  rw [patCode_eq (octTab_eq f hf)]
  exact mem_of_subCheck (of_allR (of_allR h f (isOct_mem f hf)) fc (List.mem_range.2 fc.isLt))
    (List.mem_map_of_mem (mem_setBits n.isLt hn))

theorem oct_hook_table1 : ∀ f : Fin 15, isOct f = true → ∀ fc : Fin 16, ∀ n : Fin 256,
    (hookMask1 fc).testBit n = true → patCode (octPos f) n ∈ hookTab1 f fc :=
  of_octCheck (by decide +kernel)

theorem oct_data_table1 : ∀ f : Fin 15, isOct f = true → ∀ fc : Fin 16, ∀ n : Fin 256,
    (dataMask1 fc).testBit n = true → patCode (octPos f) n ∈ dataTab1 f fc :=
  of_octCheck (by decide +kernel)

theorem oct_hook_table2 : ∀ f : Fin 15, isOct f = true → ∀ fc : Fin 16, ∀ n : Fin 256,
    (hookMask2 fc).testBit n = true → patCode (octPos f) n ∈ hookTab2 f fc :=
  of_octCheck (by decide +kernel)

theorem oct_data_table2 : ∀ f : Fin 15, isOct f = true → ∀ fc : Fin 16, ∀ n : Fin 256,
    (dataMask2 fc).testBit n = true → patCode (octPos f) n ∈ dataTab2 f fc :=
  of_octCheck (by decide +kernel)

theorem sq_hook_table1 : ∀ f : Fin 15, isOct f = false → ∀ n : Fin 16,
    (FlagCircuit.sqHookMask 1).testBit n = true → patCode (sqPos f) n ∈ hookTab1 f 1 := by
  decide +kernel

theorem sq_hook_table2 : ∀ f : Fin 15, isOct f = false → ∀ m : Fin 3, 1 ≤ m.val →
    ∀ n : Fin 16, (FlagCircuit.sqHookMask m).testBit n = true →
      patCode (sqPos f) n ∈ hookTab2 f 1 := by
  decide +kernel

theorem sq_data_table1 : ∀ f : Fin 15, isOct f = false → ∀ n : Fin 16,
    (FlagCircuit.sqDataMask 1).testBit n = true → patCode (sqPos f) n ∈ dataTab1 f 1 := by
  decide +kernel

theorem sq_data_table2 : ∀ f : Fin 15, isOct f = false → ∀ m : Fin 3, 1 ≤ m.val →
    ∀ n : Fin 16, (FlagCircuit.sqDataMask m).testBit n = true →
      patCode (sqPos f) n ∈ dataTab2 f 1 := by
  decide +kernel

theorem oct_faceCodes_8 : ∀ n : Fin 256, patCode (octPos 8) n ∈ faceCodes := fun n => by
  rw [patCode_eq (octTab_eq ⟨8, by omega⟩ rfl)]
  exact mem_of_subCheck (L := (List.range 256).map (patCodeT octTab 8 8)) (by decide +kernel)
    (List.mem_map_of_mem (List.mem_range.2 n.isLt))

theorem oct_faceCodes_9 : ∀ n : Fin 256, patCode (octPos 9) n ∈ faceCodes := fun n => by
  rw [patCode_eq (octTab_eq ⟨9, by omega⟩ rfl)]
  exact mem_of_subCheck (L := (List.range 256).map (patCodeT octTab 8 9)) (by decide +kernel)
    (List.mem_map_of_mem (List.mem_range.2 n.isLt))

theorem oct_faceCodes_10 : ∀ n : Fin 256, patCode (octPos 10) n ∈ faceCodes := fun n => by
  rw [patCode_eq (octTab_eq ⟨10, by omega⟩ rfl)]
  exact mem_of_subCheck (L := (List.range 256).map (patCodeT octTab 8 10)) (by decide +kernel)
    (List.mem_map_of_mem (List.mem_range.2 n.isLt))

theorem oct_faceCodes : ∀ f : Fin 15, isOct f = true → ∀ n : Fin 256,
    patCode (octPos f) n ∈ faceCodes
  | ⟨0, _⟩, h => Bool.noConfusion h
  | ⟨1, _⟩, h => Bool.noConfusion h
  | ⟨2, _⟩, h => Bool.noConfusion h
  | ⟨3, _⟩, h => Bool.noConfusion h
  | ⟨4, _⟩, h => Bool.noConfusion h
  | ⟨5, _⟩, h => Bool.noConfusion h
  | ⟨6, _⟩, h => Bool.noConfusion h
  | ⟨7, _⟩, h => Bool.noConfusion h
  | ⟨8, _⟩, _ => oct_faceCodes_8
  | ⟨9, _⟩, _ => oct_faceCodes_9
  | ⟨10, _⟩, _ => oct_faceCodes_10
  | ⟨11, _⟩, h => Bool.noConfusion h
  | ⟨12, _⟩, h => Bool.noConfusion h
  | ⟨13, _⟩, h => Bool.noConfusion h
  | ⟨14, _⟩, h => Bool.noConfusion h

theorem sq_faceCodes : ∀ f : Fin 15, isOct f = false → ∀ n : Fin 16,
    patCode (sqPos f) n ∈ faceCodes := by
  have h : subCheck ((List.range 15).flatMap fun f => (List.range 16).map (patCodeT sqTab 4 f))
      faceCodes = true := by
    decide +kernel
  intro f _ n
  rw [patCode_eq (sqTab_eq f)]
  exact mem_of_subCheck h (List.mem_flatMap.2 ⟨f, List.mem_range.2 f.isLt,
    List.mem_map_of_mem (List.mem_range.2 n.isLt)⟩)

/-- Every sum `a ^^^ b` of `a ∈ A f k` and `b ∈ B f k` is a set bit of `M`, for all faces `f`
and flags `k`. -/
private def closedCheck (M : ℕ) (A B : ℕ → ℕ → List ℕ) : Bool :=
  allR (List.range 15) fun f => allR (List.range 16) fun k =>
    allR (A f k) fun a => allR (B f k) fun b => !bitOff M (a ^^^ b)

private theorem of_closedCheck {L : List ℕ} {A B : ℕ → ℕ → List ℕ}
    (h : closedCheck (bitsOf L) A B = true) (f : Fin 15) (k : Fin 16) :
    ∀ a ∈ A f k, ∀ b ∈ B f k, a ^^^ b ∈ L := by
  intro a ha b hb
  have := of_allR (of_allR (of_allR (of_allR h f (List.mem_range.2 f.isLt)) k
    (List.mem_range.2 k.isLt)) a ha) b hb
  rw [bitOff_eq, Bool.not_not] at this
  exact (testBit_bitsOf _ _).1 this

theorem tab_closed1 : ∀ f : Fin 15, ∀ k : Fin 16,
    (∀ a ∈ hookTab1 f k, ∀ b ∈ hookTab1 f k, a ^^^ b ∈ oneCodes) ∧
    (∀ a ∈ dataTab1 f k, ∀ b ∈ dataTab1 f k, a ^^^ b ∈ oneCodes) := fun f k =>
  ⟨of_closedCheck (by decide +kernel) f k, of_closedCheck (by decide +kernel) f k⟩

theorem tab_closed2_hook : ∀ f : Fin 15, ∀ k : Fin 16,
    ∀ a ∈ hookTab1 f k, ∀ b ∈ hookTab2 f k, a ^^^ b ∈ twoCodes :=
  of_closedCheck (by decide +kernel)

theorem tab_closed2_data : ∀ f : Fin 15, ∀ k : Fin 16,
    ∀ a ∈ dataTab1 f k, ∀ b ∈ dataTab2 f k, a ^^^ b ∈ twoCodes :=
  of_closedCheck (by decide +kernel)

/-! ### The protocol data -/

/-- The fault types: generators `j` and `j + 15` measure face `j`. -/
def Ψ (j : ℕ) : Type := if isOct (j % 15) then SchedFaults 8 4 8 else FlagFaults 4

/-- Generator `j`: an `X`-type check for `j < 15`, a `Z`-type check for `15 ≤ j < 30`, of
face `j % 15`. -/
def isX (j : ℕ) : Bool := decide (j < 15)

/-- The flag gadget of generator `j`: four flags on an octagon, one flag on a face of weight
four. -/
def gadget (j : ℕ) : FlagGadget (Fin 31) (Ψ j) (Fin 4 → F2) :=
  if h : isOct (j % 15) = true then
    _root_.cast (congrArg (fun T => FlagGadget (Fin 31) T (Fin 4 → F2))
      (show SchedFaults 8 4 8 = Ψ j by simp only [Ψ, h, ↓reduceIte]))
      ((octCirc (j % 15) (isX j)).schedGadget fourFlagEight)
  else
    _root_.cast (congrArg (fun T => FlagGadget (Fin 31) T (Fin 4 → F2))
      (show FlagFaults 4 = Ψ j by simp only [Ψ, h, ↓reduceIte, Bool.false_eq_true]))
      ((sqCirc (j % 15) (isX j)).flagGadget.mapFlag emb4)

/-- The measured Pauli of generator `j`. -/
def pauliOf (j : ℕ) : Symp (Fin 31) F2 :=
  if isOct (j % 15) then (octCirc (j % 15) (isX j)).pauli else (sqCirc (j % 15) (isX j)).pauli

/-- The flagged errors of generator `j`, for nontrivial flags and at most three faults. -/
def flagged (j : ℕ) (c : Fin 4 → F2) (v : ℕ) : Set (Symp (Fin 31) F2) :=
  if j < 30 ∧ c ≠ 0 ∧ v ≤ 3 then
    (if isOct (j % 15) then (octCirc (j % 15) (isX j)).schedErrors fourFlagEight c v
      else {h | ∃ b, emb4 b = c ∧ h ∈ (sqCirc (j % 15) (isX j)).flaggedErrors b v})
  else ∅

/-! ### The gadgets -/

theorem gadget_isTFlag {j : ℕ} (hj : j < 30) :
    (gadget j).IsTFlag (pauliOf j) 3 (flagged j) := by
  unfold gadget pauliOf
  by_cases h : isOct (j % 15) = true
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    refine FlagGadget.IsTFlag.cast (by simp only [Ψ, h, ↓reduceIte])
      (((octCirc (j % 15) (isX j)).schedGadget_isTFlag fourFlagEight fourFlagEight_core).mono
        fun c v hc hv x hx => ?_)
    simp only [flagged, hj, ne_eq, hc, not_false_eq_true, hv, and_self, ↓reduceIte, h]
    exact hx
  · simp only [h, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
    refine FlagGadget.IsTFlag.cast (by simp only [Ψ, h, ↓reduceIte, Bool.false_eq_true])
      ((((sqCirc (j % 15) (isX j)).flagGadget_isTFlag_of_le_four le_rfl 3).mapFlag
        emb4_eq_zero).mono fun c v hc hv x hx => ?_)
    simp only [flagged, hj, ne_eq, hc, not_false_eq_true, hv, and_self, ↓reduceIte, h,
      Bool.false_eq_true]
    exact hx

/-! ### The codes of the parts of the flagged errors -/

theorem mod_lt (j : ℕ) : j % 15 < 15 := Nat.mod_lt _ (by norm_num)

/-- A flagged error is supported on the face of its generator. -/
theorem flagged_face {j : ℕ} {c : Fin 4 → F2} {v : ℕ} {h : Symp (Fin 31) F2}
    (hh : h ∈ flagged j c v) :
    (isOct (j % 15) = true ∧ ∃ A, h = push (octPos (j % 15)) A) ∨
      (isOct (j % 15) = false ∧ ∃ A, h = push (sqPos (j % 15)) A) := by
  unfold flagged at hh
  split_ifs at hh with hcond hoct
  · obtain ⟨φ, -, -, rfl⟩ := hh
    exact Or.inl ⟨hoct, _, rfl⟩
  · obtain ⟨b, -, φ, -, -, rfl⟩ := hh
    exact Or.inr ⟨by simpa using hoct, _, rfl⟩
  · exact absurd hh (Set.notMem_empty _)

/-- **The sum of the parts of two flagged errors of the same event lies on one face.** -/
theorem face_mem {j : ℕ} {c : Fin 4 → F2} {v v' : ℕ} {h h' : Symp (Fin 31) F2}
    (hh : h ∈ flagged j c v) (hh' : h' ∈ flagged j c v') :
    code (Symp.x h) ^^^ code (Symp.x h') ∈ faceCodes ∧
      code (Symp.z h) ^^^ code (Symp.z h') ∈ faceCodes := by
  rw [← code_add, ← code_add, ← map_add, ← map_add]
  rcases flagged_face hh with ⟨hx, A, rfl⟩ | ⟨hx, A, rfl⟩ <;>
    rcases flagged_face hh' with ⟨hx', B, rfl⟩ | ⟨hx', B, rfl⟩
  · rw [← map_add, code_x_push, code_z_push]
    exact ⟨oct_faceCodes ⟨j % 15, mod_lt j⟩ hx ⟨_, encW_lt (w := 8) _⟩,
      oct_faceCodes ⟨j % 15, mod_lt j⟩ hx ⟨_, encW_lt (w := 8) _⟩⟩
  · simp [hx] at hx'
  · simp [hx] at hx'
  · rw [← map_add, code_x_push, code_z_push]
    exact ⟨sq_faceCodes ⟨j % 15, mod_lt j⟩ hx ⟨_, encW_lt (w := 4) _⟩,
      sq_faceCodes ⟨j % 15, mod_lt j⟩ hx ⟨_, encW_lt (w := 4) _⟩⟩

/-- The table of the codes of the `X` parts of the flagged errors of one fault (`l = 1`) or of
at most two faults (`l = 2`). -/
def QX (l j : ℕ) (c : Fin 4 → F2) : List ℕ :=
  if l = 1 then (if j < 15 then hookTab1 (j % 15) (encW c) else dataTab1 (j % 15) (encW c))
  else (if j < 15 then hookTab2 (j % 15) (encW c) else dataTab2 (j % 15) (encW c))

/-- The table of the codes of the `Z` parts of the flagged errors of one fault (`l = 1`) or of
at most two faults (`l = 2`). -/
def QZ (l j : ℕ) (c : Fin 4 → F2) : List ℕ :=
  if l = 1 then (if j < 15 then dataTab1 (j % 15) (encW c) else hookTab1 (j % 15) (encW c))
  else (if j < 15 then dataTab2 (j % 15) (encW c) else hookTab2 (j % 15) (encW c))

/-- **The parts of the flagged errors of one or two faults lie in the tables.** -/
theorem codes_mem {l : ℕ} (hl : l = 1 ∨ l = 2) {j : ℕ} {c : Fin 4 → F2} {h : Symp (Fin 31) F2}
    (hh : h ∈ flagged j c l) : code (Symp.x h) ∈ QX l j c ∧ code (Symp.z h) ∈ QZ l j c := by
  unfold flagged at hh
  split_ifs at hh with hcond hoct
  · obtain ⟨hj, hc, -⟩ := hcond
    obtain ⟨φ, hcount, rfl, rfl⟩ := hh
    have hfl : encW (FlagCircuit.schedFlag fourFlagEight φ) < 16 := encW_lt (w := 4) _
    have hpat : ∀ x : Fin 8 → F2, encW x < 256 := fun x => encW_lt (w := 8) x
    rw [code_x_push, code_z_push]
    rcases hl with rfl | rfl
    · obtain ⟨hx1, hz1, hx2, hz2⟩ := patterns_of_tableN table1 φ hcount.le hc
      have tH := oct_hook_table1 ⟨j % 15, mod_lt j⟩ hoct ⟨_, hfl⟩
      have tD := oct_data_table1 ⟨j % 15, mod_lt j⟩ hoct ⟨_, hfl⟩
      by_cases hjX : j < 15
      · have hX : isX j = true := by simp [isX, hjX]
        simp only [octCirc, hX, Tri19Flag.mask_ctrlOf_true, map_add, Symp.x_mk, Symp.z_mk,
          zero_add, QX, QZ, hjX, ↓reduceIte]
        exact ⟨tH ⟨_, hpat _⟩ hx1, tD ⟨_, hpat _⟩ hz2⟩
      · have hX : isX j = false := by simp [isX, hjX]
        simp only [octCirc, hX, Tri19Flag.mask_ctrlOf_false, map_add, Symp.x_mk, Symp.z_mk,
          zero_add, QX, QZ, hjX, ↓reduceIte]
        exact ⟨tD ⟨_, hpat _⟩ hx2, tH ⟨_, hpat _⟩ hz1⟩
    · obtain ⟨hx1, hz1, hx2, hz2⟩ := patterns_of_tableN table2 φ hcount.le hc
      have tH := oct_hook_table2 ⟨j % 15, mod_lt j⟩ hoct ⟨_, hfl⟩
      have tD := oct_data_table2 ⟨j % 15, mod_lt j⟩ hoct ⟨_, hfl⟩
      by_cases hjX : j < 15
      · have hX : isX j = true := by simp [isX, hjX]
        simp only [octCirc, hX, Tri19Flag.mask_ctrlOf_true, map_add, Symp.x_mk, Symp.z_mk,
          zero_add, QX, QZ, hjX, ↓reduceIte]
        exact ⟨tH ⟨_, hpat _⟩ hx1, tD ⟨_, hpat _⟩ hz2⟩
      · have hX : isX j = false := by simp [isX, hjX]
        simp only [octCirc, hX, Tri19Flag.mask_ctrlOf_false, map_add, Symp.x_mk, Symp.z_mk,
          zero_add, QX, QZ, hjX, ↓reduceIte]
        exact ⟨tD ⟨_, hpat _⟩ hx2, tH ⟨_, hpat _⟩ hz1⟩
  · obtain ⟨hj, hc, -⟩ := hcond
    obtain ⟨b, rfl, φ, hcount, hflag, rfl⟩ := hh
    have hb : b = 1 := by
      rcases F2.eq_zero_or_eq_one b with rfl | h1
      · exact absurd ((emb4_eq_zero 0).2 rfl) hc
      · exact h1
    subst hb
    have hsq : isOct (j % 15) = false := by simpa using hoct
    obtain ⟨m, hm1, hmv, hx1, hz1, hx2, hz2⟩ :=
      FlagFaults.patterns_four φ (by rcases hl with rfl | rfl <;> omega)
        (by rw [hflag]; exact one_ne_zero)
    have hpat : ∀ x : Fin 4 → F2, encW x < 16 := fun x => encW_lt (w := 4) x
    rw [code_x_push, code_z_push]
    rcases hl with rfl | rfl
    · have hm : m = 1 := by omega
      subst hm
      have hH := sq_hook_table1 ⟨j % 15, mod_lt j⟩ hsq
      have hD := sq_data_table1 ⟨j % 15, mod_lt j⟩ hsq
      by_cases hjX : j < 15
      · have hX : isX j = true := by simp [isX, hjX]
        simp only [sqCirc, hX, Tri19Flag.mask_ctrlOf_true, map_add, Symp.x_mk, Symp.z_mk,
          zero_add, QX, QZ, hjX, ↓reduceIte, encW_emb4_one]
        exact ⟨hH ⟨_, hpat _⟩ hx1, hD ⟨_, hpat _⟩ hz2⟩
      · have hX : isX j = false := by simp [isX, hjX]
        simp only [sqCirc, hX, Tri19Flag.mask_ctrlOf_false, map_add, Symp.x_mk, Symp.z_mk,
          zero_add, QX, QZ, hjX, ↓reduceIte, encW_emb4_one]
        exact ⟨hD ⟨_, hpat _⟩ hx2, hH ⟨_, hpat _⟩ hz1⟩
    · have hH := sq_hook_table2 ⟨j % 15, mod_lt j⟩ hsq ⟨m, by omega⟩ hm1
      have hD := sq_data_table2 ⟨j % 15, mod_lt j⟩ hsq ⟨m, by omega⟩ hm1
      by_cases hjX : j < 15
      · have hX : isX j = true := by simp [isX, hjX]
        simp only [sqCirc, hX, Tri19Flag.mask_ctrlOf_true, map_add, Symp.x_mk, Symp.z_mk,
          zero_add, QX, QZ, hjX, ↓reduceIte, encW_emb4_one]
        exact ⟨hH ⟨_, hpat _⟩ hx1, hD ⟨_, hpat _⟩ hz2⟩
      · have hX : isX j = false := by simp [isX, hjX]
        simp only [sqCirc, hX, Tri19Flag.mask_ctrlOf_false, map_add, Symp.x_mk, Symp.z_mk,
          zero_add, QX, QZ, hjX, ↓reduceIte, encW_emb4_one]
        exact ⟨hD ⟨_, hpat _⟩ hx2, hH ⟨_, hpat _⟩ hz1⟩
  · exact absurd hh (Set.notMem_empty _)

theorem Q_closed1 (j : ℕ) (c : Fin 4 → F2) :
    (∀ a ∈ QX 1 j c, ∀ b ∈ QX 1 j c, a ^^^ b ∈ oneCodes) ∧
      ∀ a ∈ QZ 1 j c, ∀ b ∈ QZ 1 j c, a ^^^ b ∈ oneCodes := by
  have h := tab_closed1 ⟨j % 15, mod_lt j⟩ ⟨_, encW_lt (w := 4) c⟩
  simp only [QX, QZ, ↓reduceIte]
  split_ifs
  · exact ⟨h.1, h.2⟩
  · exact ⟨h.2, h.1⟩

theorem Q_closed2 (j : ℕ) (c : Fin 4 → F2) :
    (∀ a ∈ QX 1 j c, ∀ b ∈ QX 2 j c, a ^^^ b ∈ twoCodes) ∧
      ∀ a ∈ QZ 1 j c, ∀ b ∈ QZ 2 j c, a ^^^ b ∈ twoCodes := by
  have hH := tab_closed2_hook ⟨j % 15, mod_lt j⟩ ⟨_, encW_lt (w := 4) c⟩
  have hD := tab_closed2_data ⟨j % 15, mod_lt j⟩ ⟨_, encW_lt (w := 4) c⟩
  simp only [QX, QZ, ↓reduceIte, show (2 : ℕ) ≠ 1 by norm_num]
  split_ifs
  · exact ⟨hH, hD⟩
  · exact ⟨hD, hH⟩

/-- **The flagged errors of the circuits are distinguishable for three faults** on the
`[[31, 1, 7]]` color code. -/
theorem flagDistinguishable : FlagDistinguishable tri31.toStabCode.hat flagged 3 :=
  flagDistinguishable_three_of_codesW tri31.toCSSCode.isCSSSplit code_add code_add
    (fun _ _ _ _ _ _ hh hh' => (face_mem hh hh').1)
    (fun j c _ _ hh hh' => (Q_closed1 j c).1 _ (codes_mem (Or.inl rfl) hh).1 _
      (codes_mem (Or.inl rfl) hh').1)
    (fun j c _ _ hh hh' => (Q_closed2 j c).1 _ (codes_mem (Or.inl rfl) hh).1 _
      (codes_mem (Or.inr rfl) hh').1)
    (fun _ _ _ _ _ _ hh hh' => (face_mem hh hh').2)
    (fun j c _ _ hh hh' => (Q_closed1 j c).2 _ (codes_mem (Or.inl rfl) hh).2 _
      (codes_mem (Or.inl rfl) hh').2)
    (fun j c _ _ hh hh' => (Q_closed2 j c).2 _ (codes_mem (Or.inl rfl) hh).2 _
      (codes_mem (Or.inr rfl) hh').2)
    codeConditions codeConditions mem_x_of_code_ne mem_z_of_code_ne

/-! ### The measured Paulis -/

theorem pauliOf_rows : ∀ f : Fin 15, pauliOf f = Symp.mk (tri31.checkMatrix.row f) 0 ∧
    pauliOf (f + 15) = Symp.mk 0 (tri31.checkMatrix.row f) := by
  decide +kernel

theorem span_pauliOf :
    Submodule.span F2 (Set.range fun j : Fin 30 => pauliOf j) = tri31.toStabCode.hat := by
  refine span_eq_hat_ofCheck tri31.checkMatrix tri31.checkMatrix
    tri31.checkMatrix_mul_transpose_eq_zero _ ?_ (fun k => ⟨⟨k, by omega⟩, (pauliOf_rows k).1⟩)
    (fun k => ⟨⟨k + 15, by omega⟩, (pauliOf_rows k).2⟩)
  rintro _ ⟨j, rfl⟩
  change pauliOf j ∈ (CSSCode.ofCheck _ _ _).toStabCode.hat
  rw [CSSCode.mem_hat_toStabCode]
  by_cases hj : j.val < 15
  · rw [(pauliOf_rows ⟨j, hj⟩).1, Symp.x_mk, Symp.z_mk]
    exact ⟨LinearCode.row_mem_ofGenerator _ _, Submodule.zero_mem _⟩
  · have h := (pauliOf_rows ⟨j - 15, by omega⟩).2
    rw [show ((⟨j - 15, by omega⟩ : Fin 15) : ℕ) + 15 = j by simp; omega] at h
    rw [h, Symp.x_mk, Symp.z_mk]
    exact ⟨Submodule.zero_mem _, LinearCode.row_mem_ofGenerator _ _⟩

/-! ### Fault-tolerant error correction -/

/-- **Flag fault-tolerant error correction of the `[[31, 1, 7]]` color code for three faults.**
The thirty checks are measured with four flag qubits on the octagons (`X`- and `Z`-type) and
one flag qubit on the faces of weight four; the block-restart protocol with blocks of sixteen
rounds and at most four blocks satisfies ECRP and ECCP for three faults. -/
theorem flagShorEC_isFTEC :
    (flagShorEC gadget 30 pauliOf flagged 3 16 4).IsFTEC tri31.toStabCode.hat 3 :=
  PauliFrame.flagShorEC_isFTEC (tri31.toStabCode.hat_le_dual) span_pauliOf
    (fun _ hj => gadget_isTFlag hj) flagDistinguishable le_rfl le_rfl

end Tri31Flag

end PauliFrame
