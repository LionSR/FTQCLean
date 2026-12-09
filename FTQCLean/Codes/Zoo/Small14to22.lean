/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Zoo.PackedCSS

/-!
# Small qubit stabilizer codes on fourteen to twenty-two qubits

The small qubit stabilizer codes of the Error Correction Zoo on fourteen to twenty-two qubits
that the library did not yet have.

Each code is given by explicit stabilizer generators and its parameters are proved by one
`decide +kernel` on a certificate: codes whose generators are `X`-type or `Z`-type go through
`PackedCSS.check`, the others through `PackedStab.check`. Where the generators are taken from
a tableau of the Error Correction Zoo, the docstring of the code names the paper the tableau
comes from; where the Zoo describes the generators in words, the docstring states them.

## Main definitions

* `Zoo.CEPhantom1433.code`: `[[14, 3, 3]]`, Zoo `phantom_14_3_3`.
* `Zoo.RhombicDodecahedron1433.code`: `[[14, 3, 3]]`, Zoo `rhombic_dodecahedron_surface`.
* `Zoo.HammingSubcode1543.code`: `[[15, 4, 3]]`, Zoo `stab_15_4_3`.
* `Zoo.HammingSubcode1563.code`: `[[15, 6, 3]]`, Zoo `stab_15_6_3`.
* `Zoo.Biplane1644.code`: `[[16, 4, 4]]`, Zoo `biplane_16_4_4`.
* `Zoo.CopyCup1664.code`: `[[16, 6, 4]]`, Zoo `copycup_16_6_4`.
* `Zoo.Dodecahedral1643.code`: `[[16, 4, 3]]`, Zoo `quantum_dodecahedron`.
* `Zoo.TwistedColor1644.code`: `[[16, 4, 4]]`, Zoo `stab_16_4_4`.
* `Zoo.BCC1825.code`: `[[18, 2, 5]]`, Zoo `stab_18_2_5`.
* `Zoo.GrasslRoetteler2284.code`: `[[22, 8, 4]]`, Zoo `stab_22_8_4`.
-/

open FTQCLean.Cert

namespace Zoo

/-! ### The `[[14, 3, 3]]` code `phantom_14_3_3` -/

namespace CEPhantom1433

/-- The `X`-type checks, from arXiv:2507.10395. -/
def HX : PMat 8 14 :=
  ⟨[3, 12, 48, 192, 768, 3072, 12288, 5461], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 3 14 :=
  ⟨[12351, 15564, 3855], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 14 3 8 3 where
  LX := ⟨[69, 273, 1044], rfl⟩
  LZ := ⟨[255, 195, 204], rfl⟩
  selX := [0, 1, 2, 3, 4, 5, 6, 7]
  RX := ⟨[2, 7, 19, 67, 259, 1027, 4099, 3], rfl⟩
  selZ := [0, 1, 2]
  RZ := ⟨[16, 5, 17], rfl⟩
  vX := 69
  vZ := 15

theorem check_eq : PackedCSS.check HX HZ 3 4 cert = true := by decide +kernel

/-- The `[[14, 3, 3]]` code with the stabilizer generators of arXiv:2507.10395, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/phantom_14_3_3> -/
def code : CSSCode (Fin 14) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `3` logical qubits. -/
theorem numLogical_code : code.toStabCode.numLogical = 3 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `3`. -/
theorem xDistance_code : code.xDistance = 3 :=
  (PackedCSS.params check_eq checkCSS_eq).2.1

/-- The `Z`-distance is `4`. -/
theorem zDistance_code : code.zDistance = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.1

/-- The code has distance `3`. -/
theorem distance_code : code.toStabCode.distance = 3 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.2.trans (by norm_num)

/-- The stabilizer group is CSS. -/
theorem isCSS_code : code.toStabCode.IsCSS := code.isCSS_toStabCode

/-- The code is degenerate: its `X`-check number `0` has weight `2`. -/
theorem isDegenerate : code.toStabCode.IsDegenerate :=
  PackedCSS.isDegenerate_of_rowX checkCSS_eq ⟨0, by decide⟩ (by decide +kernel)
    distance_code

end CEPhantom1433

/-! ### The `[[14, 3, 3]]` code `rhombic_dodecahedron_surface` -/

namespace RhombicDodecahedron1433

open PackedStab.Letter in
/-- The 11 stabilizer generators, from arXiv:2010.06628. -/
def gens : List PackedStab.Row := List.map PackedStab.rowOf [
  [X, X, X, I, I, X, I, I, I, I, I, I, I, I],
  [I, I, X, X, I, I, X, X, I, I, I, I, I, I],
  [I, I, I, I, I, I, I, X, X, I, I, X, X, I],
  [X, I, I, I, I, I, I, I, I, X, I, I, X, X],
  [I, Y, Y, Y, Y, I, I, I, I, I, I, I, I, I],
  [I, I, Y, I, I, Y, Y, I, I, I, Y, I, I, I],
  [I, I, I, I, Y, I, I, I, Y, Y, I, I, Y, I],
  [I, I, I, I, I, I, I, I, I, I, Y, Y, Y, Y],
  [Z, Z, I, I, Z, I, I, I, I, Z, I, I, I, I],
  [I, I, I, Z, Z, I, I, Z, Z, I, I, I, I, I],
  [I, I, I, I, I, I, Z, Z, I, I, Z, Z, I, I]]

open PackedStab.Letter in
/-- The certificate: logical operators, the dual family, a logical operator of minimum
weight. -/
def cert : PackedStab.Cert where
  logs := List.map PackedStab.rowOf [
    [I, X, I, I, X, I, I, I, X, I, I, I, I, I],
    [I, X, I, X, I, I, I, I, X, X, I, I, I, I],
    [X, I, X, X, I, I, I, I, X, X, X, X, I, I],
    [I, Z, Y, Z, I, I, I, I, I, I, I, I, I, I],
    [I, X, Z, Z, X, Z, I, I, X, I, I, I, I, I],
    [I, X, Y, X, I, Z, Z, I, X, X, I, I, I, I]]
  dest :=
    [(3072, 32), (3072, 64), (3072, 192), (3854, 69), (273, 0), (3072, 0), (513, 0), (2893, 0),
     (1, 0), (769, 0), (845, 0), (4, 14), (274, 44), (782, 100), (274, 0), (778, 0), (3853, 0)]
  upper := PackedStab.rowOf [X, Y, I, I, I, Y, I, I, I, I, I, I, I, I]

theorem check_eq : PackedStab.check 14 gens 3 3 true cert = true := by
  decide +kernel

/-- The `[[14, 3, 3]]` code with the stabilizer generators of arXiv:2010.06628, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/rhombic_dodecahedron_surface> -/
def code : StabCode (Fin 14) :=
  PackedStab.code 14 gens (PackedStab.isValid_of_check check_eq)

/-- The code encodes `3` logical qubits. -/
theorem numLogical_code : code.numLogical = 3 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).1

/-- The code has distance `3`. -/
theorem distance_code : code.distance = 3 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).2

/-- The code is pure, hence not degenerate. -/
theorem not_isDegenerate : ¬ code.IsDegenerate :=
  PackedStab.not_isDegenerate_of_check check_eq _

/-- The stabilizer group is not CSS. -/
theorem not_isCSS : ¬ code.IsCSS :=
  PackedStab.not_isCSS_of_check _ (U := gens ++ cert.logs) (by decide +kernel)
    (by decide +kernel)

end RhombicDodecahedron1433

/-! ### The `[[15, 4, 3]]` code `stab_15_4_3` -/

namespace HammingSubcode1543

/-- The `X`-type checks, from arXiv:2608.05688. -/
def HX : PMat 7 15 :=
  ⟨[2945, 5890, 11780, 23560, 13200, 26400, 17856], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 4 15 :=
  ⟨[6897, 13794, 27588, 19832], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 15 4 7 4 where
  LX := ⟨[25, 43, 79, 135], rfl⟩
  LZ := ⟨[1215, 209, 418, 836], rfl⟩
  selX := [0, 1, 2, 3, 4, 5, 6]
  RX := ⟨[1, 2, 4, 8, 16, 32, 64], rfl⟩
  selZ := [0, 1, 2, 3]
  RZ := ⟨[1, 2, 4, 8], rfl⟩
  vX := 4099
  vZ := 8707

theorem check_eq : PackedCSS.check HX HZ 3 4 cert = true := by decide +kernel

/-- The `[[15, 4, 3]]` code with the stabilizer generators of arXiv:2608.05688, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_15_4_3> -/
def code : CSSCode (Fin 15) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `4` logical qubits. -/
theorem numLogical_code : code.toStabCode.numLogical = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `3`. -/
theorem xDistance_code : code.xDistance = 3 :=
  (PackedCSS.params check_eq checkCSS_eq).2.1

/-- The `Z`-distance is `4`. -/
theorem zDistance_code : code.zDistance = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.1

/-- The code has distance `3`. -/
theorem distance_code : code.toStabCode.distance = 3 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.2.trans (by norm_num)

/-- The stabilizer group is CSS. -/
theorem isCSS_code : code.toStabCode.IsCSS := code.isCSS_toStabCode

/-- Every nonidentity stabilizer element has weight at least the distance: the code is
pure, hence not degenerate. -/
theorem not_isDegenerate : ¬ code.toStabCode.IsDegenerate :=
  PackedCSS.not_isDegenerate checkCSS_eq
    (PX := (⟨[209, 371, 567, 1134, 2061, 4122, 8244, 16488], rfl⟩ : PMat 8 15))
    (PZ := (⟨[25, 43, 79, 135, 270, 517, 1034, 2061, 4099, 8198, 16396], rfl⟩ : PMat 11 15))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    distance_code

end HammingSubcode1543

/-! ### The `[[15, 6, 3]]` code `stab_15_6_3` -/

namespace HammingSubcode1563

/-- The `X`-type checks, from Grassl and Roetteler, arXiv:1302.1035. -/
def HX : PMat 5 15 :=
  ⟨[27809, 13794, 27588, 15144, 30288], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 4 15 :=
  ⟨[6897, 13794, 27588, 19832], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 15 6 5 4 where
  LX := ⟨[25, 43, 79, 135, 270, 517], rfl⟩
  LZ := ⟨[293, 344, 418, 836, 1434, 393], rfl⟩
  selX := [0, 1, 2, 3, 4]
  RX := ⟨[1, 2, 4, 8, 16], rfl⟩
  selZ := [0, 1, 2, 3]
  RZ := ⟨[1, 2, 4, 8], rfl⟩
  vX := 4099
  vZ := 135

theorem check_eq : PackedCSS.check HX HZ 3 4 cert = true := by decide +kernel

/-- The `[[15, 6, 3]]` code with the stabilizer generators of Grassl and Roetteler,
arXiv:1302.1035, as listed by the Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_15_6_3> -/
def code : CSSCode (Fin 15) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `6` logical qubits. -/
theorem numLogical_code : code.toStabCode.numLogical = 6 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `3`. -/
theorem xDistance_code : code.xDistance = 3 :=
  (PackedCSS.params check_eq checkCSS_eq).2.1

/-- The `Z`-distance is `4`. -/
theorem zDistance_code : code.zDistance = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.1

/-- The code has distance `3`. -/
theorem distance_code : code.toStabCode.distance = 3 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.2.trans (by norm_num)

/-- The stabilizer group is CSS. -/
theorem isCSS_code : code.toStabCode.IsCSS := code.isCSS_toStabCode

/-- Every nonidentity stabilizer element has weight at least the distance: the code is
pure, hence not degenerate. -/
theorem not_isDegenerate : ¬ code.toStabCode.IsDegenerate :=
  PackedCSS.not_isDegenerate checkCSS_eq
    (PX := (⟨[43, 86, 135, 270, 540, 1043, 2061, 4122, 8223, 16405], rfl⟩ : PMat 10 15))
    (PZ := (⟨[25, 43, 79, 135, 270, 517, 1034, 2061, 4099, 8198, 16396], rfl⟩ : PMat 11 15))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    distance_code

end HammingSubcode1563

/-! ### The `[[16, 4, 4]]` code `biplane_16_4_4` -/

namespace Biplane1644

/-- The `X`-type checks, from arXiv:2608.05688. -/
def HX : PMat 6 16 :=
  ⟨[65535, 43690, 52428, 61680, 65280, 34951], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 6 16 :=
  ⟨[65535, 43690, 52428, 61680, 65280, 34951], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 16 4 6 6 where
  LX := ⟨[51, 85, 771, 1285], rfl⟩
  LZ := ⟨[1285, 771, 85, 51], rfl⟩
  selX := [0, 1, 2, 3, 4, 5]
  RX := ⟨[14, 3, 5, 30, 270, 15], rfl⟩
  selZ := [0, 1, 2, 3, 4, 5]
  RZ := ⟨[14, 3, 5, 30, 270, 15], rfl⟩
  vX := 51
  vZ := 51

theorem check_eq : PackedCSS.check HX HZ 4 4 cert = true := by decide +kernel

/-- The `[[16, 4, 4]]` code with the stabilizer generators of arXiv:2608.05688, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/biplane_16_4_4> -/
def code : CSSCode (Fin 16) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `4` logical qubits. -/
theorem numLogical_code : code.toStabCode.numLogical = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `4`. -/
theorem xDistance_code : code.xDistance = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).2.1

/-- The `Z`-distance is `4`. -/
theorem zDistance_code : code.zDistance = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.1

/-- The code has distance `4`. -/
theorem distance_code : code.toStabCode.distance = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.2.trans (by norm_num)

/-- The stabilizer group is CSS. -/
theorem isCSS_code : code.toStabCode.IsCSS := code.isCSS_toStabCode

/-- Every nonidentity stabilizer element has weight at least the distance: the code is
pure, hence not degenerate. -/
theorem not_isDegenerate : ¬ code.toStabCode.IsDegenerate :=
  PackedCSS.not_isDegenerate checkCSS_eq
    (PX := (⟨[51, 85, 153, 771, 1285, 2313, 4382, 8477, 16667, 33047], rfl⟩ : PMat 10 16))
    (PZ := (⟨[51, 85, 153, 771, 1285, 2313, 4382, 8477, 16667, 33047], rfl⟩ : PMat 10 16))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    distance_code

end Biplane1644

/-! ### The `[[16, 6, 4]]` code `copycup_16_6_4` -/

namespace CopyCup1664

/-- The `X`-type checks, from arXiv:2602.23307. -/
def HX : PMat 5 16 :=
  ⟨[19215, 38430, 11580, 23160, 46320], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 5 16 :=
  ⟨[57765, 49995, 34710, 3885, 7770], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 16 6 5 5 where
  LX := ⟨[51, 85, 153, 278, 543, 1037], rfl⟩
  LZ := ⟨[1071, 1983, 414, 204, 85, 102], rfl⟩
  selX := [0, 1, 2, 3, 4]
  RX := ⟨[1, 3, 6, 12, 25], rfl⟩
  selZ := [0, 1, 2, 3, 4]
  RZ := ⟨[14, 18, 23, 29, 7], rfl⟩
  vX := 4103
  vZ := 263

theorem check_eq : PackedCSS.check HX HZ 4 4 cert = true := by decide +kernel

/-- The `[[16, 6, 4]]` code with the stabilizer generators of arXiv:2602.23307, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/copycup_16_6_4> -/
def code : CSSCode (Fin 16) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `6` logical qubits. -/
theorem numLogical_code : code.toStabCode.numLogical = 6 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `4`. -/
theorem xDistance_code : code.xDistance = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).2.1

/-- The `Z`-distance is `4`. -/
theorem zDistance_code : code.zDistance = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.1

/-- The code has distance `4`. -/
theorem distance_code : code.toStabCode.distance = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.2.trans (by norm_num)

/-- The stabilizer group is CSS. -/
theorem isCSS_code : code.toStabCode.IsCSS := code.isCSS_toStabCode

/-- Every nonidentity stabilizer element has weight at least the distance: the code is
pure, hence not degenerate. -/
theorem not_isDegenerate : ¬ code.toStabCode.IsDegenerate :=
  PackedCSS.not_isDegenerate checkCSS_eq
    (PX := (⟨[51, 85, 153, 263, 526, 1052, 2059, 4118, 8223, 16397, 32794], rfl⟩ : PMat 11 16))
    (PZ := (⟨[51, 85, 153, 278, 543, 1037, 2074, 4103, 8206, 16412, 32779], rfl⟩ : PMat 11 16))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    distance_code

end CopyCup1664

/-! ### The `[[16, 4, 3]]` code `quantum_dodecahedron` -/

namespace Dodecahedral1643

open PackedStab.Letter in
/-- The 12 stabilizer generators, from arXiv:2411.14448. -/
def gens : List PackedStab.Row := List.map PackedStab.rowOf [
  [I, Z, X, Z, I, I, I, I, Z, I, I, I, I, I, I, I],
  [I, I, Z, X, X, Z, I, I, I, Z, I, Z, I, I, I, I],
  [I, I, I, I, Z, X, X, Z, I, I, I, I, Z, I, Z, I],
  [Z, I, I, I, I, I, Z, X, I, I, I, I, I, I, I, Z],
  [X, Z, Z, I, I, I, I, Z, X, I, Z, I, I, I, I, I],
  [Z, X, Z, Z, I, I, I, I, I, X, I, Z, I, I, I, I],
  [I, I, Z, X, I, I, I, I, Z, Z, X, I, Z, I, I, I],
  [I, I, I, I, Z, I, I, I, I, Z, I, X, I, Z, I, I],
  [I, I, I, I, I, Z, I, I, I, I, Z, I, X, I, Z, I],
  [I, I, I, I, Z, X, I, I, I, I, I, Z, Z, X, I, Z],
  [X, Z, I, I, I, I, Z, Z, I, I, I, I, Z, I, X, I],
  [Z, X, Z, I, I, I, I, Z, I, I, I, I, I, Z, I, X]]

open PackedStab.Letter in
/-- The certificate: logical operators, the dual family, a logical operator of minimum
weight. -/
def cert : PackedStab.Cert where
  logs := List.map PackedStab.rowOf [
    [I, I, X, I, I, I, I, X, I, I, I, X, X, I, I, I],
    [X, I, I, X, X, I, X, I, X, I, I, I, X, X, I, I],
    [I, X, I, I, I, X, I, X, X, X, I, I, I, X, X, I],
    [I, I, I, X, I, I, X, X, X, X, X, X, I, X, X, X],
    [I, X, Y, I, X, X, I, X, I, X, X, X, I, I, I, I],
    [Z, I, I, I, X, X, I, I, I, X, X, I, X, I, I, I],
    [I, Y, X, I, X, I, I, I, X, X, I, I, X, I, I, I],
    [Z, I, I, Y, X, I, I, X, X, I, I, X, I, X, I, I]]
  dest :=
    [(30096, 0), (42224, 0), (58576, 0), (46752, 0), (41168, 0), (39504, 0), (29840, 0),
     (53856, 0), (42192, 0), (13984, 0), (46816, 0), (62048, 0), (3766, 4), (5680, 1), (4886, 2),
     (10648, 9), (6276, 0), (12633, 0), (25506, 0), (61384, 0)]
  upper := PackedStab.rowOf [Z, X, Z, I, I, I, I, I, I, I, I, I, I, I, I, I]

theorem check_eq : PackedStab.check 16 gens 4 3 true cert = true := by
  decide +kernel

/-- The `[[16, 4, 3]]` code with the stabilizer generators of arXiv:2411.14448, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_dodecahedron> -/
def code : StabCode (Fin 16) :=
  PackedStab.code 16 gens (PackedStab.isValid_of_check check_eq)

/-- The code encodes `4` logical qubits. -/
theorem numLogical_code : code.numLogical = 4 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).1

/-- The code has distance `3`. -/
theorem distance_code : code.distance = 3 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).2

/-- The code is pure, hence not degenerate. -/
theorem not_isDegenerate : ¬ code.IsDegenerate :=
  PackedStab.not_isDegenerate_of_check check_eq _

/-- The stabilizer group is not CSS. -/
theorem not_isCSS : ¬ code.IsCSS :=
  PackedStab.not_isCSS_of_check _ (U := gens ++ cert.logs) (by decide +kernel)
    (by decide +kernel)

end Dodecahedral1643

/-! ### The `[[16, 4, 4]]` code `stab_16_4_4` -/

namespace TwistedColor1644

/-- The `X`-type checks, from arXiv:2112.03785. -/
def HX : PMat 6 16 :=
  ⟨[15, 240, 3840, 61440, 13651, 21301], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 6 16 :=
  ⟨[15, 240, 3840, 61440, 13651, 21301], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 16 4 6 6 where
  LX := ⟨[53, 83, 773, 1283], rfl⟩
  LZ := ⟨[1283, 773, 83, 53], rfl⟩
  selX := [0, 1, 2, 3, 4, 5]
  RX := ⟨[7, 22, 262, 4102, 5, 3], rfl⟩
  selZ := [0, 1, 2, 3, 4, 5]
  RZ := ⟨[7, 22, 262, 4102, 5, 3], rfl⟩
  vX := 83
  vZ := 83

theorem check_eq : PackedCSS.check HX HZ 4 4 cert = true := by decide +kernel

/-- The `[[16, 4, 4]]` code with the stabilizer generators of arXiv:2112.03785, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_16_4_4> -/
def code : CSSCode (Fin 16) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `4` logical qubits. -/
theorem numLogical_code : code.toStabCode.numLogical = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `4`. -/
theorem xDistance_code : code.xDistance = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).2.1

/-- The `Z`-distance is `4`. -/
theorem zDistance_code : code.zDistance = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.1

/-- The code has distance `4`. -/
theorem distance_code : code.toStabCode.distance = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.2.trans (by norm_num)

/-- The stabilizer group is CSS. -/
theorem isCSS_code : code.toStabCode.IsCSS := code.isCSS_toStabCode

/-- Every nonidentity stabilizer element has weight at least the distance: the code is
pure, hence not degenerate. -/
theorem not_isDegenerate : ¬ code.toStabCode.IsDegenerate :=
  PackedCSS.not_isDegenerate checkCSS_eq
    (PX := (⟨[15, 53, 83, 150, 773, 1283, 2310, 12291, 20485, 36870], rfl⟩ : PMat 10 16))
    (PZ := (⟨[15, 53, 83, 150, 773, 1283, 2310, 12291, 20485, 36870], rfl⟩ : PMat 10 16))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    distance_code

end TwistedColor1644

/-! ### The `[[18, 2, 5]]` code `stab_18_2_5` -/

namespace BCC1825

/-- The `X`-type checks, from arXiv:2509.06865. -/
def HX : PMat 8 18 :=
  ⟨[43175, 172700, 166514, 141770, 42794, 171176, 160418, 117386], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 8 18 :=
  ⟨[83278, 70969, 21733, 86932, 85585, 80197, 58645, 234580], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 18 2 8 8 where
  LX := ⟨[378, 595], rfl⟩
  LZ := ⟨[809, 378], rfl⟩
  selX := [0, 1, 2, 3, 4, 5, 6, 7]
  RX := ⟨[1, 5, 21, 85, 47, 189, 166, 202], rfl⟩
  selZ := [0, 1, 2, 3, 4, 5, 6, 7]
  RZ := ⟨[2, 10, 42, 170, 249, 207, 23, 94], rfl⟩
  vX := 4123
  vZ := 4123

theorem check_eq : PackedCSS.check HX HZ 5 5 cert = true := by decide +kernel

/-- The `[[18, 2, 5]]` code with the stabilizer generators of arXiv:2509.06865, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_18_2_5> -/
def code : CSSCode (Fin 18) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `2` logical qubits. -/
theorem numLogical_code : code.toStabCode.numLogical = 2 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `5`. -/
theorem xDistance_code : code.xDistance = 5 :=
  (PackedCSS.params check_eq checkCSS_eq).2.1

/-- The `Z`-distance is `5`. -/
theorem zDistance_code : code.zDistance = 5 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.1

/-- The code has distance `5`. -/
theorem distance_code : code.toStabCode.distance = 5 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.2.trans (by norm_num)

/-- The stabilizer group is CSS. -/
theorem isCSS_code : code.toStabCode.IsCSS := code.isCSS_toStabCode

end BCC1825

/-! ### The `[[22, 8, 4]]` code `stab_22_8_4` -/

namespace GrasslRoetteler2284

/-- The `X`-type checks, from Grassl and Roetteler, arXiv:1302.1035. -/
def HX : PMat 7 22 :=
  ⟨[4095489, 4022658, 2349700, 2082056, 1042576, 1547424, 1608640], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 7 22 :=
  ⟨[4095489, 4022658, 2349700, 2082056, 1042576, 1547424, 1608640], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 22 8 7 7 where
  LX := ⟨[246, 330, 581, 1065, 2165, 4133, 8211, 16415], rfl⟩
  LZ := ⟨[20538, 14854, 14601, 10342, 18233, 9194, 22300, 10384], rfl⟩
  selX := [0, 1, 2, 3, 4, 5, 6]
  RX := ⟨[1, 2, 4, 8, 16, 32, 64], rfl⟩
  selZ := [0, 1, 2, 3, 4, 5, 6]
  RZ := ⟨[1, 2, 4, 8, 16, 32, 64], rfl⟩
  vX := 2097159
  vZ := 2097159

theorem check_eq : PackedCSS.check HX HZ 4 4 cert = true := by decide +kernel

/-- The `[[22, 8, 4]]` code with the stabilizer generators of Grassl and Roetteler,
arXiv:1302.1035, as listed by the Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_22_8_4> -/
def code : CSSCode (Fin 22) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `8` logical qubits. -/
theorem numLogical_code : code.toStabCode.numLogical = 8 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `4`. -/
theorem xDistance_code : code.xDistance = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).2.1

/-- The `Z`-distance is `4`. -/
theorem zDistance_code : code.zDistance = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.1

/-- The code has distance `4`. -/
theorem distance_code : code.toStabCode.distance = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.2.trans (by norm_num)

/-- The stabilizer group is CSS. -/
theorem isCSS_code : code.toStabCode.IsCSS := code.isCSS_toStabCode

/-- Every nonidentity stabilizer element has weight at least the distance: the code is
pure, hence not degenerate. -/
theorem not_isDegenerate : ¬ code.toStabCode.IsDegenerate :=
  PackedCSS.not_isDegenerate checkCSS_eq
    (PX := (⟨[246, 330, 581, 1065, 2165, 4133, 8211, 16415, 32892, 65598, 131133, 262203, 524379,
       1048683, 2097159], rfl⟩ :
      PMat 15 22))
    (PZ := (⟨[246, 330, 581, 1065, 2165, 4133, 8211, 16415, 32892, 65598, 131133, 262203, 524379,
       1048683, 2097159], rfl⟩ :
      PMat 15 22))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    distance_code

end GrasslRoetteler2284

end Zoo
