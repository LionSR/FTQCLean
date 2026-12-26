/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Zoo.PackedCSS

/-!
# Small qubit stabilizer codes on nine to twelve qubits

The small qubit stabilizer codes of the Error Correction Zoo on nine, ten and twelve qubits
that the library did not yet have.

Each code is given by explicit stabilizer generators and its parameters are proved by one
`decide +kernel` on a certificate: codes whose generators are `X`-type or `Z`-type go through
`PackedCSS.check`, the others through `PackedStab.check`. Where the generators are taken from
a tableau of the Error Correction Zoo, the docstring of the code names the paper the tableau
comes from; where the Zoo describes the generators in words, the docstring states them.

## Main definitions

* `Zoo.AutMaximal923.code`: `[[9, 2, 3]]`, Zoo `stab_9_2_3`.
* `Zoo.Quadric933.code`: `[[9, 3, 3]]`, Zoo `stab_9_3_3`.
* `Zoo.Surface17.code`: `[[9, 1, 3]]`, Zoo `surface-17`.
* `Zoo.VasmerKubica1012.code`: `[[10, 1, 2]]`, Zoo `stab_10_1_2`.
* `Zoo.BinarizedGalois1023.code`: `[[10, 2, 3]]`, Zoo `stab_10_2_3`.
* `Zoo.RotatedToric1023.code`: `[[10, 2, 3]]`, Zoo `xzzx_10_2_3`.
* `Zoo.Carbon1224.code`: `[[12, 2, 4]]`, Zoo `carbon`.
* `Zoo.CE1213.code`: `[[12, 1, 3]]`, Zoo `css_12_1_3`.
* `Zoo.CSS1222.code`: `[[12, 2, 2]]`, Zoo `stab_12_2_2`.
-/

open FTQCLean.Cert

namespace Zoo

/-! ### The `[[9, 2, 3]]` code `stab_9_2_3` -/

namespace AutMaximal923

open PackedStab.Letter in
/-- The 7 stabilizer generators, from arXiv:2609.19250. -/
def gens : List PackedStab.Row := List.map PackedStab.rowOf [
  [X, Z, I, I, Y, X, I, I, I],
  [I, I, X, Z, I, I, Y, X, I],
  [Y, X, I, I, I, X, I, I, Z],
  [I, I, Y, X, I, I, I, X, Z],
  [Y, Y, I, I, Z, Y, I, I, I],
  [I, I, Y, Y, I, I, Z, Y, I],
  [X, X, X, X, Z, I, Z, I, X]]

open PackedStab.Letter in
/-- The certificate: logical operators, the dual family, a logical operator of minimum
weight. -/
def cert : PackedStab.Cert where
  logs := List.map PackedStab.rowOf [
    [I, X, I, X, X, I, X, I, I],
    [X, I, X, I, I, X, I, X, X],
    [X, Y, I, I, X, I, I, I, I],
    [Y, X, I, X, I, X, X, I, I]]
  dest :=
    [(120, 0), (136, 0), (388, 0), (132, 0), (32, 0), (128, 0), (72, 0), (19, 2), (107, 1),
     (90, 0), (421, 0)]
  upper := PackedStab.rowOf [X, Y, I, I, X, I, I, I, I]

theorem check_eq : PackedStab.check 9 gens 2 3 true cert = true := by
  decide +kernel

/-- The `[[9, 2, 3]]` code with the stabilizer generators of arXiv:2609.19250, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_9_2_3> -/
def code : StabCode (Fin 9) :=
  PackedStab.code 9 gens (PackedStab.isValid_of_check check_eq)

/-- The code encodes `2` logical qubits. -/
theorem numLogical_code : code.numLogical = 2 :=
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

end AutMaximal923

/-! ### The `[[9, 3, 3]]` code `stab_9_3_3` -/

namespace Quadric933

open PackedStab.Letter in
/-- The 6 stabilizer generators, from the quadric code, doi:10.1137/S0895480104441085. -/
def gens : List PackedStab.Row := List.map PackedStab.rowOf [
  [Y, X, X, Y, X, X, I, I, I],
  [Z, Z, X, I, I, I, X, Y, X],
  [Z, I, Z, Z, Z, I, Z, Y, I],
  [I, X, Z, Y, I, Z, I, Z, Z],
  [X, Z, Z, X, Z, Z, I, I, I],
  [X, I, X, X, X, I, X, Z, I]]

open PackedStab.Letter in
/-- The certificate: logical operators, the dual family, a logical operator of minimum
weight. -/
def cert : PackedStab.Cert where
  logs := List.map PackedStab.rowOf [
    [X, X, I, X, I, X, I, I, I],
    [I, I, X, I, I, X, X, I, I],
    [I, I, I, I, X, X, X, I, X],
    [Z, X, I, X, I, I, I, X, I],
    [I, I, Z, X, I, I, I, X, I],
    [I, X, I, X, Y, I, X, X, I]]
  dest :=
    [(328, 0), (290, 0), (64, 0), (256, 0), (288, 0), (226, 0), (138, 1), (136, 4), (218, 16),
     (43, 0), (100, 0), (368, 0)]
  upper := PackedStab.rowOf [X, Y, X, I, I, I, I, I, I]

theorem check_eq : PackedStab.check 9 gens 3 3 true cert = true := by
  decide +kernel

/-- The `[[9, 3, 3]]` code with the stabilizer generators of the quadric code,
doi:10.1137/S0895480104441085, as listed by the Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_9_3_3> -/
def code : StabCode (Fin 9) :=
  PackedStab.code 9 gens (PackedStab.isValid_of_check check_eq)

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

end Quadric933

/-! ### The `[[9, 1, 3]]` code `surface-17` -/

namespace Surface17

/-- The `X`-type checks, from Tomita and Svore, arXiv:1404.3747. -/
def HX : PMat 4 9 :=
  ⟨[130, 24, 228, 297], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 4 9 :=
  ⟨[257, 68, 120, 418], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 9 1 4 4 where
  LX := ⟨[42], rfl⟩
  LZ := ⟨[25], rfl⟩
  selX := [0, 1, 2, 3]
  RX := ⟨[2, 9, 4, 1], rfl⟩
  selZ := [0, 1, 2, 3]
  RZ := ⟨[1, 4, 8, 2], rfl⟩
  vX := 259
  vZ := 37

theorem check_eq : PackedCSS.check HX HZ 3 3 cert = true := by decide +kernel

/-- The `[[9, 1, 3]]` code with the stabilizer generators of Tomita and Svore, arXiv:1404.3747, as
listed by the Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/surface-17> -/
def code : CSSCode (Fin 9) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `1` logical qubit. -/
theorem numLogical_code : code.toStabCode.numLogical = 1 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `3`. -/
theorem xDistance_code : code.xDistance = 3 :=
  (PackedCSS.params check_eq checkCSS_eq).2.1

/-- The `Z`-distance is `3`. -/
theorem zDistance_code : code.zDistance = 3 :=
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

end Surface17

/-! ### The `[[10, 1, 2]]` code `stab_10_1_2` -/

namespace VasmerKubica1012

/-- The `X`-type checks, from Vasmer and Kubica, arXiv:2112.01446. -/
def HX : PMat 3 10 :=
  ⟨[143, 310, 620], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 6 10 :=
  ⟨[15, 54, 108, 164, 268, 518], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 10 1 3 6 where
  LX := ⟨[127], rfl⟩
  LZ := ⟨[19], rfl⟩
  selX := [0, 1, 2]
  RX := ⟨[1, 3, 6], rfl⟩
  selZ := [0, 1, 2, 3, 4, 5]
  RZ := ⟨[1, 16, 63, 15, 54, 19], rfl⟩
  vX := 531
  vZ := 129

theorem check_eq : PackedCSS.check HX HZ 4 2 cert = true := by decide +kernel

/-- The `[[10, 1, 2]]` code with the stabilizer generators of Vasmer and Kubica, arXiv:2112.01446,
as listed by the Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_10_1_2> -/
def code : CSSCode (Fin 10) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `1` logical qubit. -/
theorem numLogical_code : code.toStabCode.numLogical = 1 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `4`. -/
theorem xDistance_code : code.xDistance = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).2.1

/-- The `Z`-distance is `2`. -/
theorem zDistance_code : code.zDistance = 2 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.1

/-- The code has distance `2`. -/
theorem distance_code : code.toStabCode.distance = 2 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.2.trans (by norm_num)

/-- The stabilizer group is CSS. -/
theorem isCSS_code : code.toStabCode.IsCSS := code.isCSS_toStabCode

/-- Every nonidentity stabilizer element has weight at least the distance: the code is
pure, hence not degenerate. -/
theorem not_isDegenerate : ¬ code.toStabCode.IsDegenerate :=
  PackedCSS.not_isDegenerate checkCSS_eq
    (PX := (⟨[15, 19, 37, 70, 129, 259, 518], rfl⟩ : PMat 7 10))
    (PZ := (⟨[127, 143, 310, 531], rfl⟩ : PMat 4 10))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    distance_code

end VasmerKubica1012

/-! ### The `[[10, 2, 3]]` code `stab_10_2_3` -/

namespace BinarizedGalois1023

/-- The `X`-type checks, from arXiv:2601.20927. -/
def HX : PMat 4 10 :=
  ⟨[85, 170, 484, 632], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 4 10 :=
  ⟨[85, 170, 436, 728], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 10 2 4 4 where
  LX := ⟨[30, 39], rfl⟩
  LZ := ⟨[27, 45], rfl⟩
  selX := [0, 1, 2, 3]
  RX := ⟨[1, 2, 5, 10], rfl⟩
  selZ := [0, 1, 2, 3]
  RZ := ⟨[1, 2, 5, 10], rfl⟩
  vX := 261
  vZ := 261

theorem check_eq : PackedCSS.check HX HZ 3 3 cert = true := by decide +kernel

/-- The `[[10, 2, 3]]` code with the stabilizer generators of arXiv:2601.20927, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_10_2_3> -/
def code : CSSCode (Fin 10) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `2` logical qubits. -/
theorem numLogical_code : code.toStabCode.numLogical = 2 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `3`. -/
theorem xDistance_code : code.xDistance = 3 :=
  (PackedCSS.params check_eq checkCSS_eq).2.1

/-- The `Z`-distance is `3`. -/
theorem zDistance_code : code.zDistance = 3 :=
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
    (PX := (⟨[27, 45, 78, 135, 261, 522], rfl⟩ : PMat 6 10))
    (PZ := (⟨[30, 39, 75, 141, 261, 522], rfl⟩ : PMat 6 10))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    distance_code

end BinarizedGalois1023

/-! ### The `[[10, 2, 3]]` code `xzzx_10_2_3` -/

namespace RotatedToric1023

/-- The `X`-type checks, from arXiv:1202.0928 and arXiv:1108.5490. -/
def HX : PMat 4 10 :=
  ⟨[525, 54, 216, 864], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 4 10 :=
  ⟨[27, 108, 432, 705], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 10 2 4 4 where
  LX := ⟨[14, 71], rfl⟩
  LZ := ⟨[142, 7], rfl⟩
  selX := [0, 1, 2, 3]
  RX := ⟨[1, 2, 9, 34], rfl⟩
  selZ := [0, 1, 2, 3]
  RZ := ⟨[2, 4, 18, 3], rfl⟩
  vX := 515
  vZ := 7

theorem check_eq : PackedCSS.check HX HZ 3 3 cert = true := by decide +kernel

/-- The `[[10, 2, 3]]` code with the stabilizer generators of arXiv:1202.0928 and arXiv:1108.5490,
as listed by the Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/xzzx_10_2_3> -/
def code : CSSCode (Fin 10) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `2` logical qubits. -/
theorem numLogical_code : code.toStabCode.numLogical = 2 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `3`. -/
theorem xDistance_code : code.xDistance = 3 :=
  (PackedCSS.params check_eq checkCSS_eq).2.1

/-- The `Z`-distance is `3`. -/
theorem zDistance_code : code.zDistance = 3 :=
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
    (PX := (⟨[7, 27, 107, 137, 290, 547], rfl⟩ : PMat 6 10))
    (PZ := (⟨[14, 54, 71, 145, 274, 515], rfl⟩ : PMat 6 10))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    distance_code

end RotatedToric1023

/-! ### The `[[12, 2, 4]]` code `carbon` -/

namespace Carbon1224

/-- The `X`-type checks, from arXiv:2404.02280. -/
def HX : PMat 5 12 :=
  ⟨[15, 240, 3840, 2467, 2617], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 5 12 :=
  ⟨[15, 240, 3840, 2501, 3161], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 12 2 5 5 where
  LX := ⟨[53, 86], rfl⟩
  LZ := ⟨[101, 83], rfl⟩
  selX := [0, 1, 2, 3, 4]
  RX := ⟨[4, 19, 262, 6, 3], rfl⟩
  selZ := [0, 1, 2, 3, 4]
  RZ := ⟨[2, 21, 262, 6, 5], rfl⟩
  vX := 147
  vZ := 83

theorem check_eq : PackedCSS.check HX HZ 4 4 cert = true := by decide +kernel

/-- The `[[12, 2, 4]]` code with the stabilizer generators of arXiv:2404.02280, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/carbon> -/
def code : CSSCode (Fin 12) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `2` logical qubits. -/
theorem numLogical_code : code.toStabCode.numLogical = 2 :=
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
    (PX := (⟨[15, 54, 83, 149, 773, 1286, 2307], rfl⟩ : PMat 7 12))
    (PZ := (⟨[15, 53, 86, 147, 774, 1283, 2309], rfl⟩ : PMat 7 12))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    distance_code

end Carbon1224

/-! ### The `[[12, 1, 3]]` code `css_12_1_3` -/

namespace CE1213

/-- The `X`-type checks, from arXiv:2507.10395. -/
def HX : PMat 4 12 :=
  ⟨[15, 60, 960, 3840], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 7 12 :=
  ⟨[1365, 3, 12, 48, 192, 768, 3072], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 12 1 4 7 where
  LX := ⟨[195], rfl⟩
  LZ := ⟨[21], rfl⟩
  selX := [0, 1, 2, 3]
  RX := ⟨[1, 5, 64, 320], rfl⟩
  selZ := [0, 1, 2, 3, 4, 5, 6]
  RZ := ⟨[3, 2, 7, 19, 67, 259, 1027], rfl⟩
  vX := 195
  vZ := 21

theorem check_eq : PackedCSS.check HX HZ 4 3 cert = true := by decide +kernel

/-- The `[[12, 1, 3]]` code with the stabilizer generators of arXiv:2507.10395, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/css_12_1_3> -/
def code : CSSCode (Fin 12) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `1` logical qubit. -/
theorem numLogical_code : code.toStabCode.numLogical = 1 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `4`. -/
theorem xDistance_code : code.xDistance = 4 :=
  (PackedCSS.params check_eq checkCSS_eq).2.1

/-- The `Z`-distance is `3`. -/
theorem zDistance_code : code.zDistance = 3 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.1

/-- The code has distance `3`. -/
theorem distance_code : code.toStabCode.distance = 3 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.2.trans (by norm_num)

/-- The stabilizer group is CSS. -/
theorem isCSS_code : code.toStabCode.IsCSS := code.isCSS_toStabCode

/-- The code is degenerate: its `Z`-check number `1` has weight `2`. -/
theorem isDegenerate : code.toStabCode.IsDegenerate :=
  PackedCSS.isDegenerate_of_rowZ checkCSS_eq ⟨1, by decide⟩ (by decide +kernel)
    distance_code

end CE1213

/-! ### The `[[12, 2, 2]]` code `stab_12_2_2` -/

namespace CSS1222

/-- The `X`-type checks, from arXiv:2303.15615. -/
def HX : PMat 2 12 :=
  ⟨[3855, 4080], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 8 12 :=
  ⟨[15, 51, 85, 150, 273, 530, 1044, 2071], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 12 2 2 8 where
  LX := ⟨[828, 1370], rfl⟩
  LZ := ⟨[5, 3], rfl⟩
  selX := [0, 1]
  RX := ⟨[1, 16], rfl⟩
  selZ := [0, 1, 2, 3, 4, 5, 6, 7]
  RZ := ⟨[8, 32, 64, 127, 256, 316, 346, 361], rfl⟩
  vX := 3123
  vZ := 3

theorem check_eq : PackedCSS.check HX HZ 6 2 cert = true := by decide +kernel

/-- The `[[12, 2, 2]]` code with the stabilizer generators of arXiv:2303.15615, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_12_2_2> -/
def code : CSSCode (Fin 12) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `2` logical qubits. -/
theorem numLogical_code : code.toStabCode.numLogical = 2 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `6`. -/
theorem xDistance_code : code.xDistance = 6 :=
  (PackedCSS.params check_eq checkCSS_eq).2.1

/-- The `Z`-distance is `2`. -/
theorem zDistance_code : code.zDistance = 2 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.1

/-- The code has distance `2`. -/
theorem distance_code : code.toStabCode.distance = 2 :=
  (PackedCSS.params check_eq checkCSS_eq).2.2.2.trans (by norm_num)

/-- The stabilizer group is CSS. -/
theorem isCSS_code : code.toStabCode.IsCSS := code.isCSS_toStabCode

/-- Every nonidentity stabilizer element has weight at least the distance: the code is
pure, hence not degenerate. -/
theorem not_isDegenerate : ¬ code.toStabCode.IsDegenerate :=
  PackedCSS.not_isDegenerate checkCSS_eq
    (PX := (⟨[3, 5, 9, 48, 80, 144, 273, 529, 1041, 2065], rfl⟩ : PMat 10 12))
    (PZ := (⟨[255, 828, 1370, 2409], rfl⟩ : PMat 4 12))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    distance_code

end CSS1222

end Zoo
