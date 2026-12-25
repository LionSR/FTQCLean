/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Zoo.PackedCSS

/-!
# Small qubit stabilizer codes on four to eight qubits

The small qubit stabilizer codes of the Error Correction Zoo on four to eight qubits that the
library did not yet have.

Each code is given by explicit stabilizer generators and its parameters are proved by one
`decide +kernel` on a certificate: codes whose generators are `X`-type or `Z`-type go through
`PackedCSS.check`, the others through `PackedStab.check`. Where the generators are taken from
a tableau of the Error Correction Zoo, the docstring of the code names the paper the tableau
comes from; where the Zoo describes the generators in words, the docstring states them.

## Main definitions

* `Zoo.LNCY412.code`: `[[4, 1, 2]]`, Zoo `css_4_1_2`.
* `Zoo.TwistDefect412.code`: `[[4, 1, 2]]`, Zoo `stab_4_1_2`.
* `Zoo.RotatedSurface512.code`: `[[5, 1, 2]]`, Zoo `stab_5_1_2`.
* `Zoo.SemiSelfDual612.code`: `[[6, 1, 2]]`, Zoo `css_6_1_2`.
* `Zoo.SixQubit613.code`: `[[6, 1, 3]]`, Zoo `stab_6_1_3`.
* `Zoo.Bare713.code`: `[[7, 1, 3]]`, Zoo `bare_7_1_3`.
* `Zoo.HGPPhantom722.code`: `[[7, 2, 2]]`, Zoo `hgp_7_2_2`.
* `Zoo.QETC722.code`: `[[7, 2, 2]]`, Zoo `qetc_7_2`.
* `Zoo.TwistDefect713.code`: `[[7, 1, 3]]`, Zoo `twist_defect_7_1_3`.
* `Zoo.XZZXCyclic713.code`: `[[7, 1, 3]]`, Zoo `xzzx_7_1_3`.
* `Zoo.CubeSurface832.code`: `[[8, 3, 2]]`, Zoo `cubic_surface`.
* `Zoo.ShenWangCao812.code`: `[[8, 1, 2]]`, Zoo `stab_8_1_2`.
* `Zoo.PermHadamard813.code`: `[[8, 1, 3]]`, Zoo `stab_8_1_3`.
* `Zoo.ProjPlaneColor822.code`: `[[8, 2, 2]]`, Zoo `stab_8_2_2`.
* `Zoo.Hermitian823.code`: `[[8, 2, 3]]`, Zoo `stab_8_2_3`.
* `Zoo.Gottesman833.code`: `[[8, 3, 3]]`, Zoo `stab_8_3_3`.
-/

open FTQCLean.Cert

namespace Zoo

/-! ### The `[[4, 1, 2]]` code `css_4_1_2` -/

namespace LNCY412

/-- The `X`-type checks, from Leung, Nielsen, Chuang and Yamamoto, arXiv:quant-ph/9704002. -/
def HX : PMat 2 4 :=
  ⟨[3, 12], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 1 4 :=
  ⟨[15], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 4 1 2 1 where
  LX := ⟨[5], rfl⟩
  LZ := ⟨[3], rfl⟩
  selX := [0, 1]
  RX := ⟨[1, 4], rfl⟩
  selZ := [0]
  RZ := ⟨[1], rfl⟩
  vX := 5
  vZ := 3

theorem check_eq : PackedCSS.check HX HZ 2 2 cert = true := by decide +kernel

/-- The `[[4, 1, 2]]` code with the stabilizer generators of Leung, Nielsen, Chuang and Yamamoto,
arXiv:quant-ph/9704002, as listed by the Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/css_4_1_2> -/
def code : CSSCode (Fin 4) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `1` logical qubit. -/
theorem numLogical_code : code.toStabCode.numLogical = 1 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `2`. -/
theorem xDistance_code : code.xDistance = 2 :=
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
    (PX := (⟨[3, 12], rfl⟩ : PMat 2 4))
    (PZ := (⟨[3, 5, 9], rfl⟩ : PMat 3 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    distance_code

end LNCY412

/-! ### The `[[4, 1, 2]]` code `stab_4_1_2` -/

namespace TwistDefect412

open PackedStab.Letter in
/-- The 3 stabilizer generators, from Bombin, arXiv:quant-ph/0512170 (twist-defect surface code);
tableau of arXiv:2406.09951. -/
def gens : List PackedStab.Row := List.map PackedStab.rowOf [
  [X, I, X, X],
  [Y, Y, I, Y],
  [Z, Z, Z, I]]

open PackedStab.Letter in
/-- The certificate: logical operators, the dual family, a logical operator of minimum
weight. -/
def cert : PackedStab.Cert where
  logs := List.map PackedStab.rowOf [
    [X, X, I, I],
    [X, Z, X, I]]
  dest :=
    [(3, 3), (5, 0), (4, 0), (5, 2), (3, 0)]
  upper := PackedStab.rowOf [X, X, I, I]

theorem check_eq : PackedStab.check 4 gens 1 2 true cert = true := by
  decide +kernel

/-- The `[[4, 1, 2]]` code with the stabilizer generators of Bombin, arXiv:quant-ph/0512170
(twist-defect surface code); tableau of arXiv:2406.09951, as listed by the Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_4_1_2> -/
def code : StabCode (Fin 4) :=
  PackedStab.code 4 gens (PackedStab.isValid_of_check check_eq)

/-- The code encodes `1` logical qubit. -/
theorem numLogical_code : code.numLogical = 1 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).1

/-- The code has distance `2`. -/
theorem distance_code : code.distance = 2 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).2

/-- The code is pure, hence not degenerate. -/
theorem not_isDegenerate : ¬ code.IsDegenerate :=
  PackedStab.not_isDegenerate_of_check check_eq _

/-- The stabilizer group is not CSS. -/
theorem not_isCSS : ¬ code.IsCSS :=
  PackedStab.not_isCSS_of_check _ (U := gens ++ cert.logs) (by decide +kernel)
    (by decide +kernel)

end TwistDefect412

/-! ### The `[[5, 1, 2]]` code `stab_5_1_2` -/

namespace RotatedSurface512

/-- The `X`-type checks, from the rotated surface code of arXiv:2406.09951 and arXiv:2112.01446. -/
def HX : PMat 2 5 :=
  ⟨[14, 25], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 2 5 :=
  ⟨[11, 28], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 5 1 2 2 where
  LX := ⟨[3], rfl⟩
  LZ := ⟨[6], rfl⟩
  selX := [0, 1]
  RX := ⟨[2, 1], rfl⟩
  selZ := [0, 1]
  RZ := ⟨[1, 4], rfl⟩
  vX := 3
  vZ := 17

theorem check_eq : PackedCSS.check HX HZ 2 2 cert = true := by decide +kernel

/-- The `[[5, 1, 2]]` code with the stabilizer generators of the rotated surface code of
arXiv:2406.09951 and arXiv:2112.01446, as listed by the Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_5_1_2> -/
def code : CSSCode (Fin 5) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `1` logical qubit. -/
theorem numLogical_code : code.toStabCode.numLogical = 1 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `2`. -/
theorem xDistance_code : code.xDistance = 2 :=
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
    (PX := (⟨[6, 11, 17], rfl⟩ : PMat 3 5))
    (PZ := (⟨[3, 13, 20], rfl⟩ : PMat 3 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    distance_code

end RotatedSurface512

/-! ### The `[[6, 1, 2]]` code `css_6_1_2` -/

namespace SemiSelfDual612

/-- The `X`-type checks, from arXiv:2507.10519. -/
def HX : PMat 2 6 :=
  ⟨[29, 46], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 3 6 :=
  ⟨[37, 22, 56], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 6 1 2 3 where
  LX := ⟨[7], rfl⟩
  LZ := ⟨[7], rfl⟩
  selX := [0, 1]
  RX := ⟨[1, 2], rfl⟩
  selZ := [0, 1, 2]
  RZ := ⟨[1, 2, 8], rfl⟩
  vX := 7
  vZ := 17

theorem check_eq : PackedCSS.check HX HZ 3 2 cert = true := by decide +kernel

/-- The `[[6, 1, 2]]` code with the stabilizer generators of arXiv:2507.10519, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/css_6_1_2> -/
def code : CSSCode (Fin 6) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `1` logical qubit. -/
theorem numLogical_code : code.toStabCode.numLogical = 1 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `3`. -/
theorem xDistance_code : code.xDistance = 3 :=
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
    (PX := (⟨[7, 11, 17, 34], rfl⟩ : PMat 4 6))
    (PZ := (⟨[7, 26, 41], rfl⟩ : PMat 3 6))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    distance_code

end SemiSelfDual612

/-! ### The `[[6, 1, 3]]` code `stab_6_1_3` -/

namespace SixQubit613

open PackedStab.Letter in
/-- The 5 stabilizer generators, from Calderbank, Rains, Shor and Sloane, arXiv:quant-ph/9608006. -/
def gens : List PackedStab.Row := List.map PackedStab.rowOf [
  [X, I, I, I, I, Z],
  [I, X, X, Z, Z, I],
  [I, Y, I, Y, Z, Z],
  [I, X, Z, I, X, Z],
  [Z, Y, Z, Z, I, Y]]

open PackedStab.Letter in
/-- The certificate: logical operators, the dual family, a logical operator of minimum
weight. -/
def cert : PackedStab.Cert where
  logs := List.map PackedStab.rowOf [
    [X, I, I, X, X, I],
    [Y, X, X, I, I, X]]
  dest :=
    [(62, 0), (10, 0), (26, 0), (28, 0), (24, 0), (39, 1), (25, 0)]
  upper := PackedStab.rowOf [X, Y, Y, I, I, I]

theorem check_eq : PackedStab.check 6 gens 1 3 false cert = true := by
  decide +kernel

/-- The `[[6, 1, 3]]` code with the stabilizer generators of Calderbank, Rains, Shor and Sloane,
arXiv:quant-ph/9608006, as listed by the Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_6_1_3> -/
def code : StabCode (Fin 6) :=
  PackedStab.code 6 gens (PackedStab.isValid_of_check check_eq)

/-- The code encodes `1` logical qubit. -/
theorem numLogical_code : code.numLogical = 1 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).1

/-- The code has distance `3`. -/
theorem distance_code : code.distance = 3 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).2

/-- The code is degenerate: it has a stabilizer element of weight 2. -/
theorem isDegenerate : code.IsDegenerate :=
  PackedStab.isDegenerate_of_check check_eq _
    (v := (1, 32)) (by decide +kernel)

/-- The stabilizer group is not CSS. -/
theorem not_isCSS : ¬ code.IsCSS :=
  PackedStab.not_isCSS_of_check _ (U := gens ++ cert.logs) (by decide +kernel)
    (by decide +kernel)

end SixQubit613

/-! ### The `[[7, 1, 3]]` code `bare_7_1_3` -/

namespace Bare713

open PackedStab.Letter in
/-- The 6 stabilizer generators, from Li, Miller, Chamberland and Brown (bare ancilla code),
arXiv:1702.01155. -/
def gens : List PackedStab.Row := List.map PackedStab.rowOf [
  [X, I, I, I, Z, I, I],
  [I, X, I, I, Z, I, I],
  [I, I, X, I, I, Z, I],
  [I, I, I, X, I, I, Z],
  [I, I, Z, Z, I, Y, Y],
  [Z, Z, Z, I, X, X, Z]]

open PackedStab.Letter in
/-- The certificate: logical operators, the dual family, a logical operator of minimum
weight. -/
def cert : PackedStab.Cert where
  logs := List.map PackedStab.rowOf [
    [X, I, X, X, I, I, I],
    [Z, Z, I, I, X, I, I]]
  dest :=
    [(16, 2), (0, 2), (40, 0), (68, 0), (8, 0), (12, 0), (16, 3), (13, 0)]
  upper := PackedStab.rowOf [Z, Z, I, I, X, I, I]

theorem check_eq : PackedStab.check 7 gens 1 3 false cert = true := by
  decide +kernel

/-- The `[[7, 1, 3]]` code with the stabilizer generators of Li, Miller, Chamberland and Brown
(bare ancilla code), arXiv:1702.01155, as listed by the Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/bare_7_1_3> -/
def code : StabCode (Fin 7) :=
  PackedStab.code 7 gens (PackedStab.isValid_of_check check_eq)

/-- The code encodes `1` logical qubit. -/
theorem numLogical_code : code.numLogical = 1 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).1

/-- The code has distance `3`. -/
theorem distance_code : code.distance = 3 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).2

/-- The code is degenerate: it has a stabilizer element of weight 2. -/
theorem isDegenerate : code.IsDegenerate :=
  PackedStab.isDegenerate_of_check check_eq _
    (v := (3, 0)) (by decide +kernel)

/-- The stabilizer group is not CSS. -/
theorem not_isCSS : ¬ code.IsCSS :=
  PackedStab.not_isCSS_of_check _ (U := gens ++ cert.logs) (by decide +kernel)
    (by decide +kernel)

end Bare713

/-! ### The `[[7, 2, 2]]` code `hgp_7_2_2` -/

namespace HGPPhantom722

/-- The `X`-type checks, from arXiv:2601.20927. -/
def HX : PMat 2 7 :=
  ⟨[78, 113], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 3 7 :=
  ⟨[67, 84, 104], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 7 2 2 3 where
  LX := ⟨[3, 20], rfl⟩
  LZ := ⟨[10, 12], rfl⟩
  selX := [0, 1]
  RX := ⟨[2, 1], rfl⟩
  selZ := [0, 1, 2]
  RZ := ⟨[1, 4, 8], rfl⟩
  vX := 3
  vZ := 17

theorem check_eq : PackedCSS.check HX HZ 2 2 cert = true := by decide +kernel

/-- The `[[7, 2, 2]]` code with the stabilizer generators of arXiv:2601.20927, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/hgp_7_2_2> -/
def code : CSSCode (Fin 7) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `2` logical qubits. -/
theorem numLogical_code : code.toStabCode.numLogical = 2 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `2`. -/
theorem xDistance_code : code.xDistance = 2 :=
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
    (PX := (⟨[6, 10, 17, 33, 67], rfl⟩ : PMat 5 7))
    (PZ := (⟨[3, 20, 40, 77], rfl⟩ : PMat 4 7))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    distance_code

end HGPPhantom722

/-! ### The `[[7, 2, 2]]` code `qetc_7_2` -/

namespace QETC722

open PackedStab.Letter in
/-- The 5 stabilizer generators, from arXiv:2310.10278. -/
def gens : List PackedStab.Row := List.map PackedStab.rowOf [
  [X, X, Y, Y, Z, I, Z],
  [I, Z, X, Y, Y, X, Y],
  [I, I, I, I, I, Z, Z],
  [Z, Z, I, I, Z, I, Z],
  [Z, Z, Z, Z, I, I, I]]

open PackedStab.Letter in
/-- The certificate: logical operators, the dual family, a logical operator of minimum
weight. -/
def cert : PackedStab.Cert where
  logs := List.map PackedStab.rowOf [
    [I, X, X, I, X, I, I],
    [I, I, I, I, X, X, X],
    [Z, Z, I, I, I, I, I],
    [Y, Y, I, I, Z, I, I]]
  dest :=
    [(112, 1), (3, 0), (32, 0), (19, 1), (116, 1), (0, 3), (3, 19), (22, 0), (112, 0)]
  upper := PackedStab.rowOf [Z, Z, I, I, I, I, I]

theorem check_eq : PackedStab.check 7 gens 2 2 true cert = true := by
  decide +kernel

/-- The `[[7, 2, 2]]` code with the stabilizer generators of arXiv:2310.10278, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/qetc_7_2> -/
def code : StabCode (Fin 7) :=
  PackedStab.code 7 gens (PackedStab.isValid_of_check check_eq)

/-- The code encodes `2` logical qubits. -/
theorem numLogical_code : code.numLogical = 2 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).1

/-- The code has distance `2`. -/
theorem distance_code : code.distance = 2 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).2

/-- The code is pure, hence not degenerate. -/
theorem not_isDegenerate : ¬ code.IsDegenerate :=
  PackedStab.not_isDegenerate_of_check check_eq _

/-- The stabilizer group is not CSS. -/
theorem not_isCSS : ¬ code.IsCSS :=
  PackedStab.not_isCSS_of_check _ (U := gens ++ cert.logs) (by decide +kernel)
    (by decide +kernel)

end QETC722

/-! ### The `[[7, 1, 3]]` code `twist_defect_7_1_3` -/

namespace TwistDefect713

open PackedStab.Letter in
/-- The 6 stabilizer generators, from Yoder and Kim, arXiv:1612.04795. -/
def gens : List PackedStab.Row := List.map PackedStab.rowOf [
  [X, I, I, I, I, I, Z],
  [I, X, I, I, I, Z, I],
  [I, I, X, I, Z, I, I],
  [I, I, Z, X, X, Z, I],
  [I, Z, I, Y, I, Y, Z],
  [Z, I, I, Z, Z, I, X]]

open PackedStab.Letter in
/-- The certificate: logical operators, the dual family, a logical operator of minimum
weight. -/
def cert : PackedStab.Cert where
  logs := List.map PackedStab.rowOf [
    [X, X, I, X, I, I, I],
    [Z, X, I, I, I, I, X]]
  dest :=
    [(66, 0), (38, 0), (26, 0), (4, 0), (2, 0), (10, 0), (66, 1), (11, 0)]
  upper := PackedStab.rowOf [X, X, I, X, I, I, I]

theorem check_eq : PackedStab.check 7 gens 1 3 false cert = true := by
  decide +kernel

/-- The `[[7, 1, 3]]` code with the stabilizer generators of Yoder and Kim, arXiv:1612.04795, as
listed by the Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/twist_defect_7_1_3> -/
def code : StabCode (Fin 7) :=
  PackedStab.code 7 gens (PackedStab.isValid_of_check check_eq)

/-- The code encodes `1` logical qubit. -/
theorem numLogical_code : code.numLogical = 1 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).1

/-- The code has distance `3`. -/
theorem distance_code : code.distance = 3 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).2

/-- The code is degenerate: it has a stabilizer element of weight 2. -/
theorem isDegenerate : code.IsDegenerate :=
  PackedStab.isDegenerate_of_check check_eq _
    (v := (1, 64)) (by decide +kernel)

/-- The stabilizer group is not CSS. -/
theorem not_isCSS : ¬ code.IsCSS :=
  PackedStab.not_isCSS_of_check _ (U := gens ++ cert.logs) (by decide +kernel)
    (by decide +kernel)

end TwistDefect713

/-! ### The `[[7, 1, 3]]` code `xzzx_7_1_3` -/

namespace XZZXCyclic713

open PackedStab.Letter in
/-- The 6 stabilizer generators, from arXiv:1703.08179. -/
def gens : List PackedStab.Row := List.map PackedStab.rowOf [
  [X, Z, I, Z, X, I, I],
  [I, X, Z, I, Z, X, I],
  [I, I, X, Z, I, Z, X],
  [X, I, I, X, Z, I, Z],
  [Z, X, I, I, X, Z, I],
  [I, Z, X, I, I, X, Z]]

open PackedStab.Letter in
/-- The certificate: logical operators, the dual family, a logical operator of minimum
weight. -/
def cert : PackedStab.Cert where
  logs := List.map PackedStab.rowOf [
    [X, X, X, X, X, X, X],
    [Y, I, X, X, X, X, I]]
  dest :=
    [(86, 0), (4, 0), (94, 0), (20, 0), (126, 0), (84, 0), (61, 1), (127, 0)]
  upper := PackedStab.rowOf [X, Z, X, I, I, I, I]

theorem check_eq : PackedStab.check 7 gens 1 3 true cert = true := by
  decide +kernel

/-- The `[[7, 1, 3]]` code with the stabilizer generators of arXiv:1703.08179, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/xzzx_7_1_3> -/
def code : StabCode (Fin 7) :=
  PackedStab.code 7 gens (PackedStab.isValid_of_check check_eq)

/-- The code encodes `1` logical qubit. -/
theorem numLogical_code : code.numLogical = 1 :=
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

end XZZXCyclic713

/-! ### The `[[8, 3, 2]]` code `cubic_surface` -/

namespace CubeSurface832

open PackedStab.Letter in
/-- The 5 stabilizer generators, from the surface code on the cube, arXiv:2010.06628 and
arXiv:1004.1838. -/
def gens : List PackedStab.Row := List.map PackedStab.rowOf [
  [I, Y, Y, I, Z, I, Z, I],
  [X, I, Z, Z, X, I, I, I],
  [I, X, I, X, Y, Y, I, I],
  [I, Z, I, I, I, Z, X, Z],
  [Z, I, I, Y, I, X, I, Y]]

open PackedStab.Letter in
/-- The certificate: logical operators, the dual family, a logical operator of minimum
weight. -/
def cert : PackedStab.Cert where
  logs := List.map PackedStab.rowOf [
    [I, X, I, I, X, X, I, I],
    [X, I, X, X, I, I, X, I],
    [I, I, X, X, X, X, I, X],
    [I, Z, I, I, X, I, I, I],
    [Y, I, I, X, I, I, I, I],
    [Y, I, Z, X, I, I, X, I]]
  dest :=
    [(64, 0), (248, 0), (80, 0), (112, 0), (240, 0), (16, 2), (9, 1), (73, 5), (50, 0), (77, 0),
     (188, 0)]
  upper := PackedStab.rowOf [Z, I, Y, I, I, I, I, I]

theorem check_eq : PackedStab.check 8 gens 3 2 true cert = true := by
  decide +kernel

/-- The `[[8, 3, 2]]` code with the stabilizer generators of the surface code on the cube,
arXiv:2010.06628 and arXiv:1004.1838, as listed by the Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/cubic_surface> -/
def code : StabCode (Fin 8) :=
  PackedStab.code 8 gens (PackedStab.isValid_of_check check_eq)

/-- The code encodes `3` logical qubits. -/
theorem numLogical_code : code.numLogical = 3 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).1

/-- The code has distance `2`. -/
theorem distance_code : code.distance = 2 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).2

/-- The code is pure, hence not degenerate. -/
theorem not_isDegenerate : ¬ code.IsDegenerate :=
  PackedStab.not_isDegenerate_of_check check_eq _

/-- The stabilizer group is not CSS. -/
theorem not_isCSS : ¬ code.IsCSS :=
  PackedStab.not_isCSS_of_check _ (U := gens ++ cert.logs) (by decide +kernel)
    (by decide +kernel)

end CubeSurface832

/-! ### The `[[8, 1, 2]]` code `stab_8_1_2` -/

namespace ShenWangCao812

/-- The `X`-type checks, from Shen, Wang and Cao, arXiv:2310.19538. -/
def HX : PMat 3 8 :=
  ⟨[51, 60, 192], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 4 8 :=
  ⟨[233, 234, 12, 48], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 8 1 3 4 where
  LX := ⟨[67], rfl⟩
  LZ := ⟨[21], rfl⟩
  selX := [0, 1, 2]
  RX := ⟨[1, 4, 64], rfl⟩
  selZ := [0, 1, 2, 3]
  RZ := ⟨[1, 2, 4, 16], rfl⟩
  vX := 67
  vZ := 192

theorem check_eq : PackedCSS.check HX HZ 3 2 cert = true := by decide +kernel

/-- The `[[8, 1, 2]]` code with the stabilizer generators of Shen, Wang and Cao, arXiv:2310.19538,
as listed by the Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_8_1_2> -/
def code : CSSCode (Fin 8) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `1` logical qubit. -/
theorem numLogical_code : code.toStabCode.numLogical = 1 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `3`. -/
theorem xDistance_code : code.xDistance = 3 :=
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
    (PX := (⟨[3, 12, 21, 37, 192], rfl⟩ : PMat 5 8))
    (PZ := (⟨[15, 51, 67, 131], rfl⟩ : PMat 4 8))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    distance_code

end ShenWangCao812

/-! ### The `[[8, 1, 3]]` code `stab_8_1_3` -/

namespace PermHadamard813

open PackedStab.Letter in
/-- The 7 stabilizer generators, from arXiv:2609.19250: the first six cyclic shifts of IIXXIYXZ and
X on all eight qubits (taken here with sign +1). -/
def gens : List PackedStab.Row := List.map PackedStab.rowOf [
  [I, I, X, X, I, Y, X, Z],
  [Z, I, I, X, X, I, Y, X],
  [X, Z, I, I, X, X, I, Y],
  [Y, X, Z, I, I, X, X, I],
  [I, Y, X, Z, I, I, X, X],
  [X, I, Y, X, Z, I, I, X],
  [X, X, X, X, X, X, X, X]]

open PackedStab.Letter in
/-- The certificate: logical operators, the dual family, a logical operator of minimum
weight. -/
def cert : PackedStab.Cert where
  logs := List.map PackedStab.rowOf [
    [X, I, X, I, X, I, X, I],
    [Z, Y, I, I, X, I, I, I]]
  dest :=
    [(32, 0), (64, 0), (95, 0), (20, 0), (8, 0), (16, 0), (73, 2), (18, 3), (85, 0)]
  upper := PackedStab.rowOf [X, Y, I, I, Z, I, I, I]

theorem check_eq : PackedStab.check 8 gens 1 3 false cert = true := by
  decide +kernel

/-- The `[[8, 1, 3]]` code with the stabilizer generators of arXiv:2609.19250: the first six cyclic
shifts of IIXXIYXZ and X on all eight qubits (taken here with sign +1), as listed by the Error
Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_8_1_3> -/
def code : StabCode (Fin 8) :=
  PackedStab.code 8 gens (PackedStab.isValid_of_check check_eq)

/-- The code encodes `1` logical qubit. -/
theorem numLogical_code : code.numLogical = 1 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).1

/-- The code has distance `3`. -/
theorem distance_code : code.distance = 3 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).2

/-- The code is degenerate: it has a stabilizer element of weight 2. -/
theorem isDegenerate : code.IsDegenerate :=
  PackedStab.isDegenerate_of_check check_eq _
    (v := (17, 17)) (by decide +kernel)

/-- The stabilizer group is not CSS. -/
theorem not_isCSS : ¬ code.IsCSS :=
  PackedStab.not_isCSS_of_check _ (U := gens ++ cert.logs) (by decide +kernel)
    (by decide +kernel)

end PermHadamard813

/-! ### The `[[8, 2, 2]]` code `stab_8_2_2` -/

namespace ProjPlaneColor822

/-- The `X`-type checks, from arXiv:1906.11394. -/
def HX : PMat 3 8 :=
  ⟨[15, 51, 195], rfl⟩

/-- The `Z`-type checks. -/
def HZ : PMat 3 8 :=
  ⟨[15, 51, 195], rfl⟩

theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel

/-- The certificate: a logical frame, rank certificates, and logical operators of minimum
weight. -/
def cert : PackedCSS.Cert 8 2 3 3 where
  LX := ⟨[3, 85], rfl⟩
  LZ := ⟨[85, 3], rfl⟩
  selX := [0, 1, 2]
  RX := ⟨[4, 16, 21], rfl⟩
  selZ := [0, 1, 2]
  RZ := ⟨[4, 16, 21], rfl⟩
  vX := 3
  vZ := 3

theorem check_eq : PackedCSS.check HX HZ 2 2 cert = true := by decide +kernel

/-- The `[[8, 2, 2]]` code with the stabilizer generators of arXiv:1906.11394, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_8_2_2> -/
def code : CSSCode (Fin 8) := PackedCSS.code HX HZ checkCSS_eq

/-- The code encodes `2` logical qubits. -/
theorem numLogical_code : code.toStabCode.numLogical = 2 :=
  (PackedCSS.params check_eq checkCSS_eq).1

/-- The `X`-distance is `2`. -/
theorem xDistance_code : code.xDistance = 2 :=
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
    (PX := (⟨[3, 12, 48, 85, 149], rfl⟩ : PMat 5 8))
    (PZ := (⟨[3, 12, 48, 85, 149], rfl⟩ : PMat 5 8))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    distance_code

end ProjPlaneColor822

/-! ### The `[[8, 2, 3]]` code `stab_8_2_3` -/

namespace Hermitian823

open PackedStab.Letter in
/-- The 6 stabilizer generators, from arXiv:2008.05051. -/
def gens : List PackedStab.Row := List.map PackedStab.rowOf [
  [X, X, X, X, I, I, I, I],
  [Z, Z, Z, Z, I, I, I, I],
  [I, I, I, I, X, X, X, X],
  [I, I, I, I, Z, Z, Z, Z],
  [I, X, Y, Z, I, X, Y, Z],
  [I, Z, X, Y, I, Z, X, Y]]

open PackedStab.Letter in
/-- The certificate: logical operators, the dual family, a logical operator of minimum
weight. -/
def cert : PackedStab.Cert where
  logs := List.map PackedStab.rowOf [
    [X, X, I, I, X, X, I, I],
    [X, I, X, I, X, I, X, I],
    [Z, X, Y, I, I, I, I, I],
    [Z, Y, X, I, X, X, I, I]]
  dest :=
    [(48, 7), (103, 0), (101, 22), (16, 0), (80, 0), (48, 0), (6, 5), (54, 3), (51, 0), (85, 0)]
  upper := PackedStab.rowOf [X, Y, Z, I, I, I, I, I]

theorem check_eq : PackedStab.check 8 gens 2 3 true cert = true := by
  decide +kernel

/-- The `[[8, 2, 3]]` code with the stabilizer generators of arXiv:2008.05051, as listed by the
Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_8_2_3> -/
def code : StabCode (Fin 8) :=
  PackedStab.code 8 gens (PackedStab.isValid_of_check check_eq)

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

end Hermitian823

/-! ### The `[[8, 3, 3]]` code `stab_8_3_3` -/

namespace Gottesman833

open PackedStab.Letter in
/-- The 5 stabilizer generators, from Gottesman, arXiv:quant-ph/9604038. -/
def gens : List PackedStab.Row := List.map PackedStab.rowOf [
  [X, Y, Y, X, Z, I, I, Z],
  [Z, X, I, Z, X, I, Z, Z],
  [X, Z, Z, I, I, X, Z, Z],
  [Y, I, Y, Z, I, Z, X, Z],
  [Y, Z, X, I, Z, Z, I, Y]]

open PackedStab.Letter in
/-- The certificate: logical operators, the dual family, a logical operator of minimum
weight. -/
def cert : PackedStab.Cert where
  logs := List.map PackedStab.rowOf [
    [I, X, X, I, I, X, I, I],
    [X, I, X, I, X, I, X, I],
    [I, I, X, X, I, X, I, X],
    [I, Y, X, X, X, I, I, I],
    [Y, I, X, X, I, I, I, I],
    [Z, Z, Y, X, I, I, I, I]]
  dest :=
    [(224, 0), (216, 0), (152, 0), (208, 0), (240, 0), (30, 2), (13, 1), (12, 7), (38, 0),
     (85, 0), (172, 0)]
  upper := PackedStab.rowOf [X, Z, Z, I, I, I, I, I]

theorem check_eq : PackedStab.check 8 gens 3 3 true cert = true := by
  decide +kernel

/-- The `[[8, 3, 3]]` code with the stabilizer generators of Gottesman, arXiv:quant-ph/9604038, as
listed by the Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_8_3_3> -/
def code : StabCode (Fin 8) :=
  PackedStab.code 8 gens (PackedStab.isValid_of_check check_eq)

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

end Gottesman833

end Zoo
