/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Zoo.PackedCSS

/-!
# Small qubit stabilizer codes of distance five

The `[[11, 1, 5]]` dodecacode and the two `[[13, 1, 5]]` cyclic codes of the Error Correction
Zoo. Their distance is certified by enumerating every Pauli operator of weight at most four.

Each code is given by explicit stabilizer generators and its parameters are proved by one
`decide +kernel` on a certificate: codes whose generators are `X`-type or `Z`-type go through
`PackedCSS.check`, the others through `PackedStab.check`. Where the generators are taken from
a tableau of the Error Correction Zoo, the docstring of the code names the paper the tableau
comes from; where the Zoo describes the generators in words, the docstring states them.

## Main definitions

* `Zoo.Dodecacode1115.code`: `[[11, 1, 5]]`, Zoo `stab_11_1_5`.
* `Zoo.QuantumQR1315.code`: `[[13, 1, 5]]`, Zoo `quad_residue_13_1_5`.
* `Zoo.TwistedToric1315.code`: `[[13, 1, 5]]`, Zoo `stab_13_1_5`.
-/

open FTQCLean.Cert

namespace Zoo

/-! ### The `[[11, 1, 5]]` code `stab_11_1_5` -/

namespace Dodecacode1115

open PackedStab.Letter in
/-- The 10 stabilizer generators, from Calderbank, Rains, Shor and Sloane, arXiv:quant-ph/9608006.
-/
def gens : List PackedStab.Row := List.map PackedStab.rowOf [
  [X, I, I, I, I, Z, Z, Z, I, X, X],
  [I, X, I, I, I, Z, Z, Y, Z, I, Y],
  [I, I, X, I, I, Z, Z, X, X, Z, I],
  [I, I, I, X, I, Z, Y, I, X, X, Y],
  [I, I, I, I, X, Z, X, I, Z, Z, X],
  [I, I, Z, I, I, X, Y, I, Y, Z, Z],
  [I, Z, Z, I, I, I, X, Z, I, X, Z],
  [I, Z, I, I, Z, I, Z, X, X, I, Z],
  [Z, Z, Z, I, Z, I, I, Z, X, Z, X],
  [I, Z, I, Z, I, I, Z, I, Z, X, X]]

open PackedStab.Letter in
/-- The certificate: logical operators, the dual family, a logical operator of minimum
weight. -/
def cert : PackedStab.Cert where
  logs := List.map PackedStab.rowOf [
    [I, I, I, I, I, I, X, X, X, X, X],
    [I, X, X, I, I, I, Y, X, I, X, I]]
  dest :=
    [(1578, 0), (1713, 0), (1464, 0), (677, 0), (1958, 0), (31, 0), (26, 0), (17, 0), (1, 0),
     (8, 0), (710, 64), (1984, 0)]
  upper := PackedStab.rowOf [Z, Y, Y, Z, I, I, X, I, I, I, I]

theorem check_eq : PackedStab.check 11 gens 1 5 true cert = true := by
  decide +kernel

/-- The `[[11, 1, 5]]` code with the stabilizer generators of Calderbank, Rains, Shor and Sloane,
arXiv:quant-ph/9608006, as listed by the Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_11_1_5> -/
def code : StabCode (Fin 11) :=
  PackedStab.code 11 gens (PackedStab.isValid_of_check check_eq)

/-- The code encodes `1` logical qubit. -/
theorem numLogical_code : code.numLogical = 1 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).1

/-- The code has distance `5`. -/
theorem distance_code : code.distance = 5 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).2

/-- The code is pure, hence not degenerate. -/
theorem not_isDegenerate : ¬ code.IsDegenerate :=
  PackedStab.not_isDegenerate_of_check check_eq _

/-- The stabilizer group is not CSS. -/
theorem not_isCSS : ¬ code.IsCSS :=
  PackedStab.not_isCSS_of_check _ (U := gens ++ cert.logs) (by decide +kernel)
    (by decide +kernel)

end Dodecacode1115

/-! ### The `[[13, 1, 5]]` code `quad_residue_13_1_5` -/

namespace QuantumQR1315

open PackedStab.Letter in
/-- The 12 stabilizer generators, from the twelve cyclic shifts of XXZZIZIIIZIZZ, Calderbank,
Rains, Shor and Sloane, arXiv:quant-ph/9704019. -/
def gens : List PackedStab.Row := List.map PackedStab.rowOf [
  [X, X, Z, Z, I, Z, I, I, I, Z, I, Z, Z],
  [Z, X, X, Z, Z, I, Z, I, I, I, Z, I, Z],
  [Z, Z, X, X, Z, Z, I, Z, I, I, I, Z, I],
  [I, Z, Z, X, X, Z, Z, I, Z, I, I, I, Z],
  [Z, I, Z, Z, X, X, Z, Z, I, Z, I, I, I],
  [I, Z, I, Z, Z, X, X, Z, Z, I, Z, I, I],
  [I, I, Z, I, Z, Z, X, X, Z, Z, I, Z, I],
  [I, I, I, Z, I, Z, Z, X, X, Z, Z, I, Z],
  [Z, I, I, I, Z, I, Z, Z, X, X, Z, Z, I],
  [I, Z, I, I, I, Z, I, Z, Z, X, X, Z, Z],
  [Z, I, Z, I, I, I, Z, I, Z, Z, X, X, Z],
  [Z, Z, I, Z, I, I, I, Z, I, Z, Z, X, X]]

open PackedStab.Letter in
/-- The certificate: logical operators, the dual family, a logical operator of minimum
weight. -/
def cert : PackedStab.Cert where
  logs := List.map PackedStab.rowOf [
    [X, X, X, X, X, X, X, X, X, X, X, X, X],
    [Y, I, X, I, I, X, X, X, X, I, I, X, I]]
  dest :=
    [(5658, 0), (1488, 0), (7610, 0), (4752, 0), (3268, 0), (3986, 0), (2366, 0), (1126, 0),
     (7894, 0), (5192, 0), (372, 0), (5362, 0), (2533, 1), (8191, 0)]
  upper := PackedStab.rowOf [X, Y, X, I, I, I, Z, I, I, Z, I, I, I]

theorem check_eq : PackedStab.check 13 gens 1 5 true cert = true := by
  decide +kernel

/-- The `[[13, 1, 5]]` code with the stabilizer generators of the twelve cyclic shifts of
XXZZIZIIIZIZZ, Calderbank, Rains, Shor and Sloane, arXiv:quant-ph/9704019, as listed by the Error
Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quad_residue_13_1_5> -/
def code : StabCode (Fin 13) :=
  PackedStab.code 13 gens (PackedStab.isValid_of_check check_eq)

/-- The code encodes `1` logical qubit. -/
theorem numLogical_code : code.numLogical = 1 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).1

/-- The code has distance `5`. -/
theorem distance_code : code.distance = 5 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).2

/-- The code is pure, hence not degenerate. -/
theorem not_isDegenerate : ¬ code.IsDegenerate :=
  PackedStab.not_isDegenerate_of_check check_eq _

/-- The stabilizer group is not CSS. -/
theorem not_isCSS : ¬ code.IsCSS :=
  PackedStab.not_isCSS_of_check _ (U := gens ++ cert.logs) (by decide +kernel)
    (by decide +kernel)

end QuantumQR1315

/-! ### The `[[13, 1, 5]]` code `stab_13_1_5` -/

namespace TwistedToric1315

open PackedStab.Letter in
/-- The 12 stabilizer generators, from the twelve cyclic shifts of XIZZIXIIIIIII, Kovalev and
Pryadko, arXiv:1108.5490. -/
def gens : List PackedStab.Row := List.map PackedStab.rowOf [
  [X, I, Z, Z, I, X, I, I, I, I, I, I, I],
  [I, X, I, Z, Z, I, X, I, I, I, I, I, I],
  [I, I, X, I, Z, Z, I, X, I, I, I, I, I],
  [I, I, I, X, I, Z, Z, I, X, I, I, I, I],
  [I, I, I, I, X, I, Z, Z, I, X, I, I, I],
  [I, I, I, I, I, X, I, Z, Z, I, X, I, I],
  [I, I, I, I, I, I, X, I, Z, Z, I, X, I],
  [I, I, I, I, I, I, I, X, I, Z, Z, I, X],
  [X, I, I, I, I, I, I, I, X, I, Z, Z, I],
  [I, X, I, I, I, I, I, I, I, X, I, Z, Z],
  [Z, I, X, I, I, I, I, I, I, I, X, I, Z],
  [Z, Z, I, X, I, I, I, I, I, I, I, X, I]]

open PackedStab.Letter in
/-- The certificate: logical operators, the dual family, a logical operator of minimum
weight. -/
def cert : PackedStab.Cert where
  logs := List.map PackedStab.rowOf [
    [X, X, X, X, X, X, X, X, X, X, X, X, X],
    [Z, I, I, X, X, X, X, X, X, X, X, I, I]]
  dest :=
    [(4, 0), (12, 0), (28, 0), (60, 0), (124, 0), (252, 0), (508, 0), (1020, 0), (2044, 0),
     (4092, 0), (8188, 0), (2, 0), (2040, 1), (8191, 0)]
  upper := PackedStab.rowOf [X, X, Y, X, X, I, I, I, I, I, I, I, I]

theorem check_eq : PackedStab.check 13 gens 1 5 false cert = true := by
  decide +kernel

/-- The `[[13, 1, 5]]` code with the stabilizer generators of the twelve cyclic shifts of
XIZZIXIIIIIII, Kovalev and Pryadko, arXiv:1108.5490, as listed by the Error Correction Zoo.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_13_1_5> -/
def code : StabCode (Fin 13) :=
  PackedStab.code 13 gens (PackedStab.isValid_of_check check_eq)

/-- The code encodes `1` logical qubit. -/
theorem numLogical_code : code.numLogical = 1 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).1

/-- The code has distance `5`. -/
theorem distance_code : code.distance = 5 :=
  (PackedStab.numLogical_eq_and_distance_eq check_eq _).2

/-- The code is degenerate: it has a stabilizer element of weight 4. -/
theorem isDegenerate : code.IsDegenerate :=
  PackedStab.isDegenerate_of_check check_eq _
    (v := (2056, 3)) (by decide +kernel)

/-- The stabilizer group is not CSS. -/
theorem not_isCSS : ¬ code.IsCSS :=
  PackedStab.not_isCSS_of_check _ (U := gens ++ cert.logs) (by decide +kernel)
    (by decide +kernel)

end TwistedToric1315

end Zoo
