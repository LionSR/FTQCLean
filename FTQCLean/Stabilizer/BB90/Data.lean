/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BivariateBicycle
import FTQCLean.Stabilizer.ClusterSearch

/-!
# The search for the `[[90, 8, 10]]` bivariate bicycle code: data

The bivariate bicycle code with `ℓ = 15`, `m = 3`, `A = x⁹ + y + y²` and `B = 1 + x² + x⁷` (Bravyi
et al., Nature 2024, Table 1). This file numbers the qubits in the order of the search, from the
origin with the two qubits of each group element in turn, and the `Z`-checks in the opposite order,
so that the search follows the flipped check nearest the origin. The matrix of the search has the
`Z`-checks as its first 45 rows and 8 `Z`-logical operators as its other rows, dual to the
`X`-logical operators `xMask`. The search `ClusterSearch.grow` runs from the two qubits of the
origin; its open nodes 2 levels down are `frontier`, checked in `FTQCLean.Stabilizer.BB90.Search0`.
-/

open Matrix

namespace BB90

/-- Support of `A = x⁹ + y + y²` in `ZMod 15 × ZMod 3`. -/
def A : Finset (ZMod 15 × ZMod 3) :=
  {(9, 0), (0, 1), (0, 2)}

/-- Support of `B = 1 + x² + x⁷` in `ZMod 15 × ZMod 3`. -/
def B : Finset (ZMod 15 × ZMod 3) :=
  {(0, 0), (2, 0), (7, 0)}

/-- The position of the group elements in the order of the search. -/
def diagIndex : Fin 45 → Fin 45 :=
  ![0, 5, 15, 1, 7, 18, 2, 9, 21, 3, 11, 24, 4, 13, 27, 6, 16, 30, 8, 19, 32, 10, 22, 34, 12, 25,
    36, 14, 28, 38, 17, 31, 40, 20, 33, 41, 23, 35, 42, 26, 37, 43, 29, 39, 44]

/-- The group elements in the order of the search. -/
def diagOrder : Fin 45 → Fin 45 :=
  ![0, 3, 6, 9, 12, 1, 15, 4, 18, 7, 21, 10, 24, 13, 27, 2, 16, 30, 5, 19, 33, 8, 22, 36, 11, 25,
    39, 14, 28, 42, 17, 31, 20, 34, 23, 37, 26, 40, 29, 43, 32, 35, 38, 41, 44]

/-- The group elements numbered in the order of the search. -/
def diagPerm : Fin 45 ≃ Fin 45 where
  toFun := diagIndex
  invFun := diagOrder
  left_inv := by
    unfold Function.LeftInverse
    decide +kernel
  right_inv := by
    unfold Function.RightInverse Function.LeftInverse
    decide +kernel

/-- The two qubits of each group element in turn. -/
def interleave : Fin 90 ≃ Fin 90 where
  toFun i := ⟨if i.val < 45 then 2 * i.val else 2 * (i.val - 45) + 1, by split_ifs <;> omega⟩
  invFun j := ⟨if j.val % 2 = 0 then j.val / 2 else 45 + j.val / 2, by split_ifs <;> omega⟩
  left_inv i := by
    ext
    dsimp only
    split_ifs <;> omega
  right_inv j := by
    ext
    dsimp only
    split_ifs <;> omega

/-- The qubits numbered in the order of the search. -/
def qubitEquiv : ((ZMod 15 × ZMod 3) ⊕ (ZMod 15 × ZMod 3)) ≃ Fin 90 :=
  ((Equiv.sumCongr ((gridEquiv 15 3).trans diagPerm) ((gridEquiv 15 3).trans diagPerm)).trans
    finSumFinEquiv).trans interleave

/-- The `Z`-checks in the opposite order of the search. -/
def checkEquiv : Fin 45 ≃ ZMod 15 × ZMod 3 :=
  Fin.revPerm.trans (diagPerm.symm.trans (gridEquiv 15 3).symm)

/-- `8` `Z`-logical operators, as bit masks of the qubits. -/
def zMask : Fin 8 → ℕ :=
  ![51001785370216554899177750, 1152442571024849318258409586, 1221860559774306448164520297,
    837615985438414283103797608, 427959680628509652144881745, 567205758859064152227315753,
    871597916810030274150662218, 94784374288978381413286250]

/-- The matrix of the search: the `Z`-checks, then the `Z`-logical operators. -/
def matrix : Matrix (Fin (45 + 8)) (Fin 90) F2 :=
  Matrix.of fun r q => Fin.addCases (fun j => bbHZ 15 3 A B (checkEquiv j) (qubitEquiv.symm q))
    (fun j => if (zMask j).testBit q then 1 else 0) r

theorem matrix_castAdd (j : Fin 45) (q : Fin 90) :
    matrix (Fin.castAdd 8 j) q = bbHZ 15 3 A B (checkEquiv j) (qubitEquiv.symm q) := by
  simp [matrix]

/-- The codes of the qubits, `53` bits each. -/
def colTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x00000000000000000000000138000000180406c000000004056e000000300407,
     0xa0000000040287c00000600400dc000000040148300000c00400540000000801,
     0x22140001800400064000001001105c00008004000ed000001000883d4000c002,
     0x0000ba0000080044078000400200015d000008002202d8002001000032c00004,
     0x001100100010010000258000040008800c8008008000057400020004400f5004,
     0x008000045d8002000420020002004000009d8000000210017e01004000008198,
     0x0080020800318080200000118600000104002ec02000000010bd001000820001,
     0x74100800000818e00800410000a008040000008570000020800130c200000001,
     0x04f2010010400004c00080000090000080082000000040400000081d80000410,
     0x0008001000000010200010020800000000080000090000080104000000020400,
     0x0000803680008200004000800000010100010041000000000080000090000000,
     0x2080000800104000000800000000400004100400000010080008042000000000,
     0x0800000900000002100000800084000000800000000800004080200000020080,
     0x0040440000000000800001100000002200000800000000011020000811000000,
     0x0000100000880000000880000200000000008808000104400000000002000044,
     0x0000000220000080000000004402000001100000800000400022000000000800,
     0x0040080000002200800000240000400000080011000000000200002002000000,
     0x1100400011a5000020000000001200800006f280004000002b80120100000027,
     0x40008000000ec0120200000000a001000200030c120400000006900100040000]

/-- The code of a qubit. -/
def col (q : ℕ) : ℕ := (colTable >>> (53 * q)) % 2 ^ 53

theorem matrixCode_single (i : Fin 90) :
    ClusterSearch.matrixCode matrix (Pi.single i 1) = col i := by
  rw [ClusterSearch.matrixCode, Matrix.mulVec_single_one]
  revert i
  decide +kernel

/-- The six qubits of each `Z`-check, a byte each. -/
def nbrTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x0000000000000000000000000000000000001f1d140b04002523180f06022b29,
     0x1c130804312f22170c063735281b1008392c1f120a013d3b2e21140c3f322516,
     0x0e0341342718100143382b1a1205453a2d1c1403473e31201607493322180500,
     0x4b4237261a094d39281c07024d442a1e0b014f463d2c200d513f2e2209045148,
     0x30240f034a413226110b534334280d06534c362a13054e45382c150f55473a2e,
     0x110855503c301707493e3219130a574b34150c00575240361b094d42381d170e,
     0x594f3a1910025954443c210d51463e231b12564840271f11534a42292116584c,
     0x442d2515554e462f271a5048332b1e19574a352d200a524c3931241d594e3b33,
     0x260e54503f372a235652433d302958544741362f564b453c351e584f49403b24]

/-- The qubits of a `Z`-check. -/
def nbr (c : ℕ) : List ℕ :=
  let x := nbrTable >>> (48 * c)
  [x % 256, (x >>> 8) % 256, (x >>> 16) % 256, (x >>> 24) % 256, (x >>> 32) % 256, (x >>> 40) % 256]

theorem nbr_spec : ∀ (i : Fin 90) (c : Fin 45), (col i).testBit c = true → i.val ∈ nbr c := by
  decide +kernel

theorem pop_col_le : ∀ i : Fin 90, SyndromeSearch.pop 45 (col i &&& (2 ^ 45 - 1)) ≤ 3 := by
  decide +kernel

/-- The `X`-checks, `90` bits each, by the numbering `gridEquiv`. -/
def rowTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x0000000000022040201400000000000000402020010008004000000010040000,
     0x8008000002010002201008014000000000000040080800100080040000001001,
     0x0000080080000080400220040200140000000000004002020001000801000000,
     0x1000400000800800002040020801002001400000000000400080200010008040,
     0x0000100010000008008000084002020040020014000000000040002002000100,
     0x2010000010000400000080200008400080800400200140000000001000020020,
     0x0010080400000400004000000808000850002020004002001000000001040000,
     0x2002000402000000010004040000020200081000080800040020040000000041,
     0x000002002001008000000040004040000080800a100002008000400001000000,
     0x2010400000200200400000000010800404000020200210000080080004000040,
     0x0000080410000002008010000000000408004040000820021000000800800040,
     0x0010000002010100000020200400000000004080040400022002040000008008,
     0x0010001000000080101000000808040000000000040800410002200201000000,
     0x0800800400100000002001010000020204000000000000408010400228008040,
     0x0000008000010010008000020010100000800400000002000004080410020800,
     0x2010000000080000401000200000200101000020040000000020000042010402]

/-- The `X`-check of a group element, as a bit mask of the qubits. -/
def rowMask (g : ZMod 15 × ZMod 3) : ℕ := (rowTable >>> (90 * (gridEquiv 15 3 g).val)) % 2 ^ 90

theorem rowMask_spec : ∀ (g : ZMod 15 × ZMod 3) (q : Fin 90),
    bbHX 15 3 A B g (qubitEquiv.symm q) = if (rowMask g).testBit q then 1 else 0 := by
  decide +kernel

theorem maskCode_rowMask : ∀ g : ZMod 15 × ZMod 3,
    ClusterSearch.maskCode col 90 (rowMask g) >>> 45 = 0 := by
  decide +kernel

/-- `8` `X`-logical operators, as bit masks of the qubits. -/
def xMask : Fin 8 → ℕ :=
  ![560220713483441827152396289, 1026019253216799936632324098, 991568654561936487915454468,
    234873420876891618820489224, 491321210127287992587386896, 337702435758649078032891936,
    716686652054005506394554432, 105427214564180653558988928]

theorem maskCode_xMask_syndrome : ∀ i : Fin 8,
    ClusterSearch.maskCode col 90 (xMask i) &&& (2 ^ 45 - 1) = 0 := by
  decide +kernel

theorem maskCode_xMask_logical : ∀ i j : Fin 8,
    (ClusterSearch.maskCode col 90 (xMask i)).testBit (45 + j) = decide (i = j) := by
  decide +kernel

/-- The open nodes of the search 2 levels below the two qubits of the origin. -/
def frontier : List (ℕ × ℕ × ℕ) :=
  ClusterSearch.expandBranch (ClusterSearch.expand col nbr (2 ^ 45 - 1) 3 2 8)
    col [0, 1] 0

theorem frontier_drop : frontier.drop 49 = [] := by
  decide +kernel

end BB90
