/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BivariateBicycle
import FTQCLean.Stabilizer.ClusterSearch

/-!
# The search for the `[[108, 8, 10]]` bivariate bicycle code: data

The bivariate bicycle code with `ℓ = 9`, `m = 6`, `A = x³ + y + y²` and `B = y³ + x + x²` (Bravyi et
al., Nature 2024, Table 1). This file numbers the qubits in the order of the search, from the origin
with the two qubits of each group element in turn, and the `Z`-checks in the opposite order, so that
the search follows the flipped check nearest the origin. The matrix of the search has the `Z`-checks
as its first 54 rows and 8 `Z`-logical operators as its other rows, dual to the `X`-logical
operators `xMask`. The search `ClusterSearch.grow` runs from the two qubits of the origin; its open
nodes 2 levels down are `frontier`, checked in `FTQCLean.Stabilizer.BB108.Search0`.
-/

open Matrix

namespace BB108

/-- Support of `A = x³ + y + y²` in `ZMod 9 × ZMod 6`. -/
def A : Finset (ZMod 9 × ZMod 6) :=
  {(3, 0), (0, 1), (0, 2)}

/-- Support of `B = y³ + x + x²` in `ZMod 9 × ZMod 6`. -/
def B : Finset (ZMod 9 × ZMod 6) :=
  {(0, 3), (1, 0), (2, 0)}

/-- The position of the group elements in the order of the search. -/
def diagIndex : Fin 54 → Fin 54 :=
  ![0, 1, 3, 6, 10, 15, 2, 4, 7, 11, 16, 21, 5, 8, 12, 17, 22, 27, 9, 13, 18, 23, 28, 33, 14, 19,
    24, 29, 34, 39, 20, 25, 30, 35, 40, 44, 26, 31, 36, 41, 45, 48, 32, 37, 42, 46, 49, 51, 38,
    43, 47, 50, 52, 53]

/-- The group elements in the order of the search. -/
def diagOrder : Fin 54 → Fin 54 :=
  ![0, 1, 6, 2, 7, 12, 3, 8, 13, 18, 4, 9, 14, 19, 24, 5, 10, 15, 20, 25, 30, 11, 16, 21, 26, 31,
    36, 17, 22, 27, 32, 37, 42, 23, 28, 33, 38, 43, 48, 29, 34, 39, 44, 49, 35, 40, 45, 50, 41,
    46, 51, 47, 52, 53]

/-- The group elements numbered in the order of the search. -/
def diagPerm : Fin 54 ≃ Fin 54 where
  toFun := diagIndex
  invFun := diagOrder
  left_inv := by
    unfold Function.LeftInverse
    decide +kernel
  right_inv := by
    unfold Function.RightInverse Function.LeftInverse
    decide +kernel

/-- The two qubits of each group element in turn. -/
def interleave : Fin 108 ≃ Fin 108 where
  toFun i := ⟨if i.val < 54 then 2 * i.val else 2 * (i.val - 54) + 1, by split_ifs <;> omega⟩
  invFun j := ⟨if j.val % 2 = 0 then j.val / 2 else 54 + j.val / 2, by split_ifs <;> omega⟩
  left_inv i := by
    ext
    dsimp only
    split_ifs <;> omega
  right_inv j := by
    ext
    dsimp only
    split_ifs <;> omega

/-- The qubits numbered in the order of the search. -/
def qubitEquiv : ((ZMod 9 × ZMod 6) ⊕ (ZMod 9 × ZMod 6)) ≃ Fin 108 :=
  ((Equiv.sumCongr ((gridEquiv 9 6).trans diagPerm) ((gridEquiv 9 6).trans diagPerm)).trans
    finSumFinEquiv).trans interleave

/-- The `Z`-checks in the opposite order of the search. -/
def checkEquiv : Fin 54 ≃ ZMod 9 × ZMod 6 :=
  Fin.revPerm.trans (diagPerm.symm.trans (gridEquiv 9 6).symm)

/-- `8` `Z`-logical operators, as bit masks of the qubits. -/
def zMask : Fin 8 → ℕ :=
  ![26277218625230692477329998165, 53746680919088011037779483955475,
    168081565430101573939912647901517, 180916484515034050053331516133458,
    2560277872748156538455635001366, 51251074609724771428564633391197,
    221543528003114890002059831017743, 6320265070821342427649933596]

/-- The matrix of the search: the `Z`-checks, then the `Z`-logical operators. -/
def matrix : Matrix (Fin (54 + 8)) (Fin 108) F2 :=
  Matrix.of fun r q => Fin.addCases (fun j => bbHZ 9 6 A B (checkEquiv j) (qubitEquiv.symm q))
    (fun j => if (zMask j).testBit q then 1 else 0) r

theorem matrix_castAdd (j : Fin 54) (q : Fin 108) :
    matrix (Fin.castAdd 8 j) q = bbHZ 9 6 A B (checkEquiv j) (qubitEquiv.symm q) := by
  simp [matrix]

/-- The codes of the qubits, `62` bits each. -/
def colTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x0000000000000000000000000000000000000000000000000000004c00000000,
     0x00082800000000000006462000000000081200000000000005106a0000000001,
     0x0241300000000000a205a000000001011000000000000090804c000000002022,
     0x018800000000121002a000000004044003000000000242002000000002021001,
     0xfc00000000208012e000000040420027400000002410000c0000000808400334,
     0x000000048200000000000101080018000000009040005f000000400200061c00,
     0x00000410002fb00000080840001700000000820004c100000101080003d80000,
     0x00904000060000002021000018000000120800000000000404200000b8000002,
     0x41000005a0000080000000d68000000820000838000010008000100000000104,
     0x000106a000020210000012400000208000200000004042000001340000241000,
     0x000e9000080840000025400004820000002d0001010800000144000090400000,
     0x05a0002000000005000000020800008000000400200000800000004100001000,
     0x00008084000000000000082000020000001010800000031c0009040000000a40,
     0x0202100000000d800120800000007f0000420000000400002410000000000004,
     0x0000000048000000820000100000008008000008000000104000020000001021,
     0x0000000000000208000040000002042000000001240141000000000630008400,
     0x0000008000282000000000000010800000001000040400000000100040000000,
     0x0880000010800004000000080200000100000002100000800000010440000000,
     0x000a804200001000000000880000000020001840000000000000110000000004,
     0x0002080000000002000220000000008000400000000000500200000002100000,
     0x0110000100000000404000004000000022000020000000004800000000100004,
     0x4000040000000009000000000200008800000000008001200000000040001000,
     0x0000000012008000000840000000900004000000000040000100010000120000,
     0x8000000000280000000020000040001000000400050000000004000aa0000000,
     0x000088000000021002000002800100000000000200004000400031d000200000,
     0x040000c0000000080000b400040000008400000008400800002ee00400000080,
     0x00e480010001000003d400800000104005a002100200000019c0800000208000]

/-- The code of a qubit. -/
def col (q : ℕ) : ℕ := (colTable >>> (62 * q)) % 2 ^ 62

theorem matrixCode_single (i : Fin 108) :
    ClusterSearch.matrixCode matrix (Pi.single i 1) = col i := by
  rw [ClusterSearch.matrixCode, Matrix.mulVec_single_one]
  revert i
  decide +kernel

/-- The six qubits of each `Z`-check, a byte each. -/
def nbrTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x00000000000000000000000000000000000000000000000000000000130c0a07,
     0x04031b14100d08071d16120f0a09251e18150e0d27201a17100f29221c191211,
     0x2f221f161500312a24211817332c26231a19352e28251c1b392c201f02013b2e,
     0x2b2221043d36302d24233f38322f2625413a3431282743362a06030145382c2b,
     0x0805473a372e2d0a49423c39302f4b443e3b32314d46403d34334f42360e0905,
     0x51443837100b5346433a3912554e48453c3b57504a473e3d524c49403f01594e,
     0x4218110b5b5044431a135d524f46451c5f58545148475a56534a49035c554c4b,
     0x050061584e241b13635a504f261d655c59525128605e5b545307625d56550902,
     0x645f570b040067605830271d69625a59322964615c5b340d66635e5d0f066865,
     0x5f1108026b66603c33296862613e351567646340170c6a6965190e066a66483f,
     0x351f68674a4121146b694c23160c6a544b412b1e6b564d2d20145e574d372a1e]

/-- The qubits of a `Z`-check. -/
def nbr (c : ℕ) : List ℕ :=
  let x := nbrTable >>> (48 * c)
  [x % 256, (x >>> 8) % 256, (x >>> 16) % 256, (x >>> 24) % 256, (x >>> 32) % 256, (x >>> 40) % 256]

theorem nbr_spec : ∀ (i : Fin 108) (c : Fin 54), (col i).testBit c = true → i.val ∈ nbr c := by
  decide +kernel

theorem pop_col_le : ∀ i : Fin 108, SyndromeSearch.pop 54 (col i &&& (2 ^ 54 - 1)) ≤ 3 := by
  decide +kernel

/-- The `X`-checks, `108` bits each, by the numbering `gridEquiv`. -/
def rowTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x0000000000000019281000000000000000000000001848810000000000000000,
     0x0000000604820400000000000000000800006012001000000000000000600000,
     0x0180080040000000000005200000000200200100000000000061220400000000,
     0x0000000000000018120810000000000000000000000180482040000000000000,
     0x0080000006012001000000000000048000000018008004000000000044200000,
     0x0000200200100000000000604820400000000000000000000006012081000000,
     0x0000000000000000180482040000000000000200000000601200100000000000,
     0x1080000000018008004000000001040800000000020020040000000000180482,
     0x0400000000000000000000006012081000000000000000000000018048204000,
     0x0000000002000000000601200100000000001020000000001800801000000001,
     0x0100800000000020080400000000000180482040000000000000000000000601,
     0x2081000000000000000000000018048204000000000000800000000060120040,
     0x0000000004020000000001802010000000004010080000000008081000000000,
     0x0000180482040000000000000000000000601208100000000000000000000001,
     0x8048810000000000000800000000060480400000000000402000000000602040,
     0x0000000004010080000000082140000000000000018048200000010000000000,
     0x0000000601220000010000000000000000001812800000400000000080000000,
     0x0184800000040000000402000000006080000000100000401008000000228400,
     0x0000000000000018040800020400000000000000000060420002010000000000,
     0x0000000006120000801000000000080000000190000008004000000040200000,
     0x0180000000200100000401008000028810000000000000000001010802080400,
     0x0000000000000000104802020040000000000000000004600080200100000000,
     0x0080000005000008008004000000040200001000000020020010000040102000]

/-- The `X`-check of a group element, as a bit mask of the qubits. -/
def rowMask (g : ZMod 9 × ZMod 6) : ℕ := (rowTable >>> (108 * (gridEquiv 9 6 g).val)) % 2 ^ 108

theorem rowMask_spec : ∀ (g : ZMod 9 × ZMod 6) (q : Fin 108),
    bbHX 9 6 A B g (qubitEquiv.symm q) = if (rowMask g).testBit q then 1 else 0 := by
  decide +kernel

theorem maskCode_rowMask : ∀ g : ZMod 9 × ZMod 6,
    ClusterSearch.maskCode col 108 (rowMask g) >>> 54 = 0 := by
  decide +kernel

/-- `8` `X`-logical operators, as bit masks of the qubits. -/
def xMask : Fin 8 → ℕ :=
  ![316085959997052011171415349788673, 237449513478891466070209794670594,
    69496470229313012483777101828, 120684484875695016203667655622664,
    236678335039799923039927859150864, 289045517990928374033519531261984,
    36902992724576411573399337828480, 315299872898364340049031899127808]

theorem maskCode_xMask_syndrome : ∀ i : Fin 8,
    ClusterSearch.maskCode col 108 (xMask i) &&& (2 ^ 54 - 1) = 0 := by
  decide +kernel

theorem maskCode_xMask_logical : ∀ i j : Fin 8,
    (ClusterSearch.maskCode col 108 (xMask i)).testBit (54 + j) = decide (i = j) := by
  decide +kernel

/-- The open nodes of the search 2 levels below the two qubits of the origin. -/
def frontier : List (ℕ × ℕ × ℕ) :=
  ClusterSearch.expandBranch (ClusterSearch.expand col nbr (2 ^ 54 - 1) 3 2 8)
    col [0, 1] 0

theorem frontier_drop : frontier.drop 49 = [] := by
  decide +kernel

end BB108
