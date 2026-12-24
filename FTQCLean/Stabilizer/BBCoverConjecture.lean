/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BivariateBicycleCluster

/-!
# Covers of bivariate bicycle codes can lose or gain distance: a counterexample

Symons, Rajput and Browne (arXiv:2511.13560v3, "Sequences of bivariate bicycle codes from covering
graphs") call a CSS code an `h`-cover code of a base code when its Tanner graph is an `h`-sheeted
covering graph of the Tanner graph of the base code. For bivariate bicycle (BB) codes they prove
`k_h ≥ k`, and for odd `h` that `d_h ≤ h d`, and `d ≤ d_h` when moreover `k_h = k`. They state
(Section 4, Conjecture): "*All* `h`-cover BB codes obey `d ≤ d_h ≤ hd`." and, in the abstract,
"We conjecture it is always true that an `h`-cover BB code of a base `[[n,k,d]]` BB code obeys
the distance bounds `d ≤ d_h ≤ hd`", noting that their weight-8 codes are "further empirical
evidence that our conjectured bounds hold".

Both bounds fail for `h = 2`, with checks of weight `8` and `k_h = k`:

* `BBCover.low_counterexample`: the BB code `LowCover` (`ℓ = 6`, `m = 4`,
  `A = 1 + x⁴y³ + xy + y²`, `B = 1 + x⁵y³ + x⁵y² + x⁴`) is a `[[48, 2, 4]]` code whose Tanner
  graph is a `2`-sheeted covering of that of the `[[24, 2, 5]]` BB code `LowBase` (`ℓ = 3`,
  `m = 4`, the reductions of `A` and `B`); so `d_h = 4 < 5 = d`.
* `BBCover.high_counterexample`: the BB code `HighCover` (`ℓ = 2`, `m = 10`,
  `A = 1 + y⁸ + xy² + xy³`, `B = 1 + y + xy⁷ + x`) is a `[[40, 4, 7]]` code whose Tanner graph is a
  `2`-sheeted covering of that of the `[[20, 4, 3]]` BB code `HighBase` (`ℓ = 2`, `m = 5`); so
  `d_h = 7 > 6 = h d`.
* `not_BBCoverConjecture`: the conjecture, stated for codes encoding at least one qubit
  (`BBCover.BBCoverConjecture`), is false.

The covering map reduces the group elements of the qubits and of the checks modulo `(ℓ, m)`
(`BBCover.coverMap`); that it is a covering is checked vertex by vertex. The numbers of logical
qubits come from certificates for `ker A ∩ ker B` (`BBCover.finrank_inf_ofCheck_of_cert`), and
the distances from the cluster search of `FTQCLean.Stabilizer.ClusterSearch` (lower bounds) and
explicit logical operators (upper bounds).

## Not proved here

The counterexamples have checks of weight `8`. For the weight-`6` BB codes, which are the main
subject of the paper, a random search over about `6 · 10⁶` `2`- and `4`-covers of base codes with
`ℓ m ≤ 18` found no violation, and none is claimed here. Only `h = 2` is treated; the paper
proves the bounds for odd `h` (with `k_h = k` for the lower one).
-/

open Matrix Finset

namespace BBCover

/-! ### Tools -/

/-- A binary matrix with rows indexed by `Fin r` and columns by `ZMod ℓ × ZMod m`, from bit masks
of its rows in the order `gridEquiv`. -/
def bitMatG (ℓ m r : ℕ) [NeZero ℓ] [NeZero m] (rows : List ℕ) :
    Matrix (Fin r) (ZMod ℓ × ZMod m) F2 :=
  Matrix.of fun i g => if (rows.getD i 0).testBit (gridEquiv ℓ m g) then 1 else 0

/-- A binary matrix with rows indexed by `ZMod ℓ × ZMod m` in the order `gridEquiv`, from bit masks
of its rows. -/
def bitMatGT (ℓ m r : ℕ) [NeZero ℓ] [NeZero m] (rows : List ℕ) :
    Matrix (ZMod ℓ × ZMod m) (Fin r) F2 :=
  Matrix.of fun g j => if (rows.getD (gridEquiv ℓ m g) 0).testBit j then 1 else 0

/-- **Dimension of `ker A ∩ ker B` from a certificate**: rows `H = E_A A + E_B B` with a right
inverse and a basis `G` of vectors killed by `A` and `B`, also with a right inverse, whose numbers
of rows add up to the length. -/
theorem finrank_inf_ofCheck_of_cert {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] {A B : Matrix ι ι F2}
    (H EA EB : Matrix κ ι F2) (G : Matrix κ' ι F2) (R : Matrix ι κ F2)
    (R' : Matrix ι κ' F2)
    (hH : H = EA * A + EB * B) (hA : A * Gᵀ = 0) (hB : B * Gᵀ = 0) (hR : H * R = 1)
    (hR' : G * R' = 1) (hcard : Fintype.card κ' + Fintype.card κ = Fintype.card ι) :
    Module.finrank F2 ↥(LinearCode.ofCheck A ⊓ LinearCode.ofCheck B) = Fintype.card κ' := by
  have hHG : H * Gᵀ = 0 := by
    rw [hH, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hA, hB, Matrix.mul_zero,
      Matrix.mul_zero, add_zero]
  have heq : LinearCode.ofGenerator G = LinearCode.ofCheck H :=
    LinearCode.ofGenerator_eq_ofCheck_of_mul_eq_one hHG hR hR' hcard
  have hinf : LinearCode.ofCheck A ⊓ LinearCode.ofCheck B = LinearCode.ofGenerator G := by
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [heq, LinearCode.mem_ofCheck, hH, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, LinearCode.mem_ofCheck.1 hx.1, LinearCode.mem_ofCheck.1 hx.2,
        Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    · rw [LinearCode.ofGenerator, Submodule.span_le, Set.range_subset_iff]
      intro i
      refine ⟨LinearCode.mem_ofCheck.2 ?_, LinearCode.mem_ofCheck.2 ?_⟩
      · funext j
        have := congrFun (congrFun hA j) i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
      · funext j
        have := congrFun (congrFun hB j) i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  rw [hinf, LinearCode.finrank_ofGenerator_of_mul_eq_one hR']

namespace LowBase

/-- Support of `A` in `ZMod 3 × ZMod 4`. -/
def A : Finset (ZMod 3 × ZMod 4) := {(0, 0), (1, 3), (1, 1), (0, 2)}

/-- Support of `B` in `ZMod 3 × ZMod 4`. -/
def B : Finset (ZMod 3 × ZMod 4) := {(0, 0), (2, 3), (2, 2), (1, 0)}

/-- The `[[24, 2, 5]]` bivariate bicycle code. -/
def css : CSSCode ((ZMod 3 × ZMod 4) ⊕ (ZMod 3 × ZMod 4)) := CSSCode.bivariateBicycle 3 4 A B

/-! #### The number of logical qubits -/

/-- Independent rows of `A` and `B`, as bit masks in the order `gridEquiv`. -/
def kH : Matrix (Fin 11) (ZMod 3 × ZMod 4) F2 := bitMatG 3 4 11 [2565, 1290, 90, 165, 1440, 353,
    706, 1553, 3106, 278, 556]
/-- The rows of `A` among them. -/
def kEA : Matrix (Fin 11) (ZMod 3 × ZMod 4) F2 := bitMatG 3 4 11 [1, 2, 16, 32, 256, 0, 0, 0, 0, 0,
    0]
/-- The rows of `B` among them. -/
def kEB : Matrix (Fin 11) (ZMod 3 × ZMod 4) F2 := bitMatG 3 4 11 [0, 0, 0, 0, 0, 1, 2, 16, 32, 256,
    512]
/-- A basis of `ker A ∩ ker B`. -/
def kG : Matrix (Fin 1) (ZMod 3 × ZMod 4) F2 := bitMatG 3 4 1 [4095]
/-- A right inverse of `kH`. -/
def kRH : Matrix (ZMod 3 × ZMod 4) (Fin 11) F2 := bitMatGT 3 4 11 [470, 1386, 1573, 643, 1434, 1876,
    631, 175, 1237, 2034, 830, 0]
/-- A right inverse of `kG`. -/
def kRG : Matrix (ZMod 3 × ZMod 4) (Fin 1) F2 := bitMatGT 3 4 1 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- **The code encodes `2` logical qubits.** -/
theorem numLogical : css.toStabCode.numLogical = 2 := by
  rw [css, CSSCode.numLogical_bivariateBicycle,
    finrank_inf_ofCheck_of_cert kH kEA kEB kG kRH kRG (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)]
  simp

/-! #### The search -/

/-- The two qubits of each group element in turn. -/
def interleave : Fin 24 ≃ Fin 24 where
  toFun i := ⟨if i.val < 12 then 2 * i.val else 2 * (i.val - 12) + 1, by split_ifs <;> omega⟩
  invFun j := ⟨if j.val % 2 = 0 then j.val / 2 else 12 + j.val / 2, by split_ifs <;> omega⟩
  left_inv i := by
    ext
    dsimp only
    split_ifs <;> omega
  right_inv j := by
    ext
    dsimp only
    split_ifs <;> omega

/-- The qubits in a row. -/
def qubitEquiv : ((ZMod 3 × ZMod 4) ⊕ (ZMod 3 × ZMod 4)) ≃ Fin 24 :=
  ((Equiv.sumCongr (gridEquiv 3 4) (gridEquiv 3 4)).trans finSumFinEquiv).trans interleave

/-- The `Z`-checks in the opposite order. -/
def checkEquiv : Fin 12 ≃ ZMod 3 × ZMod 4 :=
  Fin.revPerm.trans (gridEquiv 3 4).symm

/-- `2` `Z`-logical operators, as bit masks of the qubits. -/
def zMask : Fin 2 → ℕ :=
  ![5242978, 9961507]

/-- The matrix of the search: the `Z`-checks, then the `Z`-logical operators. -/
def matrix : Matrix (Fin (12 + 2)) (Fin 24) F2 :=
  Matrix.of fun r q => Fin.addCases (fun j => bbHZ 3 4 A B (checkEquiv j) (qubitEquiv.symm q))
    (fun j => if (zMask j).testBit q then 1 else 0) r

theorem matrix_castAdd (j : Fin 12) (q : Fin 24) :
    matrix (Fin.castAdd 2 j) q = bbHZ 3 4 A B (checkEquiv j) (qubitEquiv.symm q) := by
  simp [matrix]

/-- The codes of the qubits, `14` bits each. -/
def colTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x000000000000000000000000000000000000000000008295c11016b922829434,
     0x40168688294011c16802292940443168088614291c1e8142921428434e816868]

/-- The code of a qubit. -/
def col (q : ℕ) : ℕ := (colTable >>> (14 * q)) % 2 ^ 14

theorem matrixCode_single (i : Fin 24) :
    ClusterSearch.matrixCode matrix (Pi.single i 1) = col i := by
  rw [ClusterSearch.matrixCode, Matrix.mulVec_single_one]
  revert i
  decide +kernel

/-- The 8 qubits of each `Z`-check, a byte each. -/
def nbrTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x16140f0b0805010016100d0a0907030212100f0c0b05040114120e0d09070603,
     0x1713100d090806041512110f0b0a06001714130d0c0902001615110f0e0b0402,
     0x1511100e0c0703001713120e080502011514110a080704031716130c0a060501]

/-- The qubits of a `Z`-check. -/
def nbr (c : ℕ) : List ℕ :=
  let x := nbrTable >>> (64 * c)
  [x % 256, (x >>> 8) % 256, (x >>> 16) % 256, (x >>> 24) % 256, (x >>> 32) % 256, (x >>> 40) % 256,
      (x >>> 48) % 256, (x >>> 56) % 256]

theorem nbr_spec : ∀ (i : Fin 24) (c : Fin 12), (col i).testBit c = true → i.val ∈ nbr c := by
  decide +kernel

theorem pop_col_le : ∀ i : Fin 24, SyndromeSearch.pop 12 (col i &&& (2 ^ 12 - 1)) ≤ 4 := by
  decide +kernel

/-- The `X`-checks, `24` bits each, by the numbering `gridEquiv`. -/
def rowTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x00000000000000000000000000000000000000000000000000000000c4910a31,
     0x64824c19a01346280ac491823164a04c19281346910ac464823119a04c462813]

/-- The `X`-check of a group element, as a bit mask of the qubits. -/
def rowMask (g : ZMod 3 × ZMod 4) : ℕ := (rowTable >>> (24 * (gridEquiv 3 4 g).val)) % 2 ^ 24

theorem rowMask_spec : ∀ (g : ZMod 3 × ZMod 4) (q : Fin 24),
    bbHX 3 4 A B g (qubitEquiv.symm q) = if (rowMask g).testBit q then 1 else 0 := by
  decide +kernel

theorem maskCode_rowMask : ∀ g : ZMod 3 × ZMod 4,
    ClusterSearch.maskCode col 24 (rowMask g) >>> 12 = 0 := by
  decide +kernel

/-- `2` `X`-logical operators, as bit masks of the qubits. -/
def xMask : Fin 2 → ℕ :=
  ![12845201, 6553730]

theorem maskCode_xMask_syndrome : ∀ i : Fin 2,
    ClusterSearch.maskCode col 24 (xMask i) &&& (2 ^ 12 - 1) = 0 := by
  decide +kernel

theorem maskCode_xMask_logical : ∀ i j : Fin 2,
    (ClusterSearch.maskCode col 24 (xMask i)).testBit (12 + j) = decide (i = j) := by
  decide +kernel

/-- The open nodes of the search 1 level below the two qubits of the origin. -/
def frontier : List (ℕ × ℕ × ℕ) :=
  ClusterSearch.expandBranch (ClusterSearch.expand col nbr (2 ^ 12 - 1) 4 1 3)
    col [0, 1] 0

/-- The search (300 nodes). -/
theorem grow_frontier : ∀ x ∈ frontier,
    ClusterSearch.grow col nbr (2 ^ 12 - 1) 4 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- **Every `X`-logical operator outside the stabilizer has weight at least `5`.** -/
theorem xDistGE : css.XDistGE 5 :=
  ClusterSearch.xDistGE_bivariateBicycle_of_grow (K := 3) qubitEquiv checkEquiv matrix
    matrix_castAdd numLogical matrixCode_single rowMask rowMask_spec maskCode_rowMask xMask
    maskCode_xMask_syndrome maskCode_xMask_logical (fun i c hc h => nbr_spec i ⟨c, hc⟩ h)
    pop_col_le (ClusterSearch.branch_grow_of_expand (D := 1) grow_frontier)
    (by decide +kernel) (by decide +kernel)

/-! #### A logical operator of weight `5` -/

/-- A weight-`5` `X`-logical operator. -/
def logicalX : (ZMod 3 × ZMod 4) ⊕ (ZMod 3 × ZMod 4) → F2 :=
  Sum.elim (finsetIndicator {(0, 0), (0, 2)}) (finsetIndicator {(0, 2), (2, 0), (2, 3)})

/-- A `Z`-logical operator anticommuting with `logicalX`. -/
def logicalZ : (ZMod 3 × ZMod 4) ⊕ (ZMod 3 × ZMod 4) → F2 :=
  Sum.elim (finsetIndicator {(0, 3), (2, 2), (2, 3)}) (finsetIndicator {(0, 0), (0, 2)})

/-- **The distance is `5`.** -/
theorem distance : css.toStabCode.distance = 5 := by
  rw [css, CSSCode.distance_bivariateBicycle]
  refine le_antisymm ?_ (CSSCode.le_xDistance_iff.2 xDistGE)
  have hle := CSSCode.xDistance_le_of_anticomm (bbHX_mul_bbHZ_transpose 3 4 A B)
    (x := logicalX) (z := logicalZ) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hwt : hammingNorm logicalX = 5 := by decide +kernel
  rw [hwt] at hle
  exact hle

end LowBase

namespace LowCover

/-- Support of `A` in `ZMod 6 × ZMod 4`. -/
def A : Finset (ZMod 6 × ZMod 4) := {(0, 0), (4, 3), (1, 1), (0, 2)}

/-- Support of `B` in `ZMod 6 × ZMod 4`. -/
def B : Finset (ZMod 6 × ZMod 4) := {(0, 0), (5, 3), (5, 2), (4, 0)}

/-- The `[[48, 2, 4]]` bivariate bicycle code. -/
def css : CSSCode ((ZMod 6 × ZMod 4) ⊕ (ZMod 6 × ZMod 4)) := CSSCode.bivariateBicycle 6 4 A B

/-! #### The number of logical qubits -/

/-- Independent rows of `A` and `B`, as bit masks in the order `gridEquiv`. -/
def kH : Matrix (Fin 23) (ZMod 6 × ZMod 4) F2 := bitMatG 6 4 23 [8389125, 1049610, 2099205, 4194570,
    8280, 16545, 32850, 4260, 132480, 264720, 525600, 68160, 353, 706, 1172, 2104, 5648, 11296,
    18752, 33664, 90368, 180736, 300032]
/-- The rows of `A` among them. -/
def kEA : Matrix (Fin 23) (ZMod 6 × ZMod 4) F2 := bitMatG 6 4 23 [1, 2, 4, 8, 16, 32, 64, 128, 256,
    512, 1024, 2048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- The rows of `B` among them. -/
def kEB : Matrix (Fin 23) (ZMod 6 × ZMod 4) F2 := bitMatG 6 4 23 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]
/-- A basis of `ker A ∩ ker B`. -/
def kG : Matrix (Fin 1) (ZMod 6 × ZMod 4) F2 := bitMatG 6 4 1 [16777215]
/-- A right inverse of `kH`. -/
def kRH : Matrix (ZMod 6 × ZMod 4) (Fin 23) F2 := bitMatGT 6 4 23 [5647041, 8244081, 3807489,
    4936209, 2687393, 7172929, 1730657, 766161, 2171361, 7091137, 1632369, 1024241, 6085137,
    7879617, 3205489, 5153521, 7992145, 3307585, 4886673, 5553873, 3043603, 6525749, 1554569, 0]
/-- A right inverse of `kG`. -/
def kRG : Matrix (ZMod 6 × ZMod 4) (Fin 1) F2 := bitMatGT 6 4 1 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- **The code encodes `2` logical qubits.** -/
theorem numLogical : css.toStabCode.numLogical = 2 := by
  rw [css, CSSCode.numLogical_bivariateBicycle,
    finrank_inf_ofCheck_of_cert kH kEA kEB kG kRH kRG (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)]
  simp

/-! #### The search -/

/-- The two qubits of each group element in turn. -/
def interleave : Fin 48 ≃ Fin 48 where
  toFun i := ⟨if i.val < 24 then 2 * i.val else 2 * (i.val - 24) + 1, by split_ifs <;> omega⟩
  invFun j := ⟨if j.val % 2 = 0 then j.val / 2 else 24 + j.val / 2, by split_ifs <;> omega⟩
  left_inv i := by
    ext
    dsimp only
    split_ifs <;> omega
  right_inv j := by
    ext
    dsimp only
    split_ifs <;> omega

/-- The qubits in a row. -/
def qubitEquiv : ((ZMod 6 × ZMod 4) ⊕ (ZMod 6 × ZMod 4)) ≃ Fin 48 :=
  ((Equiv.sumCongr (gridEquiv 6 4) (gridEquiv 6 4)).trans finSumFinEquiv).trans interleave

/-- The `Z`-checks in the opposite order. -/
def checkEquiv : Fin 24 ≃ ZMod 6 × ZMod 4 :=
  Fin.revPerm.trans (gridEquiv 6 4).symm

/-- `2` `Z`-logical operators, as bit masks of the qubits. -/
def zMask : Fin 2 → ℕ :=
  ![226153348464649, 74767059124225]

/-- The matrix of the search: the `Z`-checks, then the `Z`-logical operators. -/
def matrix : Matrix (Fin (24 + 2)) (Fin 48) F2 :=
  Matrix.of fun r q => Fin.addCases (fun j => bbHZ 6 4 A B (checkEquiv j) (qubitEquiv.symm q))
    (fun j => if (zMask j).testBit q then 1 else 0) r

theorem matrix_castAdd (j : Fin 24) (q : Fin 48) :
    matrix (Fin.castAdd 2 j) q = bbHZ 6 4 A B (checkEquiv j) (qubitEquiv.symm q) := by
  simp [matrix]

/-- The codes of the qubits, `26` bits each. -/
def colTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x000000004200097c100010040128920002408021734000401000696800086000,
     0x94010001c44012802000294802141400043500068180008600094210001c1401,
     0x2806000292402140900043440068100008680094200001c10012804000292002,
     0x140800043400068100008680094200001c100128040002920021408000434000,
     0x68100008680014200081c1000280401029200054080204340002810007868000]

/-- The code of a qubit. -/
def col (q : ℕ) : ℕ := (colTable >>> (26 * q)) % 2 ^ 26

theorem matrixCode_single (i : Fin 48) :
    ClusterSearch.matrixCode matrix (Pi.single i 1) = col i := by
  rw [ClusterSearch.matrixCode, Matrix.mulVec_single_one]
  revert i
  decide +kernel

/-- The 8 qubits of each `Z`-check, a byte each. -/
def nbrTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x2e2c27200b0501002e2822210d0703022a2824230f0504012c2a262509070603,
     0x2f28130d090806042a29150f0b0a06002c2b170d0c0902002e2d110f0e0b0402,
     0x1b1511100e0c07001d1713120e0802011f1514110a080403191716130c0a0605,
     0x231d191816140f08251f1b1a16100a09271d1c1912100c0b211f1e1b14120e0d,
     0x2b2521201e1c17102d2723221e1812112f2524211a181413292726231c1a1615,
     0x2d292826241f18032f2b2a26201a19052d2c2922201c1b072f2e2b24221e1d01]

/-- The qubits of a `Z`-check. -/
def nbr (c : ℕ) : List ℕ :=
  let x := nbrTable >>> (64 * c)
  [x % 256, (x >>> 8) % 256, (x >>> 16) % 256, (x >>> 24) % 256, (x >>> 32) % 256, (x >>> 40) % 256,
      (x >>> 48) % 256, (x >>> 56) % 256]

theorem nbr_spec : ∀ (i : Fin 48) (c : Fin 24), (col i).testBit c = true → i.val ∈ nbr c := by
  decide +kernel

theorem pop_col_le : ∀ i : Fin 48, SyndromeSearch.pop 24 (col i &&& (2 ^ 24 - 1)) ≤ 4 := by
  decide +kernel

/-- The `X`-checks, `48` bits each, by the numbering `gridEquiv`. -/
def rowTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x00000000000000000000000000000000c4100000810a3104000060824c010000,
     0x18a01340000006280ac410000081823104000060a04c01000018281340000006,
     0x810ac410000060823104000018a04c01000006281340000000810ac410000060,
     0x823104000018a04c01000006281340000000810ac410000060823104000018a0,
     0x4c01000006281340100000810ac404000060823101000018a04c400000062813]

/-- The `X`-check of a group element, as a bit mask of the qubits. -/
def rowMask (g : ZMod 6 × ZMod 4) : ℕ := (rowTable >>> (48 * (gridEquiv 6 4 g).val)) % 2 ^ 48

theorem rowMask_spec : ∀ (g : ZMod 6 × ZMod 4) (q : Fin 48),
    bbHX 6 4 A B g (qubitEquiv.symm q) = if (rowMask g).testBit q then 1 else 0 := by
  decide +kernel

theorem maskCode_rowMask : ∀ g : ZMod 6 × ZMod 4,
    ClusterSearch.maskCode col 48 (rowMask g) >>> 24 = 0 := by
  decide +kernel

/-- `2` `X`-logical operators, as bit masks of the qubits. -/
def xMask : Fin 2 → ℕ :=
  ![11983361409025, 105079931666448]

theorem maskCode_xMask_syndrome : ∀ i : Fin 2,
    ClusterSearch.maskCode col 48 (xMask i) &&& (2 ^ 24 - 1) = 0 := by
  decide +kernel

theorem maskCode_xMask_logical : ∀ i j : Fin 2,
    (ClusterSearch.maskCode col 48 (xMask i)).testBit (24 + j) = decide (i = j) := by
  decide +kernel

/-- The open nodes of the search 1 level below the two qubits of the origin. -/
def frontier : List (ℕ × ℕ × ℕ) :=
  ClusterSearch.expandBranch (ClusterSearch.expand col nbr (2 ^ 24 - 1) 4 1 2)
    col [0, 1] 0

/-- The search (43 nodes). -/
theorem grow_frontier : ∀ x ∈ frontier,
    ClusterSearch.grow col nbr (2 ^ 24 - 1) 4 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- **Every `X`-logical operator outside the stabilizer has weight at least `4`.** -/
theorem xDistGE : css.XDistGE 4 :=
  ClusterSearch.xDistGE_bivariateBicycle_of_grow (K := 2) qubitEquiv checkEquiv matrix
    matrix_castAdd numLogical matrixCode_single rowMask rowMask_spec maskCode_rowMask xMask
    maskCode_xMask_syndrome maskCode_xMask_logical (fun i c hc h => nbr_spec i ⟨c, hc⟩ h)
    pop_col_le (ClusterSearch.branch_grow_of_expand (D := 1) grow_frontier)
    (by decide +kernel) (by decide +kernel)

/-! #### A logical operator of weight `4` -/

/-- A weight-`4` `X`-logical operator. -/
def logicalX : (ZMod 6 × ZMod 4) ⊕ (ZMod 6 × ZMod 4) → F2 :=
  Sum.elim (finsetIndicator ∅) (finsetIndicator {(0, 0), (1, 1), (1, 3), (3, 2)})

/-- A `Z`-logical operator anticommuting with `logicalX`. -/
def logicalZ : (ZMod 6 × ZMod 4) ⊕ (ZMod 6 × ZMod 4) → F2 :=
  Sum.elim (finsetIndicator {(3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (5, 0)}) (finsetIndicator {(0,
      1), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2), (4, 3), (5, 1), (5, 3)})

/-- **The distance is `4`.** -/
theorem distance : css.toStabCode.distance = 4 := by
  rw [css, CSSCode.distance_bivariateBicycle]
  refine le_antisymm ?_ (CSSCode.le_xDistance_iff.2 xDistGE)
  have hle := CSSCode.xDistance_le_of_anticomm (bbHX_mul_bbHZ_transpose 6 4 A B)
    (x := logicalX) (z := logicalZ) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hwt : hammingNorm logicalX = 4 := by decide +kernel
  rw [hwt] at hle
  exact hle

end LowCover

namespace HighBase

/-- Support of `A` in `ZMod 2 × ZMod 5`. -/
def A : Finset (ZMod 2 × ZMod 5) := {(0, 0), (0, 3), (1, 2), (1, 3)}

/-- Support of `B` in `ZMod 2 × ZMod 5`. -/
def B : Finset (ZMod 2 × ZMod 5) := {(0, 0), (0, 1), (1, 2), (1, 0)}

/-- The `[[20, 4, 3]]` bivariate bicycle code. -/
def css : CSSCode ((ZMod 2 × ZMod 5) ⊕ (ZMod 2 × ZMod 5)) := CSSCode.bivariateBicycle 2 5 A B

/-! #### The number of logical qubits -/

/-- Independent rows of `A` and `B`, as bit masks in the order `gridEquiv`. -/
def kH : Matrix (Fin 8) (ZMod 2 × ZMod 5) F2 := bitMatG 2 5 8 [389, 778, 564, 105, 172, 344, 657,
    291]
/-- The rows of `A` among them. -/
def kEA : Matrix (Fin 8) (ZMod 2 × ZMod 5) F2 := bitMatG 2 5 8 [1, 2, 4, 8, 32, 64, 128, 256]
/-- The rows of `B` among them. -/
def kEB : Matrix (Fin 8) (ZMod 2 × ZMod 5) F2 := bitMatG 2 5 8 [0, 0, 0, 0, 0, 0, 0, 0]
/-- A basis of `ker A ∩ ker B`. -/
def kG : Matrix (Fin 2) (ZMod 2 × ZMod 5) F2 := bitMatG 2 5 2 [31, 992]
/-- A right inverse of `kH`. -/
def kRH : Matrix (ZMod 2 × ZMod 5) (Fin 8) F2 := bitMatGT 2 5 8 [109, 168, 210, 57, 0, 214, 138, 45,
    147, 0]
/-- A right inverse of `kG`. -/
def kRG : Matrix (ZMod 2 × ZMod 5) (Fin 2) F2 := bitMatGT 2 5 2 [1, 0, 0, 0, 0, 2, 0, 0, 0, 0]

/-- **The code encodes `4` logical qubits.** -/
theorem numLogical : css.toStabCode.numLogical = 4 := by
  rw [css, CSSCode.numLogical_bivariateBicycle,
    finrank_inf_ofCheck_of_cert kH kEA kEB kG kRH kRG (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)]
  simp

/-! #### The search -/

/-- The two qubits of each group element in turn. -/
def interleave : Fin 20 ≃ Fin 20 where
  toFun i := ⟨if i.val < 10 then 2 * i.val else 2 * (i.val - 10) + 1, by split_ifs <;> omega⟩
  invFun j := ⟨if j.val % 2 = 0 then j.val / 2 else 10 + j.val / 2, by split_ifs <;> omega⟩
  left_inv i := by
    ext
    dsimp only
    split_ifs <;> omega
  right_inv j := by
    ext
    dsimp only
    split_ifs <;> omega

/-- The qubits in a row. -/
def qubitEquiv : ((ZMod 2 × ZMod 5) ⊕ (ZMod 2 × ZMod 5)) ≃ Fin 20 :=
  ((Equiv.sumCongr (gridEquiv 2 5) (gridEquiv 2 5)).trans finSumFinEquiv).trans interleave

/-- The `Z`-checks in the opposite order. -/
def checkEquiv : Fin 10 ≃ ZMod 2 × ZMod 5 :=
  Fin.revPerm.trans (gridEquiv 2 5).symm

/-- `4` `Z`-logical operators, as bit masks of the qubits. -/
def zMask : Fin 4 → ℕ :=
  ![335891, 978994, 892976, 262162]

/-- The matrix of the search: the `Z`-checks, then the `Z`-logical operators. -/
def matrix : Matrix (Fin (10 + 4)) (Fin 20) F2 :=
  Matrix.of fun r q => Fin.addCases (fun j => bbHZ 2 5 A B (checkEquiv j) (qubitEquiv.symm q))
    (fun j => if (zMask j).testBit q then 1 else 0) r

theorem matrix_castAdd (j : Fin 10) (q : Fin 20) :
    matrix (Fin.castAdd 4 j) q = bbHZ 2 5 A B (checkEquiv j) (qubitEquiv.symm q) := by
  simp [matrix]

/-- The codes of the qubits, `14` bits each. -/
def colTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x00000000000000000000000000000000000000000000000000000000006627ca,
     0x32c495466894a8c71a8938035025104b006509600ca62c7d94050c309ba18632]

/-- The code of a qubit. -/
def col (q : ℕ) : ℕ := (colTable >>> (14 * q)) % 2 ^ 14

theorem matrixCode_single (i : Fin 20) :
    ClusterSearch.matrixCode matrix (Pi.single i 1) = col i := by
  rw [ClusterSearch.matrixCode, Matrix.mulVec_single_one]
  revert i
  decide +kernel

/-- The 8 qubits of each `Z`-check, a byte each. -/
def nbrTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x00000000000000000000000000000000110f0e0a070201001311100c09040302,
     0x13120e0b06050401100d0b0a08070603120f0d0c09080500110c0b0a07050400,
     0x130e0d0c09070602100f0e0b090804011211100d0603010013120f0a08050302]

/-- The qubits of a `Z`-check. -/
def nbr (c : ℕ) : List ℕ :=
  let x := nbrTable >>> (64 * c)
  [x % 256, (x >>> 8) % 256, (x >>> 16) % 256, (x >>> 24) % 256, (x >>> 32) % 256, (x >>> 40) % 256,
      (x >>> 48) % 256, (x >>> 56) % 256]

theorem nbr_spec : ∀ (i : Fin 20) (c : Fin 10), (col i).testBit c = true → i.val ∈ nbr c := by
  decide +kernel

theorem pop_col_le : ∀ i : Fin 20, SyndromeSearch.pop 10 (col i &&& (2 ^ 10 - 1)) ≤ 4 := by
  decide +kernel

/-- The `X`-checks, `20` bits each, by the numbering `gridEquiv`. -/
def rowTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x00000000000000e12343848d4e12313b4884cd28d384234e148d38d204e34a13]

/-- The `X`-check of a group element, as a bit mask of the qubits. -/
def rowMask (g : ZMod 2 × ZMod 5) : ℕ := (rowTable >>> (20 * (gridEquiv 2 5 g).val)) % 2 ^ 20

theorem rowMask_spec : ∀ (g : ZMod 2 × ZMod 5) (q : Fin 20),
    bbHX 2 5 A B g (qubitEquiv.symm q) = if (rowMask g).testBit q then 1 else 0 := by
  decide +kernel

theorem maskCode_rowMask : ∀ g : ZMod 2 × ZMod 5,
    ClusterSearch.maskCode col 20 (rowMask g) >>> 10 = 0 := by
  decide +kernel

/-- `4` `X`-logical operators, as bit masks of the qubits. -/
def xMask : Fin 4 → ℕ :=
  ![704513, 294914, 106500, 479240]

theorem maskCode_xMask_syndrome : ∀ i : Fin 4,
    ClusterSearch.maskCode col 20 (xMask i) &&& (2 ^ 10 - 1) = 0 := by
  decide +kernel

theorem maskCode_xMask_logical : ∀ i j : Fin 4,
    (ClusterSearch.maskCode col 20 (xMask i)).testBit (10 + j) = decide (i = j) := by
  decide +kernel

/-- The open nodes of the search 1 level below the two qubits of the origin. -/
def frontier : List (ℕ × ℕ × ℕ) :=
  ClusterSearch.expandBranch (ClusterSearch.expand col nbr (2 ^ 10 - 1) 4 1 1)
    col [0, 1] 0

/-- The search (15 nodes). -/
theorem grow_frontier : ∀ x ∈ frontier,
    ClusterSearch.grow col nbr (2 ^ 10 - 1) 4 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- **Every `X`-logical operator outside the stabilizer has weight at least `3`.** -/
theorem xDistGE : css.XDistGE 3 :=
  ClusterSearch.xDistGE_bivariateBicycle_of_grow (K := 1) qubitEquiv checkEquiv matrix
    matrix_castAdd numLogical matrixCode_single rowMask rowMask_spec maskCode_rowMask xMask
    maskCode_xMask_syndrome maskCode_xMask_logical (fun i c hc h => nbr_spec i ⟨c, hc⟩ h)
    pop_col_le (ClusterSearch.branch_grow_of_expand (D := 1) grow_frontier)
    (by decide +kernel) (by decide +kernel)

/-! #### A logical operator of weight `3` -/

/-- A weight-`3` `X`-logical operator. -/
def logicalX : (ZMod 2 × ZMod 5) ⊕ (ZMod 2 × ZMod 5) → F2 :=
  Sum.elim (finsetIndicator {(0, 2)}) (finsetIndicator {(0, 0), (1, 3)})

/-- A `Z`-logical operator anticommuting with `logicalX`. -/
def logicalZ : (ZMod 2 × ZMod 5) ⊕ (ZMod 2 × ZMod 5) → F2 :=
  Sum.elim (finsetIndicator {(1, 1), (1, 2)}) (finsetIndicator {(0, 2), (1, 1), (1, 2), (1, 3), (1,
      4)})

/-- **The distance is `3`.** -/
theorem distance : css.toStabCode.distance = 3 := by
  rw [css, CSSCode.distance_bivariateBicycle]
  refine le_antisymm ?_ (CSSCode.le_xDistance_iff.2 xDistGE)
  have hle := CSSCode.xDistance_le_of_anticomm (bbHX_mul_bbHZ_transpose 2 5 A B)
    (x := logicalX) (z := logicalZ) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hwt : hammingNorm logicalX = 3 := by decide +kernel
  rw [hwt] at hle
  exact hle

end HighBase

namespace HighCover

/-- Support of `A` in `ZMod 2 × ZMod 10`. -/
def A : Finset (ZMod 2 × ZMod 10) := {(0, 0), (0, 8), (1, 2), (1, 3)}

/-- Support of `B` in `ZMod 2 × ZMod 10`. -/
def B : Finset (ZMod 2 × ZMod 10) := {(0, 0), (0, 1), (1, 7), (1, 0)}

/-- The `[[40, 4, 7]]` bivariate bicycle code. -/
def css : CSSCode ((ZMod 2 × ZMod 10) ⊕ (ZMod 2 × ZMod 10)) := CSSCode.bivariateBicycle 2 10 A B

/-! #### The number of logical qubits -/

/-- Independent rows of `A` and `B`, as bit masks in the order `gridEquiv`. -/
def kH : Matrix (Fin 18) (ZMod 2 × ZMod 10) F2 := bitMatG 2 10 18 [393221, 786442, 525332, 3112,
    6224, 12448, 24896, 49792, 98561, 5504, 11008, 20993, 40963, 81926, 163852, 327704, 655408,
    263264]
/-- The rows of `A` among them. -/
def kEA : Matrix (Fin 18) (ZMod 2 × ZMod 10) F2 := bitMatG 2 10 18 [1, 2, 4, 8, 16, 32, 64, 128,
    256, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144]
/-- The rows of `B` among them. -/
def kEB : Matrix (Fin 18) (ZMod 2 × ZMod 10) F2 := bitMatG 2 10 18 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0]
/-- A basis of `ker A ∩ ker B`. -/
def kG : Matrix (Fin 2) (ZMod 2 × ZMod 10) F2 := bitMatG 2 10 2 [1023, 1047552]
/-- A right inverse of `kH`. -/
def kRH : Matrix (ZMod 2 × ZMod 10) (Fin 18) F2 := bitMatGT 2 10 18 [140190, 104797, 70363, 1576,
    143310, 98813, 74651, 26455, 192207, 0, 212241, 178892, 112265, 20483, 236823, 260800, 210577,
    175667, 106359, 0]
/-- A right inverse of `kG`. -/
def kRG : Matrix (ZMod 2 × ZMod 10) (Fin 2) F2 := bitMatGT 2 10 2 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2,
    0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- **The code encodes `4` logical qubits.** -/
theorem numLogical : css.toStabCode.numLogical = 4 := by
  rw [css, CSSCode.numLogical_bivariateBicycle,
    finrank_inf_ofCheck_of_cert kH kEA kEB kG kRH kRG (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)]
  simp

/-! #### The search -/

/-- The two qubits of each group element in turn. -/
def interleave : Fin 40 ≃ Fin 40 where
  toFun i := ⟨if i.val < 20 then 2 * i.val else 2 * (i.val - 20) + 1, by split_ifs <;> omega⟩
  invFun j := ⟨if j.val % 2 = 0 then j.val / 2 else 20 + j.val / 2, by split_ifs <;> omega⟩
  left_inv i := by
    ext
    dsimp only
    split_ifs <;> omega
  right_inv j := by
    ext
    dsimp only
    split_ifs <;> omega

/-- The qubits in a row. -/
def qubitEquiv : ((ZMod 2 × ZMod 10) ⊕ (ZMod 2 × ZMod 10)) ≃ Fin 40 :=
  ((Equiv.sumCongr (gridEquiv 2 10) (gridEquiv 2 10)).trans finSumFinEquiv).trans interleave

/-- The `Z`-checks in the opposite order. -/
def checkEquiv : Fin 20 ≃ ZMod 2 × ZMod 10 :=
  Fin.revPerm.trans (gridEquiv 2 10).symm

/-- `4` `Z`-logical operators, as bit masks of the qubits. -/
def zMask : Fin 4 → ℕ :=
  ![130149253126, 267147804683, 354070560777, 1074089951246]

/-- The matrix of the search: the `Z`-checks, then the `Z`-logical operators. -/
def matrix : Matrix (Fin (20 + 4)) (Fin 40) F2 :=
  Matrix.of fun r q => Fin.addCases (fun j => bbHZ 2 10 A B (checkEquiv j) (qubitEquiv.symm q))
    (fun j => if (zMask j).testBit q then 1 else 0) r

theorem matrix_castAdd (j : Fin 20) (q : Fin 40) :
    matrix (Fin.castAdd 4 j) q = bbHZ 2 10 A B (checkEquiv j) (qubitEquiv.symm q) := by
  simp [matrix]

/-- The codes of the qubits, `24` bits each. -/
def colTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x0000000000000000803101c20403a06202f40806b0c00538100cf1800a002418,
     0x030014504830660028e090601c00509120c02804a0324180900d40e48300001a,
     0x8009020104040c000c810808180019020014300032040028600060090050c000,
     0xc01200a180018024014300030048028201060090e500039c0120ba0006680640]

/-- The code of a qubit. -/
def col (q : ℕ) : ℕ := (colTable >>> (24 * q)) % 2 ^ 24

theorem matrixCode_single (i : Fin 40) :
    ClusterSearch.matrixCode matrix (Pi.single i 1) = col i := by
  rw [ClusterSearch.matrixCode, Matrix.mulVec_single_one]
  revert i
  decide +kernel

/-- The 8 qubits of each `Z`-check, a byte each. -/
def nbrTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x221b191411020100241d1b1613040302261f1d1806050401211f1a1408070603,
     0x23211c160a09080525231e180c0b0a072725201a0e0d0c0927221c15100f0e0b,
     0x241e17151211100d2620191713120f00251615140e0705002718171610090702,
     0x1a191815120b09041c1b1a170d0b06001e1d1c190f0d0802201f1e1b110f0a04,
     0x2221201d13110c062423221f130e080126252421100a030127262314120c0503]

/-- The qubits of a `Z`-check. -/
def nbr (c : ℕ) : List ℕ :=
  let x := nbrTable >>> (64 * c)
  [x % 256, (x >>> 8) % 256, (x >>> 16) % 256, (x >>> 24) % 256, (x >>> 32) % 256, (x >>> 40) % 256,
      (x >>> 48) % 256, (x >>> 56) % 256]

theorem nbr_spec : ∀ (i : Fin 40) (c : Fin 20), (col i).testBit c = true → i.val ∈ nbr c := by
  decide +kernel

theorem pop_col_le : ∀ i : Fin 40, SyndromeSearch.pop 20 (col i &&& (2 ^ 20 - 1)) ≤ 4 := by
  decide +kernel

/-- The `X`-checks, `40` bits each, by the numbering `gridEquiv`. -/
def rowTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x00000000000000000000000000000000000000000000000000000000e0004850,
     0x2038001214084e00008502138008214004e00208500138008214004e00208500,
     0x138408210004e50208800131408285020e00042140838001085024e000821401,
     0x38002085004e00082140138002085004e04082100138502080004e1408280013]

/-- The `X`-check of a group element, as a bit mask of the qubits. -/
def rowMask (g : ZMod 2 × ZMod 10) : ℕ := (rowTable >>> (40 * (gridEquiv 2 10 g).val)) % 2 ^ 40

theorem rowMask_spec : ∀ (g : ZMod 2 × ZMod 10) (q : Fin 40),
    bbHX 2 10 A B g (qubitEquiv.symm q) = if (rowMask g).testBit q then 1 else 0 := by
  decide +kernel

theorem maskCode_rowMask : ∀ g : ZMod 2 × ZMod 10,
    ClusterSearch.maskCode col 40 (rowMask g) >>> 20 = 0 := by
  decide +kernel

/-- `4` `X`-logical operators, as bit masks of the qubits. -/
def xMask : Fin 4 → ℕ :=
  ![208532406273, 159370969090, 1061523816464, 1078548496416]

theorem maskCode_xMask_syndrome : ∀ i : Fin 4,
    ClusterSearch.maskCode col 40 (xMask i) &&& (2 ^ 20 - 1) = 0 := by
  decide +kernel

theorem maskCode_xMask_logical : ∀ i j : Fin 4,
    (ClusterSearch.maskCode col 40 (xMask i)).testBit (20 + j) = decide (i = j) := by
  decide +kernel

/-- The open nodes of the search 1 level below the two qubits of the origin. -/
def frontier : List (ℕ × ℕ × ℕ) :=
  ClusterSearch.expandBranch (ClusterSearch.expand col nbr (2 ^ 20 - 1) 4 1 5)
    col [0, 1] 0

/-- The search (6227 nodes). -/
theorem grow_frontier : ∀ x ∈ frontier,
    ClusterSearch.grow col nbr (2 ^ 20 - 1) 4 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- **Every `X`-logical operator outside the stabilizer has weight at least `7`.** -/
theorem xDistGE : css.XDistGE 7 :=
  ClusterSearch.xDistGE_bivariateBicycle_of_grow (K := 5) qubitEquiv checkEquiv matrix
    matrix_castAdd numLogical matrixCode_single rowMask rowMask_spec maskCode_rowMask xMask
    maskCode_xMask_syndrome maskCode_xMask_logical (fun i c hc h => nbr_spec i ⟨c, hc⟩ h)
    pop_col_le (ClusterSearch.branch_grow_of_expand (D := 1) grow_frontier)
    (by decide +kernel) (by decide +kernel)

/-! #### A logical operator of weight `7` -/

/-- A weight-`7` `X`-logical operator. -/
def logicalX : (ZMod 2 × ZMod 10) ⊕ (ZMod 2 × ZMod 10) → F2 :=
  Sum.elim (finsetIndicator {(1, 0), (1, 1), (1, 5)}) (finsetIndicator {(0, 2), (0, 3), (0, 8), (1,
      4)})

/-- A `Z`-logical operator anticommuting with `logicalX`. -/
def logicalZ : (ZMod 2 × ZMod 10) ⊕ (ZMod 2 × ZMod 10) → F2 :=
  Sum.elim (finsetIndicator {(0, 0), (1, 2), (1, 7), (1, 8)}) (finsetIndicator {(1, 3), (1, 4), (1,
      6), (1, 8), (1, 9)})

/-- **The distance is `7`.** -/
theorem distance : css.toStabCode.distance = 7 := by
  rw [css, CSSCode.distance_bivariateBicycle]
  refine le_antisymm ?_ (CSSCode.le_xDistance_iff.2 xDistGE)
  have hle := CSSCode.xDistance_le_of_anticomm (bbHX_mul_bbHZ_transpose 2 10 A B)
    (x := logicalX) (z := logicalZ) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hwt : hammingNorm logicalX = 7 := by decide +kernel
  rw [hwt] at hle
  exact hle

end HighCover
/-! ### Tanner graphs and their coverings -/

/-- The vertices of the Tanner graph of a bivariate bicycle code: the qubits, then the `X`-checks
and the `Z`-checks. -/
abbrev TannerV (ℓ m : ℕ) := ((ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m)) ⊕
  ((ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m))

/-- The Tanner graph of a CSS code with check matrices `HX` and `HZ`: a qubit is joined to the
checks that act on it. -/
def tannerAdj {ι ρX ρZ : Type*} (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) :
    ι ⊕ (ρX ⊕ ρZ) → ι ⊕ (ρX ⊕ ρZ) → Prop
  | .inl q, .inr (.inl c) => HX c q = 1
  | .inl q, .inr (.inr c) => HZ c q = 1
  | .inr (.inl c), .inl q => HX c q = 1
  | .inr (.inr c), .inl q => HZ c q = 1
  | _, _ => False

instance {ι ρX ρZ : Type*} (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) :
    DecidableRel (tannerAdj HX HZ)
  | .inl _, .inl _ => isFalse id
  | .inl _, .inr (.inl _) => inferInstanceAs (Decidable (_ = _))
  | .inl _, .inr (.inr _) => inferInstanceAs (Decidable (_ = _))
  | .inr (.inl _), .inl _ => inferInstanceAs (Decidable (_ = _))
  | .inr (.inr _), .inl _ => inferInstanceAs (Decidable (_ = _))
  | .inr (.inl _), .inr _ => isFalse id
  | .inr (.inr _), .inr _ => isFalse id

/-- The Tanner graph of the bivariate bicycle code `(ℓ, m, A, B)`. -/
def bbTanner (ℓ m : ℕ) [NeZero ℓ] [NeZero m] (A B : Finset (ZMod ℓ × ZMod m)) :
    TannerV ℓ m → TannerV ℓ m → Prop :=
  tannerAdj (bbHX ℓ m A B) (bbHZ ℓ m A B)

instance (ℓ m : ℕ) [NeZero ℓ] [NeZero m] (A B : Finset (ZMod ℓ × ZMod m)) :
    DecidableRel (bbTanner ℓ m A B) :=
  inferInstanceAs (DecidableRel (tannerAdj _ _))

/-- **Covering graph** (Definition "Covering Graph" of arXiv:2511.13560): `p` is surjective and
restricts, at every vertex `v`, to a bijection from the neighbours of `v` onto the neighbours of
`p v`. -/
def IsCovering {V V' : Type*} (adj' : V' → V' → Prop) (adj : V → V → Prop) (p : V' → V) : Prop :=
  Function.Surjective p ∧ ∀ v, Set.BijOn p {w | adj' v w} {w | adj (p v) w}

/-- The covering is `h`-sheeted: every fibre has `h` elements. -/
def IsSheeted {V V' : Type*} (p : V' → V) (h : ℕ) : Prop :=
  ∀ v, Nat.card (p ⁻¹' {v}) = h

/-- A covering from finite data: the image of each neighbourhood is the neighbourhood of the image,
with as many elements. -/
theorem isCovering_of_finset {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V]
    {adj' : V' → V' → Prop} {adj : V → V → Prop} [DecidableRel adj'] [DecidableRel adj]
    {p : V' → V} (hs : ∀ v, ∃ v', p v' = v)
    (h : ∀ v, (univ.filter (adj' v)).image p = univ.filter (adj (p v)) ∧
      (univ.filter (adj' v)).card = (univ.filter (adj (p v))).card) :
    IsCovering adj' adj p := by
  refine ⟨hs, fun v => ?_⟩
  obtain ⟨himg, hcard⟩ := h v
  have hinj : Set.InjOn p (univ.filter (adj' v) : Set V') := by
    rw [← Finset.card_image_iff, himg, hcard]
  refine ⟨fun w hw => ?_, by simpa using hinj, fun w hw => ?_⟩
  · have : p w ∈ (univ.filter (adj' v)).image p := Finset.mem_image_of_mem p (by simpa using hw)
    rw [himg] at this
    simpa using this
  · have : w ∈ univ.filter (adj (p v)) := by simpa using hw
    rw [← himg] at this
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 this
    exact ⟨u, by simpa using hu, rfl⟩

/-- An `h`-sheeted covering from finite data. -/
theorem isSheeted_of_finset {V V' : Type*} [Fintype V'] [DecidableEq V] {p : V' → V} {h : ℕ}
    (hc : ∀ v, (univ.filter fun v' => p v' = v).card = h) : IsSheeted p h := by
  intro v
  have hv : p ⁻¹' {v} = ↑(univ.filter fun v' => p v' = v) := by
    ext
    simp
  rw [← hc v, hv, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Reduction from `ZMod ℓ' × ZMod m'` to `ZMod ℓ × ZMod m`. -/
def reduce (ℓ m ℓ' m' : ℕ) (g : ZMod ℓ' × ZMod m') : ZMod ℓ × ZMod m :=
  ((g.1.val : ZMod ℓ), (g.2.val : ZMod m))

/-- The map of Tanner graphs induced by `reduce`, on qubits and on checks. -/
def coverMap (ℓ m ℓ' m' : ℕ) : TannerV ℓ' m' → TannerV ℓ m :=
  Sum.map (Sum.map (reduce ℓ m ℓ' m') (reduce ℓ m ℓ' m'))
    (Sum.map (reduce ℓ m ℓ' m') (reduce ℓ m ℓ' m'))

/-! ### The conjecture -/

/-- **The conjecture of arXiv:2511.13560** (Conjecture in Section 4: "*All* `h`-cover BB codes obey
`d ≤ d_h ≤ hd`"), for codes that encode at least one qubit: if the Tanner graph of the bivariate
bicycle code `(ℓ', m', A', B')` is an `h`-sheeted covering of the Tanner graph of `(ℓ, m, A, B)`,
then the distances satisfy `d ≤ d_h ≤ h d`. -/
def BBCoverConjecture : Prop :=
  ∀ (ℓ m ℓ' m' : ℕ) [NeZero ℓ] [NeZero m] [NeZero ℓ'] [NeZero m']
    (A B : Finset (ZMod ℓ × ZMod m)) (A' B' : Finset (ZMod ℓ' × ZMod m')) (h : ℕ)
    (p : TannerV ℓ' m' → TannerV ℓ m),
    IsCovering (bbTanner ℓ' m' A' B') (bbTanner ℓ m A B) p → IsSheeted p h →
    0 < (CSSCode.bivariateBicycle ℓ m A B).toStabCode.numLogical →
    0 < (CSSCode.bivariateBicycle ℓ' m' A' B').toStabCode.numLogical →
    (CSSCode.bivariateBicycle ℓ m A B).toStabCode.distance ≤
        (CSSCode.bivariateBicycle ℓ' m' A' B').toStabCode.distance ∧
      (CSSCode.bivariateBicycle ℓ' m' A' B').toStabCode.distance ≤
        h * (CSSCode.bivariateBicycle ℓ m A B).toStabCode.distance

/-! ### The lower bound fails: a `2`-cover `[[48, 2, 4]]` of a `[[24, 2, 5]]` code -/

/-- The Tanner graph of `LowCover` is a covering of the Tanner graph of `LowBase`. -/
theorem low_isCovering :
    IsCovering (bbTanner 6 4 LowCover.A LowCover.B) (bbTanner 3 4 LowBase.A LowBase.B)
      (coverMap 3 4 6 4) :=
  isCovering_of_finset (by decide +kernel) (by decide +kernel)

/-- The covering is `2`-sheeted. -/
theorem low_isSheeted : IsSheeted (coverMap 3 4 6 4) 2 :=
  isSheeted_of_finset (by decide +kernel)

/-- **The lower bound `d ≤ d_h` fails**: the `2`-cover `LowCover` of `LowBase` encodes as many
qubits, `k_h = k = 2`, and has distance `4 < 5`. -/
theorem low_counterexample :
    IsCovering (bbTanner 6 4 LowCover.A LowCover.B) (bbTanner 3 4 LowBase.A LowBase.B)
        (coverMap 3 4 6 4) ∧ IsSheeted (coverMap 3 4 6 4) 2 ∧
      LowBase.css.toStabCode.numLogical = 2 ∧ LowCover.css.toStabCode.numLogical = 2 ∧
      LowBase.css.toStabCode.distance = 5 ∧ LowCover.css.toStabCode.distance = 4 :=
  ⟨low_isCovering, low_isSheeted, LowBase.numLogical, LowCover.numLogical, LowBase.distance,
    LowCover.distance⟩

/-! ### The upper bound fails: a `2`-cover `[[40, 4, 7]]` of a `[[20, 4, 3]]` code -/

/-- The Tanner graph of `HighCover` is a covering of the Tanner graph of `HighBase`. -/
theorem high_isCovering :
    IsCovering (bbTanner 2 10 HighCover.A HighCover.B) (bbTanner 2 5 HighBase.A HighBase.B)
      (coverMap 2 5 2 10) :=
  isCovering_of_finset (by decide +kernel) (by decide +kernel)

/-- The covering is `2`-sheeted. -/
theorem high_isSheeted : IsSheeted (coverMap 2 5 2 10) 2 :=
  isSheeted_of_finset (by decide +kernel)

/-- **The upper bound `d_h ≤ h d` fails**: the `2`-cover `HighCover` of `HighBase` encodes as
many qubits, `k_h = k = 4`, and has distance `7 > 2 · 3`. -/
theorem high_counterexample :
    IsCovering (bbTanner 2 10 HighCover.A HighCover.B) (bbTanner 2 5 HighBase.A HighBase.B)
        (coverMap 2 5 2 10) ∧ IsSheeted (coverMap 2 5 2 10) 2 ∧
      HighBase.css.toStabCode.numLogical = 4 ∧ HighCover.css.toStabCode.numLogical = 4 ∧
      HighBase.css.toStabCode.distance = 3 ∧ HighCover.css.toStabCode.distance = 7 :=
  ⟨high_isCovering, high_isSheeted, HighBase.numLogical, HighCover.numLogical, HighBase.distance,
    HighCover.distance⟩

/-- **Both bounds of the conjecture fail.** -/
theorem not_lower_and_not_upper :
    ¬ (LowBase.css.toStabCode.distance ≤ LowCover.css.toStabCode.distance) ∧
      ¬ (HighCover.css.toStabCode.distance ≤ 2 * HighBase.css.toStabCode.distance) := by
  rw [LowBase.distance, LowCover.distance, HighBase.distance, HighCover.distance]
  constructor <;> decide

end BBCover

open BBCover in
/-- **The conjecture of arXiv:2511.13560 is false**, already for `2`-sheeted covers with
`k_h = k`. -/
theorem not_BBCoverConjecture : ¬ BBCoverConjecture := by
  intro h
  have := (h 3 4 6 4 LowBase.A LowBase.B LowCover.A LowCover.B 2 (coverMap 3 4 6 4) low_isCovering
    low_isSheeted (by rw [← LowBase.css, LowBase.numLogical]; decide)
    (by rw [← LowCover.css, LowCover.numLogical]; decide)).1
  exact not_lower_and_not_upper.1 this
