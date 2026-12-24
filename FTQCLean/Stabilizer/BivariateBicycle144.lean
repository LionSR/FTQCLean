/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BivariateBicycleCluster
import FTQCLean.Stabilizer.BB144.Search0
import FTQCLean.Stabilizer.BB144.Search1
import FTQCLean.Stabilizer.BB144.Search2
import FTQCLean.Stabilizer.BB144.Search3
import FTQCLean.Stabilizer.BB144.Search4
import FTQCLean.Stabilizer.BB144.Search5
import FTQCLean.Stabilizer.BB144.Search6

/-!
# The gross code `[[144, 12, 12]]`

The gross code is the bivariate bicycle code with `ℓ = 12`, `m = 6`, `A = x³ + y + y²` and
`B = y³ + x + x²` (Bravyi et al., Nature 2024, Table 1). It is certified with all its
parameters: `144` qubits, `12` logical qubits and distance `12`, with checks of weight `6`.

The lower bound on the distance uses the translations of the group, which preserve the code
(`FTQCLean.Stabilizer.TwoBlockShift`): an `X`-logical operator outside the stabilizer can be
translated to contain a qubit of the origin. The search `ClusterSearch.grow` grows clusters of
qubits from the two qubits of the origin along the flipped `Z`-checks, and shows that every vector
of the kernel of the `Z`-checks with such a qubit and weight at most eleven has zero parity with
twelve `Z`-logical operators, so it is a stabilizer. The search cuts a branch when more checks are
flipped than the remaining qubits can restore, and visits 393,381 nodes, checked in 7 chunks in
`FTQCLean.Stabilizer.BB144.Search0` and the following files.

## Main statements

* `BB144.numLogical`: the code encodes `12` logical qubits.
* `BB144.xDistGE`: every `X`-logical operator outside the stabilizer has weight at least `12`.
* `BB144.distance`: the code has distance `12`, which certifies `[[144, 12, 12]]`.

Source: S. Bravyi, A. W. Cross, J. M. Gambetta, D. Maslov, P. Rall, and T. J. Yoder,
*High-threshold and low-overhead fault-tolerant quantum memory*, Nature 627, 778–782 (2024),
arXiv:2308.07915v2, Table 1.
-/

open Matrix

namespace BB144

/-- The gross code `[[144, 12, 12]]`. -/
def css : CSSCode ((ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6)) :=
  CSSCode.bivariateBicycle 12 6 A B

/-- The code has `144` physical qubits. -/
theorem card_qubits :
    Fintype.card ((ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6)) = 144 := by
  simp

/-- Every `X`-check has weight `6`. -/
theorem checkWeight_X (g : ZMod 12 × ZMod 6) :
    hammingNorm ((bbHX 12 6 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHX]
  decide

/-- Every `Z`-check has weight `6`. -/
theorem checkWeight_Z (g : ZMod 12 × ZMod 6) :
    hammingNorm ((bbHZ 12 6 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHZ]
  decide

/-! ### The number of logical qubits -/

private def kMask : Fin 6 → ℕ :=
  ![0x1b6c06db01b6c06db, 0x2db40b6d02db40b6d, 0x14f9de89114f9de891, 0x28553c7b928553c7b9,
    0x4453e77a24453e77a2, 0x88a78ff0588a78ff05]

private def piv : Fin 6 → Fin 72 :=
  ![64, 65, 68, 69, 70, 71]

private def selList : List (Fin 72 ⊕ Fin 72) :=
  [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7,
    Sum.inl 8, Sum.inl 9, Sum.inl 10, Sum.inl 11, Sum.inl 12, Sum.inl 13, Sum.inl 14, Sum.inl 15,
    Sum.inl 16, Sum.inl 17, Sum.inl 18, Sum.inl 19, Sum.inl 20, Sum.inl 21, Sum.inl 22,
    Sum.inl 23, Sum.inl 24, Sum.inl 25, Sum.inl 26, Sum.inl 27, Sum.inl 28, Sum.inl 29,
    Sum.inl 30, Sum.inl 31, Sum.inl 32, Sum.inl 33, Sum.inl 34, Sum.inl 35, Sum.inl 36,
    Sum.inl 37, Sum.inl 38, Sum.inl 39, Sum.inl 40, Sum.inl 41, Sum.inl 42, Sum.inl 43,
    Sum.inl 44, Sum.inl 45, Sum.inl 46, Sum.inl 47, Sum.inl 48, Sum.inl 49, Sum.inl 50,
    Sum.inl 51, Sum.inl 52, Sum.inl 53, Sum.inl 54, Sum.inl 55, Sum.inl 60, Sum.inl 61,
    Sum.inl 66, Sum.inl 67, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 6, Sum.inr 7]

private def sel : Fin 66 → Fin 72 ⊕ Fin 72 :=
  fun i => selList.get ⟨i.val, by
    have hlen : selList.length = 66 := by decide
    omega⟩

private def rMaskArr : List ℕ :=
  [0x3500003ffffaaad40, 0x500003ffffa95540, 0xa00003ffff56aa80, 0x19000fc002a000e40,
    0x3f00003f000a807c0, 0x1c000fc0fd5015b00, 0xfc0015000c00, 0x18000000fc0015600,
    0x2500003f03fabf940, 0x2500003f03fabfd40, 0x2500003f03fabf540, 0x3d000ffffd5aaab40,
    0x3f000540030000, 0x3f000540034000, 0x3f00054003c000, 0x3f00054002c000, 0x3f00054000c000,
    0x3f000a80018000, 0x230c0ffbfd5995cd1, 0x290c0fc402adff651, 0x300c0004000fff811,
    0xf0c003b00017ffd1, 0x130c0ffbfd596a4d1, 0x260c0fc402a380991, 0x18300ec0fe6015a40,
    0x3d300efffddaaa300, 0x18300ec0fea015e40, 0x3d300efffc5aaab00, 0x300100030000040,
    0x300ec0024000c40, 0xc04000cc0005000, 0xc3b000880039000, 0xc04000fc0015000, 0xc3b000e80019000,
    0xc04000c00001000, 0xc3b000900031000, 0x35040000ffffead70, 0x5080000fff015561,
    0xa040033fff16aab0, 0x19080fd802a800e61, 0x3f04003c000b807f0, 0x1c080fc6fd5215b21,
    0x100000000000000, 0x18200fc0fea015e40, 0x2510033f02fabf540, 0x2520063f01fabf500,
    0x251000ff03babf940, 0x3d200e7ffddaaa300, 0x400000000000000, 0x800000fc0015000,
    0x43300014000c000, 0x827000d4000d000, 0x43c00044003c000, 0x839000880039000,
    0x23000ffffd5a95cc1, 0x29000fff02aabf642, 0x3000000000003f804, 0xf000000000ffffc8,
    0x13000ffffd556a4d0, 0x26000fff02aa809a0, 0x18000fc0fea015e40, 0x3d00003ffc0aaa7c0,
    0x18000fc0fd5015b00, 0x3d00003ffffaaad40, 0x0, 0x0, 0xfc0015000, 0xfc002a000, 0x0, 0x0, 0x0,
    0x0]

private def rMask : Fin 72 → ℕ :=
  fun u => rMaskArr.get ⟨u.val, by
    have hlen : rMaskArr.length = 72 := by decide
    omega⟩

/-- `ker A ∩ ker B` has dimension `6`. -/
theorem finrank_ker_inf :
    Module.finrank F2
      ↥(LinearCode.ofCheck (circMatrix (bbPoly 12 6 A)) ⊓
        LinearCode.ofCheck (circMatrix (bbPoly 12 6 B))) = 6 := by
  exact finrank_inf_ofCheck_triple_eq_of_bitmasks (gridEquiv 12 6) (by omega : 66 + 6 = 72)
    (a₀ := (3, 0)) (a₁ := (0, 1)) (a₂ := (0, 2))
    (b₀ := (0, 3)) (b₁ := (1, 0)) (b₂ := (2, 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    kMask piv sel rMask (by decide) (by decide) (by decide) (by decide)

/-- **The code encodes `12` logical qubits** (Bravyi et al., Table 1). -/
theorem numLogical : css.toStabCode.numLogical = 12 := by
  rw [css, CSSCode.numLogical_bivariateBicycle, finrank_ker_inf]

/-! ### The search -/

/-- The search from every open node of `frontier`, from the chunks. -/
theorem grow_frontier : ∀ x ∈ frontier,
    ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true :=
  SyndromeSearch.forall_mem_of_chunks (F := frontier) (a := 0)
    (P := fun x : ℕ × ℕ × ℕ => ClusterSearch.grow col nbr (2 ^ 72 - 1) 3 x.1 x.2.1 x.2.2 = true)
    (bs := [1, 4, 5, 6, 9, 12, 15, 18, 21, 24, 25, 27, 30, 33, 36, 39, 43, 46, 48, 50, 52, 54, 56,
      58, 60, 63, 65, 68, 69, 71, 74, 76, 79, 82, 83, 85, 89, 92, 96, 99, 102, 105, 108, 111, 114,
      116, 118, 120, 122, 125, 127, 129, 132, 135, 138, 141, 143, 146, 149, 152, 153, 155, 158, 160,
      163, 166, 168, 171, 173, 175, 178, 181, 184, 187, 191, 193, 195, 198, 200, 203, 206, 208, 211,
      213, 216, 218, 220, 222, 224, 227, 229, 231, 234, 236, 238, 240])
    ⟨search0, search1, search2, search3, search4, search5, search6, search7, search8, search9,
      search10, search11, search12, search13, search14, search15, search16, search17, search18,
      search19, search20, search21, search22, search23, search24, search25, search26, search27,
      search28, search29, search30, search31, search32, search33, search34, search35, search36,
      search37, search38, search39, search40, search41, search42, search43, search44, search45,
      search46, search47, search48, search49, search50, search51, search52, search53, search54,
      search55, search56, search57, search58, search59, search60, search61, search62, search63,
      search64, search65, search66, search67, search68, search69, search70, search71, search72,
      search73, search74, search75, search76, search77, search78, search79, search80, search81,
      search82, search83, search84, search85, search86, search87, search88, search89, search90,
      search91, search92, search93, search94, search95, frontier_drop⟩

/-- **Every `X`-logical operator outside the stabilizer has weight at least `12`.** -/
theorem xDistGE : css.XDistGE 12 :=
  ClusterSearch.xDistGE_bivariateBicycle_of_grow (K := 10) qubitEquiv checkEquiv matrix
    matrix_castAdd numLogical matrixCode_single rowMask rowMask_spec maskCode_rowMask xMask
    maskCode_xMask_syndrome maskCode_xMask_logical (fun i c hc h => nbr_spec i ⟨c, hc⟩ h)
    pop_col_le (ClusterSearch.branch_grow_of_expand (D := 3) grow_frontier)
    (by decide +kernel) (by decide +kernel)

/-! ### A logical operator of weight `12` -/

/-- A weight-`12` `X`-logical operator. -/
def logicalX : (ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6) → F2 :=
  Sum.elim (finsetIndicator {(0, 0), (1, 0), (1, 3), (2, 3), (3, 0), (11, 0)})
    (finsetIndicator {(0, 0), (0, 1), (0, 5), (6, 3), (9, 1), (9, 2)})

/-- A `Z`-logical operator anticommuting with `logicalX`. -/
def logicalZ : (ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6) → F2 :=
  Sum.elim (finsetIndicator
    {(0, 1), (0, 2), (0, 3), (0, 4), (3, 0), (3, 2),
      (6, 1), (6, 2), (6, 3), (6, 4), (9, 0), (9, 2)}) 0

/-- **The `X`-distance is `12`.** -/
theorem xDistance : css.xDistance = 12 := by
  refine le_antisymm ?_ (CSSCode.le_xDistance_iff.2 xDistGE)
  have hle := CSSCode.xDistance_le_of_anticomm (bbHX_mul_bbHZ_transpose 12 6 A B)
    (x := logicalX) (z := logicalZ) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hwt : hammingNorm logicalX = 12 := by decide +kernel
  rw [hwt] at hle
  exact hle

/-- The `Z`-distance is `12`. -/
theorem zDistance : css.zDistance = 12 := by
  rw [css, ← CSSCode.xDistance_eq_zDistance_bivariateBicycle 12 6 A B]
  exact xDistance

/-- **The distance is `12`**, which certifies `[[144, 12, 12]]`. -/
theorem distance : css.toStabCode.distance = 12 := by
  rw [css, CSSCode.distance_bivariateBicycle 12 6 A B]
  exact xDistance

end BB144
