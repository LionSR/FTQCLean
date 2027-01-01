/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Cluster
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Search90Chunk0

/-!
# The `[[90, 8, 10]]` bivariate bicycle code

The bivariate bicycle code with `ℓ = 15`, `m = 3`, `A = x⁹ + y + y²` and `B = 1 + x² + x⁷`
(Bravyi et al., Nature 2024, Table 1) is certified with all its parameters: `90` qubits, `8`
logical qubits and distance `10`, with checks of weight `6`.

The lower bound on the distance uses the translations of the group, which preserve the code
(`FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.TwoBlockShift`): an `X`-logical operator outside
the stabilizer can be translated to contain a qubit of the origin. The search `ClusterSearch.grow`
grows clusters of qubits from the two qubits of the origin along the flipped `Z`-checks, and shows
that every vector of the kernel of the `Z`-checks with such a qubit and weight at most nine has zero
parity with eight `Z`-logical operators, so it is a stabilizer. The search cuts a branch when more
checks are flipped than the remaining qubits can restore, and visits 47,138 nodes, checked in
`FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Search90Chunk0`.

## Main statements

* `BB90.numLogical`: the code encodes `8` logical qubits.
* `BB90.xDistGE`: every `X`-logical operator outside the stabilizer has weight at least `10`.
* `BB90.distance`: the code has distance `10`, which certifies `[[90, 8, 10]]`.

Source: S. Bravyi, A. W. Cross, J. M. Gambetta, D. Maslov, P. Rall, and T. J. Yoder,
*High-threshold and low-overhead fault-tolerant quantum memory*, Nature 627, 778–782 (2024),
arXiv:2308.07915v2, Table 1.
-/

open Matrix

namespace BB90

/-- The `[[90, 8, 10]]` bivariate bicycle code. -/
def css : CSSCode ((ZMod 15 × ZMod 3) ⊕ (ZMod 15 × ZMod 3)) :=
  CSSCode.bivariateBicycle 15 3 A B

/-- The code has `90` physical qubits. -/
theorem card_qubits :
    Fintype.card ((ZMod 15 × ZMod 3) ⊕ (ZMod 15 × ZMod 3)) = 90 := by
  simp

/-- Every `X`-check has weight `6`. -/
theorem checkWeight_X (g : ZMod 15 × ZMod 3) :
    hammingNorm ((bbHX 15 3 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHX]
  decide

/-- Every `Z`-check has weight `6`. -/
theorem checkWeight_Z (g : ZMod 15 × ZMod 3) :
    hammingNorm ((bbHZ 15 3 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHZ]
  decide

/-! ### The number of logical qubits -/

private def kMask : Fin 4 → ℕ :=
  ![0x1b0d86c361b, 0x2d168b45a2d, 0xc361b0d86c3, 0x145a2d168b45]

private def piv : Fin 4 → Fin 45 :=
  ![40, 41, 43, 44]

private def selList : List (Fin 45 ⊕ Fin 45) :=
  [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7,
    Sum.inl 8, Sum.inl 9, Sum.inl 10, Sum.inl 11, Sum.inl 12, Sum.inl 13, Sum.inl 14, Sum.inl 15,
    Sum.inl 16, Sum.inl 17, Sum.inl 18, Sum.inl 19, Sum.inl 20, Sum.inl 21, Sum.inl 22,
    Sum.inl 23, Sum.inl 24, Sum.inl 25, Sum.inl 26, Sum.inl 27, Sum.inl 28, Sum.inl 29,
    Sum.inl 30, Sum.inl 31, Sum.inl 32, Sum.inl 33, Sum.inl 34, Sum.inl 35, Sum.inl 36,
    Sum.inl 39, Sum.inl 42, Sum.inr 0, Sum.inr 1]

private def sel : Fin 41 → Fin 45 ⊕ Fin 45 :=
  fun i => selList.get ⟨i.val, by
    have hlen : selList.length = 41 := by decide
    omega⟩

private def rMaskArr : List ℕ :=
  [0x8006e001c0, 0x100020001c0, 0x1803ce00000, 0x1c0c00030, 0x1c0400028, 0x1c0800018, 0xe06000180,
    0xe02000140, 0xe040000c0, 0x903ef801c6, 0x110221807c6, 0x1902cf80a06, 0x2000000000,
    0x20c0803018, 0x2140405028, 0x4000000000, 0x46040180c0, 0x4a02028140, 0x803ee001c1,
    0x1003a0001c2, 0x18004e00004, 0xc00038, 0x400038, 0x800038, 0x60001c0, 0x20001c0, 0x40001c0,
    0x800ee00fc0, 0x10012000fc0, 0x1801ce00e00, 0x180c07030, 0x140407028, 0xc0807018, 0xc06038180,
    0xa02038140, 0x6040380c0, 0x803ee401c6, 0x1003a0801c5, 0x18004f00003, 0xe00000, 0x0, 0x0,
    0x7000000, 0x0, 0x0]

private def rMask : Fin 45 → ℕ :=
  fun u => rMaskArr.get ⟨u.val, by
    have hlen : rMaskArr.length = 45 := by decide
    omega⟩

/-- `ker A ∩ ker B` has dimension `4`. -/
theorem finrank_ker_inf :
    Module.finrank F2
      ↥(LinearCode.ofCheck (circMatrix (bbPoly 15 3 A)) ⊓
        LinearCode.ofCheck (circMatrix (bbPoly 15 3 B))) = 4 := by
  exact finrank_inf_ofCheck_triple_eq_of_bitmasks (gridEquiv 15 3) (by omega : 41 + 4 = 45)
    (a₀ := (9, 0)) (a₁ := (0, 1)) (a₂ := (0, 2))
    (b₀ := (0, 0)) (b₁ := (2, 0)) (b₂ := (7, 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    kMask piv sel rMask (by decide) (by decide) (by decide) (by decide)

/-- **The code encodes `8` logical qubits** (Bravyi et al., Table 1). -/
theorem numLogical : css.toStabCode.numLogical = 8 := by
  rw [css, CSSCode.numLogical_bivariateBicycle, finrank_ker_inf]

/-! ### The search -/

/-- The search from every open node of `frontier`, from the chunks. -/
theorem grow_frontier : ∀ x ∈ frontier,
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true :=
  SyndromeSearch.forall_mem_of_chunks (F := frontier) (a := 0)
    (P := fun x : ℕ × ℕ × ℕ => ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true)
    (bs := [4, 8, 12, 17, 22, 27, 32, 36, 40, 46, 49])
    ⟨search0, search1, search2, search3, search4, search5, search6, search7, search8, search9,
      search10, frontier_drop⟩

/-- **Every `X`-logical operator outside the stabilizer has weight at least `10`.** -/
theorem xDistGE : css.XDistGE 10 :=
  ClusterSearch.xDistGE_bivariateBicycle_of_grow (K := 8) qubitEquiv checkEquiv matrix
    matrix_castAdd numLogical matrixCode_single rowMask rowMask_spec maskCode_rowMask xMask
    maskCode_xMask_syndrome maskCode_xMask_logical (fun i c hc h => nbr_spec i ⟨c, hc⟩ h)
    pop_col_le (ClusterSearch.branch_grow_of_expand (D := 2) grow_frontier)
    (by decide +kernel) (by decide +kernel)

/-! ### A logical operator of weight `10` -/

/-- A weight-`10` `X`-logical operator. -/
def logicalX : (ZMod 15 × ZMod 3) ⊕ (ZMod 15 × ZMod 3) → F2 :=
  Sum.elim (F2.indicator {(0, 0), (0, 1), (2, 0), (2, 1)})
    (F2.indicator {(2, 0), (2, 1), (4, 0), (4, 1), (13, 0), (13, 1)})

/-- A `Z`-logical operator anticommuting with `logicalX`. -/
def logicalZ : (ZMod 15 × ZMod 3) ⊕ (ZMod 15 × ZMod 3) → F2 :=
  Sum.elim (F2.indicator
    {(0, 0), (0, 2), (3, 0), (3, 2), (6, 0), (6, 2), (9, 0), (9, 2), (12, 0), (12, 2)}) 0

/-- **The `X`-distance is `10`.** -/
theorem xDistance : css.xDistance = 10 := by
  refine le_antisymm ?_ (CSSCode.le_xDistance_iff.2 xDistGE)
  have hle := CSSCode.xDistance_le_of_anticomm (bbHX_mul_bbHZ_transpose 15 3 A B)
    (x := logicalX) (z := logicalZ) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hwt : hammingNorm logicalX = 10 := by decide +kernel
  rw [hwt] at hle
  exact hle

/-- The `Z`-distance is `10`. -/
theorem zDistance : css.zDistance = 10 := by
  rw [css, ← CSSCode.xDistance_eq_zDistance_bivariateBicycle 15 3 A B]
  exact xDistance

/-- **The distance is `10`**, which certifies `[[90, 8, 10]]`. -/
theorem distance : css.toStabCode.distance = 10 := by
  rw [css, CSSCode.distance_bivariateBicycle 15 3 A B]
  exact xDistance

end BB90
