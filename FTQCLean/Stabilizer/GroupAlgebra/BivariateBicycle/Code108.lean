/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Cluster
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Search108Chunk0

/-!
# The `[[108, 8, 10]]` bivariate bicycle code

The bivariate bicycle code with `ℓ = 9`, `m = 6`, `A = x³ + y + y²` and `B = y³ + x + x²`
(Bravyi et al., Nature 2024, Table 1) is certified with all its parameters: `108` qubits, `8`
logical qubits and distance `10`, with checks of weight `6`.

The lower bound on the distance uses the translations of the group, which preserve the code
(`FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.TwoBlockShift`): an `X`-logical operator outside
the stabilizer can be translated to contain a qubit of the origin. The search `ClusterSearch.grow`
grows clusters of qubits from the two qubits of the origin along the flipped `Z`-checks, and shows
that every vector of the kernel of the `Z`-checks with such a qubit and weight at most nine has zero
parity with eight `Z`-logical operators, so it is a stabilizer. The search cuts a branch when more
checks are flipped than the remaining qubits can restore, and visits 40,884 nodes, checked in
`FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Search108Chunk0`.

## Main statements

* `BB108.numLogical`: the code encodes `8` logical qubits.
* `BB108.xDistGE`: every `X`-logical operator outside the stabilizer has weight at least `10`.
* `BB108.distance`: the code has distance `10`, which certifies `[[108, 8, 10]]`.

Source: S. Bravyi, A. W. Cross, J. M. Gambetta, D. Maslov, P. Rall, and T. J. Yoder,
*High-threshold and low-overhead fault-tolerant quantum memory*, Nature 627, 778–782 (2024),
arXiv:2308.07915v2, Table 1.
-/

open Matrix

namespace BB108

/-- The `[[108, 8, 10]]` bivariate bicycle code. -/
def css : CSSCode ((ZMod 9 × ZMod 6) ⊕ (ZMod 9 × ZMod 6)) :=
  CSSCode.bivariateBicycle 9 6 A B

/-- The code has `108` physical qubits. -/
theorem card_qubits :
    Fintype.card ((ZMod 9 × ZMod 6) ⊕ (ZMod 9 × ZMod 6)) = 108 := by
  simp

/-- Every `X`-check has weight `6`. -/
theorem checkWeight_X (g : ZMod 9 × ZMod 6) :
    hammingNorm ((bbHX 9 6 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHX]
  decide

/-- Every `Z`-check has weight `6`. -/
theorem checkWeight_Z (g : ZMod 9 × ZMod 6) :
    hammingNorm ((bbHZ 9 6 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHZ]
  decide

/-! ### The number of logical qubits -/

private def kMask : Fin 4 → ℕ :=
  ![0x6db01b6c06db, 0xb6d02db40b6d, 0x1b01b6c06db01b, 0x2d02db40b6d02d]

private def piv : Fin 4 → Fin 54 :=
  ![46, 47, 52, 53]

private def selList : List (Fin 54 ⊕ Fin 54) :=
  [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7,
    Sum.inl 8, Sum.inl 9, Sum.inl 10, Sum.inl 11, Sum.inl 12, Sum.inl 13, Sum.inl 14, Sum.inl 15,
    Sum.inl 16, Sum.inl 17, Sum.inl 18, Sum.inl 19, Sum.inl 20, Sum.inl 21, Sum.inl 22,
    Sum.inl 23, Sum.inl 24, Sum.inl 25, Sum.inl 26, Sum.inl 27, Sum.inl 28, Sum.inl 29,
    Sum.inl 30, Sum.inl 31, Sum.inl 32, Sum.inl 33, Sum.inl 34, Sum.inl 35, Sum.inl 36,
    Sum.inl 37, Sum.inl 38, Sum.inl 39, Sum.inl 42, Sum.inl 43, Sum.inl 44, Sum.inl 45,
    Sum.inl 48, Sum.inl 49, Sum.inl 50, Sum.inl 51, Sum.inr 0, Sum.inr 1]

private def sel : Fin 50 → Fin 54 ⊕ Fin 54 :=
  fun i => selList.get ⟨i.val, by
    have hlen : selList.length = 50 := by decide
    omega⟩

private def rMaskArr : List ℕ :=
  [0x1ff5aeb325973, 0x2aaa9e7635d67, 0x355c30cbd0405, 0x1ff0aeb025940, 0x2aa09e7035d40,
    0x355330c110411, 0x90023000180, 0x60037000c80, 0xc002f000940, 0xc002f000d40, 0xc002f000540,
    0x30004000c40, 0x9008c0006000, 0x600dc0032000, 0xc00bc0025000, 0xc00bc0035000, 0xc00bc0015000,
    0x300100031000, 0x1ffdaebbe5975, 0x2aa19e7135d70, 0x355130c310430, 0x1ff1aeb725970,
    0x2aa29e7e35d61, 0x355730cd50412, 0x10000000000, 0xd002b000940, 0x1000c000400, 0xd0033000140,
    0xe0017000d00, 0x70035000c80, 0x100000000000, 0xd00ac0025000, 0x100300010000, 0xd00cc0005000,
    0xe005c0034000, 0x700d40032000, 0x1ff3aeb125950, 0x2aa69e7235d60, 0x355f30c510410,
    0x1ff6aebde596a, 0x2aac9e7bf5d55, 0x355030c010420, 0xf002b000940, 0xa0027000d40,
    0xf0014000c00, 0xa00180007c0, 0x0, 0x0, 0xf00ac0025000, 0xa009c0035000, 0xf00500030000,
    0xa0060001f000, 0x0, 0x0]

private def rMask : Fin 54 → ℕ :=
  fun u => rMaskArr.get ⟨u.val, by
    have hlen : rMaskArr.length = 54 := by decide
    omega⟩

/-- `ker A ∩ ker B` has dimension `4`. -/
theorem finrank_ker_inf :
    Module.finrank F2
      ↥(LinearCode.ofCheck (circMatrix (bbPoly 9 6 A)) ⊓
        LinearCode.ofCheck (circMatrix (bbPoly 9 6 B))) = 4 := by
  exact finrank_inf_ofCheck_triple_eq_of_bitmasks (gridEquiv 9 6) (by omega : 50 + 4 = 54)
    (a₀ := (3, 0)) (a₁ := (0, 1)) (a₂ := (0, 2))
    (b₀ := (0, 3)) (b₁ := (1, 0)) (b₂ := (2, 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    kMask piv sel rMask (by decide) (by decide) (by decide) (by decide)

/-- **The code encodes `8` logical qubits** (Bravyi et al., Table 1). -/
theorem numLogical : css.toStabCode.numLogical = 8 := by
  rw [css, CSSCode.numLogical_bivariateBicycle, finrank_ker_inf]

/-! ### The search -/

/-- The search from every open node of `frontier`, from the chunks. -/
theorem grow_frontier : ∀ x ∈ frontier,
    ClusterSearch.grow col nbr (2 ^ 54 - 1) 3 x.1 x.2.1 x.2.2 = true :=
  SyndromeSearch.forall_mem_of_chunks (F := frontier) (a := 0)
    (P := fun x : ℕ × ℕ × ℕ => ClusterSearch.grow col nbr (2 ^ 54 - 1) 3 x.1 x.2.1 x.2.2 = true)
    (bs := [5, 10, 16, 22, 28, 33, 38, 44, 49])
    ⟨search0, search1, search2, search3, search4, search5, search6, search7, search8, frontier_drop⟩

/-- **Every `X`-logical operator outside the stabilizer has weight at least `10`.** -/
theorem xDistGE : css.XDistGE 10 :=
  ClusterSearch.xDistGE_bivariateBicycle_of_grow (K := 8) qubitEquiv checkEquiv matrix
    matrix_castAdd numLogical matrixCode_single rowMask rowMask_spec maskCode_rowMask xMask
    maskCode_xMask_syndrome maskCode_xMask_logical (fun i c hc h => nbr_spec i ⟨c, hc⟩ h)
    pop_col_le (ClusterSearch.branch_grow_of_expand (D := 2) grow_frontier)
    (by decide +kernel) (by decide +kernel)

/-! ### A logical operator of weight `10` -/

/-- A weight-`10` `X`-logical operator. -/
def logicalX : (ZMod 9 × ZMod 6) ⊕ (ZMod 9 × ZMod 6) → F2 :=
  Sum.elim (F2.indicator {(0, 0), (1, 1), (3, 4), (7, 3)})
    (F2.indicator {(0, 4), (3, 1), (3, 2), (5, 4), (6, 5), (8, 2)})

/-- A `Z`-logical operator anticommuting with `logicalX`. -/
def logicalZ : (ZMod 9 × ZMod 6) ⊕ (ZMod 9 × ZMod 6) → F2 :=
  Sum.elim (F2.indicator
    {(0, 0), (0, 2), (0, 3), (0, 5), (3, 0), (3, 2),
      (3, 3), (3, 5), (6, 0), (6, 2), (6, 3), (6, 5)}) 0

/-- **The `X`-distance is `10`.** -/
theorem xDistance : css.xDistance = 10 := by
  refine le_antisymm ?_ (CSSCode.le_xDistance_iff.2 xDistGE)
  have hle := CSSCode.xDistance_le_of_anticomm (bbHX_mul_bbHZ_transpose 9 6 A B)
    (x := logicalX) (z := logicalZ) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hwt : hammingNorm logicalX = 10 := by decide +kernel
  rw [hwt] at hle
  exact hle

/-- The `Z`-distance is `10`. -/
theorem zDistance : css.zDistance = 10 := by
  rw [css, ← CSSCode.xDistance_eq_zDistance_bivariateBicycle 9 6 A B]
  exact xDistance

/-- **The distance is `10`**, which certifies `[[108, 8, 10]]`. -/
theorem distance : css.toStabCode.distance = 10 := by
  rw [css, CSSCode.distance_bivariateBicycle 9 6 A B]
  exact xDistance

end BB108
