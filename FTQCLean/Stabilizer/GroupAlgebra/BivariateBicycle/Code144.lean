/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Cluster
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Search144Chunk0
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Search144Chunk1
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Search144Chunk2
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Search144Chunk3
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Search144Chunk4
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Search144Chunk5
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Search144Chunk6

/-!
# The gross code `[[144, 12, 12]]`

The gross code is the bivariate bicycle code with `ℓ = 12`, `m = 6`, `A = x³ + y + y²` and
`B = y³ + x + x²` (Bravyi et al., Nature 2024, Table 1).
`FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle` defines it (`GrossCode.css`) and proves that it
has `144` qubits, `12` logical qubits, checks of weight `6` and a logical operator of weight `12`;
this file proves that its distance is `12`.

The lower bound on the distance uses the translations of the group, which preserve the code
(`FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.TwoBlockShift`): an `X`-logical operator outside
the stabilizer can be translated to contain a qubit of the origin. The search `ClusterSearch.grow`
grows clusters of qubits from the two qubits of the origin along the flipped `Z`-checks, and shows
that every vector of the kernel of the `Z`-checks with such a qubit and weight at most eleven has
zero parity with twelve `Z`-logical operators, so it is a stabilizer. The search cuts a branch when
more checks are flipped than the remaining qubits can restore, and visits 393,381 nodes, checked in
7 chunks in `FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Search144Chunk0` and the following
files.

## Main statements

* `BB144.xDistGE`: every `X`-logical operator outside the stabilizer has weight at least `12`.
* `BB144.distance`: the code has distance `12`, which certifies `[[144, 12, 12]]`.

Source: S. Bravyi, A. W. Cross, J. M. Gambetta, D. Maslov, P. Rall, and T. J. Yoder,
*High-threshold and low-overhead fault-tolerant quantum memory*, Nature 627, 778–782 (2024),
arXiv:2308.07915v2, Table 1.
-/

open Matrix GrossCode

namespace BB144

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

/-- **The `X`-distance is `12`.** -/
theorem xDistance : css.xDistance = 12 :=
  le_antisymm (distance_eq_xDistance ▸ distance_le_twelve) (CSSCode.le_xDistance_iff.2 xDistGE)

/-- The `Z`-distance is `12`. -/
theorem zDistance : css.zDistance = 12 := xDistance_eq_zDistance ▸ xDistance

/-- **The distance is `12`**, which certifies `[[144, 12, 12]]`. -/
theorem distance : css.toStabCode.distance = 12 := distance_eq_xDistance.trans xDistance

end BB144
