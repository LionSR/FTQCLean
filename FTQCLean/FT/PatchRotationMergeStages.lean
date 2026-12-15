/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PatchRotationRegionCode

/-!
# The patch rotation: the first two merged patches

`merged1_encodesOne` and `merged2_encodesOne`: the regions after the first two lattice-surgery
merges of the patch rotation encode one qubit with `X`- and `Z`-distance `≥ L`, for every
`L ≥ 2`. Part of the certificates of `FTQCLean.FT.PatchRotationStages`, in a module of its own
so that each part compiles within the memory of one build worker.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3 (lattice surgery, patch rotation, Figure 17.24).
-/

open Matrix Finset

namespace PatchRotation

namespace RegionCode

section Stages

variable {L : ℕ}

/-! ### The patches after the merges -/

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem merged1_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (merged1 L) L := by
  refine encodesOneIn_of (fun x y h => by reg_simp; omega) (merged1_diag hL)
    (chi_merged1 hL) true true true true ?_ ?_
    (fun j => hrun (a L) (a L + 2 * L - 2) (b L + 1 + 2 * j))
    (fun i => uni (vrun (a L + 2 * i) (b L + 1) (b L + 2 * L + 2 * i - 1))
      (hrun (a L + 2 * i + 1) (a L + 2 * L - 1) (b L + 2 * L + 2 * i)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · intro x y h _; box_pick
  · intro x y h _; box_pick
  · intro j hj u v h; box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc; par_omega
  · intro i hi x y h hc; par_omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; cross_tac (a L + 2 * i) (b L + 1)
  · intro j hj; cross_tac (a L) (b L + 1 + 2 * j)

set_option maxHeartbeats 4000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem merged2_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (merged2 L) L := by
  refine encodesOneIn_of (fun x y h => by reg_simp; omega) (merged2_diag hL)
    (chi_merged2 hL) true true true false ?_ ?_
    (fun j => uni (hrun (a L) (a L + 2 * L - 2 + 2 * j) (b L + 1 + 2 * j))
      (vrun (a L + 2 * L - 1 + 2 * j) (b L) (b L + 2 * j)))
    (fun i => uni (vrun (a L + 2 * i) (b L + 1) (b L + 2 * L + 2 * i - 1))
      (hrun (a L + 2 * i + 1) (a L + 2 * L - 1) (b L + 2 * L + 2 * i)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · exact merged2_quadX
  · exact merged2_quadZ
  · intro j hj u v h; box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc; par_omega
  · intro i hi x y h hc; par_omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; cross_tac (a L + 2 * i) (b L + 1)
  · intro j hj; cross_tac (a L) (b L + 1 + 2 * j)

/-- The `X` strings after the lower merge: the column `a - 1` across the lower ancilla, and
the columns `a + 2j - 1` (`j ≥ 1`) across the whole cross. -/
def m3X (L j : ℕ) : Region :=
  if j = 0 then vrun (a L - 1) (b L - 2 * L) (b L)
  else vrun (a L + 2 * j - 1) (b L - 2 * L) (b L + 4 * L)

end Stages

end RegionCode

end PatchRotation
