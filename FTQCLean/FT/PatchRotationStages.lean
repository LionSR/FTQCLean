/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PatchRotationMerged
import FTQCLean.FT.PatchRotationMergedLower

/-!
# The patch rotation encodes one qubit at distance `L` in every stage, for every `L ≥ 2`

`FTQCLean.FT.PatchRotation` follows the rotation of a distance-`L` surface-code patch through
four lattice-surgery merges and four splits (§17.3 of Gottesman's book, Figure 17.24), and
checks by kernel computation, at
`L = 3` only, that every stage encodes one logical qubit with distance `≥ 3`
(`PatchRotation.encodesOne_stages`) and that the final data region is the rotated patch
(`PatchRotation.data4_eq`). `FTQCLean.FT.PatchRotationAllL` proves for all `L` that the check
regions commute (`*_diag`). This file proves the **k = 1 and distance ≥ L certificates for
every `L ≥ 2`**.

The certificates for regions are in `FTQCLean.FT.PatchRotationRegions`, and the merged patches in
`FTQCLean.FT.PatchRotationMerged` and `FTQCLean.FT.PatchRotationMergedLower`.

## Main results

* `CSSCode.xDistGE_of_crossing`, `CSSCode.zDistGE_of_crossing`: in a CSS code with one logical
  qubit, `d` pairwise disjoint `Z`-type (resp. `X`-type) operators commuting with the checks,
  each overlapping one fixed logical operator oddly, give `X`-distance (resp. `Z`-distance)
  at least `d`.
* `PatchRotation.RegionCode.encodesOneIn_of`: a certificate for a region of the doubled
  lattice (qubits at `x + y` odd, `X` checks at even sites, `Z` checks at odd sites) to encode
  one qubit with distance `≥ d`: diagonal closedness (the checks commute), Euler
  characteristic `#qubits − #checks = 1` together with a sweep direction for each check type
  (the checks are independent, so `k = 1`), and `d` disjoint strings of each type crossing a
  fixed string of the other type once.
* `PatchRotation.RegionCode.data1_eq`, `data2_eq`, `data3_eq`, and
  **`data4_eq_allL`**: the data part after each split is an explicit union of boxes; after
  the four splits it is the rotated patch `patchDRot L`, for every `L ≥ 2`.
* `patchD_encodesOne`, `merged1_encodesOne` … `merged4_encodesOne`, `D1_encodesOne` …
  `D3_encodesOne`, `patchDRot_encodesOne`: each of the nine code regions of the rotation
  encodes one qubit with `X`- and `Z`-distance `≥ L`.
* **`encodesOne_stages_allL`**: the conjunction over the nine stages, with the data regions
  given by the split construction itself (`data1 L`, `data2 L`, `data3 L`, `data4 L`).

## Model and restrictions

The code of a region `R` is the CSS code `CSSCode.ofCheck` on the qubits of `R` inside the
bounding box `W L × H L`, with one check per check site of `R` supported on its qubit neighbours
in `R` (`EncodesOneIn`). The certificates are statements about these stabilizer codes; the
fault-tolerance of the merge/split rounds (measurement errors, cluster witnesses) is not
treated here. `encodesNoneIn_of` gives the matching `k = 0` certificate, but it is not applied
to the ancilla regions here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3 (lattice surgery, patch rotation, Figure 17.24).
-/

open Matrix Finset

namespace PatchRotation

namespace RegionCode

section Stages

variable {L : ℕ}

/-! ### The data parts after the splits -/

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem D1_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (D1 L) L := by
  refine encodesOneIn_of (fun x y h => by reg_simp; omega)
    (D1_diag hL) (chi_D1 hL) false true true false ?_ ?_
    (fun j => vrun (a L + 2 * j - 1) (b L - 2 * L) (b L + 2 * L - 2))
    (zRow L (a L + 4 * L - 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · intro x y h _; box_pick
  · intro x y h _; box_pick
  · intro j hj u v h; box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc; par_omega
  · intro i hi x y h hc; par_omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; cross_tac (a L - 1) (b L + 2 * i)
  · intro j hj; cross_tac (a L + 2 * j - 1) (b L)

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem D2_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (D2 L) L := by
  refine encodesOneIn_of (fun x y h => by reg_simp; omega)
    (D2_diag hL) (chi_D2 hL) false true true true ?_ ?_
    (fun j => vrun (a L + 2 * j - 1) (b L - 2 * L) (b L + 2 * L - 2))
    (zRow L (a L + 2 * L - 3)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · intro x y h _; box_pick
  · intro x y h _; box_pick
  · intro j hj u v h; box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc; par_omega
  · intro i hi x y h hc; par_omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; cross_tac (a L - 1) (b L + 2 * i)
  · intro j hj; cross_tac (a L + 2 * j - 1) (b L)

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem D3_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (D3 L) L := by
  refine encodesOneIn_of (fun x y h => by reg_simp; omega)
    (D3_diag hL) (chi_D3 hL) false true true true ?_ ?_
    (fun j => vrun (a L + 2 * j - 1) (b L) (b L + 2 * L - 2))
    (zRow L (a L + 2 * L - 3)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · intro x y h _; box_pick
  · intro x y h _; box_pick
  · intro j hj u v h; box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc; par_omega
  · intro i hi x y h hc; par_omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; cross_tac (a L - 1) (b L + 2 * i)
  · intro j hj; cross_tac (a L + 2 * j - 1) (b L)

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem patchDRot_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (patchDRot L) L := by
  refine encodesOneIn_of (fun x y h => by reg_simp; omega) patchDRot_diag
    (chi_patchDRot hL) true true true true ?_ ?_
    (fun j => vrun (a L + 2 * j - 1) (b L) (b L + 2 * L - 2))
    (fun i => hrun (a L - 1) (a L + 2 * L - 3) (b L + 2 * i)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · intro x y h _; box_pick
  · intro x y h _; box_pick
  · intro j hj u v h; box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc; par_omega
  · intro i hi x y h hc; par_omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; cross_tac (a L - 1) (b L + 2 * i)
  · intro j hj; cross_tac (a L + 2 * j - 1) (b L)

/-! ### All stages -/

/-- **Every stage of the patch rotation encodes one logical qubit with `X`- and `Z`-distance at
least `L`, for every `L ≥ 2`**: the data patch, the four merged patches, the data parts after
the first three splits, and the final data part (`PatchRotation.encodesOne_stages` is the case
`L = 3`, by kernel computation). -/
theorem encodesOne_stages_allL (hL : 2 ≤ L) :
    EncodesOneIn (W L) (H L) (patchD L) L ∧ EncodesOneIn (W L) (H L) (merged1 L) L ∧
      EncodesOneIn (W L) (H L) (merged2 L) L ∧ EncodesOneIn (W L) (H L) (merged3 L) L ∧
      EncodesOneIn (W L) (H L) (merged4 L) L ∧ EncodesOneIn (W L) (H L) (data1 L) L ∧
      EncodesOneIn (W L) (H L) (data2 L) L ∧ EncodesOneIn (W L) (H L) (data3 L) L ∧
      EncodesOneIn (W L) (H L) (data4 L) L := by
  rw [data1_eq hL, data2_eq hL, data3_eq hL, data4_eq_allL hL]
  exact ⟨patchD_encodesOne hL, merged1_encodesOne hL, merged2_encodesOne hL,
    merged3_encodesOne hL, merged4_encodesOne hL, D1_encodesOne hL, D2_encodesOne hL,
    D3_encodesOne hL, patchDRot_encodesOne hL⟩

/-- An instance beyond the kernel-checked `L = 3`: the rotated distance-`10` patch encodes one
qubit with distance `≥ 10`. -/
example : EncodesOneIn (W 10) (H 10) (data4 10) 10 :=
  (encodesOne_stages_allL (by norm_num)).2.2.2.2.2.2.2.2

end Stages

end RegionCode

end PatchRotation
