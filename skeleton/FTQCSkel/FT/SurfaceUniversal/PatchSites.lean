/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PatchRotationAllL
import FTQCLean.FT.LatticeSurgery

/-!
# The data patch of the rotation is the surface code of the register

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §17.3.4 (Figure 17.24) and
§17.3.5.

The patch rotation (`FTQCLean.FT.PatchRotation`) lives on a doubled lattice: qubits at the sites
`(x, y)` with `x + y` odd, `X` checks at even sites, `Z` checks at odd sites. The register of the
surface-code computation carries the hypergraph-product code `surfaceCode m` on
`LatticeSurgery.SurfaceQubit m`. This file identifies the two for `m = L - 1`.

## Main definitions

* `PatchRotation.patchSite L`: the site of a qubit of `surfaceCode (L - 1)` in the data patch
  `patchD L`; `rotSite L`: its site in the rotated patch `patchDRot L` (half a cell down and to
  the left).
* `PatchRotation.xSite L`, `zSite L`: the sites of the `X` and `Z` checks of `surfaceCode (L - 1)`.
* `PatchRotation.padD L`, `padR L`: a binary vector on the patch as a vector on the register of
  the rotation (`Fin (N L)`), supported on the data patch, respectively on the rotated patch.

## Main statements

* `padD_hgpHX`, `padD_hgpHZ`: the checks of `surfaceCode (L - 1)` are the checks of `patchD L`.
* `padD_logical`: `X̄` (top row) is `X0 L` and `Z̄` (left column) is `Z0 L`.
* `padR_hgpHX`, `padR_hgpHZ`, `padR_logical`: on the rotated patch the `X` checks of the code
  sit on `Z`-check sites and conversely, the left-column `Z̄` string is the support of `Xr L` and
  the top-row `X̄` string the support of `Zr L`. After the transversal Hadamard of §17.3.4 the
  rotated patch therefore carries `surfaceCode (L - 1)` again, with a logical Hadamard.

All statements were evaluated for `L = 1, 2, 3` before being fixed.
-/

open Finset Matrix

namespace PatchRotation

open LatticeSurgery

/-- The site of a qubit of `surfaceCode (L - 1)` in the data patch: the first family of qubits
on the vertical edges `(a + 2c, b + 1 + 2r)`, the second on the horizontal edges
`(a + 1 + 2c, b + 2 + 2r)`. -/
def patchSite (L : ℕ) : SurfaceQubit (L - 1) → Site
  | Sum.inl p => (a L + 2 * p.2.val, b L + 1 + 2 * p.1.val)
  | Sum.inr p => (a L + 1 + 2 * p.2.val, b L + 2 + 2 * p.1.val)

/-- The site of a qubit of `surfaceCode (L - 1)` in the rotated patch: `patchSite` moved by
`(-1, -1)`. -/
def rotSite (L : ℕ) (q : SurfaceQubit (L - 1)) : Site :=
  ((patchSite L q).1 - 1, (patchSite L q).2 - 1)

/-- The site of the `X` check `c` of `surfaceCode (L - 1)` (a row of `hgpHX`). -/
def xSite (L : ℕ) (c : Fin (L - 1) × Fin (L - 1 + 1)) : Site :=
  (a L + 2 * c.2.val, b L + 2 + 2 * c.1.val)

/-- The site of the `Z` check `c` of `surfaceCode (L - 1)` (a row of `hgpHZ`). -/
def zSite (L : ℕ) (c : Fin (L - 1 + 1) × Fin (L - 1)) : Site :=
  (a L + 1 + 2 * c.2.val, b L + 1 + 2 * c.1.val)

/-- A binary vector on the patch as a vector on the register of the rotation, supported on the
data patch. -/
def padD (L : ℕ) (u : SurfaceQubit (L - 1) → F2) : Fin (N L) → F2 :=
  fun i => ∑ q, if patchSite L q = site L i then u q else 0

/-- A binary vector on the patch as a vector on the register of the rotation, supported on the
rotated patch. -/
def padR (L : ℕ) (u : SurfaceQubit (L - 1) → F2) : Fin (N L) → F2 :=
  fun i => ∑ q, if rotSite L q = site L i then u q else 0

variable {L : ℕ}

/-- Distinct qubits of the patch have distinct sites. -/
theorem patchSite_injective (L : ℕ) : Function.Injective (patchSite L) := by
  -- SKEL unit=g17.rotation_sites size=S route=cases on the two summands, Prod.ext_iff and omega
  sorry

/-- The sites of the patch are qubit sites of the data patch, and their translates are qubit
sites of the rotated patch. -/
theorem patchSite_mem (hL : 1 ≤ L) (q : SurfaceQubit (L - 1)) :
    (patchD L (patchSite L q).1 (patchSite L q).2 = true ∧
      isQ (patchSite L q).1 (patchSite L q).2 = true) ∧
    (patchDRot L (rotSite L q).1 (rotSite L q).2 = true ∧
      isQ (rotSite L q).1 (rotSite L q).2 = true) := by
  -- SKEL unit=g17.rotation_sites size=S route=unfold patchD patchDRot box isQ a b, omega
  sorry

/-- Every qubit site of the data patch is the site of a qubit of `surfaceCode (L - 1)`. -/
theorem exists_patchSite (hL : 1 ≤ L) {x y : ℕ} (h : patchD L x y = true)
    (hq : isQ x y = true) : ∃ q, patchSite L q = (x, y) := by
  -- SKEL unit=g17.rotation_sites size=M route=parity of x - a decides the summand; build Fin
  sorry

/-- The sites of the patch and of the rotated patch are sites of the register of the
rotation. -/
theorem patchSite_mem_gq (hL : 1 ≤ L) (q : SurfaceQubit (L - 1)) :
    patchSite L q ∈ gq L ∧ rotSite L q ∈ gq L := by
  -- SKEL unit=g17.rotation_sites size=M route=mem_gq_of_merged4, patchD and patchDRot in merged4
  sorry

/-- The `X`-check sites of the data patch are the sites `xSite L c`. -/
theorem xSite_iff (hL : 1 ≤ L) (x y : ℕ) :
    (patchD L x y = true ∧ isCheck true x y = true) ↔ ∃ c, xSite L c = (x, y) := by
  -- SKEL unit=g17.rotation_sites size=M route=unfold box isCheck, omega; build the Fin pair
  sorry

/-- The `Z`-check sites of the data patch are the sites `zSite L c`. -/
theorem zSite_iff (hL : 1 ≤ L) (x y : ℕ) :
    (patchD L x y = true ∧ isCheck false x y = true) ↔ ∃ c, zSite L c = (x, y) := by
  -- SKEL unit=g17.rotation_sites size=M route=unfold box isCheck, omega; build the Fin pair
  sorry

/-- **The `X` checks of `surfaceCode (L - 1)` are the vertex checks of the data patch.** -/
theorem padD_hgpHX (hL : 1 ≤ L) (c : Fin (L - 1) × Fin (L - 1 + 1)) :
    padD L (fun q => hgpHX (openRepCheck (L - 1)) (openRepCheck (L - 1)) c q) =
      vec L (checkSupp (patchD L) (xSite L c)) := by
  -- SKEL unit=g17.rotation_sites size=L route=funext i; exists_patchSite; hgpHX_apply_* against adj
  sorry

/-- **The `Z` checks of `surfaceCode (L - 1)` are the face checks of the data patch.** -/
theorem padD_hgpHZ (hL : 1 ≤ L) (c : Fin (L - 1 + 1) × Fin (L - 1)) :
    padD L (fun q => hgpHZ (openRepCheck (L - 1)) (openRepCheck (L - 1)) c q) =
      vec L (checkSupp (patchD L) (zSite L c)) := by
  -- SKEL unit=g17.rotation_sites size=L route=as padD_hgpHX with hgpHZ_apply_inl/inr
  sorry

/-- **The logical operators of the patch are those of the rotation's initial stage**: the
top-row `X̄` is `X0 L` and the left-column `Z̄` is `Z0 L`. -/
theorem padD_logical (hL : 1 ≤ L) :
    padD L (surfaceXLog (L - 1)) = X0 L ∧ padD L (surfaceZLogLeft (L - 1)) = Z0 L := by
  -- SKEL unit=g17.rotation_sites size=M route=funext i, vec_apply, hseg/vseg unfolded, omega
  sorry

/-- **On the rotated patch the `X` checks of `surfaceCode (L - 1)` sit on `Z`-check sites**:
the support of the `X` check `c` is the set of qubits of `patchDRot L` next to the face
`xSite L c - (1, 1)`. -/
theorem padR_hgpHX (hL : 1 ≤ L) (c : Fin (L - 1) × Fin (L - 1 + 1)) :
    isCheck false ((xSite L c).1 - 1) ((xSite L c).2 - 1) = true ∧
    padR L (fun q => hgpHX (openRepCheck (L - 1)) (openRepCheck (L - 1)) c q) =
      vec L (checkSupp (patchDRot L) ((xSite L c).1 - 1, (xSite L c).2 - 1)) := by
  -- SKEL unit=g17.rotation_sites size=M route=translate padD_hgpHX by patchDRot_translate
  sorry

/-- **On the rotated patch the `Z` checks of `surfaceCode (L - 1)` sit on `X`-check sites.** -/
theorem padR_hgpHZ (hL : 1 ≤ L) (c : Fin (L - 1 + 1) × Fin (L - 1)) :
    isCheck true ((zSite L c).1 - 1) ((zSite L c).2 - 1) = true ∧
    padR L (fun q => hgpHZ (openRepCheck (L - 1)) (openRepCheck (L - 1)) c q) =
      vec L (checkSupp (patchDRot L) ((zSite L c).1 - 1, (zSite L c).2 - 1)) := by
  -- SKEL unit=g17.rotation_sites size=M route=translate padD_hgpHZ by patchDRot_translate
  sorry

/-- **The logical strings of the rotated patch**: the left-column `Z̄` string of the patch is
the support of `Xr L` and the top-row `X̄` string is the support of `Zr L`, so that after the
transversal Hadamard `Xr` is a logical `Z` and `Zr` a logical `X` of `surfaceCode (L - 1)`. -/
theorem padR_logical (hL : 1 ≤ L) :
    padR L (surfaceZLogLeft (L - 1)) = Xr L ∧ padR L (surfaceXLog (L - 1)) = Zr L := by
  -- SKEL unit=g17.rotation_sites size=M route=funext i, vec_apply, hseg/vseg unfolded, omega
  sorry

end PatchRotation
