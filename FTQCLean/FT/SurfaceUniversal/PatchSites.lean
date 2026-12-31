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
  rintro (⟨r, c⟩ | ⟨r, c⟩) (⟨r', c'⟩ | ⟨r', c'⟩) h <;>
    simp only [patchSite, Prod.mk.injEq, a_def, b_def] at h
  · simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]; omega
  · omega
  · omega
  · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]; omega

/-- The sites of the patch are qubit sites of the data patch, and their translates are qubit
sites of the rotated patch. -/
theorem patchSite_mem (hL : 1 ≤ L) (q : SurfaceQubit (L - 1)) :
    (patchD L (patchSite L q).1 (patchSite L q).2 = true ∧
      isQ (patchSite L q).1 (patchSite L q).2 = true) ∧
    (patchDRot L (rotSite L q).1 (rotSite L q).2 = true ∧
      isQ (rotSite L q).1 (rotSite L q).2 = true) := by
  have ha := a_def L
  have hb := b_def L
  rcases q with ⟨r, c⟩ | ⟨r, c⟩ <;>
  · have hr := r.isLt
    have hc := c.isLt
    simp only [patchD, patchDRot, box, isQ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    simp only [rotSite, patchSite]
    omega

/-- Every qubit site of the data patch is the site of a qubit of `surfaceCode (L - 1)`. -/
theorem exists_patchSite (hL : 1 ≤ L) {x y : ℕ} (h : patchD L x y = true)
    (hq : isQ x y = true) : ∃ q, patchSite L q = (x, y) := by
  have ha := a_def L
  have hb := b_def L
  simp only [patchD, box, isQ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h hq
  by_cases hx : x % 2 = 0
  · refine ⟨Sum.inl (⟨(y - (2 * L + 3)) / 2, by omega⟩,
      ⟨(x - (2 * L + 2)) / 2, by omega⟩), ?_⟩
    simp only [patchSite, Prod.mk.injEq]
    omega
  · refine ⟨Sum.inr (⟨(y - (2 * L + 4)) / 2, by omega⟩,
      ⟨(x - (2 * L + 3)) / 2, by omega⟩), ?_⟩
    simp only [patchSite, Prod.mk.injEq]
    omega

/-- The data patch lies in the merged region of the rotation. -/
theorem merged4_of_patchD {x y : ℕ} (h : patchD L x y = true) : merged4 L x y = true := by
  region_omega

/-- The rotated patch lies in the merged region of the rotation. -/
theorem merged4_of_patchDRot {x y : ℕ} (h : patchDRot L x y = true) : merged4 L x y = true := by
  region_omega

/-- The sites of the patch and of the rotated patch are sites of the register of the
rotation. -/
theorem patchSite_mem_gq (hL : 1 ≤ L) (q : SurfaceQubit (L - 1)) :
    patchSite L q ∈ gq L ∧ rotSite L q ∈ gq L := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := patchSite_mem hL q
  exact ⟨mem_gq_of_merged4 L (merged4_of_patchD h1) h2,
    mem_gq_of_merged4 L (merged4_of_patchDRot h3) h4⟩

/-- The `X`-check sites of the data patch are the sites `xSite L c`. -/
theorem xSite_iff (hL : 1 ≤ L) (x y : ℕ) :
    (patchD L x y = true ∧ isCheck true x y = true) ↔ ∃ c, xSite L c = (x, y) := by
  have ha := a_def L
  have hb := b_def L
  simp only [patchD, box, isCheck, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, ite_true]
  constructor
  · rintro ⟨h, hx, hy⟩
    exact ⟨(⟨(y - (2 * L + 4)) / 2, by omega⟩, ⟨(x - (2 * L + 2)) / 2, by omega⟩),
      by simp only [xSite, Prod.mk.injEq]; omega⟩
  · rintro ⟨⟨i, j⟩, hc⟩
    have hi := i.isLt
    have hj := j.isLt
    simp only [xSite, Prod.mk.injEq] at hc
    omega

/-- The `Z`-check sites of the data patch are the sites `zSite L c`. -/
theorem zSite_iff (hL : 1 ≤ L) (x y : ℕ) :
    (patchD L x y = true ∧ isCheck false x y = true) ↔ ∃ c, zSite L c = (x, y) := by
  have ha := a_def L
  have hb := b_def L
  simp only [patchD, box, isCheck, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨h, hx, hy⟩
    exact ⟨(⟨(y - (2 * L + 3)) / 2, by omega⟩, ⟨(x - (2 * L + 3)) / 2, by omega⟩),
      by simp only [zSite, Prod.mk.injEq]; omega⟩
  · rintro ⟨⟨i, j⟩, hc⟩
    have hi := i.isLt
    have hj := j.isLt
    simp only [zSite, Prod.mk.injEq] at hc
    omega

/-! ### Padding a vector of the patch -/

/-- Distinct qubits of the patch have distinct sites in the rotated patch. -/
theorem rotSite_injective (L : ℕ) : Function.Injective (rotSite L) := by
  intro q q' h
  apply patchSite_injective L
  have hb : ∀ p, 1 ≤ (patchSite L p).1 ∧ 1 ≤ (patchSite L p).2 := by
    rintro (p | p) <;> simp only [patchSite, a_def, b_def] <;> omega
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨hq1, hq2⟩ := hb q
  obtain ⟨hq1', hq2'⟩ := hb q'
  exact Prod.ext (by omega) (by omega)

/-- Every qubit site of the rotated patch is the translated site of a qubit. -/
theorem exists_rotSite (hL : 1 ≤ L) {x y : ℕ} (h : patchDRot L x y = true)
    (hq : isQ x y = true) : ∃ q, rotSite L q = (x, y) := by
  rw [patchDRot_translate hL] at h
  have hq' : isQ (x + 1) (y + 1) = true := by
    simp only [isQ, beq_iff_eq] at hq ⊢; omega
  obtain ⟨q, hq⟩ := exists_patchSite hL h hq'
  exact ⟨q, by simp [rotSite, hq]⟩

/-- A padded vector is the vector of a region `P` of qubit sites of the data patch, once its
value at every qubit is the indicator of `P` at the site of that qubit. -/
theorem padD_eq_vec (hL : 1 ≤ L) {u : SurfaceQubit (L - 1) → F2} {P : Region}
    (hu : ∀ q, u q = F2.ofBool (P (patchSite L q).1 (patchSite L q).2))
    (hP : ∀ x y, P x y = true → patchD L x y = true ∧ isQ x y = true) :
    padD L u = vec L P := by
  funext i
  rw [vec_apply]
  by_cases h : ∃ q, patchSite L q = site L i
  · obtain ⟨q, hq⟩ := h
    rw [padD, Finset.sum_eq_single q (fun q' _ hq' => ite_eq_right fun h' =>
      hq' (patchSite_injective L (h'.trans hq.symm))) (by simp), ite_eq_left hq, hu, hq]
  · push Not at h
    rw [padD, Finset.sum_eq_zero fun q _ => ite_eq_right (h q)]
    cases hPi : P (site L i).1 (site L i).2
    · rfl
    · obtain ⟨h1, h2⟩ := hP _ _ hPi
      obtain ⟨q, hq⟩ := exists_patchSite hL h1 h2
      exact absurd hq (h q)

/-- A vector padded on the rotated patch is the vector of a region `P` of qubit sites of the
rotated patch, once its value at every qubit is the indicator of `P` at the translated site of
that qubit. -/
theorem padR_eq_vec (hL : 1 ≤ L) {u : SurfaceQubit (L - 1) → F2} {P : Region}
    (hu : ∀ q, u q = F2.ofBool (P (rotSite L q).1 (rotSite L q).2))
    (hP : ∀ x y, P x y = true → patchDRot L x y = true ∧ isQ x y = true) :
    padR L u = vec L P := by
  funext i
  rw [vec_apply]
  by_cases h : ∃ q, rotSite L q = site L i
  · obtain ⟨q, hq⟩ := h
    rw [padR, Finset.sum_eq_single q (fun q' _ hq' => ite_eq_right fun h' =>
      hq' (rotSite_injective L (h'.trans hq.symm))) (by simp), ite_eq_left hq, hu, hq]
  · push Not at h
    rw [padR, Finset.sum_eq_zero fun q _ => ite_eq_right (h q)]
    cases hPi : P (site L i).1 (site L i).2
    · rfl
    · obtain ⟨h1, h2⟩ := hP _ _ hPi
      obtain ⟨q, hq⟩ := exists_rotSite hL h1 h2
      exact absurd hq (h q)

/-- Adjacency is invariant under the translation by `(-1, -1)` of sites with positive
coordinates. -/
theorem adj_sub_one {x y u v : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    adj (x - 1, y - 1) (u - 1, v - 1) = adj (x, y) (u, v) := by
  rw [Bool.eq_iff_iff]
  simp only [adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  omega

/-- The entries of the `X`-check matrix of `surfaceCode (L - 1)` are the adjacencies of the
sites of the qubits and of the `X` checks. -/
theorem hgpHX_eq_adj (c : Fin (L - 1) × Fin (L - 1 + 1)) (q : SurfaceQubit (L - 1)) :
    hgpHX (openRepCheck (L - 1)) (openRepCheck (L - 1)) c q =
      F2.ofBool (adj (patchSite L q) (xSite L c)) := by
  obtain ⟨i, j⟩ := c
  rcases q with ⟨r, s⟩ | ⟨r, s⟩ <;>
  · simp only [hgpHX_apply_inl, hgpHX_apply_inr, openRepCheck, of_apply, patchSite, xSite,
      F2.ofBool,
      adj, a_def, b_def, Fin.ext_iff, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- The entries of the `Z`-check matrix of `surfaceCode (L - 1)` are the adjacencies of the
sites of the qubits and of the `Z` checks. -/
theorem hgpHZ_eq_adj (c : Fin (L - 1 + 1) × Fin (L - 1)) (q : SurfaceQubit (L - 1)) :
    hgpHZ (openRepCheck (L - 1)) (openRepCheck (L - 1)) c q =
      F2.ofBool (adj (patchSite L q) (zSite L c)) := by
  obtain ⟨i, j⟩ := c
  rcases q with ⟨r, s⟩ | ⟨r, s⟩ <;>
  · simp only [hgpHZ_apply_inl, hgpHZ_apply_inr, openRepCheck, of_apply, patchSite, zSite,
      F2.ofBool,
      adj, a_def, b_def, Fin.ext_iff, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- **The `X` checks of `surfaceCode (L - 1)` are the vertex checks of the data patch.** -/
theorem padD_hgpHX (hL : 1 ≤ L) (c : Fin (L - 1) × Fin (L - 1 + 1)) :
    padD L (fun q => hgpHX (openRepCheck (L - 1)) (openRepCheck (L - 1)) c q) =
      vec L (checkSupp (patchD L) (xSite L c)) := by
  refine padD_eq_vec hL (fun q => ?_) fun x y h => ?_
  · obtain ⟨⟨h1, h2⟩, -⟩ := patchSite_mem hL q
    simp only [checkSupp, h1, h2, Bool.true_and, Prod.mk.eta, hgpHX_eq_adj]
  · simp only [checkSupp, Bool.and_eq_true] at h
    exact h.1

/-- **The `Z` checks of `surfaceCode (L - 1)` are the face checks of the data patch.** -/
theorem padD_hgpHZ (hL : 1 ≤ L) (c : Fin (L - 1 + 1) × Fin (L - 1)) :
    padD L (fun q => hgpHZ (openRepCheck (L - 1)) (openRepCheck (L - 1)) c q) =
      vec L (checkSupp (patchD L) (zSite L c)) := by
  refine padD_eq_vec hL (fun q => ?_) fun x y h => ?_
  · obtain ⟨⟨h1, h2⟩, -⟩ := patchSite_mem hL q
    simp only [checkSupp, h1, h2, Bool.true_and, Prod.mk.eta, hgpHZ_eq_adj]
  · simp only [checkSupp, Bool.and_eq_true] at h
    exact h.1

/-- **The logical operators of the patch are those of the rotation's initial stage**: the
top-row `X̄` is `X0 L` and the left-column `Z̄` is `Z0 L`. -/
theorem padD_logical (hL : 1 ≤ L) :
    padD L (surfaceXLog (L - 1)) = X0 L ∧ padD L (surfaceZLogLeft (L - 1)) = Z0 L := by
  have ha := a_def L
  have hb := b_def L
  constructor
  · refine padD_eq_vec hL (fun q => ?_) fun x y h => ?_
    · rcases q with ⟨r, s⟩ | ⟨r, s⟩ <;>
      · have hr := r.isLt
        have hs := s.isLt
        simp only [surfaceXLog, Sum.elim_inl, Sum.elim_inr, hseg, ind_decide, Fin.ext_iff,
          Fin.val_zero]
        split_ifs <;> simp only [patchSite] at * <;> exfalso <;> omega
    · simp only [hseg, decide_eq_true_eq] at h
      simp only [patchD, box, isQ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      omega
  · refine padD_eq_vec hL (fun q => ?_) fun x y h => ?_
    · rcases q with ⟨r, s⟩ | ⟨r, s⟩ <;>
      · have hr := r.isLt
        have hs := s.isLt
        simp only [surfaceZLogLeft, Sum.elim_inl, Sum.elim_inr, vseg, ind_decide, Fin.ext_iff,
          Fin.val_zero]
        split_ifs <;> simp only [patchSite] at * <;> exfalso <;> omega
    · simp only [vseg, decide_eq_true_eq] at h
      simp only [patchD, box, isQ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      omega

/-- The coordinates of the site of a qubit of the patch are positive. -/
theorem one_le_patchSite (q : SurfaceQubit (L - 1)) :
    1 ≤ (patchSite L q).1 ∧ 1 ≤ (patchSite L q).2 := by
  rcases q with p | p <;> simp only [patchSite, a_def, b_def] <;> omega

/-- **On the rotated patch the `X` checks of `surfaceCode (L - 1)` sit on `Z`-check sites**:
the support of the `X` check `c` is the set of qubits of `patchDRot L` next to the face
`xSite L c - (1, 1)`. -/
theorem padR_hgpHX (hL : 1 ≤ L) (c : Fin (L - 1) × Fin (L - 1 + 1)) :
    isCheck false ((xSite L c).1 - 1) ((xSite L c).2 - 1) = true ∧
    padR L (fun q => hgpHX (openRepCheck (L - 1)) (openRepCheck (L - 1)) c q) =
      vec L (checkSupp (patchDRot L) ((xSite L c).1 - 1, (xSite L c).2 - 1)) := by
  refine ⟨?_, padR_eq_vec hL (fun q => ?_) fun x y h => ?_⟩
  · simp only [isCheck, xSite, a_def, b_def, Bool.false_eq_true, ite_false, Bool.and_eq_true,
      beq_iff_eq]
    omega
  · obtain ⟨-, h1, h2⟩ := patchSite_mem hL q
    obtain ⟨hq1, hq2⟩ := one_le_patchSite q
    simp only [checkSupp, h1, h2, Bool.true_and, hgpHX_eq_adj]
    simp only [rotSite]
    rw [adj_sub_one hq1 hq2 (by simp only [xSite, a_def]; omega)
      (by simp only [xSite, b_def]; omega)]
  · simp only [checkSupp, Bool.and_eq_true] at h
    exact h.1

/-- **On the rotated patch the `Z` checks of `surfaceCode (L - 1)` sit on `X`-check sites.** -/
theorem padR_hgpHZ (hL : 1 ≤ L) (c : Fin (L - 1 + 1) × Fin (L - 1)) :
    isCheck true ((zSite L c).1 - 1) ((zSite L c).2 - 1) = true ∧
    padR L (fun q => hgpHZ (openRepCheck (L - 1)) (openRepCheck (L - 1)) c q) =
      vec L (checkSupp (patchDRot L) ((zSite L c).1 - 1, (zSite L c).2 - 1)) := by
  refine ⟨?_, padR_eq_vec hL (fun q => ?_) fun x y h => ?_⟩
  · simp only [isCheck, zSite, a_def, b_def, ite_true, Bool.and_eq_true, beq_iff_eq]
    omega
  · obtain ⟨-, h1, h2⟩ := patchSite_mem hL q
    obtain ⟨hq1, hq2⟩ := one_le_patchSite q
    simp only [checkSupp, h1, h2, Bool.true_and, hgpHZ_eq_adj]
    simp only [rotSite]
    rw [adj_sub_one hq1 hq2 (by simp only [zSite, a_def]; omega)
      (by simp only [zSite, b_def]; omega)]
  · simp only [checkSupp, Bool.and_eq_true] at h
    exact h.1

/-- **The logical strings of the rotated patch**: the left-column `Z̄` string of the patch is
the support of `Xr L` and the top-row `X̄` string is the support of `Zr L`, so that after the
transversal Hadamard `Xr` is a logical `Z` and `Zr` a logical `X` of `surfaceCode (L - 1)`. -/
theorem padR_logical (hL : 1 ≤ L) :
    padR L (surfaceZLogLeft (L - 1)) = Xr L ∧ padR L (surfaceXLog (L - 1)) = Zr L := by
  have ha := a_def L
  have hb := b_def L
  constructor
  · refine padR_eq_vec hL (fun q => ?_) fun x y h => ?_
    · rcases q with ⟨r, s⟩ | ⟨r, s⟩ <;>
      · have hr := r.isLt
        have hs := s.isLt
        simp only [surfaceZLogLeft, Sum.elim_inl, Sum.elim_inr, vseg, ind_decide,
          Fin.ext_iff, Fin.val_zero]
        split_ifs <;> simp only [rotSite, patchSite] at * <;> exfalso <;> omega
    · simp only [vseg, decide_eq_true_eq] at h
      simp only [patchDRot, box, isQ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      omega
  · refine padR_eq_vec hL (fun q => ?_) fun x y h => ?_
    · rcases q with ⟨r, s⟩ | ⟨r, s⟩ <;>
      · have hr := r.isLt
        have hs := s.isLt
        simp only [surfaceXLog, Sum.elim_inl, Sum.elim_inr, hseg, ind_decide,
          Fin.ext_iff, Fin.val_zero]
        split_ifs <;> simp only [rotSite, patchSite] at * <;> exfalso <;> omega
    · simp only [hseg, decide_eq_true_eq] at h
      simp only [patchDRot, box, isQ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      omega

end PatchRotation
