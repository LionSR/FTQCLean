/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Chains on the periodic square lattice of the toric code

The two edge types use the qubit indices of `toricCode`. A horizontal edge is indexed by
its right endpoint and a vertical edge by its lower endpoint. Vertex checks detect the
endpoints of a chain of Z errors. Face boundaries are precisely the Z stabilizers.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, March 2026,
§17.1, Definition 17.1 and Eq. (17.4), and §17.2.
-/

open Matrix

namespace Toric

/-- Periodic lattice coordinates, used for vertices and lower face labels. -/
abbrev Site (L : ℕ) := Fin L × Fin L

/-- The detector coordinates of a memory with `T` rounds: a time layer and a site. -/
abbrev Detector (L T : ℕ) := Fin (T + 1) × Site L

/-- Horizontal and vertical edges in the order used by the hypergraph product. -/
abbrev Edge (L : ℕ) := Site L ⊕ Site L

/-- The `L × L` torus has `L²` sites. -/
theorem card_site (L : ℕ) : Fintype.card (Site L) = L * L := by
  simp [Site]

/-- The `L × L` torus has `2 L²` edges. -/
theorem card_edge (L : ℕ) : Fintype.card (Edge L) = 2 * L ^ 2 := by
  simp only [Edge, Site, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

variable {L : ℕ}

/-- Parity of the four incident edges at each vertex. -/
def boundary : (Edge L → F2) →ₗ[F2] (Site L → F2) where
  toFun e v := e (.inl v) + e (.inl (finRotate L v.1, v.2)) +
    (e (.inr v) + e (.inr (v.1, (finRotate L).symm v.2)))
  map_add' e f := by
    funext v
    simp only [Pi.add_apply]
    abel
  map_smul' c e := by
    funext v
    simp [mul_add, smul_eq_mul]

/-- Mod-two edge boundary of a collection of faces. -/
def faceBoundary (a : Site L → F2) : Edge L → F2
  | .inl (i, j) => a (i, j) + a (i, (finRotate L).symm j)
  | .inr (i, j) => a (i, j) + a (finRotate L i, j)

/-- The coordinate of the next site of a cycle of length `L`. -/
theorem rotate_val (i : Fin L) : (finRotate L i).val = (i.val + 1) % L := by
  have := i.neZero
  rw [finRotate_apply]
  simp [Fin.val_add, Nat.add_mod_mod]

/-- On a cycle of length at least two the next site is a different one. -/
theorem rotate_ne (hL : 2 ≤ L) (i : Fin L) : finRotate L i ≠ i := by
  intro heq
  have h := congrArg Fin.val heq
  rw [rotate_val] at h
  by_cases hi : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hi] at h
    omega
  · have hi' : i.val + 1 = L := by omega
    rw [hi', Nat.mod_self] at h
    omega

theorem rotate_symm_ne (hL : 2 ≤ L) (i : Fin L) : (finRotate L).symm i ≠ i := by
  intro h
  apply rotate_ne hL i
  conv_lhs => rw [← h]
  exact (finRotate L).apply_symm_apply i

private theorem ring_entry (hL : 2 ≤ L) (i j : Fin L) :
    ringRepCheck L hL i j =
      (if i = j then 1 else 0) + (if finRotate L i = j then 1 else 0) := by
  change (if j = i ∨ j = ⟨(i.val + 1) % L, _⟩ then (1 : F2) else 0) = _
  have hs : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = finRotate L i :=
    Fin.ext (rotate_val i).symm
  rw [hs]
  by_cases h : i = j
  · subst j
    simp only [true_or, ite_true, ite_false, rotate_ne hL i, add_zero]
  · simp [h, Ne.symm h, eq_comm]

private theorem sum_ring_row (hL : 2 ≤ L) (i : Fin L) (f : Fin L → F2) :
    ∑ j, ringRepCheck L hL i j * f j = f i + f (finRotate L i) := by
  simp [ring_entry, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem sum_ring_col (hL : 2 ≤ L) (j : Fin L) (f : Fin L → F2) :
    ∑ i, ringRepCheck L hL i j * f i = f j + f ((finRotate L).symm j) := by
  simp only [ring_entry, ← Equiv.eq_symm_apply, add_mul, Finset.sum_add_distrib, ite_mul]
  simp

/-- The syndrome of the existing X checks is exactly the vertex boundary. -/
theorem checks_mulVec_eq_boundary (hL : 2 ≤ L) (e : Edge L → F2) :
    hgpHX (ringRepCheck L hL) (ringRepCheck L hL) *ᵥ e = boundary e := by
  funext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hgpHX_apply_inl, hgpHX_apply_inr, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [sum_ring_row, sum_ring_col, boundary]

/-- Multiplying face coefficients by the existing Z-check rows fills exactly those faces. -/
theorem vecMul_checks_eq_faceBoundary (hL : 2 ≤ L) (a : Site L → F2) :
    a ᵥ* hgpHZ (ringRepCheck L hL) (ringRepCheck L hL) = faceBoundary a := by
  funext edge
  rcases edge with ⟨i, j⟩ | ⟨i, j⟩ <;>
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, hgpHZ_apply_inl,
      hgpHZ_apply_inr, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] <;>
    simp [mul_comm, sum_ring_row, sum_ring_col, faceBoundary]

/-- A Z chain is a stabilizer precisely when it bounds a collection of plaquettes. -/
theorem mem_zStabilizers_iff (hL : 2 ≤ L) (e : Edge L → F2) :
    e ∈ (toricCode L hL).C_Z ↔ ∃ a, faceBoundary a = e := by
  change e ∈ LinearCode.ofGenerator _ ↔ _
  simp only [LinearCode.mem_ofGenerator, vecMul_checks_eq_faceBoundary]

/-- Closed Z chains commute with all the X checks. -/
theorem mem_dual_xStabilizers_iff (hL : 2 ≤ L) (e : Edge L → F2) :
    e ∈ (toricCode L hL).C_X.dual ↔ boundary e = 0 := by
  change e ∈ (LinearCode.ofGenerator _).dual ↔ _
  rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck, checks_mulVec_eq_boundary]

/-- A face filling has no endpoint defects. -/
theorem boundary_faceBoundary (hL : 2 ≤ L) (a : Site L → F2) :
    boundary (faceBoundary a) = 0 := by
  apply (mem_dual_xStabilizers_iff hL _).1
  exact (toricCode L hL).C_Z_le_C_X_dual ((mem_zStabilizers_iff hL _).2 ⟨a, rfl⟩)

/-- The parity of horizontal and vertical crossings at a chosen pair of cuts. -/
def winding (cut : Site L) : (Edge L → F2) →ₗ[F2] F2 × F2 where
  toFun e := (∑ j, e (.inl (cut.1, j)), ∑ i, e (.inr (i, cut.2)))
  map_add' e f := by simp [Finset.sum_add_distrib]
  map_smul' c e := by simp [Finset.mul_sum, smul_eq_mul]

/-- The horizontal circuit through the chosen row and the vertical circuit through the
chosen column, with independent binary coefficients. -/
def loops (base : Site L) (w : F2 × F2) : Edge L → F2
  | .inl (_, j) => if j = base.2 then w.1 else 0
  | .inr (i, _) => if i = base.1 then w.2 else 0

theorem boundary_loops (base : Site L) (w : F2 × F2) : boundary (loops base w) = 0 := by
  funext ⟨i, j⟩
  simp [boundary, loops, F2.add_self]

/-- Each fundamental circuit crosses its own cut once and the other cut zero times. -/
theorem winding_loops (cut base : Site L) (w : F2 × F2) : winding cut (loops base w) = w := by
  ext <;> simp [winding, loops]

/-- A plaquette filling has even intersection with either periodic cut. -/
theorem winding_faceBoundary (cut : Site L) (a : Site L → F2) :
    winding cut (faceBoundary a) = 0 := by
  apply Prod.ext
  · change (∑ j, (a (cut.1, j) + a (cut.1, (finRotate L).symm j))) = 0
    rw [Finset.sum_add_distrib, (finRotate L).symm.sum_comp (fun j => a (cut.1, j)), F2.add_self]
  · change (∑ i, (a (i, cut.2) + a (finRotate L i, cut.2))) = 0
    rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate L) (fun i => a (i, cut.2)), F2.add_self]

/-- A closed Z chain bounds plaquettes if and only if both winding parities vanish.
The two explicit circuits reach all four winding sectors; the known logical dimension
of the existing code rules out any further sectors. -/
theorem bounds_iff_winding_eq_zero (hL : 2 ≤ L) (cut : Site L) {e : Edge L → F2}
    (he : boundary e = 0) : (∃ a, faceBoundary a = e) ↔ winding cut e = 0 := by
  let C := toricCode L hL
  let cycles := C.C_X.dual
  let W := (winding cut).comp cycles.subtype
  let B := C.C_Z.comap cycles.subtype
  have hBW : B ≤ LinearMap.ker W := by
    intro z hz
    obtain ⟨a, ha⟩ := (mem_zStabilizers_iff hL z).1 hz
    change winding cut (z : Edge L → F2) = 0
    rw [← ha, winding_faceBoundary]
  have hsurj : Function.Surjective W := by
    intro w
    exact ⟨⟨loops cut w, (mem_dual_xStabilizers_iff hL _).2 (boundary_loops cut w)⟩,
      winding_loops cut cut w⟩
  have hdim := W.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod] at hdim
  simp only [Module.finrank_self] at hdim
  have hC := C.numLogical_toStabCode_add
  rw [show C.toStabCode.numLogical = 2 from numLogical_toricCode L hL] at hC
  have hdual := LinearCode.finrank_dual_add_finrank C.C_X
  have hB : Module.finrank F2 B = Module.finrank F2 C.C_Z :=
    (Submodule.comapSubtypeEquivOfLe C.C_Z_le_C_X_dual).finrank_eq
  change 2 + Module.finrank F2 (LinearMap.ker W) = Module.finrank F2 C.C_X.dual at hdim
  have hker : B = LinearMap.ker W := Submodule.eq_of_le_of_finrank_eq hBW (by omega)
  let z : cycles := ⟨e, (mem_dual_xStabilizers_iff hL e).2 he⟩
  rw [← mem_zStabilizers_iff hL e]
  change z ∈ B ↔ z ∈ LinearMap.ker W
  rw [hker]

/-- Perfect vertex syndromes determine the endpoints of the residual chain. A correction
succeeds up to a Z stabilizer precisely when its syndrome and winding match the error. -/
theorem correction_iff (hL : 2 ≤ L) (cut : Site L) (e c : Edge L → F2) :
    e + c ∈ (toricCode L hL).C_Z ↔ boundary e = boundary c ∧ winding cut e = winding cut c := by
  have hz : boundary (e + c) = 0 ↔ boundary e = boundary c := by
    rw [map_add, add_eq_zero_iff_eq_neg,
      show -boundary c = boundary c from funext fun _ => F2.neg_eq _]
  have hw : winding cut (e + c) = 0 ↔ winding cut e = winding cut c := by
    rw [map_add, CharTwo.add_eq_zero]
  rw [mem_zStabilizers_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨hz.mp (ha ▸ boundary_faceBoundary hL a), hw.mp (ha ▸ winding_faceBoundary cut a)⟩
  · rintro ⟨hs, hp⟩
    exact (bounds_iff_winding_eq_zero hL cut (hz.mpr hs)).2 (hw.mpr hp)

/-- Every closed chain differs from its pair of fundamental circuits by a face boundary. -/
theorem homologous_loops (hL : 2 ≤ L) (cut base : Site L) {e : Edge L → F2}
    (he : boundary e = 0) : e + loops base (winding cut e) ∈ (toricCode L hL).C_Z := by
  rw [correction_iff hL cut, he, boundary_loops, winding_loops]
  exact ⟨rfl, rfl⟩

/-- Moving either cut preserves the winding of a closed chain. -/
theorem winding_eq_of_closed (hL : 2 ≤ L) (cut cut' : Site L) {e : Edge L → F2}
    (he : boundary e = 0) : winding cut e = winding cut' e := by
  have h := (correction_iff hL cut e _).mp (homologous_loops hL cut' cut he)
  simpa only [winding_loops] using h.2

end Toric
