/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.BoundedCodes

/-!
# A planar code with `e` rough edges separated by `e` smooth edges

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §3.2 (toric.tex, the paragraph on
generalizations): "For planar codes, we may consider a surface with `e` distinct rough edges
separated by `e` distinct smooth edges. Then `e − 1` qubits can be encoded, associated with the
relative 1-cycles that connect one rough edge with any of the others. The distance is the length
of the shortest path reaching from one rough edge to another, or from one smooth edge to another
on the dual lattice."

In the cellulation model of `FTQCLean.Codes.Quantum.Surface.BoundedCodes` (Gottesman §17.1.4) a
rough edge is a collapsed boundary vertex, and the smooth edges of the outer boundary of a disk
are sides of the one missing face outside the disk (as in Fig. 17.11, where the two smooth sides
of a rectangle belong to one missing face). The surface closed up by these is a sphere.

* `BoundedSurface.numLogical_alternating`: **`e − 1` encoded qubits** for a connected genus-`0`
  map with `e` rough boundary vertices and one smooth missing face (`numLogical_ofMap`).
* `BoundedSurface.zDistance_alternating`: **the `Z` distance is the length of the shortest path
  from one rough edge to another** (`distance_ofMap_genus_zero`; with one smooth missing face no
  loop separates smooth holes).
* `BoundedSurface.xDistance_alternating`: the `X` distance is the least weight of a dual loop
  separating the rough edges, i.e. of a dual path leaving the outer missing face between two smooth
  edges and returning to it (`distance_ofMap_genus_zero`; with one smooth missing face there is no
  dual path between two distinct smooth faces).
-/

open Finset Matrix

namespace BoundedSurface

open SurfaceCode SurfaceCode.CombinatorialMap

variable {D : Type} [Fintype D] [DecidableEq D] (M : CombinatorialMap D)

/-- **`e` rough edges separated by `e` smooth edges encode `e − 1` qubits** (DKLP §3.2): a
connected genus-`0` surface with `e` rough boundaries and its smooth edges on one missing face. -/
theorem numLogical_alternating [Nonempty D] (hc : M.Connected) (hg : M.genus = 0)
    (R : Finset M.Vertex) (S : Finset M.Face) {e : ℕ} (hR : R.card = e) (hS : S.card = 1) :
    ((ofMap M).code R S).toStabCode.numLogical = e - 1 := by
  rw [numLogical_ofMap M hc R S, hg, hR, hS]
  omega

/-- **The `Z` distance of a planar code with `e` rough edges** (DKLP §3.2): the length of the
shortest path on the lattice from one rough edge to another. -/
theorem zDistance_alternating [Nonempty D] (hc : M.Connected) (hg : M.genus = 0)
    (R : Finset M.Vertex) (S : Finset M.Face) (hS : S.card = 1) :
    ((ofMap M).code R S).zDistance =
      ⨅ C : {C : Finset M.Edge // ∃ r₁ ∈ R, ∃ r₂ ∈ R, r₁ ≠ r₂ ∧
        IsPath (ofMap M).ends C r₁ r₂}, (C.val.card : ℕ∞) := by
  rw [(distance_ofMap_genus_zero M hc hg R S).1]
  obtain ⟨s, rfl⟩ := card_eq_one.mp hS
  have hempty : IsEmpty {a : M.Face → F2 //
      (∃ t ∈ ({s} : Finset M.Face), a t = 1) ∧ ∃ t ∈ ({s} : Finset M.Face), a t = 0} := by
    refine ⟨fun ⟨a, ⟨t, ht, h1⟩, ⟨u, hu, h0⟩⟩ => ?_⟩
    rw [mem_singleton] at ht hu
    subst ht hu
    rw [h1] at h0
    exact one_ne_zero h0
  rw [iInf_of_empty, min_eq_right le_top]

/-- **The `X` distance of a planar code with `e` rough edges** (DKLP §3.2): the least weight of a
dual loop separating the rough edges (a dual path from one smooth edge to another through the
outer missing face). -/
theorem xDistance_alternating [Nonempty D] (hc : M.Connected) (hg : M.genus = 0)
    (R : Finset M.Vertex) (S : Finset M.Face) (hS : S.card = 1) :
    ((ofMap M).code R S).xDistance =
      ⨅ b : {b : M.Vertex → F2 // (∃ r ∈ R, b r = 1) ∧ ∃ r ∈ R, b r = 0},
        (hammingNorm (b.val ᵥ* incid (ofMap M).ends) : ℕ∞) := by
  rw [(distance_ofMap_genus_zero M hc hg R S).2]
  obtain ⟨s, rfl⟩ := card_eq_one.mp hS
  have hempty : IsEmpty {C : Finset M.Edge // ∃ s₁ ∈ ({s} : Finset M.Face),
      ∃ s₂ ∈ ({s} : Finset M.Face), s₁ ≠ s₂ ∧ IsPath (ofMap M).sides C s₁ s₂} := by
    refine ⟨fun x => ?_⟩
    obtain ⟨C, s₁, h1, s₂, h2, hne, -⟩ := x
    rw [mem_singleton] at h1 h2
    exact hne (h1.trans h2.symm)
  exact min_eq_left (le_iInf fun C => (IsEmpty.false C).elim)

end BoundedSurface
