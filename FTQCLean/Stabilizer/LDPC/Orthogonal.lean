/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.Frame

/-!
# Orthogonal collections of local errors

On each of two mutually orthogonal coordinate subspaces, restrict to enough
rows to read its syndrome and discard just enough local directions to exclude
stabilizers. The number of directions discarded on one side plus the number of
checks retained on the other side cannot exceed the original check rank.
-/

open Finset Module Submodule

namespace CheckWeight

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {G : Finset ι} {l : ℕ}
  {g : κ → Symp ι F2}

/-- Checks indexed by a subset of the original rows. -/
def rows (g : κ → Symp ι F2) (J : Finset κ) (j : J) := g j.val

theorem column_rows_le [Fintype κ] (J : Finset κ) (i : ι) (a : Letter) :
    hammingNorm (column (rows g J) i a) ≤ hammingNorm (column g i a) := by
  refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
  exact fun j hj => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩

namespace Frame

variable (E : Frame ι)

/-- Select independent restrictions of checks to the error subspace. -/
theorem check_subset [Finite κ] (g : κ → Symp ι F2) :
    ∃ J : Finset κ,
      J.card + finrank F2 (span F2 (Set.range g) ⊓ Symp.dual E.space :
        Submodule F2 (Symp ι F2)) = finrank F2 (span F2 (Set.range g)) ∧
      ∀ v ∈ E.space, syndrome (rows g J) v = 0 → syndrome g v = 0 := by
  let := Fintype.ofFinite κ
  obtain ⟨J, _, _, hle, hc⟩ := basis_mod (Symp.dual E.space) g univ
  rw [coe_univ, Set.image_univ] at hle hc
  refine ⟨J, hc, fun v hv hz => ?_⟩
  have he : Set.range (rows g J) = g '' (J : Set κ) :=
    (Set.range_comp g ((↑) : J → κ)).trans (by rw [Subtype.range_coe])
  rw [syndrome_eq_zero, he] at hz
  rw [syndrome_eq_zero]
  apply Symp.dual_le_dual hle
  refine Symp.mem_dual.2 fun u hu => ?_
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hu
  rw [map_add, LinearMap.add_apply, Symp.mem_dual.1 hz x hx, zero_add]
  exact Symp.mem_dual'.1 hy _ hv

/-- Delete a minimal set of directions to eliminate the intersection with
the entire check space. -/
theorem without_checks (g : κ → Symp ι F2) :
    ∃ D : Frame ι, (∀ i, D.labels i ⊆ E.labels i) ∧
      D.points.card + finrank F2 (span F2 (Set.range g) ⊓ E.space :
        Submodule F2 (Symp ι F2)) = E.points.card ∧
      Disjoint D.space (span F2 (Set.range g)) := by
  obtain ⟨B, hB, hd, _, hc⟩ := basis_mod (span F2 (Set.range g)) err E.points
  refine ⟨E.select B, E.select_subset B, ?_, ?_⟩
  · rw [E.select_points hB, inf_comm, ← E.dim]
    exact hc
  · rw [space, E.select_points hB]
    exact hd

variable {E} {F : Frame ι}

/-- A compressed frame has no stabilizer ambiguity and requires few rows. -/
structure Compression (E : Frame ι) (g : κ → Symp ι F2) where
  D : Frame ι
  J : Finset κ
  subset : ∀ i, D.labels i ⊆ E.labels i
  keep : D.points.card + finrank F2 (span F2 (Set.range g) ⊓ E.space :
    Submodule F2 (Symp ι F2)) = E.points.card
  rank : J.card + finrank F2 (span F2 (Set.range g) ⊓ Symp.dual E.space :
    Submodule F2 (Symp ι F2)) = finrank F2 (span F2 (Set.range g))
  disjoint : Disjoint D.space (span F2 (Set.range g))
  detects : ∀ v ∈ E.space, syndrome (rows g J) v = 0 → syndrome g v = 0

theorem compress [Finite κ] (E : Frame ι) (g : κ → Symp ι F2) :
    Nonempty (E.Compression g) := by
  obtain ⟨J, hj, hd⟩ := E.check_subset g
  obtain ⟨D, he, hc, hdis⟩ := E.without_checks g
  exact ⟨⟨D, J, he, hc, hj, hdis, hd⟩⟩

theorem space_mono (h : ∀ i, F.labels i ⊆ E.labels i) : F.space ≤ E.space := by
  refine span_mono (Set.image_mono ?_)
  rintro ⟨i, a⟩ ha
  exact E.mem_points.2 (h i (F.mem_points.1 ha))

theorem Compression.clear (A : E.Compression g) (hG : ∀ i, i ∉ G → E.labels i = ∅)
    (hd : Protected g G l) : A.D.Clear (rows g A.J) l := by
  intro v hv hw hz
  have hm := space_mono A.subset hv
  exact Submodule.disjoint_def.1 A.disjoint v hv
    (hd _ (E.supported hG hm) hw (A.detects v hm hz))

/-- The two selections share a dimension budget. This estimate also works
for noncommuting rows and for dependent generating families. -/
theorem Compression.cross [Fintype κ] (A : E.Compression g) (B : F.Compression g)
    (horth : E.space ≤ Symp.dual F.space) :
    E.points.card + B.J.card ≤ A.D.points.card + Fintype.card κ := by
  have h := Submodule.finrank_mono (inf_le_inf_left (span F2 (Set.range g)) horth)
  have : finrank F2 (span F2 (Set.range g)) ≤ Fintype.card κ := finrank_range_le_card g
  have := A.keep
  have := B.rank
  omega

end Frame

end CheckWeight
