/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Triangles

/-!
# All offers can be accepted

The index of a panel adds the same time offset for every
participant. Its interactions follow the common order even
when one symbol is used in several panels.
-/

open Finset Function Symp.Checks.TripartiteLatin
open Symp.Checks.PairedLatin (Piece Trio ends sides ends_eq board free outer)
open Symp.Checks.PairedLatin.Piece

set_option synthInstance.maxSize 512

namespace PauliReadout.TripartiteLatin

open PairedLatin (Ready ready_edge ready_triangle ready_star)

namespace Numbering

variable {H X D J R : Type*} {ρ : ℕ} [DecidableEq H] [DecidableEq X] [DecidableEq D]
  [Fintype H] [Fintype X] [Fintype D] [Fintype J] [Fintype R]
  {M : Pairs H X (Slots H X D ρ)} {n : ℕ}
  (N : Numbering H X D J n ρ) (F : Filling M) (L : Layout M J R)
  (ht : 10 + ρ + 4 * Fintype.card (Hub H X) + Fintype.card J ≤ n)

theorem panel_ready (j : J) :
    Ready (N.booking F L ht) (.inr (some j)) (embed anchor (L.blocks.sites j)) := by
  let f := fun v => n + 10 + ρ + 3 * Fintype.card (Hub H X) +
    (N.rank v - 2 * n) + N.panel.num j
  let p := L.blocks.sites j
  have h (v : Row H X D ρ) (hv : v ∈ (embed anchor p).a ∨ v ∈ (embed anchor p).b ∨
      v ∈ (embed anchor p).c) : ∃ x, v = anchor x := by
    have hn : v ∈ (p.a ∪ p.b ∪ p.c).map anchor := by
      simpa [embed, map_union, mem_union, or_assoc] using hv
    obtain ⟨x, _, rfl⟩ := mem_map.mp hn
    exact ⟨x, rfl⟩
  refine ⟨f, fun v hv => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := h v hv
    have he : f (anchor x) = N.panelTime x j := by
      change _ + (2 * n + N.z (hub x) - 2 * n) + _ = _
      rw [Nat.add_sub_cancel_left, N.z_key]
      rfl
    rw [he]
    refine ⟨Or.inl (Or.inr (Or.inr ⟨x, rfl, j, rfl, rfl⟩)), ?_⟩
    have := N.key.bound x
    have := N.panel.bound j
    unfold panelTime
    omega
  intro v hv w _ hl
  obtain ⟨x, rfl⟩ := h v hv
  have hh : 2 * n ≤ N.rank (anchor x) := Nat.le_add_right _ (N.z (hub x))
  change N.rank (anchor x) < N.rank w at hl
  unfold f
  omega

/-- Every site admits a locally increasing assignment. -/
theorem ready (hp : 4 ≤ Fintype.card (Index H X D)) (i : Site H X D J R ρ) :
    Ready (N.booking F L ht) i ((F.extended L).join (L.heavy hp) i) := by
  rcases i with ((p | ⟨b, p | x⟩) | ((e | ⟨b, p | w⟩) | r) | p) | (_ | j)
  · exact N.diag_ready F L ht p
  · exact N.flank_ready F L ht b p
  · exact N.spare_ready F L ht b x
  · exact N.cell_ready F L ht e
  · exact N.corner_ready F L ht b p
  · exact N.chord_ready F L ht b w
  · exact N.inside_ready F L ht r
  · exact N.fork_ready F L ht p
  · exact N.root F L ht
  exact N.panel_ready F L ht j

end Numbering

end PauliReadout.TripartiteLatin
