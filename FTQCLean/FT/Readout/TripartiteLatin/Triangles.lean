/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Flanks

/-!
# Ordering the three contacts at every triangle

Use the local rank within the triangle to select a window.
For triangles touching a line, the line already has an earlier
reservation. For internal triangles all three windows are used.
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

theorem edge_offer {i : Site H X D J R ρ} {h k : Hub H X} (he : serves L h k i) (a : Fin 3) :
    (N.booking F L ht).offer (anchor h) i (N.edgeTime k a) :=
  Or.inl (Or.inr (Or.inl ⟨h, k, rfl, he, a, rfl⟩))

include ht in
theorem edge_end {i : Site H X D J R ρ} {h k : Hub H X} (he : serves L h k i) (a : Fin 3) :
    N.edgeTime k a < 3 * n + 2 * ρ + 1 := by
  have hh := N.edge_bounds L (z := hub (D := D) (ρ := ρ) h) (i := i) (t := N.edgeTime k a)
    ⟨h, k, rfl, he, a, rfl⟩
  omega

/-- Base edges get the ordinary lateral contact. Each full batch
has its own tick before the two symbol contacts. -/
private theorem chord_offer (b : Bool) (w : Slots H X D ρ) :
    ∃ t < n + 10 + ρ, (N.booking F L ht).offer (line b (F.plan.position b w)) (chord b w) t := by
  rcases w with w | v
  · exact ⟨_, (N.side_end b (edgePos w)).trans (by omega),
      N.side_offer F L ht b (edgePos w) (by cases w <;> rfl)⟩
  obtain ⟨⟨r, i⟩, rfl⟩ := (F.plan.perm b).surjective v
  cases b
  · refine ⟨n + 2 + r.val, by omega, Or.inr (Or.inr (Or.inr ⟨r, ?_, rfl⟩))⟩
    simp [Assignment.position]
  refine ⟨n - 3 - r.val, by omega, Or.inr (Or.inr (Or.inr ⟨r, ?_, rfl⟩))⟩
  simp [Assignment.position]

private theorem chord_order {b : Bool} {w : Slots H X D ρ} {h k : Hub H X}
    (he : ends (h, k) = ends (M.x b w, M.y b w))
    (hl : N.key.num h < N.key.num k) :
    (N.booking F L ht).Ready (chord b w)
      (fun j => j = line b (F.plan.position b w) ∨ j = anchor h ∨ j = anchor k) := by
  have hf : ends (k, h) = ends (h, k) := ends_eq.mpr (Or.inr ⟨rfl, rfl⟩)
  have h₀ : serves L h k (chord b w) := Or.inl ⟨b, w, rfl, he⟩
  have h₁ : serves L k h (chord b w) := Or.inl ⟨b, w, rfl, hf.trans he⟩
  obtain ⟨t, ht', ho⟩ := N.chord_offer F L ht b w
  refine OrderedBooking.triple ho
    (N.edge_offer F L ht h₀ 0) (N.edge_offer F L ht h₁ 1)
    (N.side_rank F L ht b _ (hub h)) ?_ ?_ (N.edgeTime_lt _ _ (by decide))
    (N.edge_end L ht h₁ 1)
  · change 2 * n + N.z (hub h) < 2 * n + N.z (hub k)
    rw [N.z_key, N.z_key]
    omega
  unfold edgeTime
  omega

theorem chord_ready (b : Bool) (w : Slots H X D ρ) :
    Ready (N.booking F L ht) (chord b w) (triangle (F.triangles (.inr (b, .inr w)))) := by
  rw [show F.triangles (.inr (b, .inr w)) =
      (line b (F.plan.position b w), anchor (M.x b w), anchor (M.y b w)) by cases b <;> rfl]
  apply ready_triangle
  rcases lt_trichotomy (N.key.num (M.x b w)) (N.key.num (M.y b w)) with hl | hl | hl
  · exact N.chord_order F L ht rfl hl
  · exact (M.apart b w (N.key.inj hl)).elim
  apply (N.chord_order F L ht (b := b) (w := w) (ends_eq.mpr (Or.inr ⟨rfl, rfl⟩)) hl).mono
  rintro _ (rfl | rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  exact Or.inr (Or.inl rfl)

private theorem local_order (s : Finset (Row H X D ρ)) (hs : #s ≤ 3) (i : Site H X D J R ρ)
    (h : ∀ v ∈ s, ∃ x y, v = anchor x ∧ serves L x y i) :
    (N.booking F L ht).Ready i (· ∈ s) := by
  classical
  let lower (v : Row H X D ρ) := s.filter fun u => N.rank u < N.rank v
  have hc (v) (hv : v ∈ s) : #(lower v) < 3 := by
    apply lt_of_lt_of_le _ hs
    apply card_lt_card
    exact ⟨filter_subset _ _, fun he => lt_irrefl _ (mem_filter.mp (he hv)).2⟩
  choose x y hy using h
  let a (v) (hv : v ∈ s) : Fin 3 := ⟨_, hc v hv⟩
  refine ⟨fun v => if hv : v ∈ s then N.edgeTime (y v hv) (a v hv) else 0, ?_, ?_⟩
  · intro v hv
    simp only [dite_eq_left hv]
    have ho := N.edge_offer F L ht (hy v hv).2 (a v hv)
    rw [← (hy v hv).1] at ho
    exact ⟨ho, N.edge_end L ht (hy v hv).2 _⟩
  intro v hv u hu hlt
  simp only [dite_eq_left hv, dite_eq_left hu]
  apply N.edgeTime_lt
  change #(lower v) < #(lower u)
  apply card_lt_card
  refine ⟨?_, ?_⟩
  · intro w hw
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hw, he.trans hlt⟩
  intro he
  exact lt_irrefl _ (mem_filter.mp (he (mem_filter.mpr ⟨hv, hlt⟩))).2

theorem inside_ready (r : R) :
    Ready (N.booking F L ht) (inside r) (triangle (liftTrio anchor (L.extra r))) := by
  apply ready_triangle
  let t := L.extra r
  let s : Finset (Row H X D ρ) := {anchor t.1, anchor t.2.1, anchor t.2.2}
  have hs : #s ≤ 3 := (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_le_two) 1)
  apply (N.local_order F L ht s hs (inside r) ?_).mono
  · simp [s, t]
  intro v hv
  simp only [s, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨_, t.2.1, rfl, Or.inr ⟨r, 2, rfl, rfl⟩⟩
  · exact ⟨_, t.2.2, rfl, Or.inr ⟨r, 1, rfl, rfl⟩⟩
  exact ⟨_, t.1, rfl, Or.inr ⟨r, 0, rfl, ends_eq.mpr (Or.inr ⟨rfl, rfl⟩)⟩⟩

end Numbering

end PauliReadout.TripartiteLatin
