/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Blueprint

/-!
# Pairing all local anticommutations

Missing row and column occurrences of a panel symbol can come
from an extra double, a center or one of the two ends of a panel
edge. All three cases are paired explicitly.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

namespace Filling

variable {H X D : Type*} {ρ : ℕ} [DecidableEq H] [DecidableEq X] [DecidableEq D]
  [Fintype H] [Fintype X] [Fintype D] {M : Pairs H X (Slots H X D ρ)} (F : Filling M)

noncomputable def given := supplied F.doubles F.triangles

private theorem across (i j : Index H X D) :
    ∃ e, F.given e = (line false i, line true j) := by
  by_cases h : (i, j) ∈ board (Outer H X D) (H ⊕ D)
  · exact ⟨.inr (.inl ⟨(i, j), h⟩, 2), rfl⟩
  rw [mem_board, not_or, not_not] at h
  obtain ⟨rfl, hn⟩ := h
  rcases i with i | i | i
  · exact (hn rfl).elim
  · exact ⟨.inl (.inl (.inl i)), rfl⟩
  exact ⟨.inl (.inl (.inr i)), rfl⟩

private theorem panel (b : Bool) (i : Index H X D) (z : Special H X ρ)
    (h : i ∈ F.plan.absent b z) :
    ∃ e, F.given e = (line b i, symbol (.inl z)) := by
  rcases F.absent_cases b i z h with ⟨x, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨w, rfl, rfl | rfl⟩
  · exact ⟨.inl (.inr (b, .inr x)), by cases b <;> rfl⟩
  · exact ⟨.inr (.inr (b, .inl (.inl a)), 2), by cases b <;> rfl⟩
  · exact ⟨.inr (.inr (b, .inr w), 2), by cases b <;> rfl⟩
  exact ⟨.inr (.inr (b, .inr w), 0), by cases b <;> rfl⟩

private theorem left (i : Index H X D) (z : Alphabet H X D ρ) :
    ∃ e, F.given e = (line false i, symbol z) := by
  rcases F.findL i z with ⟨e, rfl, rfl⟩ | h
  · exact ⟨.inr (.inl e, 0), rfl⟩
  rcases z with z | d | p | p
  · exact F.panel false i z h
  all_goals simp only [missingL, Sum.elim_inr, Sum.elim_inl, mem_singleton] at h; subst i
  · exact ⟨.inr (.inr (false, .inl (.inr d)), 2), rfl⟩
  · exact ⟨.inr (.inr (false, .inl p), 0), rfl⟩
  exact ⟨.inl (.inr (false, .inl p)), rfl⟩

private theorem right (i : Index H X D) (z : Alphabet H X D ρ) :
    ∃ e, F.given e = (line true i, symbol z) := by
  rcases F.findR i z with ⟨e, rfl, rfl⟩ | h
  · exact ⟨.inr (.inl e, 1), rfl⟩
  rcases z with z | d | p | p
  · exact F.panel true i z h
  all_goals simp only [missingR, Sum.elim_inr, Sum.elim_inl, mem_singleton] at h; subst i
  · exact ⟨.inr (.inr (true, .inl (.inr d)), 2), rfl⟩
  · exact ⟨.inl (.inr (true, .inl p)), rfl⟩
  obtain ⟨q, rfl⟩ := F.mate.surjective p
  rw [mate_col]
  exact ⟨.inr (.inr (true, .inl q), 0), rfl⟩

theorem cover (i : Ledger H X D ρ) : ∃ e, F.given e = F.required i := by
  rcases i with ⟨x, y⟩ | ⟨⟨b, x⟩, z⟩ | ⟨b, p⟩ | ⟨b, w⟩
  · exact F.across x y
  · cases b
    · exact F.left x z
    exact F.right x z
  · exact ⟨.inr (.inr (b, .inl p), 1), by cases b <;> rfl⟩
  exact ⟨.inr (.inr (b, .inr w), 1), by cases b <;> rfl⟩

end Filling

end Symp.Checks.TripartiteLatin
