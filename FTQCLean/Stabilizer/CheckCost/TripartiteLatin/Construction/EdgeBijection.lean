/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Coverage

/-!
# Edge bijection and uniqueness of sparse pair labels

The required inventory has no repeated unordered edges. Together
with coverage and the cardinal identity this proves exact matching
of the two lists, including their chosen orientations.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

namespace Filling

variable {H X D : Type*} {ρ : ℕ} [DecidableEq H] [DecidableEq X] [DecidableEq D]
  [Fintype H] [Fintype X] [Fintype D] {M : Pairs H X (Slots H X D ρ)} (F : Filling M)

private theorem chord_inj {i j : Bool × Slots H X D ρ}
    (he : ends (anchor (D := D) (ρ := ρ) (M.x i.1 i.2), anchor (M.y i.1 i.2)) =
      ends (anchor (M.x j.1 j.2), anchor (M.y j.1 j.2))) : i = j := by
  apply M.simple
  change ends (_, _) = ends (_, _)
  simpa only [ends_eq, Function.Embedding.apply_eq_iff_eq] using he

private theorem rays_eq {a b : Bool} {p q : H ⊕ D}
    (he : ends (ray (F.stars p) a) = ends (ray (F.stars q) b)) : (a, p) = (b, q) := by
  have he₁ := pivot_front (X := X) (H := H) (D := D) (ρ := ρ)
  have he₂ := pivot_back (X := X) (H := H) (D := D) (ρ := ρ)
  cases a <;> cases b <;> simp only [ray, stars, Bool.false_eq_true, ↓reduceIte, ends_eq, symbol,
    Sum.inr.injEq, pivot_inj.eq_iff, he₁, he₂, false_and, or_false] at he
  · rw [he.1]
  · simp [front, back] at he
  · simp [front, back] at he
  rw [he.1]

private theorem ray_ne_chord (a b : Bool) (p : H ⊕ D) (w : Slots H X D ρ) :
    ends (ray (F.stars p) a) ≠
      ends (anchor (M.x b w), anchor (D := D) (ρ := ρ) (M.y b w)) := by
  cases a <;> simp [ray, stars, anchor, pivot, hub, ends_eq, symbol, front, back]

theorem required_injective : Injective (ends ∘ F.required) := by
  rintro (⟨i, j⟩ | ⟨⟨b, i⟩, z⟩ | ⟨b, p⟩ | ⟨b, w⟩)
    (⟨i', j'⟩ | ⟨⟨b', i'⟩, z'⟩ | ⟨b', p'⟩ | ⟨b', w'⟩) he
  all_goals simp only [comp_apply, required] at he
  case inr.inr.inl.inr.inr.inl =>
    exact congrArg (fun e => Sum.inr (Sum.inr (Sum.inl e))) (F.rays_eq he)
  case inr.inr.inr.inr.inr.inr =>
    exact congrArg (fun e => Sum.inr (Sum.inr (Sum.inr e))) (chord_inj he)
  case inr.inr.inl.inr.inr.inr => exact (F.ray_ne_chord _ _ _ _ he).elim
  case inr.inr.inr.inr.inr.inl => exact (F.ray_ne_chord _ _ _ _ he.symm).elim
  case inl.inl => simpa [ends_eq, line] using he
  case inr.inl.inr.inl => simpa [ends_eq, line, symbol] using he
  case inr.inl.inr.inr.inl =>
    cases b' <;> simp [ends_eq, line, symbol, ray, stars] at he
  case inr.inr.inl.inr.inl =>
    cases b <;> simp [ends_eq, line, symbol, ray, stars] at he
  all_goals simp [line, symbol, ends_eq, ray, stars, anchor, hub] at he

theorem required_size (i : Ledger H X D ρ) : #(ends (F.required i)) = 2 := by
  apply ends_size
  rcases i with ⟨i, j⟩ | ⟨⟨b, i⟩, z⟩ | ⟨b, p⟩ | ⟨b, w⟩
  · simp [required, line]
  · simp [required, line, symbol]
  · cases b <;> simp [required, ray, stars, symbol, pivot_front, pivot_back]
  exact fun he => M.apart b w (anchor.injective he)

/-- All partners can be chosen bijectively. No orientation
changes are required. -/
theorem partners :
    ∃ e : Ledger H X D ρ ≃ (Twin H X D ⊕ Face H X D ρ × Fin 3),
      ∀ i, F.given (e i) = F.required i :=
  cover_equiv (fun _ _ he => F.required_injective (congrArg ends he))
    ledger_count F.cover

theorem pair_injective :
    Injective (ends ∘ F.given) := by
  apply injective_of_cover F.required_injective ledger_count
  intro i
  obtain ⟨j, hj⟩ := F.cover i
  exact ⟨j, congrArg ends hj⟩

theorem pair_size
    (i : Twin H X D ⊕ Face H X D ρ × Fin 3) : #(ends (F.given i)) = 2 := by
  obtain ⟨e, he⟩ := F.partners
  obtain ⟨i, rfl⟩ := e.surjective i
  rw [he, required_size]

end Filling

end Symp.Checks.TripartiteLatin
