/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Coverage

/-!
# Edge bijection and uniqueness of sparse pair labels

The required inventory has no repeated unordered edges. Together
with coverage and the cardinal identity this proves exact matching
of the two lists, including their chosen orientations.
-/

open Finset Function

-- The named vertex sum includes all three row classes and their subtypes.
set_option synthInstance.maxSize 512

namespace Symp.Checks.PairedLatin

variable {H D W : Type*} [DecidableEq H] [Fintype W]

/-- No two of the prescribed chords have the same unordered ends. -/
def Chords.Simple (M : Chords H W) : Prop :=
  Injective (fun i : Bool × W => ends (M.x i.1 i.2, M.y i.1 i.2))

variable [DecidableEq D] [DecidableEq W] [Fintype H] [Fintype D] {M : Chords H W}

namespace Filling

variable (F : Filling M D)

omit [Fintype H] [Fintype D] in
private theorem chord_inj (h : M.Simple) {i j : Bool × W}
    (he : ends (anchor (D := D) (W := W) (M.x i.1 i.2), anchor (M.y i.1 i.2)) =
      ends (anchor (M.x j.1 j.2), anchor (M.y j.1 j.2))) : i = j := by
  apply h
  change ends (_, _) = ends (_, _)
  simpa only [ends_eq, Function.Embedding.apply_eq_iff_eq] using he

private theorem rays_eq {a b : Bool} {p q : H ⊕ D}
    (he : ends (ray (F.stars p) a) = ends (ray (F.stars q) b)) : (a, p) = (b, q) := by
  have he₁ := center_first (H := H) (D := D)
  have he₂ := center_last (H := H) (D := D)
  cases a <;> cases b <;> simp only [ray, stars, Bool.false_eq_true, ↓reduceIte, ends_eq, mark,
    Sum.inr.injEq, center_inj.eq_iff, he₁, he₂, false_and, or_false] at he
  · rw [he.1]
  · simp [firstLeaf, lastLeaf] at he
  · simp [firstLeaf, lastLeaf] at he
  rw [he.1]

private theorem ray_ne_chord (a b : Bool) (p : H ⊕ D) (w : W) :
    ends (ray (F.stars p) a) ≠
      ends (anchor (M.x b w), anchor (D := D) (W := W) (M.y b w)) := by
  cases a <;> simp [ray, stars, anchor, center, ends_eq, mark, firstLeaf, lastLeaf]

theorem required_injective (h : M.Simple) : Injective (ends ∘ F.required) := by
  rintro (⟨i, j⟩ | ⟨⟨b, i⟩, z⟩ | ⟨b, p⟩ | ⟨b, w⟩)
    (⟨i', j'⟩ | ⟨⟨b', i'⟩, z'⟩ | ⟨b', p'⟩ | ⟨b', w'⟩) he
  all_goals simp only [comp_apply, required] at he
  case inr.inr.inl.inr.inr.inl =>
    exact congrArg (fun e => Sum.inr (Sum.inr (Sum.inl e))) (F.rays_eq he)
  case inr.inr.inr.inr.inr.inr =>
    exact congrArg (fun e => Sum.inr (Sum.inr (Sum.inr e))) (chord_inj h he)
  case inr.inr.inl.inr.inr.inr => exact (F.ray_ne_chord _ _ _ _ he).elim
  case inr.inr.inr.inr.inr.inl => exact (F.ray_ne_chord _ _ _ _ he.symm).elim
  case inl.inl => simpa [ends_eq, axis] using he
  case inr.inl.inr.inl => simpa [ends_eq, axis, mark] using he
  case inr.inl.inr.inr.inl =>
    cases b' <;> simp [ends_eq, axis, mark, ray, stars] at he
  case inr.inr.inl.inr.inl =>
    cases b <;> simp [ends_eq, axis, mark, ray, stars] at he
  all_goals simp [axis, mark, ends_eq, ray, stars, anchor] at he

theorem required_size (i : Inventory H D W) : #(ends (F.required i)) = 2 := by
  apply ends_size
  rcases i with ⟨i, j⟩ | ⟨⟨b, i⟩, z⟩ | ⟨b, p⟩ | ⟨b, w⟩
  · simp [required, axis]
  · simp [required, axis, mark]
  · cases b <;> simp [required, ray, stars, mark, center_first, center_last]
  exact fun he => M.apart b w (anchor.injective he)

/-- All partners can be chosen bijectively. No orientation
changes are required. -/
theorem partners (h : M.Simple) (hw : Fintype.card W = Fintype.card (H ⊕ D)) :
    ∃ e : Inventory H D W ≃ (Double (H ⊕ D) W ⊕ Triangle (H ⊕ D) W × Fin 3),
      ∀ i, F.given (e i) = F.required i :=
  cover_equiv (fun _ _ he => F.required_injective h (congrArg ends he))
    (inventory_count rfl hw) F.cover

theorem pair_injective (h : M.Simple) (hw : Fintype.card W = Fintype.card (H ⊕ D)) :
    Injective (ends ∘ F.given) := by
  apply injective_of_cover (F.required_injective h) (inventory_count rfl hw)
  intro i
  obtain ⟨j, hj⟩ := F.cover i
  exact ⟨j, congrArg ends hj⟩

theorem pair_size (h : M.Simple) (hw : Fintype.card W = Fintype.card (H ⊕ D))
    (i : Double (H ⊕ D) W ⊕ Triangle (H ⊕ D) W × Fin 3) : #(ends (F.given i)) = 2 := by
  obtain ⟨e, he⟩ := F.partners h hw
  obtain ⟨i, rfl⟩ := e.surjective i
  rw [he, required_size]

end Filling

end Symp.Checks.PairedLatin
