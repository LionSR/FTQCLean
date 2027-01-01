/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Layout
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Board

/-!
# Prescribed positions on a Latin board

One list of edges is assigned directly to positions no longer
needed by the stars. The other lists each have the length of
a full row. They will be permuted to avoid repeated symbols.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

abbrev Outer (H X D : Type*) := (H ⊕ D) ⊕ X
abbrev Index (H X D : Type*) := Track (Outer H X D) (H ⊕ D)
abbrev Slots (H X D : Type*) (ρ : ℕ) := Outer H X D ⊕ Fin ρ × Index H X D
abbrev Special (H X : Type*) (ρ : ℕ) := Hub H X ⊕ Fin (2 * ρ + 1)
abbrev Alphabet (H X D : Type*) (ρ : ℕ) := Special H X ρ ⊕ D ⊕ (H ⊕ D) ⊕ (H ⊕ D)

variable {H X D : Type*} {ρ : ℕ}

def middle : H ⊕ D ↪ Index H X D := Embedding.inl.trans PairedLatin.inner

def edgePos : Outer H X D ↪ Index H X D where
  toFun := Sum.elim patch (fun x => PairedLatin.inner (.inr x))
  inj' := by rintro (p | x) (q | y) <;> simp [patch, PairedLatin.inner]

def first : H ⊕ D ↪ Index H X D := Embedding.inl.trans outer

def basic : D ↪ Index H X D := Embedding.inr.trans middle

variable [DecidableEq H] [DecidableEq X]

namespace Pairs

/-- The simple edge lists use a vertex at most once per neighbor. -/
theorem degree_le {U W : Type*} [Fintype U] [Fintype W] [Fintype H] [Fintype X]
    (M : Pairs H X W) (b : Bool) (f : U ↪ W) (v : Hub H X) :
    #(univ.filter fun i => v ∈ ends (M.x b (f i), M.y b (f i))) ≤ Fintype.card (Hub H X) := by
  let s := univ.filter fun i => v ∈ ends (M.x b (f i), M.y b (f i))
  let other (i : U) := if v = M.x b (f i) then M.y b (f i) else M.x b (f i)
  have he (i) (hi : i ∈ s) : ends (M.x b (f i), M.y b (f i)) = ends (v, other i) := by
    have hh : v = M.x b (f i) ∨ v = M.y b (f i) := by simpa [ends] using (mem_filter.mp hi).2
    unfold other
    rw [ends_eq]
    split <;> tauto
  have hh : Set.InjOn other s := by
    intro i hi j hj h
    apply f.injective
    exact (Prod.mk.inj (M.simple (a₁ := (b, f i)) (a₂ := (b, f j))
      (by dsimp; rw [he i hi, he j hj, h]))).2
  exact (card_image_of_injOn hh).symm.le.trans (card_le_univ _)

variable [Fintype H] [Fintype X] [Fintype D] (M : Pairs H X (Slots H X D ρ))

def entry (b : Bool) (w : Slots H X D ρ) := ends (M.x b w, M.y b w)

theorem entry_size (b : Bool) (w : Slots H X D ρ) : #(M.entry b w) = 2 :=
  ends_size (M.apart b w)

/-- The base omissions on the side `b`, before the full batches. -/
def marks (b : Bool) : Index H X D → Finset (Hub H X)
  | .inl (.inl _) => ∅
  | .inl (.inr x) => {.inr (b, x)}
  | .inr (.inl (.inl (.inl h))) => {.inl h}
  | .inr (.inl (.inl (.inr _))) => ∅
  | .inr (.inl (.inr x)) => M.entry b (.inl (.inr x))
  | .inr (.inr p) => M.entry b (.inl (.inl p))

theorem marks_le (b : Bool) (i : Index H X D) : #(M.marks b i) ≤ 2 := by
  rcases i with (p | x) | ((h | d) | x) | p <;> simp [marks, entry_size]

theorem marks_count (b : Bool) (v : Hub H X) :
    #(univ.filter fun i => v ∈ M.marks b i) =
      #(univ.filter fun w => v ∈ M.entry b (.inl w)) +
        (match v with | .inl _ => 1 | .inr _ => bias b v) := by
  rw [card_filter, card_filter]
  simp only [Fintype.sum_sum_type, marks, notMem_empty, ↓reduceIte, sum_const_zero,
    zero_add, mem_singleton]
  rcases v with h | ⟨s, x⟩
  · simp
    simp only [card_filter]
    ac_rfl
  by_cases he : s = b
  · subst s
    simp [bias]
    simp only [card_filter]
    ac_rfl
  simp [bias, he, Ne.symm he]
  simp only [card_filter]
  ac_rfl

end Pairs

end Symp.Checks.TripartiteLatin
