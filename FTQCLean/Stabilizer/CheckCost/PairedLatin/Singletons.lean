/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.EdgeBijection

/-!
# All but one singleton syndrome

Every endpoint of a double and every center of a star is allocated
its own singleton syndrome. The only unused singleton belongs to
the extra symbol. The two other star labels use the paired leaves.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.PairedLatin

variable {V A P : Type*}

/-- The two singletons at a double, or the one at a star. -/
def singles (d : A → V × V) (s : P → Trio V) : A × Bool ⊕ P → V :=
  Sum.elim (fun p => if p.2 then (d p.1).2 else (d p.1).1) (fun p => (s p).1)

def leaves [DecidableEq V] (t : Trio V) := ends t.2

def whole [DecidableEq V] (t : Trio V) := insert t.1 (leaves t)

namespace Filling

variable {H D W : Type*} [DecidableEq H] [DecidableEq D] [DecidableEq W]
  [Fintype H] [Fintype D] [Fintype W] {M : Chords H W} (F : Filling M D)

private def extendSingles : Option (Double (H ⊕ D) W × Bool ⊕ (H ⊕ D)) → Vertex H D W
  | none => mark (.inl none)
  | some i => singles F.doubles F.stars i

private theorem singles_onto : Surjective F.extendSingles := by
  rintro (⟨b, p | p | w⟩ | (_ | h) | d | p | p)
  · cases b
    · exact ⟨some (.inl (.inr (false, p), false)), rfl⟩
    obtain ⟨q, rfl⟩ := F.τ.surjective p
    exact ⟨some (.inl (.inr (true, q), false)), rfl⟩
  · exact ⟨some (.inl (.inl (.inl p), b)), by cases b <;> rfl⟩
  · exact ⟨some (.inl (.inl (.inr w), b)), by cases b <;> rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some (.inr (.inl h)), rfl⟩
  · exact ⟨some (.inr (.inr d)), rfl⟩
  · exact ⟨some (.inl (.inr (true, p), true)), rfl⟩
  exact ⟨some (.inl (.inr (false, p), true)), rfl⟩

theorem single_injective (hw : Fintype.card W = Fintype.card (H ⊕ D)) :
    Injective (singles F.doubles F.stars) := by
  have hb : Bijective F.extendSingles := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨F.singles_onto, ?_⟩
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, double_count rfl hw,
      Fintype.card_bool, vertex_count rfl hw]
    omega
  exact fun i j h => Option.some.inj (hb.1 (show F.extendSingles (some i) =
    F.extendSingles (some j) from h))

theorem leaves_size (p : H ⊕ D) : #(leaves (F.stars p)) = 2 := by
  apply card_pair
  simp [stars, mark, firstLeaf, lastLeaf]

theorem center_out (p : H ⊕ D) : (F.stars p).1 ∉ leaves (F.stars p) := by
  simp [stars, leaves, ends, mark, center_first, center_last]

theorem leaves_inj : Injective (fun p => leaves (F.stars p)) := by
  intro p q he
  have hh := ends_eq.mp he
  simpa [stars, mark, firstLeaf, lastLeaf] using hh

theorem whole_inj : Injective (fun p => whole (F.stars p)) := by
  intro p q he
  change whole (F.stars p) = whole (F.stars q) at he
  have hh : mark (firstLeaf p) ∈ whole (F.stars q) := by
    rw [← he]
    simp [whole, leaves, ends, stars]
  cases q <;> simpa [whole, leaves, ends, stars, mark, center, firstLeaf, lastLeaf] using hh

private theorem leaf_ne_required (p : H ⊕ D) (i : Inventory H D W) :
    leaves (F.stars p) ≠ ends (F.required i) := by
  have hn : (F.required i).1 ∉ leaves (F.stars p) := by
    rcases i with ⟨i, j⟩ | ⟨⟨b, i⟩, z⟩ | ⟨b, q⟩ | ⟨b, w⟩ <;>
      simp [required, leaves, ends, axis, mark, stars, ray, anchor, center_first, center_last]
  intro he
  exact hn (by rw [he]; simp [ends])

theorem leaf_ne_pair (h : M.Simple) (hw : Fintype.card W = Fintype.card (H ⊕ D))
    (p : H ⊕ D) (i : Double (H ⊕ D) W ⊕ Triangle (H ⊕ D) W × Fin 3) :
    leaves (F.stars p) ≠ ends (F.given i) := by
  obtain ⟨e, he⟩ := F.partners h hw
  obtain ⟨i, rfl⟩ := e.surjective i
  rw [he]
  exact F.leaf_ne_required p i

end Filling

end Symp.Checks.PairedLatin
