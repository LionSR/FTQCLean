/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TripartiteLatin.EdgeBijection

/-!
# All but one singleton syndrome

Every endpoint of a double and every center of a star is allocated
its own singleton syndrome. The only unused singleton belongs to
the extra symbol. The two other star labels use the paired leaves.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

namespace Filling

variable {H X D : Type*} [DecidableEq H] [DecidableEq X] [DecidableEq D]
  [Fintype H] [Fintype X] [Fintype D] {M : Pairs H X (Outer H X D)} (F : Filling M)

private def extendSingles : Option (Twin H X D × Bool ⊕ (H ⊕ D)) → Row H X D
  | none => symbol (.inl none)
  | some i => singles F.doubles F.stars i

private theorem singles_onto : Surjective F.extendSingles := by
  rintro (⟨b, (p | x) | p | w⟩ | (_ | (h | ⟨b, x⟩)) | d | p | p)
  · cases b
    · exact ⟨some (.inl (.inr (false, .inl p), false)), rfl⟩
    obtain ⟨q, rfl⟩ := F.τ.surjective p
    exact ⟨some (.inl (.inr (true, .inl q), false)), rfl⟩
  · exact ⟨some (.inl (.inr (b, .inr x), false)), by cases b <;> rfl⟩
  · exact ⟨some (.inl (.inl (.inl p), b)), by cases b <;> rfl⟩
  · exact ⟨some (.inl (.inl (.inr w), b)), by cases b <;> rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some (.inr (.inl h)), rfl⟩
  · exact ⟨some (.inl (.inr (b, .inr x), true)), by cases b <;> rfl⟩
  · exact ⟨some (.inr (.inr d)), rfl⟩
  · exact ⟨some (.inl (.inr (true, .inl p), true)), rfl⟩
  exact ⟨some (.inl (.inr (false, .inl p), true)), rfl⟩

theorem single_injective :
    Injective (singles F.doubles F.stars) := by
  have hb : Bijective F.extendSingles := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨F.singles_onto, ?_⟩
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, twin_count,
      Fintype.card_bool, row_count]
    simp only [Index, Track, Fintype.card_sum]
    omega
  exact fun i j h => Option.some.inj (hb.1 (show F.extendSingles (some i) =
    F.extendSingles (some j) from h))

theorem leaves_size (p : H ⊕ D) : #(leaves (F.stars p)) = 2 := by
  apply card_pair
  simp [stars, symbol, front, back]

theorem center_out (p : H ⊕ D) : (F.stars p).1 ∉ leaves (F.stars p) := by
  simp [stars, leaves, ends, symbol, pivot_front, pivot_back]

theorem leaves_inj : Injective (fun p => leaves (F.stars p)) := by
  intro p q he
  have hh := ends_eq.mp he
  simpa [stars, symbol, front, back] using hh

theorem whole_inj : Injective (fun p => whole (F.stars p)) := by
  intro p q he
  change whole (F.stars p) = whole (F.stars q) at he
  have hh : symbol (front p) ∈ whole (F.stars q) := by
    rw [← he]
    simp [whole, leaves, ends, stars]
  cases q <;> simpa [whole, leaves, ends, stars, symbol, pivot, front, back] using hh

private theorem leaf_ne_required (p : H ⊕ D) (i : Ledger H X D) :
    leaves (F.stars p) ≠ ends (F.required i) := by
  have hn : (F.required i).1 ∉ leaves (F.stars p) := by
    rcases i with ⟨i, j⟩ | ⟨⟨b, i⟩, z⟩ | ⟨b, h | d⟩ | ⟨b, w⟩ <;>
      simp [required, leaves, ends, line, symbol, stars, ray, anchor, hub,
        front, back, pivot]
  intro he
  exact hn (by rw [he]; simp [ends])

theorem leaf_ne_pair
    (p : H ⊕ D) (i : Twin H X D ⊕ Face H X D × Fin 3) :
    leaves (F.stars p) ≠ ends (F.given i) := by
  obtain ⟨e, he⟩ := F.partners
  obtain ⟨i, rfl⟩ := e.surjective i
  rw [he]
  exact F.leaf_ne_required p i

end Filling

end Symp.Checks.TripartiteLatin
