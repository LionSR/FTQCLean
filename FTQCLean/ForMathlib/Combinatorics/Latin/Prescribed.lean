/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Latin.DenseMatching
import FTQCLean.ForMathlib.Combinatorics.Latin.Omissions

/-!
# Packing symbols with prescribed omissions

A small alphabet may have a different, fully specified set of
omissions for every symbol. Successively reserve one matching per
symbol, removing at most one incident edge at each step. This is
the first stage of the Latin construction for sparse Pauli checks.
-/

open Finset

namespace BipartiteEdgeColoring.PartialLatin

variable {L R C : Type*} [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
  {n d : ℕ}

private theorem place (A : C → Finset L) (B : C → Finset R) (hL : Fintype.card L = n)
    (hR : Fintype.card R = n) (he : ∀ z, #(A z) = #(B z)) (I : Finset C)
    (P : Finset (L × R))
    (hd : ∀ z ∈ I, #(A z) + 2 * (d + #I) ≤ n) (hl : ∀ x, n ≤ degL P x + d)
    (hr : ∀ y, n ≤ degR P y + d) :
    ∃ S : C → Finset (L × R), (∀ z ∈ I, S z ⊆ P) ∧
      (∀ z ∈ I, ∀ x, degL (S z) x + (if x ∈ A z then 1 else 0) = 1) ∧
      (∀ z ∈ I, ∀ y, degR (S z) y + (if y ∈ B z then 1 else 0) = 1) ∧
      ∀ i ∈ I, ∀ j ∈ I, ∀ e, e ∈ S i → e ∈ S j → i = j := by
  classical
  induction I using Finset.induction_on generalizing P d with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | @insert a I ha ih =>
    obtain ⟨T, ht, hx, hy⟩ := avoid_matching P (A a) (B a) hL hR (he a) (d := d)
      (by have := hd a (mem_insert_self _ _); omega) hl hr
    obtain ⟨S, hs, hu, hv, hw⟩ := ih (d := d + 1) (P \ T) (fun z hz => by
      have hm := hd z (mem_insert_of_mem hz)
      rw [card_insert_of_notMem ha] at hm
      omega) (fun x => by
      have := degL_sdiff ht x
      have := hx x
      have := hl x
      omega) (fun y => by
      have := degR_sdiff ht y
      have := hy y
      have := hr y
      omega)
    let F := fun z => if z = a then T else S z
    have hf (z) (hz : z ∈ I) : F z = S z := ite_eq_right (by rintro rfl; contradiction)
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · simpa [F]
      rw [hf z hz]
      exact (hs z hz).trans sdiff_subset
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · simpa [F]
      rw [hf z hz]
      exact hu z hz
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · simpa [F]
      rw [hf z hz]
      exact hv z hz
    intro i hi₀ j hj₀ e h₁ h₂
    rcases mem_insert.mp hi₀ with rfl | hi <;> rcases mem_insert.mp hj₀ with rfl | hj
    · rfl
    · rw [hf j hj] at h₂
      exact ((mem_sdiff.mp (hs _ hj h₂)).2 (by simpa [F] using h₁)).elim
    · rw [hf i hi] at h₁
      exact ((mem_sdiff.mp (hs _ hi h₁)).2 (by simpa [F] using h₂)).elim
    rw [hf i hi] at h₁
    rw [hf j hj] at h₂
    exact hw i hi j hj _ h₁ h₂

/-- Fully prescribed symbols on a dense set of cells. A separate
filling can then occupy all remaining cells. -/
theorem prescribed [Fintype C] (P : Finset (L × R)) (A : C → Finset L) (B : C → Finset R)
    (hL : Fintype.card L = n) (hR : Fintype.card R = n) (he : ∀ z, #(A z) = #(B z))
    (hd : ∀ z, #(A z) + 2 * (d + Fintype.card C) ≤ n)
    (hl : ∀ x, n ≤ degL P x + d) (hr : ∀ y, n ≤ degR P y + d) :
    ∃ Q ⊆ P, Nonempty (PartialLatin Q A B) := by
  obtain ⟨S, hs, hu, hv, hw⟩ := place A B hL hR he univ P
    (fun z _ => by rw [card_univ]; exact hd z) hl hr
  exact ⟨univ.biUnion S, biUnion_subset.mpr hs, ⟨S, fun _ => by simp,
    fun _ _ _ h h' => hw _ (mem_univ _) _ (mem_univ _) _ h h',
    fun z => hu z (mem_univ _), fun z => hv z (mem_univ _)⟩⟩

end BipartiteEdgeColoring.PartialLatin
