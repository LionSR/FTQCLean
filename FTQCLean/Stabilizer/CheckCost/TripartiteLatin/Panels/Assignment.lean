/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Omissions
import FTQCLean.ForMathlib.Combinatorics.DisjointBatches

/-!
# Assigning multiple panel edges to each line

A full batch supplies one extra edge per line. Permute batches
separately on each axis to make their ends disjoint on each
line. Each additional edge accounts for two missing symbols.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

variable {H X D : Type*} {ρ : ℕ} [DecidableEq H] [DecidableEq X]
  [Fintype H] [Fintype X] [Fintype D] {M : Pairs H X (Slots H X D ρ)}

structure Assignment (M : Pairs H X (Slots H X D ρ)) where
  perm : Bool → Equiv.Perm (Fin ρ × Index H X D)
  holes : Bool → Index H X D → Finset (Hub H X)
  size : ∀ b i, #(holes b i) = #(M.marks b i) + 2 * ρ
  count : ∀ b v, #(univ.filter fun i => v ∈ holes b i) =
    #(univ.filter fun w => v ∈ M.entry b w) +
      (match v with | .inl _ => 1 | .inr _ => bias b v)
  mem : ∀ b i v, v ∈ holes b i ↔ v ∈ M.marks b i ∨
    ∃ r, v ∈ M.entry b (.inr (perm b (r, i)))

theorem assign (M : Pairs H X (Slots H X D ρ))
    (ht : ρ = 0 ∨ 8 * (Fintype.card (Hub H X) + 1) < Fintype.card (Index H X D)) :
    Nonempty (Assignment M) := by
  let E (b : Bool) (j : Fin ρ × Index H X D) := M.entry b (.inr j)
  have hx (b : Bool) (v : Hub H X) :
      #(univ.filter fun i => v ∈ M.marks b i) ≤ Fintype.card (Hub H X) + 1 := by
    rw [M.marks_count]
    refine Nat.add_le_add (M.degree_le b .inl v) ?_
    rcases v with h | ⟨s, x⟩
    · exact le_rfl
    simp only [bias]
    split <;> decide
  have he (b : Bool) (v : Hub H X) :
      #(univ.filter fun j => v ∈ E b j) ≤ Fintype.card (Hub H X) + 1 :=
    Nat.le_succ_of_le (M.degree_le b .inr v)
  choose f Y h using fun b => DisjointBatches.pack
    (M.marks b) (E b) (M.marks_le b) (fun _ => M.entry_size b _) (hx b) (he b) ht
  refine ⟨f, Y, fun b => (h b).1, ?_, fun b => (h b).2.2⟩
  intro b v
  rw [(h b).2.1, M.marks_count, card_filter, card_filter]
  simp only [card_filter, E, Fintype.sum_sum_type]
  ac_rfl

namespace Assignment

variable (P : Assignment M)

def position (b : Bool) : Slots H X D ρ → Index H X D
  | .inl w => edgePos w
  | .inr j => ((P.perm b).symm j).2

def absent (b : Bool) : Special H X ρ → Finset (Index H X D)
  | .inl v => univ.filter fun i => v ∈ P.holes b i
  | .inr _ => ∅

theorem absent_balance (z : Special H X ρ) : #(P.absent false z) = #(P.absent true z) := by
  rcases z with v | _
  · rw [absent, absent, P.count, P.count]
    have hh : #(univ.filter fun w => v ∈ M.entry false w) + bias false v =
        #(univ.filter fun w => v ∈ M.entry true w) + bias true v := M.balance v
    cases v <;> simp only [bias] at hh ⊢ <;> omega
  rfl

theorem absent_le (z : Special H X ρ) (b : Bool) :
    #(P.absent b z) ≤ Fintype.card (Hub H X) + 1 := by
  rcases z with v | _
  · rw [absent, P.count]
    refine Nat.add_le_add (M.degree_le b (Embedding.refl _) v) ?_
    rcases v with h | ⟨s, x⟩
    · exact le_rfl
    simp only [bias]
    split <;> decide
  simp [absent]

theorem miss_count [DecidableEq D] (b : Bool) (i : Index H X D) :
    #(univ.filter fun z => i ∈ P.absent b z) = #(M.marks b i) + 2 * ρ := by
  have hh : (univ.filter fun z => i ∈ P.absent b z) =
      (P.holes b i).map Embedding.inl := by
    ext (v | j) <;> rw [mem_filter] <;> simp [absent]
  rw [hh, card_map, P.size]

end Assignment

end Symp.Checks.TripartiteLatin
