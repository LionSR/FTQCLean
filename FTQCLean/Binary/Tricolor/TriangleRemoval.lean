/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.TriangleCounting

/-!
# Arithmetic triangle removal over the binary field

The removal implication in Fox–Lovász, Theorem 1
(arXiv:1606.01230), for `p = 2`. We first give the exact
packing versus deletion certificate. The vertex sets need
not be disjoint and the same list can occur in several parts.
-/

open Finset Real

namespace F2.Triangles

variable {V : Type*}

private def matched (E : Finset (Edge V)) : Prop :=
  Set.InjOn Prod.fst (E : Set (Edge V)) ∧ Set.InjOn (fun p : Edge V => p.2.1) (E : Set (Edge V)) ∧
    Set.InjOn (fun p : Edge V => p.2.2) (E : Set (Edge V))

private theorem extend [DecidableEq V] (E : Finset (Edge V)) (e : Edge V)
    (h : matched E) (h₁ : e.1 ∉ E.image Prod.fst)
    (h₂ : e.2.1 ∉ E.image (fun p => p.2.1))
    (h₃ : e.2.2 ∉ E.image (fun p => p.2.2)) :
    e ∉ E ∧ matched (insert e E) := by
  have hn : e ∉ E := fun he => h₁ (mem_image_of_mem _ he)
  refine ⟨hn, ?_⟩
  unfold matched
  rw [coe_insert, Set.injOn_insert hn, Set.injOn_insert hn, Set.injOn_insert hn]
  simp only [← coe_image, mem_coe]
  exact ⟨⟨h.1, h₁⟩, ⟨h.2.1, h₂⟩, h.2.2, h₃⟩

private theorem packing [DecidableEq V] (F : Finset (Edge V)) :
    ∃ M ⊆ F, matched M ∧ ∀ e ∈ F,
      e.1 ∈ M.image Prod.fst ∨ e.2.1 ∈ M.image (fun p => p.2.1) ∨
        e.2.2 ∈ M.image (fun p => p.2.2) := by
  classical
  let C := F.powerset.filter matched
  have he : ∅ ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [matched]⟩
  obtain ⟨M, hm, hmax⟩ := exists_max_image C Finset.card ⟨_, he⟩
  obtain ⟨hs, hh⟩ := mem_filter.mp hm
  have hs' := mem_powerset.mp hs
  refine ⟨M, hs', hh, fun e he' => ?_⟩
  by_contra! hn
  obtain ⟨h₁, h₂⟩ := extend M e hh hn.1 hn.2.1 hn.2.2
  have := hmax (insert e M) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset he' hs'), h₂⟩)
  rw [card_insert_of_notMem h₁] at this
  omega

variable {ρ : Type*} [Fintype ρ]

/-- All triples in a box satisfying the binary sum equation. -/
def solutions (X Y Z : Finset (ρ → F2)) : Finset (Edge (ρ → F2)) :=
  (X ×ˢ Y ×ˢ Z).filter fun p => p.1 + p.2.1 = p.2.2

variable {X Y Z : Finset (ρ → F2)}

theorem mem_solutions {p : Edge (ρ → F2)} :
    p ∈ solutions X Y Z ↔ p.1 ∈ X ∧ p.2.1 ∈ Y ∧ p.2.2 ∈ Z ∧ p.1 + p.2.1 = p.2.2 := by
  simp [solutions, and_assoc]

theorem count_le {I : Type*} [Fintype I] {x y z : I → ρ → F2}
    (h : Triangles x y z) (hx : ∀ i, x i ∈ X) (hy : ∀ i, y i ∈ Y) (hz : ∀ i, z i ∈ Z) :
    count x y z ≤ #(solutions X Y Z) := by
  apply card_le_card_of_injOn (fun p => (x p.1, y p.2.1, z p.2.2))
  · exact fun p hp => mem_solutions.mpr ⟨hx _, hy _, hz _, (mem.mp hp).2.2.2⟩
  intro p _ q _ he
  exact Prod.ext (h.left (congrArg Prod.fst he)) (Prod.ext
    (h.right (congrArg (fun a => a.2.1) he)) (h.output (congrArg (fun a => a.2.2) he)))

/-- A simultaneous bound on packing and the cost of destroying
all solutions, with at most `m` deletions per part. -/
theorem delete (X Y Z : Finset (ρ → F2)) :
    ∃ (m : ℕ) (A B C : Finset (ρ → F2)),
      A ⊆ X ∧ B ⊆ Y ∧ C ⊆ Z ∧ #A ≤ m ∧ #B ≤ m ∧ #C ≤ m ∧
      solutions (X \ A) (Y \ B) (Z \ C) = ∅ ∧
      ((m : ℝ) / 2 ^ Fintype.card ρ) ^ exponent * ((2 : ℝ) ^ Fintype.card ρ) ^ 2 ≤
        #(solutions X Y Z) := by
  obtain ⟨M, hs, hm, hc⟩ := packing (solutions X Y Z)
  have hp := fun p h => mem_solutions.mp (hs (show p ∈ M from h))
  refine ⟨#M, M.image Prod.fst, M.image (fun p => p.2.1), M.image (fun p => p.2.2),
    image_subset_iff.mpr (fun p h => (hp p h).1), image_subset_iff.mpr (fun p h => (hp p h).2.1),
    image_subset_iff.mpr (fun p h => (hp p h).2.2.1), card_image_le, card_image_le,
    card_image_le, ?_, ?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro p h
    obtain ⟨ha, hb, hd, he⟩ := mem_solutions.mp h
    obtain ⟨hx, hx'⟩ := mem_sdiff.mp ha
    obtain ⟨hy, hy'⟩ := mem_sdiff.mp hb
    obtain ⟨hz, hz'⟩ := mem_sdiff.mp hd
    exact (hc p (mem_solutions.mpr ⟨hx, hy, hz, he⟩)).elim hx' (fun a => a.elim hy' hz')
  have ht : Triangles (fun p : M => p.val.1) (fun p => p.val.2.1) (fun p => p.val.2.2) :=
    ⟨fun p => (hp _ p.property).2.2.2,
      fun p q he => Subtype.ext (hm.1 p.property q.property he),
      fun p q he => Subtype.ext (hm.2.1 p.property q.property he),
      fun p q he => Subtype.ext (hm.2.2 p.property q.property he)⟩
  have hb := ht.counting
  rw [Fintype.card_coe] at hb
  exact hb.trans (Nat.cast_le.mpr (ht.count_le (fun p => (hp _ p.property).1)
    (fun p => (hp _ p.property).2.1) (fun p => (hp _ p.property).2.2.1)))

/-- Fox–Lovász, Theorem 1 (removal implication, binary case).
Fewer than `(ε/3)^C₂ N²` triangles can be destroyed by removing
fewer than `εN` points in total. -/
theorem removal {ε : ℝ} (hε : 0 < ε)
    (hw : (#(solutions X Y Z) : ℝ) < (ε / 3) ^ exponent * ((2 : ℝ) ^ Fintype.card ρ) ^ 2) :
    ∃ U ⊆ X ∪ Y ∪ Z, (#U : ℝ) < ε * 2 ^ Fintype.card ρ ∧
      solutions (X \ U) (Y \ U) (Z \ U) = ∅ := by
  obtain ⟨m, A, B, C, hx, hy, hz, ha, hb, hc, he, h⟩ := delete X Y Z
  have ht := (mul_lt_mul_iff_left₀ (by positivity)).mp (h.trans_lt hw)
  have hm := (rpow_lt_rpow_iff (by positivity) (by positivity) exponent_pos).mp ht
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hm
  refine ⟨A ∪ B ∪ C, union_subset_union (union_subset_union hx hy) hz, ?_, ?_⟩
  · have hh : #(A ∪ B ∪ C) ≤ 3 * m := by
      have := card_union_le (A ∪ B) C
      have := card_union_le A B
      omega
    exact (Nat.cast_le.mpr hh).trans_lt (by push_cast; linarith)
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  apply eq_empty_iff_forall_notMem.mp he p
  simp only [mem_solutions, mem_sdiff, mem_union] at hp ⊢
  tauto

end F2.Triangles
