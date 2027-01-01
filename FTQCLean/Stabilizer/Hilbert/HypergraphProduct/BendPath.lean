/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.GridMasks

/-!
# Two critical masks on a single bend

A split at the critical order partitions the entire path. Exactly one
mask contains the joint. The other uses distinct columns and is either
on one active row or spans both segments.
-/

open Finset Matrix

namespace HGP

variable {R I S J M N U V : Type}
variable {H : Matrix R I F2} {K : Matrix S J F2} {d t : ℕ}
  {e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))} {X Y : Finset ((U × V) ⊕ (M × N))}

namespace Bend

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq S] [DecidableEq R]
variable (D : Bend H K d)

omit [DecidableEq R] [DecidableEq I] in
/-- The joint of a bend has no support in the dual product sector. -/
theorem inactive [Fintype S] : D.s ∉ Kᵀ.activeSites := by
  intro h
  obtain ⟨u, hu, hn⟩ := mem_activeSites.mp h
  have he : u ⬝ᵥ (K *ᵥ D.x) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hu, zero_dotProduct]
  rw [D.leftCheck, dotProduct_single_one] at he
  exact hn he

omit [DecidableEq R] in
theorem other_active [Fintype R] : D.b ∈ H.activeSites := by
  obtain ⟨u, hu, ha⟩ := D.active
  refine mem_activeSites.mpr ⟨u, hu, fun hb => ?_⟩
  have h : ∑ i, H D.r i * u i = 0 := congrFun hu D.r
  have hr := (D.edge D.a).mpr (.inl rfl)
  rw [sum_eq_single D.a] at h
  · exact mul_ne_zero hr ha h
  · intro i _ hi
    by_cases h : H D.r i = 0
    · exact mul_eq_zero_of_left h _
    rw [((D.edge i).mp h).resolve_left hi, hb, mul_zero]
  · simp

/-- The location of the single occupied qubit in the other block. -/
def corner (e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))) :=
  e (Sum.inr (D.r, D.s))

/-- The two segments of the bend as a membership test. -/
def OnSegment (e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))) (q : ((U × V) ⊕ (M × N))) : Prop :=
  (∃ j, e (Sum.inl (D.a, j)) = q ∧ D.x j ≠ 0) ∨
  (∃ j, e (Sum.inl (D.b, j)) = q ∧ D.y j ≠ 0)

variable [Fintype R] [Fintype S]

/-- Support of the bent logical word, in physical coordinates. -/
def path (e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))) : Finset ((U × V) ⊕ (M × N)) :=
  (univ.filter fun q => hgpBlockWord D.segments D.joint q ≠ 0).map e.toEmbedding

theorem card_path (e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))) :
    (D.path e).card = d + 1 := by
  rw [path, card_map]
  exact D.norm

theorem mem_path {q : ((U × V) ⊕ (M × N))} :
    q ∈ D.path e ↔ q = D.corner e ∨ D.OnSegment e q := by
  obtain ⟨p, rfl⟩ := e.surjective q
  have hh : e p ∈ D.path e ↔ hgpBlockWord D.segments D.joint p ≠ 0 := by
    simp [path]
  rw [hh]
  rcases p with ⟨i, j⟩ | ⟨r, s⟩
  · by_cases ha : i = D.a
    · simp [hgpBlockWord, segments, ha, corner, OnSegment, D.ne.symm]
    by_cases hb : i = D.b
    · simp [hgpBlockWord, segments, hb, corner, OnSegment, D.ne, D.ne.symm]
    · simp [hgpBlockWord, segments, ha, hb, corner, OnSegment, Ne.symm ha, Ne.symm hb]
  · simp [hgpBlockWord, joint, single_apply, corner, OnSegment, eq_comm (a := D.r),
      eq_comm (a := D.s)]

theorem path_subset_iff :
    D.path e ⊆ X ↔ ∀ q, hgpBlockWord D.segments D.joint q ≠ 0 → e q ∈ X := by
  constructor
  · exact fun h q hq => h (mem_map_of_mem e.toEmbedding (mem_filter.mpr ⟨mem_univ _, hq⟩))
  · intro h q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact h p (mem_filter.mp hp).2

variable [DecidableEq U] [DecidableEq V] [DecidableEq M] [DecidableEq N]

/-- A critical pair containing a bend is a partition of its support. -/
theorem partition (ht : 2 * t ≤ d + 1) (hx : X.card ≤ t) (hy : Y.card ≤ t)
    (h : D.path e ⊆ X ∪ Y) :
    d + 1 = 2 * t ∧ X.card = t ∧ Y.card = t ∧ Disjoint X Y ∧ D.path e = X ∪ Y := by
  have h₁ := card_le_card h
  rw [card_path] at h₁
  have h₂ := card_union_le X Y
  refine ⟨by omega, by omega, by omega, card_union_eq_card_add_card.mp (by omega),
    eq_of_subset_of_card_le h ?_⟩
  rw [card_path]
  omega

end Bend

end HGP
