/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sum

/-!
# Recovering a sum of errors at different masks

An event has a binary label. For each nonempty set of at most r
coordinates one records the sum of the errors at events whose labels
are one on the entire set. Labels and errors may repeat. The total
error is determined for short lists, even if the individual errors
are not. We allow values in any additive commutative group.
-/

open Finset

namespace Reliability.Multiple

noncomputable section

variable {α β ι V : Type*} [AddCommGroup V]

open Classical in
/-- Sum over events with exactly the specified label. -/
def mass (s : Finset α) (a : α → ι → Bool) (v : α → V) (w : ι → Bool) : V :=
  ∑ x ∈ s with a x = w, v x

/-- Record indexed by a set of coordinates. -/
def record (s : Finset α) (a : α → ι → Bool) (v : α → V) (u : Finset ι) : V :=
  ∑ x ∈ s with ∀ i ∈ u, a x i = true, v x

@[simp] theorem record_empty (s : Finset α) (a : α → ι → Bool) (v : α → V) :
    record s a v ∅ = ∑ x ∈ s, v x := by simp [record]

/-- Summing on the half with a specified coordinate equal to one. -/
theorem one [DecidableEq ι] (s : Finset α) (a : α → ι → Bool) (v : α → V) (i : ι) (u : Finset ι) :
    record (s.filter fun x ↦ a x i = true) a v u = record s a v (insert i u) := by
  simp [record, filter_filter]

theorem split (s : Finset α) (a : α → ι → Bool) (v : α → V) (i : ι) (u : Finset ι) :
    record (s.filter fun x ↦ a x i = true) a v u +
    record (s.filter fun x ↦ a x i ≠ true) a v u = record s a v u := by
  simpa only [record, filter_filter, and_comm] using
    sum_filter_add_sum_filter_not (s.filter fun x ↦ ∀ j ∈ u, a x j = true)
      (fun x ↦ a x i = true) v

theorem point {s : Finset α} {a : α → ι → Bool} {v : α → V} {w : ι → Bool}
    (h : mass s a v w ≠ 0) : ∃ x ∈ s, a x = w := by
  classical
  by_contra! hnone
  exact h (by simp [mass, filter_eq_empty_iff.mpr hnone])

theorem other (s : Finset α) (a : α → ι → Bool) (v : α → V) (w : ι → Bool)
    (ht : ∑ x ∈ s, v x = 0) (h : mass s a v w ≠ 0) :
    ∃ z, z ≠ w ∧ mass s a v z ≠ 0 := by
  classical
  have he : ∑ z ∈ s.image a, mass s a v z = 0 :=
    (sum_fiberwise_of_maps_to (fun x hx ↦ mem_image_of_mem a hx) v).trans ht
  by_contra! hz
  obtain ⟨x, hx, hw⟩ := point h
  rw [sum_eq_single_of_mem w (mem_image.mpr ⟨x, hx, hw⟩)
    (fun z _ hne ↦ hz z hne)] at he
  exact h he

theorem keep (s : Finset α) (a : α → ι → Bool) (v : α → V) (w : ι → Bool)
    (p : α → Prop) [DecidablePred p] (hp : ∀ x, a x = w → p x) :
    mass (s.filter p) a v w = mass s a v w := by
  classical
  unfold mass
  rw [filter_filter]
  exact sum_congr (by ext x; simp [and_iff_right_of_imp (hp x)]) (fun _ _ ↦ rfl)

/-- If all records through degree r, including the empty record, vanish,
a nonzero mass requires at least two to the power r+1 occurrences. -/
theorem minimum (r : ℕ) (s : Finset α) (a : α → ι → Bool) (v : α → V)
    (hw : ∃ w, mass s a v w ≠ 0)
    (h : ∀ u, #u ≤ r → record s a v u = 0) : 2 ^ (r + 1) ≤ #s := by
  classical
  induction r generalizing s with
  | zero =>
    obtain ⟨w, hw⟩ := hw
    obtain ⟨z, hz, hm⟩ := other s a v w (by simpa using h ∅ (by simp)) hw
    obtain ⟨x, hx, hw⟩ := point hw
    obtain ⟨y, hy, hm⟩ := point hm
    have hne : x ≠ y := by
      intro he
      subst y
      exact hz (hm.symm.trans hw)
    exact one_lt_card.mpr ⟨x, hx, y, hy, hne⟩
  | succ r ih =>
    obtain ⟨w, hw⟩ := hw
    obtain ⟨z, hz, hm⟩ := other s a v w (by simpa using h ∅ (by simp)) hw
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ w i := by
      by_contra! h
      exact hz (funext h)
    let p (x : α) := a x i = true
    have h1 (u : Finset ι) (hu : #u ≤ r) : record (s.filter p) a v u = 0 := by
      unfold p
      rw [one]
      exact h _ (le_trans (card_insert_le _ _) (Nat.add_le_add_right hu 1))
    have h0 (u : Finset ι) (hu : #u ≤ r) :
        record (s.filter fun x ↦ ¬ p x) a v u = 0 := by
      have hh := split s a v i u
      rw [show record (s.filter fun x ↦ a x i = true) a v u = 0 from h1 u hu,
        h u (Nat.le_succ_of_le hu), zero_add] at hh
      exact hh
    have hex (b : Bool) : ∃ t, t i = b ∧ mass s a v t ≠ 0 := by
      by_cases he : z i = b
      · exact ⟨z, he, hm⟩
      exact ⟨w, by cases b <;> cases hw' : w i <;> cases hz' : z i <;> simp_all, hw⟩
    obtain ⟨u, hu, hmu⟩ := hex true
    obtain ⟨t, ht, hmt⟩ := hex false
    have hu' := keep s a v u p fun x hx ↦ by simp [p, hx, hu]
    have ht' := keep s a v t (fun x ↦ ¬ p x) fun x hx ↦ by simp [p, hx, ht]
    have ha := ih _ ⟨u, hu'.symm ▸ hmu⟩ h1
    have hb := ih _ ⟨t, ht'.symm ▸ hmt⟩ h0
    rw [pow_succ, Nat.mul_two, ← card_filter_add_card_filter_not (s := s) p]
    exact Nat.add_le_add ha hb


/-- Add one formal occurrence with zero label. All the nonempty
records are unchanged and its value cancels the empty record. -/
theorem odd_bound (r : ℕ) (s : Finset α) (a : α → ι → Bool) (v : α → V)
    (ha : ∀ x ∈ s, a x ≠ fun _ ↦ false)
    (ht : ∑ x ∈ s, v x ≠ 0)
    (h : ∀ u, u ≠ ∅ → #u ≤ r → record s a v u = 0) :
    2 ^ (r + 1) ≤ #s + 1 := by
  classical
  let S := s.disjSum ({()} : Finset Unit)
  let A : α ⊕ Unit → ι → Bool := Sum.elim a fun _ _ ↦ false
  let F : α ⊕ Unit → V := Sum.elim v fun _ ↦ -(∑ x ∈ s, v x)
  have hw : mass S A F (fun _ ↦ false) ≠ 0 := by
    have hu : ∑ x ∈ s, (if a x = (fun _ ↦ false) then v x else 0) = 0 :=
      sum_eq_zero fun x hx ↦ ite_eq_right (ha x hx)
    rw [mass, sum_filter, show S = s.disjSum {()} from rfl, sum_disjSum, sum_singleton]
    have hc : (∑ x ∈ s, (if A (.inl x) = (fun _ ↦ false) then F (.inl x) else 0)) = 0 := hu
    rw [hc, zero_add, ite_eq_left (show A (.inr ()) = (fun _ ↦ false) from rfl)]
    exact neg_ne_zero.mpr ht
  have hc : #S = #s + 1 := by simp [S]
  rw [← hc]
  refine minimum r S A F ⟨_, hw⟩ ?_
  intro u hu
  by_cases he : u = ∅
  · simp only [he, record_empty, S, F, sum_disjSum, sum_singleton, Sum.elim_inl,
      Sum.elim_inr, add_neg_cancel]
  obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp he
  have hn : ¬ (∀ _j ∈ u, false = true) := fun hfalse ↦ Bool.false_ne_true (hfalse i hi)
  rw [record, sum_filter, show S = s.disjSum {()} from rfl, sum_disjSum, sum_singleton]
  have hnn : ¬ (∀ j ∈ u, A (.inr ()) j = true) := hn
  rw [ite_eq_right hnn, add_zero]
  have hc' := h u he hu
  rw [record, sum_filter] at hc'
  exact hc'

/-- Two lists have equal total whenever their short records agree.
For vector-valued errors one can apply this directly to a whole group. -/
theorem recover (r : ℕ) (s : Finset α) (t : Finset β)
    (a : α → ι → Bool) (b : β → ι → Bool) (v : α → V) (w : β → V)
    (ha : ∀ x ∈ s, a x ≠ fun _ ↦ false) (hb : ∀ y ∈ t, b y ≠ fun _ ↦ false)
    (hc : #s + #t + 1 < 2 ^ (r + 1))
    (h : ∀ u, u ≠ ∅ → #u ≤ r → record s a v u = record t b w u) :
    ∑ x ∈ s, v x = ∑ y ∈ t, w y := by
  classical
  by_contra hn
  let A : α ⊕ β → ι → Bool := Sum.elim a b
  let F : α ⊕ β → V := Sum.elim v fun y ↦ -w y
  have hp (x) (hx : x ∈ s.disjSum t) : A x ≠ fun _ ↦ false := by
    cases x with
    | inl i => exact ha i (by simpa using hx)
    | inr i => exact hb i (by simpa using hx)
  have ht : ∑ x ∈ s.disjSum t, F x ≠ 0 := by
    simpa [F, sum_disjSum, ← sub_eq_add_neg, sub_ne_zero] using hn
  rw [← card_disjSum] at hc
  refine (not_le_of_gt hc) (odd_bound r _ A F hp ht ?_)
  intro u he hu
  have hg := sub_eq_zero.mpr (h u he hu)
  rw [record, sum_filter, sum_disjSum]
  have hs : (∑ x ∈ s, if ∀ i ∈ u, A (.inl x) i = true then F (.inl x) else 0) =
      record s a v u := (sum_filter ..).symm
  have ht' : (∑ y ∈ t, if ∀ i ∈ u, A (.inr y) i = true then F (.inr y) else 0) =
      -record t b w u := by
    rw [record, sum_filter, ← sum_neg_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    by_cases hz : ∀ i ∈ u, A (.inr y) i = true
    · rw [ite_eq_left hz, ite_eq_left (show ∀ i ∈ u, b y i = true from hz)]
      rfl
    rw [ite_eq_right hz, ite_eq_right (show ¬ ∀ i ∈ u, b y i = true from hz), neg_zero]
  rwa [hs, ht', ← sub_eq_add_neg]

/-- Repeated observations. The first reading can have discrepancies
on many groups. Between a given reading and the first, the bound is on
the rows that change somewhere. If each group is clear on at least one
reading then the final bound is independent of the number of groups. -/
theorem clear_rows {τ G R X : Type*} [Fintype τ] [Zero X]
    (a : τ) (c : τ → G → R → X) (k : ℕ)
    (bad : τ → Finset R) (hbad : ∀ i, #(bad i) ≤ k)
    (he : ∀ i j, j ∉ bad i → ∀ g, c i g j = c a g j)
    (hc : ∀ g, ∃ i, ∀ j, c i g j = 0) :
    ∃ exceptional : Finset R, #exceptional ≤ Fintype.card τ * k ∧
      ∀ j, j ∉ exceptional → ∀ g, c a g j = 0 := by
  classical
  refine ⟨univ.biUnion bad, ?_, ?_⟩
  · calc
      _ ≤ ∑ i, #(bad i) := card_biUnion_le
      _ ≤ ∑ _i : τ, k := sum_le_sum fun i _ ↦ hbad i
      _ = _ := by simp
  intro j hj g
  obtain ⟨i, hi⟩ := hc g
  exact (he i j (fun hm ↦ hj (mem_biUnion.mpr ⟨i, mem_univ _, hm⟩)) g).symm.trans (hi j)

/-- Two descriptions with at most t disturbed observations in a group
have one common clear observation among any 2t+1 observations. -/
theorem clear_time {τ : Type*} [Fintype τ] (u v : Finset τ) (t : ℕ)
    (hn : 2 * t < Fintype.card τ) (hu : #u ≤ t) (hv : #v ≤ t) :
    ∃ i, i ∉ u ∧ i ∉ v := by
  classical
  by_contra! h
  have he : u ∪ v = univ := eq_univ_of_forall fun i ↦
    mem_union.mpr (or_iff_not_imp_left.mpr (h i))
  have hs := card_union_le u v
  rw [he, card_univ] at hs
  omega


end

end Reliability.Multiple
