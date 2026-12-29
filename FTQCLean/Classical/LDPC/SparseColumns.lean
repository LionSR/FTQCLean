/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith

/-!
# A binary parity check with columns of weight at most two

A Moore-type bound with a direct linear proof. Represent a column by the sum of two
vertex labels, using a zero label for columns of weight one. Inside a sufficiently dense
induced subgraph, balls grow geometrically. The key counting fact does not need a theory
of simple paths or cycles. In a ball, express each vertex by a short combination of
columns relative to the center. In the absence of a short kernel vector, every incident
edge basis vector is the sum of the chosen representations of its two endpoints.
-/

open Finset Module Submodule

namespace SparseColumns

variable {E V I : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  (s t : E → V)

private def inside (A : Finset V) : Finset E :=
  univ.filter fun e => s e ∈ A ∧ t e ∈ A

omit [DecidableEq E] [Fintype V] in
private theorem mem_inside {e : E} {A : Finset V} :
    e ∈ inside s t A ↔ s e ∈ A ∧ t e ∈ A := by simp [inside]

private theorem exists_expansion {q : ℕ} (hd : (q + 1) * Fintype.card V < q * Fintype.card E) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ A ⊆ S, A.Nonempty →
      (q + 1) * A.card ≤ q * (inside s t S \ inside s t (S \ A)).card := by
  let T := univ.filter fun S : Finset V => (q + 1) * S.card < q * (inside s t S).card
  have hT : T.Nonempty := ⟨univ, mem_filter.2 ⟨mem_univ _, by simpa [inside] using hd⟩⟩
  obtain ⟨S, hs, hmin⟩ := exists_min_image T Finset.card hT
  have hh := (mem_filter.1 hs).2
  have hn : S.Nonempty := by
    by_contra! he
    simp [he, inside] at hh
  refine ⟨S, hn, fun A ha hne => ?_⟩
  have h₁ : q * (inside s t (S \ A)).card ≤ (q + 1) * (S \ A).card := by
    by_contra! hc
    have h' := hmin (S \ A) (mem_filter.2 ⟨mem_univ _, hc⟩)
    have := card_sdiff_add_card_eq_card ha
    have := card_pos.2 hne
    omega
  have hsub : inside s t (S \ A) ⊆ inside s t S := by
    intro e he
    obtain ⟨hu, hv⟩ := (mem_inside s t).1 he
    exact (mem_inside s t).2 ⟨sdiff_subset hu, sdiff_subset hv⟩
  have h₂ := hh
  rw [← card_sdiff_add_card_eq_card ha, ← card_sdiff_add_card_eq_card hsub,
    Nat.mul_add, Nat.mul_add] at h₂
  omega

variable (H : (E → F2) →ₗ[F2] (I → F2)) (b : V → I → F2)

omit [Fintype V] in
private theorem inside_le (A : Finset V) {m : ℕ}
    (he : ∀ e, H (Pi.single e 1) = b (s e) + b (t e))
    (hker : ∀ x, hammingNorm x ≤ 2 * m + 1 → H x = 0 → x = 0)
    (o : V) (ha : ∀ v ∈ A, ∃ x, hammingNorm x ≤ m ∧ H x = b o + b v) :
    (inside s t A).card ≤ A.card := by
  choose p hp hq using (show ∀ v : A, ∃ x, hammingNorm x ≤ m ∧ H x = b o + b v from
    fun v => ha v v.property)
  let f (e : inside s t A) := (Pi.single e.val 1 : E → F2)
  have hli : LinearIndependent F2 f :=
    (Pi.linearIndependent_single_one E F2).comp Subtype.val Subtype.val_injective
  have hs : span F2 (Set.range f) ≤ span F2 (Set.range p) := by
    refine span_le.2 ?_
    rintro _ ⟨e, rfl⟩
    obtain ⟨hu, hv⟩ := (mem_inside s t).1 e.property
    let u : A := ⟨s e, hu⟩
    let v : A := ⟨t e, hv⟩
    have hx : f e = p u + p v := by
      apply F2.vec_add_eq_zero_iff.1
      apply hker
      · refine (hammingNorm_add_le _ _).trans ?_
        have hf : hammingNorm (f e) ≤ 1 := hammingNorm_single_le _ _
        have := hammingNorm_add_le (p u) (p v)
        have hu' := hp u
        have hv' := hp v
        omega
      · rw [map_add, map_add, hq, hq, add_add_add_comm (b o), F2.vec_add_self, zero_add]
        exact F2.vec_add_eq_zero_iff.2 (he e)
    rw [hx]
    exact add_mem (subset_span (Set.mem_range_self u)) (subset_span (Set.mem_range_self v))
  rw [← Fintype.card_coe, ← finrank_span_eq_card hli, ← Fintype.card_coe (s := A)]
  exact (Submodule.finrank_mono hs).trans (finrank_range_le_card _)

omit [DecidableEq V] in
private theorem edge_bound {q m : ℕ}
    (he : ∀ e, H (Pi.single e 1) = b (s e) + b (t e))
    (hker : ∀ x, hammingNorm x ≤ 2 * m + 1 → H x = 0 → x = 0)
    (hm : q ^ m * Fintype.card V < (q + 1) ^ m) :
    q * Fintype.card E ≤ (q + 1) * Fintype.card V := by
  classical
  by_contra! hd
  obtain ⟨S, hn, hs⟩ := exists_expansion s t hd
  obtain ⟨o, ho⟩ := hn
  let B (j : ℕ) := S.filter fun v => ∃ x, hammingNorm x ≤ j ∧ H x = b o + b v
  have ho' (j : ℕ) : o ∈ B j :=
    mem_filter.2 ⟨ho, 0, by simp, by rw [map_zero, F2.vec_add_self]⟩
  have step (j : ℕ) (hj : j < m) :
      (q + 1) * (B j).card ≤ q * (B (j + 1)).card := by
    have ha : B j ⊆ S := filter_subset _ _
    refine (hs _ ha ⟨o, ho' j⟩).trans (Nat.mul_le_mul_left q ?_)
    have hsub : inside s t S \ inside s t (S \ B j) ⊆ inside s t (B (j + 1)) := by
      intro e h
      obtain ⟨hs₀, ht₀⟩ := (mem_inside s t).1 (mem_sdiff.1 h).1
      have hx {u v : V} (hv : v ∈ S) (he' : H (Pi.single e 1) = b u + b v)
          (hu : u ∈ B j) : u ∈ B (j + 1) ∧ v ∈ B (j + 1) := by
        obtain ⟨hu', x, hw, hz⟩ := mem_filter.1 hu
        refine ⟨mem_filter.2 ⟨hu', x, hw.trans (Nat.le_succ _), hz⟩,
          mem_filter.2 ⟨hv, x + Pi.single e 1, ?_, ?_⟩⟩
        · exact (hammingNorm_add_le _ _).trans (Nat.add_le_add hw (hammingNorm_single_le _ _))
        · rw [map_add, hz, he', ← add_assoc, F2.vec_add_add_cancel]
      rw [mem_inside]
      by_cases hu : s e ∈ B j
      · exact hx ht₀ (he e) hu
      have hv : t e ∈ B j := by
        by_contra hv
        exact (mem_sdiff.1 h).2 ((mem_inside s t).2
          ⟨mem_sdiff.2 ⟨hs₀, hu⟩, mem_sdiff.2 ⟨ht₀, hv⟩⟩)
      exact (hx hs₀ ((he e).trans (add_comm _ _)) hv).symm
    refine (card_le_card hsub).trans (inside_le s t H b _ he hker o ?_)
    intro v hv
    obtain ⟨x, hw, hx⟩ := (mem_filter.1 hv).2
    exact ⟨x, hw.trans hj, hx⟩
  have growth (j : ℕ) (hj : j ≤ m) : (q + 1) ^ j ≤ q ^ j * (B j).card := by
    induction j with
    | zero => simpa using (card_pos.2 (show (B 0).Nonempty from ⟨o, ho' _⟩))
    | succ j ih =>
      rw [pow_succ, pow_succ, mul_assoc]
      refine (Nat.mul_le_mul_right _ (ih (by omega))).trans ?_
      rw [mul_assoc, mul_comm (B j).card]
      exact Nat.mul_le_mul_left _ (step _ hj)
  exact hm.not_ge ((growth _ le_rfl).trans (Nat.mul_le_mul_left _ (card_le_univ _)))

variable [Fintype I] [DecidableEq I]

private def label : Option I → I → F2
  | none => 0
  | some i => Pi.single i 1

private theorem endpoints (v : I → F2) (hv : hammingNorm v ≤ 2) :
    ∃ u w, v = label u + label w := by
  let S := univ.filter fun i => v i ≠ 0
  have he (i : I) : i ∈ S ↔ v i ≠ 0 := by simp [S]
  change S.card ≤ 2 at hv
  interval_cases hc : S.card
  · exact ⟨none, none, by rw [hammingNorm_eq_zero.1 hc]; simp [label]⟩
  · obtain ⟨i, hi⟩ := card_eq_one.1 hc
    refine ⟨some i, none, ?_⟩
    funext j
    have hj := he j
    rw [hi, mem_singleton] at hj
    by_cases h : j = i
    · subst j
      simp [label, F2.eq_one_of_ne_zero (hj.mp rfl)]
    · simp [label, Pi.single_eq_of_ne h, not_not.1 (mt hj.mpr h)]
  · obtain ⟨i, l, hil, h⟩ := card_eq_two.1 hc
    refine ⟨some i, some l, ?_⟩
    funext j
    have hj := he j
    rw [h, mem_insert, mem_singleton] at hj
    by_cases hji : j = i
    · subst j
      simp [label, Pi.single_eq_of_ne hil, F2.eq_one_of_ne_zero (hj.mp (.inl rfl))]
    by_cases hjl : j = l
    · subst j
      simp [label, Pi.single_eq_of_ne hil.symm, F2.eq_one_of_ne_zero (hj.mp (.inr rfl))]
    have hz : v j = 0 := Classical.byContradiction fun h' => (hj.mpr h').elim hji hjl
    simp [label, hz, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hjl]

omit [DecidableEq I] in
/-- **Sparse-column bound.** For a binary check matrix with each column of weight at
most two and no nonzero kernel vector of weight at most $2m+1$, there are at most
$(1+1/q)(r+1)$ columns when $(1+1/q)^m>r+1$. Products of naturals avoid all rounding. -/
theorem card_le {q m : ℕ}
    (hw : ∀ e, hammingNorm (H (Pi.single e 1)) ≤ 2)
    (hker : ∀ x, hammingNorm x ≤ 2 * m + 1 → H x = 0 → x = 0)
    (hm : q ^ m * (Fintype.card I + 1) < (q + 1) ^ m) :
    q * Fintype.card E ≤ (q + 1) * (Fintype.card I + 1) := by
  classical
  choose u v h using fun e => endpoints _ (hw e)
  rw [← Fintype.card_option] at hm ⊢
  exact edge_bound u v H label h hker hm

end SparseColumns
