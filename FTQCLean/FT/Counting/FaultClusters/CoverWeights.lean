/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sets of weighted edges that cover a set of locations

Every edge `e` of a finite set `T` has at most two ends and a weight `w e ≥ 0`, and the weights at
every location sum to at most `q²`, with `q ≤ 1`. Then the sets of edges whose ends cover `Q` have
total weight

  `∑_{S ⊆ T, Q ⊆ ends S} ∏_{e ∈ S} w e ≤ ∏_{e ∈ T} (1 + w e) · q ^ #Q`

(`docs/research/baths/noncommuting_bath_proof.md`, Lemma 6). An edge between two points of `Q` costs
`w ≤ q²` for the two of them, an edge with one end in `Q` costs at most `q² ≤ q`.

The proof is by induction on `#Q`: a set that covers `Q ∋ a` has an edge `e ∋ a`, and without
`e` it covers `Q \ ends e`.

* `sum_cover_le`: **the total weight of the sets of edges that cover `Q`.**
-/

open Finset

namespace CoverWeights

variable {Loc 𝓔 : Type*} [DecidableEq Loc] [DecidableEq 𝓔] (ends : 𝓔 → Finset Loc) (w : 𝓔 → ℝ)

/-- The sets of edges of `T` that contain `e`, from the sets of the other edges. -/
theorem sum_powerset_mem (T : Finset 𝓔) {e : 𝓔} (he : e ∈ T) (f : Finset 𝓔 → ℝ) :
    ∑ S ∈ T.powerset with e ∈ S, f S = ∑ S' ∈ (T.erase e).powerset, f (insert e S') := by
  have e1 : T.powerset.filter (e ∈ ·) = (T.erase e).powerset.image (insert e) := by
    ext S
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hS, heS⟩
      exact ⟨S.erase e, erase_subset_erase e hS, insert_erase heS⟩
    · rintro ⟨S', hS', rfl⟩
      exact ⟨insert_subset he (hS'.trans (erase_subset e T)), mem_insert_self e S'⟩
  rw [e1, sum_image]
  intro S hS S' hS' h
  have h1 : e ∉ S := fun h' => (notMem_erase e T) (mem_powerset.1 hS h')
  have h2 : e ∉ S' := fun h' => (notMem_erase e T) (mem_powerset.1 hS' h')
  rw [← erase_insert h1, ← erase_insert h2, h]

variable {ends w}

omit [DecidableEq 𝓔] in
/-- **The total weight of the sets of edges that cover `Q`.** -/
theorem sum_cover_le (hends : ∀ e, #(ends e) ≤ 2) (hw : ∀ e, 0 ≤ w e) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) :
    ∀ (n : ℕ) (Q : Finset Loc), #Q = n → ∀ T : Finset 𝓔,
      (∀ x ∈ Q, ∑ e ∈ T with x ∈ ends e, w e ≤ q ^ 2) →
      ∑ S ∈ T.powerset with Q ⊆ S.biUnion ends, ∏ e ∈ S, w e ≤ (∏ e ∈ T, (1 + w e)) * q ^ #Q := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q hQn T hs
  rcases Q.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp only [empty_subset, filter_true, card_empty, pow_zero, mul_one]
    rw [prod_one_add]
  have hprodT : ∀ e ∈ T, ∏ e' ∈ T.erase e, (1 + w e') ≤ ∏ e' ∈ T, (1 + w e') := by
    intro e he
    rw [← mul_prod_erase T _ he]
    have h1 : 0 ≤ ∏ e' ∈ T.erase e, (1 + w e') :=
      prod_nonneg fun e' _ => by linarith [hw e']
    nlinarith [hw e]
  -- a covering set has an edge at `a`
  have hstep : ∑ S ∈ T.powerset with Q ⊆ S.biUnion ends, ∏ e ∈ S, w e ≤
      ∑ e ∈ T with a ∈ ends e, w e *
        ∑ S' ∈ (T.erase e).powerset with Q \ ends e ⊆ S'.biUnion ends, ∏ e' ∈ S', w e' := by
    have h1 : ∀ S ∈ T.powerset.filter (Q ⊆ ·.biUnion ends), ∏ e ∈ S, w e ≤
        ∑ e ∈ S with a ∈ ends e, ∏ e' ∈ S, w e' := by
      intro S hS
      obtain ⟨e, heS, hae⟩ := mem_biUnion.1 ((mem_filter.1 hS).2 ha)
      exact single_le_sum (f := fun _ => ∏ e' ∈ S, w e')
        (fun _ _ => prod_nonneg fun e' _ => hw e') (mem_filter.2 ⟨heS, hae⟩)
    refine (sum_le_sum h1).trans ?_
    rw [sum_comm' (t' := T.filter (a ∈ ends ·))
      (s' := fun e => (T.powerset.filter (Q ⊆ ·.biUnion ends)).filter (e ∈ ·))]
    · refine sum_le_sum fun e he => ?_
      have heT := (mem_filter.1 he).1
      rw [filter_filter]
      have e2 : ∑ S ∈ T.powerset with (Q ⊆ S.biUnion ends ∧ e ∈ S), ∏ e' ∈ S, w e' =
          ∑ S ∈ T.powerset with e ∈ S,
            (if Q ⊆ S.biUnion ends then ∏ e' ∈ S, w e' else 0) := by
        rw [sum_filter, sum_filter]
        refine sum_congr rfl fun S _ => ?_
        by_cases h1 : Q ⊆ S.biUnion ends <;> by_cases h2 : e ∈ S <;> simp [h1, h2]
      rw [e2, sum_powerset_mem T heT (fun S => if Q ⊆ S.biUnion ends then
        ∏ e' ∈ S, w e' else 0), mul_sum, sum_filter]
      refine sum_le_sum fun S' hS' => ?_
      have heS' : e ∉ S' := fun h' => (notMem_erase e T) (mem_powerset.1 hS' h')
      rw [prod_insert heS']
      split_ifs with h2 h3
      · exact le_rfl
      · exact absurd (fun x hx => by
          obtain ⟨hxQ, hxe⟩ := mem_sdiff.1 hx
          obtain ⟨e', he', hx'⟩ := mem_biUnion.1 (h2 hxQ)
          rcases mem_insert.1 he' with rfl | he'
          · exact absurd hx' hxe
          · exact mem_biUnion.2 ⟨e', he', hx'⟩) h3
      · exact mul_nonneg (hw e) (prod_nonneg fun e' _ => hw e')
      · exact le_rfl
    · intro S e
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨⟨hS, hQ⟩, heS, hae⟩
        exact ⟨⟨⟨hS, hQ⟩, heS⟩, hS heS, hae⟩
      · rintro ⟨⟨⟨hS, hQ⟩, heS⟩, -, hae⟩
        exact ⟨⟨hS, hQ⟩, heS, hae⟩
  refine hstep.trans ?_
  -- the induction hypothesis for every edge at `a`
  have hbound : ∀ e ∈ T.filter (a ∈ ends ·),
      w e * ∑ S' ∈ (T.erase e).powerset with Q \ ends e ⊆ S'.biUnion ends, ∏ e' ∈ S', w e' ≤
        w e * ((∏ e' ∈ T, (1 + w e')) * q ^ (#Q - 2)) := by
    intro e he
    have heT := (mem_filter.1 he).1
    have hae := (mem_filter.1 he).2
    have hlt : #(Q \ ends e) < n := by
      rw [← hQn]
      exact card_lt_card ⟨sdiff_subset, fun h' => (mem_sdiff.1 (h' ha)).2 hae⟩
    have hs' : ∀ x ∈ Q \ ends e, ∑ e' ∈ T.erase e with x ∈ ends e', w e' ≤ q ^ 2 := by
      intro x hx
      refine le_trans ?_ (hs x (mem_sdiff.1 hx).1)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset e T))
        fun e' _ _ => hw e'
    have h1 := ih _ hlt (Q \ ends e) rfl (T.erase e) hs'
    have hcard : #Q - 2 ≤ #(Q \ ends e) := by
      have := le_card_sdiff (ends e) Q
      have := hends e
      omega
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (hw e)
    refine mul_le_mul (hprodT e heT) (pow_le_pow_of_le_one hq0 hq1 hcard) (pow_nonneg hq0 _)
      (prod_nonneg fun e' _ => by linarith [hw e'])
  refine (sum_le_sum hbound).trans ?_
  rw [← sum_mul]
  have hprod : 0 ≤ ∏ e' ∈ T, (1 + w e') := prod_nonneg fun e' _ => by linarith [hw e']
  have hsa := hs a ha
  have hQ1 : 1 ≤ #Q := card_pos.2 ⟨a, ha⟩
  have hq : q ^ 2 * q ^ (#Q - 2) ≤ q ^ #Q := by
    rcases Nat.lt_or_ge #Q 2 with h | h
    · have e1 : #Q = 1 := by omega
      rw [e1]
      simp only [pow_zero, mul_one, pow_one, Nat.reduceSub]
      nlinarith
    · rw [← pow_add]
      exact le_of_eq (by congr 1; omega)
  calc (∑ e ∈ T with a ∈ ends e, w e) * ((∏ e' ∈ T, (1 + w e')) * q ^ (#Q - 2))
      ≤ q ^ 2 * ((∏ e' ∈ T, (1 + w e')) * q ^ (#Q - 2)) :=
        mul_le_mul_of_nonneg_right hsa (mul_nonneg hprod (pow_nonneg hq0 _))
    _ = (∏ e' ∈ T, (1 + w e')) * (q ^ 2 * q ^ (#Q - 2)) := by ring
    _ ≤ (∏ e' ∈ T, (1 + w e')) * q ^ #Q := mul_le_mul_of_nonneg_left hq hprod

end CoverWeights
