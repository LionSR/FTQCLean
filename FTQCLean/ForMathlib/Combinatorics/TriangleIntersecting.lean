/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.Shearer
import Mathlib.Data.Fintype.Powerset

/-!
# Triangle-intersecting families of graphs

A family `𝓕` of graphs on the vertex set `[n]` is *triangle-intersecting* if any two members
(possibly equal) share a triangle. Chung, Frankl, Graham and Shearer proved that then
`|𝓕| ≤ 2^(C(n,2) - 2)`, i.e. `4 |𝓕| ≤ 2^(C(n,2))`. This was the first application of Shearer's
lemma.

For each `S ⊆ [n]` let `E_S` be the edges with both ends on the same side of `(S, Sᶜ)`. Every
triangle has two vertices on one side, so the projection of `𝓕` to `E_S` is intersecting, hence
has at most `2^(|E_S| - 1)` members. Each edge lies in `E_S` for exactly half of the `2^n` sets
`S`. Shearer's lemma then gives `|𝓕|^(2^(n-1)) ≤ ∏_S 2^(|E_S| - 1) = 2^(2^(n-1) (C(n,2) - 2))`.

## Main results

* `TriangleIntersecting.card_proj_mul_two_le`: an intersecting family of `0/1` vectors on a
  nonempty index set has at most half of all vectors.
* `TriangleIntersecting.card_filter_mem_side`: each edge lies in `E_S` for `2^(n-1)` sets `S`.
* `TriangleIntersecting.card_mul_four_le`: **the Chung–Frankl–Graham–Shearer theorem**.

## References

* F. R. K. Chung, P. Frankl, R. L. Graham and J. B. Shearer, *Some intersection theorems for
  ordered sets and graphs*, J. Combin. Theory Ser. A 43 (1986).
-/

open Finset DiscreteEntropy

namespace TriangleIntersecting

/-- An intersecting family of `0/1` vectors on a nonempty index set has at most half of all
vectors: a vector and its complement cannot both occur. -/
theorem card_proj_mul_two_le {κ : Type*} [Fintype κ] [Nonempty κ]
    {P : Finset (κ → Bool)} (hP : ∀ u ∈ P, ∀ v ∈ P, ∃ i, u i = true ∧ v i = true) :
    #P * 2 ≤ 2 ^ Fintype.card κ := by
  classical
  let neg : (κ → Bool) → (κ → Bool) := fun u i => !u i
  have hinj : Function.Injective neg := fun u v h => funext fun i => by
    simpa [neg] using congrFun h i
  have hdisj : Disjoint P (P.image neg) := by
    rw [disjoint_left]
    intro u hu hu'
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu'
    obtain ⟨i, h1, h2⟩ := hP v hv (neg v) hu
    simp [neg, h1] at h2
  have := card_le_univ (P ∪ P.image neg)
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ hinj, Fintype.card_fun,
    Fintype.card_bool] at this
  omega

variable {n : ℕ}

/-- Edges of the complete graph on `Fin n`: pairs `i < j`. -/
abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- `K_n` has `C(n, 2)` edges. -/
theorem card_edge : Fintype.card (Edge n) = n.choose 2 := by
  rw [Fintype.card_subtype, show n.choose 2 = #(powersetCard 2 (univ : Finset (Fin n))) by
    rw [card_powersetCard, card_univ, Fintype.card_fin]]
  refine card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) (fun p hp => ?_) ?_ ?_
  · rw [mem_filter] at hp
    exact mem_powersetCard.2 ⟨subset_univ _, card_pair hp.2.ne⟩
  · intro p hp q hq h
    rw [mem_filter] at hp hq
    have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := h ▸ mem_insert_self _ _
    have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    have h3 : q.1 ∈ ({p.1, p.2} : Finset (Fin n)) := h.symm ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at h1 h2 h3
    have := hp.2
    have := hq.2
    rw [Fin.lt_def] at *
    ext <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      simp only [Fin.ext_iff] at h1 h2 h3 <;> omega
  · intro t ht
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 ht).2
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨(x, y), mem_filter.2 ⟨mem_univ _, hlt⟩, rfl⟩
    · exact ⟨(y, x), mem_filter.2 ⟨mem_univ _, hlt⟩, pair_comm _ _⟩

/-- The edges with both ends on the same side of `(S, Sᶜ)`. -/
def side (S : Finset (Fin n)) : Finset (Edge n) := univ.filter fun e => (e.val.1 ∈ S ↔ e.val.2 ∈ S)

/-- Toggling one vertex in or out of `S`. -/
def toggle (j : Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  if j ∈ S then S.erase j else insert j S

theorem toggle_toggle (j : Fin n) (S : Finset (Fin n)) : toggle j (toggle j S) = S := by
  unfold toggle
  by_cases h : j ∈ S
  · simp [h]
  · simp [h]

theorem mem_toggle_of_ne {j k : Fin n} (h : k ≠ j) (S : Finset (Fin n)) :
    k ∈ toggle j S ↔ k ∈ S := by
  unfold toggle
  split_ifs <;> simp [h]

theorem mem_toggle_self (j : Fin n) (S : Finset (Fin n)) : j ∈ toggle j S ↔ j ∉ S := by
  unfold toggle
  split_ifs with h <;> simp [h]

/-- Each edge lies in `E_S` for exactly half of the sets `S`. -/
theorem card_filter_mem_side (e : Edge n) :
    #(univ.filter fun S : Finset (Fin n) => e ∈ side S) * 2 = 2 ^ n := by
  have hne : e.val.1 ≠ e.val.2 := e.property.ne
  have hmem : ∀ S, e ∈ side (toggle e.val.2 S) ↔ e ∉ side S := by
    intro S
    simp only [side, mem_filter, mem_univ, true_and, mem_toggle_of_ne hne,
      mem_toggle_self]
    tauto
  have heq : #(univ.filter fun S : Finset (Fin n) => e ∈ side S) =
      #(univ.filter fun S : Finset (Fin n) => e ∉ side S) := by
    refine card_bij' (fun S _ => toggle e.val.2 S) (fun S _ => toggle e.val.2 S) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_univ, true_and] at hS ⊢
      rw [hmem]
      exact not_not.2 hS
    · intro S hS
      simp only [mem_filter, mem_univ, true_and] at hS ⊢
      rwa [hmem]
    · intro S _
      exact toggle_toggle _ _
    · intro S _
      exact toggle_toggle _ _
  have := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin n))))
    (fun S => e ∈ side S)
  rw [card_univ, Fintype.card_finset, Fintype.card_fin] at this
  omega

/-- For `n ≥ 3`, every `E_S` is nonempty. -/
theorem side_nonempty (hn : 3 ≤ n) (S : Finset (Fin n)) : (side S).Nonempty := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  by_cases hab : (a ∈ S ↔ b ∈ S)
  · exact ⟨⟨(a, b), by simp [a, b, Fin.lt_def]⟩, by simpa [side] using hab⟩
  by_cases hbc : (b ∈ S ↔ c ∈ S)
  · exact ⟨⟨(b, c), by simp [b, c, Fin.lt_def]⟩, by simpa [side] using hbc⟩
  · refine ⟨⟨(a, c), by simp [a, c, Fin.lt_def]⟩, ?_⟩
    simp only [side, mem_filter, mem_univ, true_and]
    tauto

/-- The edge `{a, b}` with `a < b`. -/
def edge {a b : Fin n} (h : a < b) : Edge n := ⟨(a, b), h⟩

/-- `𝓕` is triangle-intersecting: any two members share a triangle. -/
def TriInt (𝓕 : Finset (Edge n → Bool)) : Prop :=
  ∀ x ∈ 𝓕, ∀ y ∈ 𝓕, ∃ (a b c : Fin n) (hab : a < b) (hbc : b < c),
    x (edge hab) = true ∧ y (edge hab) = true ∧ x (edge hbc) = true ∧ y (edge hbc) = true ∧
    x (edge (hab.trans hbc)) = true ∧ y (edge (hab.trans hbc)) = true

/-- Two members of a triangle-intersecting family share an edge of each `E_S`. -/
theorem exists_side {𝓕 : Finset (Edge n → Bool)} (h𝓕 : TriInt 𝓕) (S : Finset (Fin n))
    {x y : Edge n → Bool} (hx : x ∈ 𝓕) (hy : y ∈ 𝓕) :
    ∃ e ∈ side S, x e = true ∧ y e = true := by
  obtain ⟨a, b, c, hab, hbc, h1, h2, h3, h4, h5, h6⟩ := h𝓕 x hx y hy
  by_cases h₁ : (a ∈ S ↔ b ∈ S)
  · exact ⟨edge hab, by simpa [side, edge] using h₁, h1, h2⟩
  by_cases h₂ : (b ∈ S ↔ c ∈ S)
  · exact ⟨edge hbc, by simpa [side, edge] using h₂, h3, h4⟩
  · refine ⟨edge (hab.trans hbc), ?_, h5, h6⟩
    simp only [side, edge, mem_filter, mem_univ, true_and]
    tauto

/-- **The Chung–Frankl–Graham–Shearer theorem.** For `n ≥ 3`, a triangle-intersecting family of
graphs on `[n]` has at most `2^(C(n,2) - 2)` members: `4 |𝓕| ≤ 2^|E(K_n)|`. -/
theorem card_mul_four_le (hn : 3 ≤ n) {𝓕 : Finset (Edge n → Bool)} (h𝓕 : TriInt 𝓕) :
    #𝓕 * 4 ≤ 2 ^ Fintype.card (Edge n) := by
  rcases 𝓕.eq_empty_or_nonempty with he | hne
  · simp [he]
  set k := 2 ^ (n - 1) with hk
  have hk2 : k * 2 = 2 ^ n := by
    rw [hk, ← pow_succ]
    congr 1
    omega
  have hcov : ∀ e : Edge n, k ≤ #(univ.filter fun S : Finset (Fin n) => e ∈ side S) := by
    intro e
    have := card_filter_mem_side e
    omega
  have hsh := card_pow_le_prod_card_image hne side univ k hcov
  -- each projection is intersecting
  have hproj : ∀ S : Finset (Fin n), #(𝓕.image (res (side S))) * 2 ≤ 2 ^ #(side S) := by
    intro S
    have : Nonempty ↥(side S) := (side_nonempty hn S).coe_sort
    have h := card_proj_mul_two_le (P := 𝓕.image (res (side S))) (fun u hu v hv => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
      obtain ⟨e, he, h1, h2⟩ := exists_side h𝓕 S hx hy
      exact ⟨⟨e, he⟩, h1, h2⟩)
    rwa [Fintype.card_coe] at h
  -- double counting `∑_S |E_S| = |E| · 2^(n-1)`
  have hdouble : ∑ S : Finset (Fin n), #(side S) = Fintype.card (Edge n) * k := by
    have : ∑ S : Finset (Fin n), #(side S) =
        ∑ e : Edge n, #(univ.filter fun S : Finset (Fin n) => e ∈ side S) := by
      simp only [card_filter, side, mem_filter, mem_univ, true_and]
      exact sum_comm
    rw [this, sum_congr rfl fun e _ => (show #(univ.filter fun S : Finset (Fin n) =>
      e ∈ side S) = k by have := card_filter_mem_side e; omega), sum_const, card_univ,
      smul_eq_mul]
  have key : (#𝓕 * 4) ^ k ≤ (2 ^ Fintype.card (Edge n)) ^ k := by
    calc (#𝓕 * 4) ^ k = #𝓕 ^ k * 2 ^ (2 ^ n) := by
          rw [mul_pow, ← hk2, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k]
      _ ≤ (∏ S : Finset (Fin n), #(𝓕.image (res (side S)))) * 2 ^ (2 ^ n) := by
          gcongr
      _ = ∏ S : Finset (Fin n), #(𝓕.image (res (side S))) * 2 := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_finset, Fintype.card_fin]
      _ ≤ ∏ S : Finset (Fin n), 2 ^ #(side S) := prod_le_prod fun S _ => hproj S
      _ = (2 ^ Fintype.card (Edge n)) ^ k := by
          rw [prod_pow_eq_pow_sum, hdouble, pow_mul]
  exact (Nat.pow_le_pow_iff_left (by rw [hk]; positivity)).1 key

/-- The theorem in the form `|𝓕| ≤ 2^(C(n,2) - 2)`. -/
theorem card_le (hn : 3 ≤ n) {𝓕 : Finset (Edge n → Bool)} (h𝓕 : TriInt 𝓕) :
    #𝓕 ≤ 2 ^ (n.choose 2 - 2) := by
  have h := card_mul_four_le hn h𝓕
  rw [card_edge] at h
  have h3 : 3 ≤ n.choose 2 := by
    calc 3 = (3 : ℕ).choose 2 := by decide
      _ ≤ n.choose 2 := Nat.choose_le_choose 2 hn
  have : 2 ^ n.choose 2 = 2 ^ (n.choose 2 - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega)]
  omega

end TriangleIntersecting
