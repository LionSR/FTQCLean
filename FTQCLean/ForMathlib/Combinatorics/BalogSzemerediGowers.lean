/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity


/-!
# The Balog–Szemerédi–Gowers theorem

If a finite subset `A` of an abelian group has additive energy `E(A) ≥ |A|³ / K`, then a large
part of `A` has small doubling:

* `BSG.bsg`: there are `A', B' ⊆ A` with `|A'| ≥ |A|/(12K)`, `|B'| ≥ |A|/(8K)` and
  `|A' + B'| ≤ 786432 K⁸ |A|`;
* `BSG.bsg_sub`: some `A' ⊆ A` with `|A'| ≥ |A|/(12K)` has `|A' - A'| ≤ 8 · 786432² K¹⁷ |A|`
  (from the above by Ruzsa's triangle inequality).

The polynomial dependence on `K` is the point; the constants are not optimized.

## Proof

Graph-theoretic part (Gowers; Sudakov–Szemerédi–Vu), for a bipartite relation `r ⊆ A × B` with
`e(A, B) ≥ δ |A| |B|`:

* `BSG.path_two` (*paths of length two*): averaging over `b ∈ B`, some neighbourhood
  `U = N(b)` has `|U|² ≥ e²/(2|B|²)` while at most `ε |U|²` pairs of `U` have fewer than
  `θ` common neighbours — the expected number of such pairs in `N(b)` is
  `∑_{bad (x,y)} codeg(x,y) / |B| ≤ θ |A|² / |B|`.
* `BSG.path_three` (*paths of length three*): restrict to vertices of degree `≥ δ|B|/2`, apply
  `path_two` with `ε = δ/16`, keep `x ∈ U` with few bad partners (`A'`) and `y ∈ B` with
  `≥ δ|U|/4` neighbours in `U` (`B'`). Then `x ∈ A'`, `y ∈ B'` have `≥ δ|U|/8` good common
  partners `x' ∈ N(y)`, each giving `≥ δ³|B|/128` paths `x - b - x' - y`.

Additive part: let `S` be the popular sums `{x | r(x) ≥ |A|/(2K)}` and join `a ~ b` when
`a + b ∈ S`. Then `e ≥ |A|²/(2K)` (from the energy) and `|S| ≤ 2K|A|`. A path `a' - b₁ - a₁ - b'`
writes `a' + b' = (a' + b₁) - (a₁ + b₁) + (a₁ + b')` with all three in `S`, and the path is
determined by the triple; so `|A' + B'| · η |A|² ≤ |S|³`.
-/

open Finset

namespace BSG

variable {α β : Type*} (r : α → β → Prop) [∀ a b, Decidable (r a b)]

lemma card_filter_prod_right {γ δ : Type*} (s : Finset γ) (t : Finset δ) (P : γ → δ → Prop)
    [∀ x y, Decidable (P x y)] :
    #{q ∈ s ×ˢ t | P q.1 q.2} = ∑ y ∈ t, #{x ∈ s | P x y} := by
  rw [card_filter, sum_product_right]
  simp only [card_filter]

lemma card_filter_prod_left {γ δ : Type*} (s : Finset γ) (t : Finset δ) (P : γ → δ → Prop)
    [∀ x y, Decidable (P x y)] :
    #{q ∈ s ×ˢ t | P q.1 q.2} = ∑ x ∈ s, #{y ∈ t | P x y} := by
  rw [card_filter, sum_product]
  simp only [card_filter]

/-- The number of edges between `A` and `B`. -/
def edges (A : Finset α) (B : Finset β) : ℕ := #{p ∈ A ×ˢ B | r p.1 p.2}

/-- The number of common neighbours in `B` of `x, y`. -/
def codeg (B : Finset β) (x y : α) : ℕ := #{b ∈ B | r x b ∧ r y b}

/-- The number of paths `x - b - x' - y` of length three with `b ∈ B`, `x' ∈ A`. -/
def paths (A : Finset α) (B : Finset β) (x : α) (y : β) : ℕ :=
  #{q ∈ B ×ˢ A | r x q.1 ∧ r q.2 q.1 ∧ r q.2 y}

/-- **Paths of length two.** For any `ε > 0` and threshold `θ ≥ 0` with
`θ |A|² ≤ ε e² / (2|B|)` (`e` the number of edges), some neighbourhood `U = N(b) ⊆ A` has
`|U|² ≥ e² / (2|B|²)`, and at most `ε |U|²` pairs in `U` have fewer than `θ` common
neighbours. -/
lemma path_two (A : Finset α) (B : Finset β) (hB : B.Nonempty) {ε θ : ℝ} (hε : 0 < ε)
    (hθ0 : 0 ≤ θ) (hθ : θ * #A ^ 2 ≤ ε * (edges r A B : ℝ) ^ 2 / (2 * #B)) :
    ∃ U ⊆ A, (edges r A B : ℝ) ^ 2 / (2 * #B ^ 2) ≤ #U ^ 2 ∧
      (#{p ∈ U ×ˢ U | (codeg r B p.1 p.2 : ℝ) < θ} : ℝ) ≤ ε * #U ^ 2 := by
  classical
  set N : β → Finset α := fun b => {a ∈ A | r a b}
  set bad : Finset α → ℕ := fun U => #{p ∈ U ×ˢ U | (codeg r B p.1 p.2 : ℝ) < θ}
  have hB0 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  set e : ℝ := (edges r A B : ℝ)
  have hsum1 : ∑ b ∈ B, (#(N b) : ℝ) = e := by
    simp only [e, edges, N]
    rw [card_filter_prod_right A B r]; push_cast; rfl
  have hCS : e ^ 2 ≤ #B * ∑ b ∈ B, (#(N b) : ℝ) ^ 2 := by
    rw [← hsum1]; exact sq_sum_le_card_mul_sum_sq
  have hbad : ∑ b ∈ B, (bad (N b) : ℝ) ≤ θ * #A ^ 2 := by
    have e1 : ∀ b ∈ B, bad (N b) = #{p ∈ A ×ˢ A | (codeg r B p.1 p.2 : ℝ) < θ ∧
        (r p.1 b ∧ r p.2 b)} := by
      intro b _
      simp only [bad, N]
      congr 1
      ext p
      simp only [mem_filter, mem_product]
      tauto
    have e2 : ∑ b ∈ B, bad (N b) =
        ∑ p ∈ A ×ˢ A, if (codeg r B p.1 p.2 : ℝ) < θ then codeg r B p.1 p.2 else 0 := by
      rw [sum_congr rfl e1, ← card_filter_prod_right (A ×ˢ A) B
        (fun p b => (codeg r B p.1 p.2 : ℝ) < θ ∧ (r p.1 b ∧ r p.2 b)),
        card_filter_prod_left (A ×ˢ A) B
        (fun p b => (codeg r B p.1 p.2 : ℝ) < θ ∧ (r p.1 b ∧ r p.2 b))]
      refine sum_congr rfl fun p _ => ?_
      split_ifs with hp
      · simp only [hp, true_and]; rfl
      · simp [hp]
    have e3 : ∑ b ∈ B, (bad (N b) : ℝ) =
        ∑ p ∈ A ×ˢ A, if (codeg r B p.1 p.2 : ℝ) < θ then (codeg r B p.1 p.2 : ℝ) else 0 := by
      rw [← Nat.cast_sum, e2]; push_cast; rfl
    rw [e3]
    calc ∑ p ∈ A ×ˢ A, (if (codeg r B p.1 p.2 : ℝ) < θ then (codeg r B p.1 p.2 : ℝ) else 0)
        ≤ ∑ p ∈ A ×ˢ A, θ := by
          refine sum_le_sum fun p _ => ?_
          split_ifs with hp
          · exact hp.le
          · exact hθ0
      _ = θ * #A ^ 2 := by rw [sum_const, card_product, nsmul_eq_mul]; push_cast; ring_nf
  -- averaging
  have havg : ∑ b ∈ B, e ^ 2 / (2 * #B ^ 2) ≤
      ∑ b ∈ B, ((#(N b) : ℝ) ^ 2 - (bad (N b) : ℝ) / ε) := by
    rw [sum_const, nsmul_eq_mul, sum_sub_distrib, ← sum_div]
    have h1 : (#B : ℝ) * (e ^ 2 / (2 * #B ^ 2)) = e ^ 2 / (2 * #B) := by field_simp
    have h2 : (∑ b ∈ B, (bad (N b) : ℝ)) / ε ≤ e ^ 2 / (2 * #B) := by
      rw [div_le_iff₀ hε]
      have : θ * #A ^ 2 ≤ e ^ 2 / (2 * #B) * ε := by rw [mul_comm _ ε, ← mul_div_assoc]; exact hθ
      linarith
    have h3 : e ^ 2 / #B ≤ ∑ b ∈ B, (#(N b) : ℝ) ^ 2 := by
      rw [div_le_iff₀ hB0]; linarith
    have h4 : e ^ 2 / #B = 2 * (e ^ 2 / (2 * #B)) := by field_simp
    linarith
  obtain ⟨b, -, hb⟩ := exists_le_of_sum_le hB havg
  refine ⟨N b, filter_subset _ _, ?_, ?_⟩
  · have : 0 ≤ (bad (N b) : ℝ) / ε := by positivity
    linarith
  · have h : (bad (N b) : ℝ) / ε ≤ (#(N b) : ℝ) ^ 2 := by
      have : 0 ≤ e ^ 2 / (2 * #B ^ 2) := by positivity
      linarith
    rw [div_le_iff₀ hε] at h
    simp only [bad] at h
    linarith

/-- **Paths of length three.** If `e(A, B) ≥ δ |A| |B|` with `δ > 0`, there are `A' ⊆ A`,
`B' ⊆ B` with `|A'| ≥ δ|A|/6`, `|B'| ≥ δ|B|/4`, such that every `x ∈ A'`, `y ∈ B'` are joined by
at least `δ⁵ |A| |B| / 3072` paths `x - b - x' - y` of length three. -/
lemma path_three (A : Finset α) (B : Finset β) (hA : A.Nonempty) (hB : B.Nonempty) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ * #A * #B ≤ edges r A B) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, δ * #A / 6 ≤ #A' ∧ δ * #B / 4 ≤ #B' ∧
      ∀ x ∈ A', ∀ y ∈ B', δ ^ 5 * #A * #B / 3072 ≤ paths r A B x y := by
  classical
  have ha : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hb : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  set deg : α → ℕ := fun x => #{y ∈ B | r x y}
  set A1 := {x ∈ A | δ * #B / 2 ≤ (deg x : ℝ)}
  have hedges : ∀ X : Finset α, (edges r X B : ℝ) = ∑ x ∈ X, (deg x : ℝ) := by
    intro X; simp only [edges, deg]; rw [card_filter_prod_left X B r]; push_cast; rfl
  -- the high-degree vertices carry half the edges
  have he1 : δ * #A * #B / 2 ≤ edges r A1 B := by
    have hsplit := sum_filter_add_sum_filter_not A (fun x => δ * #B / 2 ≤ (deg x : ℝ))
      (fun x => (deg x : ℝ))
    have hlow : ∑ x ∈ A with ¬ (δ * #B / 2 ≤ (deg x : ℝ)), (deg x : ℝ) ≤ #A * (δ * #B / 2) := by
      calc _ ≤ ∑ x ∈ A with ¬ (δ * #B / 2 ≤ (deg x : ℝ)), δ * #B / 2 :=
            sum_le_sum fun x hx => (not_le.mp (mem_filter.mp hx).2).le
        _ ≤ ∑ x ∈ A, δ * #B / 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => by positivity)
        _ = #A * (δ * #B / 2) := by rw [sum_const, nsmul_eq_mul]
    rw [hedges A1]
    rw [hedges A] at hδ
    linarith
  set ε := δ / 16
  set θ := δ ^ 3 * #B / 128
  have hA1 : (#A1 : ℝ) ≤ #A := by exact_mod_cast card_le_card (filter_subset _ _)
  have hθ : θ * #A1 ^ 2 ≤ ε * (edges r A1 B : ℝ) ^ 2 / (2 * #B) := by
    have h1 : (δ * #A * #B / 2) ^ 2 ≤ (edges r A1 B : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) he1 2
    have h2 : (#A1 : ℝ) ^ 2 ≤ #A ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hA1 2
    rw [le_div_iff₀ (by positivity)]
    simp only [θ, ε]
    have h3 : δ ^ 3 * #B / 128 * #A1 ^ 2 * (2 * #B) ≤ δ ^ 3 * #B / 128 * #A ^ 2 * (2 * #B) := by
      have : 0 ≤ δ ^ 3 * #B / 128 := by positivity
      have : 0 ≤ (2 : ℝ) * #B := by positivity
      gcongr
    have h4 : δ ^ 3 * #B / 128 * #A ^ 2 * (2 * #B) = δ / 16 * (δ * #A * #B / 2) ^ 2 := by ring
    have h5 : δ / 16 * (δ * #A * #B / 2) ^ 2 ≤ δ / 16 * (edges r A1 B : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  obtain ⟨U, hUA1, hUsize, hbad⟩ := path_two r A1 B hB (by positivity : 0 < ε)
    (by positivity : 0 ≤ θ) hθ
  have hUA : U ⊆ A := hUA1.trans (filter_subset _ _)
  have hU2 : (δ * #A) ^ 2 / 8 ≤ (#U : ℝ) ^ 2 := by
    have h1 : (δ * #A * #B / 2) ^ 2 ≤ (edges r A1 B : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) he1 2
    have h2 : (δ * #A * #B / 2) ^ 2 / (2 * #B ^ 2) = (δ * #A) ^ 2 / 8 := by field_simp; ring
    have h3 : (δ * #A * #B / 2) ^ 2 / (2 * #B ^ 2) ≤ (edges r A1 B : ℝ) ^ 2 / (2 * #B ^ 2) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    linarith
  have hU3 : δ * #A / 3 ≤ (#U : ℝ) := by
    by_contra h
    push Not at h
    have h0 : (0 : ℝ) ≤ #U := Nat.cast_nonneg _
    have : (#U : ℝ) ^ 2 < (δ * #A / 3) ^ 2 := pow_lt_pow_left₀ h h0 (by norm_num)
    nlinarith
  have hU0 : (0 : ℝ) < #U := lt_of_lt_of_le (by positivity) hU3
  -- `A'`: vertices of `U` with few bad partners
  set badx : α → ℕ := fun x => #{y ∈ U | (codeg r B x y : ℝ) < θ}
  set A' := {x ∈ U | (badx x : ℝ) ≤ 2 * ε * #U}
  have hbadsum : (#{p ∈ U ×ˢ U | (codeg r B p.1 p.2 : ℝ) < θ} : ℝ) = ∑ x ∈ U, (badx x : ℝ) := by
    rw [card_filter_prod_left U U (fun x y => (codeg r B x y : ℝ) < θ)]; push_cast; rfl
  have hA' : δ * #A / 6 ≤ (#A' : ℝ) := by
    have hsplit := card_filter_add_card_filter_not (s := U)
      (fun x => (badx x : ℝ) ≤ 2 * ε * #U)
    have hnot : (#{x ∈ U | ¬ (badx x : ℝ) ≤ 2 * ε * #U} : ℝ) * (2 * ε * #U) ≤ ε * #U ^ 2 := by
      calc (#{x ∈ U | ¬ (badx x : ℝ) ≤ 2 * ε * #U} : ℝ) * (2 * ε * #U)
          = ∑ x ∈ U with ¬ (badx x : ℝ) ≤ 2 * ε * #U, 2 * ε * #U := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ U with ¬ (badx x : ℝ) ≤ 2 * ε * #U, (badx x : ℝ) :=
            sum_le_sum fun x hx => (not_le.mp (mem_filter.mp hx).2).le
        _ ≤ ∑ x ∈ U, (badx x : ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ ε * #U ^ 2 := by rw [← hbadsum]; exact hbad
    have hεU : 0 < ε * #U := by positivity
    have hnot' : (#{x ∈ U | ¬ (badx x : ℝ) ≤ 2 * ε * #U} : ℝ) ≤ #U / 2 := by
      have e : ε * (#U : ℝ) ^ 2 = (#U / 2) * (2 * ε * #U) := by ring
      rw [e] at hnot
      exact le_of_mul_le_mul_right hnot (by positivity)
    have hsplit' : (#A' : ℝ) + #{x ∈ U | ¬ (badx x : ℝ) ≤ 2 * ε * #U} = #U := by
      exact_mod_cast hsplit
    linarith
  -- `B'`: vertices of `B` with many neighbours in `U`
  set degU : β → ℕ := fun y => #{x ∈ U | r x y}
  set B' := {y ∈ B | δ * #U / 4 ≤ (degU y : ℝ)}
  have hB' : δ * #B / 4 ≤ (#B' : ℝ) := by
    have htot : (#U : ℝ) * (δ * #B / 2) ≤ ∑ y ∈ B, (degU y : ℝ) := by
      have e : ∑ y ∈ B, (degU y : ℝ) = ∑ x ∈ U, (deg x : ℝ) := by
        simp only [degU, deg]
        rw [← Nat.cast_sum, ← Nat.cast_sum, ← card_filter_prod_right U B r,
          card_filter_prod_left U B r]
      rw [e]
      calc (#U : ℝ) * (δ * #B / 2) = ∑ x ∈ U, δ * #B / 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ U, (deg x : ℝ) := sum_le_sum fun x hx => (mem_filter.mp (hUA1 hx)).2
    have hsplit := sum_filter_add_sum_filter_not B (fun y => δ * #U / 4 ≤ (degU y : ℝ))
      (fun y => (degU y : ℝ))
    have hin : ∑ y ∈ B with δ * #U / 4 ≤ (degU y : ℝ), (degU y : ℝ) ≤ #B' * #U := by
      calc _ ≤ ∑ y ∈ B with δ * #U / 4 ≤ (degU y : ℝ), (#U : ℝ) :=
            sum_le_sum fun y _ => by exact_mod_cast card_filter_le _ _
        _ = #B' * #U := by rw [sum_const, nsmul_eq_mul]
    have hout : ∑ y ∈ B with ¬ (δ * #U / 4 ≤ (degU y : ℝ)), (degU y : ℝ) ≤ #B * (δ * #U / 4) := by
      calc _ ≤ ∑ y ∈ B with ¬ (δ * #U / 4 ≤ (degU y : ℝ)), δ * #U / 4 :=
            sum_le_sum fun y hy => (not_le.mp (mem_filter.mp hy).2).le
        _ ≤ ∑ y ∈ B, δ * #U / 4 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => by positivity)
        _ = #B * (δ * #U / 4) := by rw [sum_const, nsmul_eq_mul]
    have : δ * #B / 4 * #U ≤ #B' * #U := by nlinarith
    exact le_of_mul_le_mul_right this hU0
  refine ⟨A', (filter_subset _ _).trans hUA, B', filter_subset _ _, hA', hB', ?_⟩
  intro x hx y hy
  have hxbad : (badx x : ℝ) ≤ 2 * ε * #U := (mem_filter.mp hx).2
  have hydeg : δ * #U / 4 ≤ (degU y : ℝ) := (mem_filter.mp hy).2
  set Gd := {x' ∈ U | r x' y ∧ θ ≤ (codeg r B x x' : ℝ)}
  have hGd : δ * #U / 8 ≤ (#Gd : ℝ) := by
    have hsub : {x' ∈ U | r x' y} ⊆ Gd ∪ {x' ∈ U | (codeg r B x x' : ℝ) < θ} := by
      intro x' hx'
      rw [mem_filter] at hx'
      rw [mem_union, mem_filter, mem_filter]
      by_cases h : θ ≤ (codeg r B x x' : ℝ)
      · exact Or.inl ⟨hx'.1, hx'.2, h⟩
      · exact Or.inr ⟨hx'.1, not_le.mp h⟩
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : (degU y : ℝ) ≤ #Gd + badx x := by exact_mod_cast h1
    simp only [ε] at hxbad
    linarith
  have hpaths : (#Gd : ℝ) * θ ≤ paths r A B x y := by
    have hsub : {q ∈ B ×ˢ Gd | r x q.1 ∧ r q.2 q.1} ⊆
        {q ∈ B ×ˢ A | r x q.1 ∧ r q.2 q.1 ∧ r q.2 y} := by
      intro q hq
      simp only [mem_filter, mem_product, Gd] at hq ⊢
      exact ⟨⟨hq.1.1, hUA hq.1.2.1⟩, hq.2.1, hq.2.2, hq.1.2.2.1⟩
    have h1 := card_le_card hsub
    rw [card_filter_prod_right B Gd (fun b x' => r x b ∧ r x' b)] at h1
    have h2 : (#Gd : ℝ) * θ ≤ ∑ x' ∈ Gd, (codeg r B x x' : ℝ) := by
      calc (#Gd : ℝ) * θ = ∑ x' ∈ Gd, θ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun x' hx' => (mem_filter.mp hx').2.2
    have h3 : (∑ x' ∈ Gd, (codeg r B x x' : ℝ)) ≤ paths r A B x y := by
      simp only [codeg, paths]; exact_mod_cast h1
    linarith
  have hfin : δ ^ 5 * #A * #B / 3072 ≤ (#Gd : ℝ) * θ := by
    have h1 : δ * (δ * #A / 3) / 8 ≤ (#Gd : ℝ) := by
      have : δ * (δ * #A / 3) ≤ δ * #U := mul_le_mul_of_nonneg_left hU3 hδ0.le
      linarith
    have h2 : δ * (δ * #A / 3) / 8 * θ ≤ (#Gd : ℝ) * θ :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have e : δ ^ 5 * #A * #B / 3072 = δ * (δ * #A / 3) / 8 * θ := by simp only [θ]; ring
    linarith
  linarith

section Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

open scoped Pointwise

/-- The number of representations `x = a + b` with `a, b ∈ A`. -/
def rep (A : Finset G) (x : G) : ℕ := #{p ∈ A ×ˢ A | p.1 + p.2 = x}

lemma sum_rep (A : Finset G) : ∑ x ∈ A + A, (rep A x : ℝ) = (#A : ℝ) ^ 2 := by
  have h := card_eq_sum_card_fiberwise (f := fun p : G × G => p.1 + p.2) (s := A ×ˢ A)
    (t := A + A) (fun p hp => by
      rw [mem_coe, mem_product] at hp; exact add_mem_add hp.1 hp.2)
  rw [card_product] at h
  simp only [rep]
  rw [sq]; exact_mod_cast h.symm

lemma rep_le (A : Finset G) (x : G) : rep A x ≤ #A := by
  refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq h => ?_)
  · simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp
    exact hp.1.1
  · simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
    refine Prod.ext h ?_
    have := hp.2.trans hq.2.symm
    rw [h] at this
    exact add_left_cancel this

/-- **The Balog–Szemerédi–Gowers theorem** (asymmetric form). If `E(A) ≥ |A|³ / K`, there are
`A', B' ⊆ A` with `|A'| ≥ |A| / (12 K)`, `|B'| ≥ |A| / (8 K)` and `|A' + B'| ≤ 786432 K⁸ |A|`. -/
theorem bsg (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (hE : (#A : ℝ) ^ 3 ≤ K * Finset.addEnergy A A) :
    ∃ A' ⊆ A, ∃ B' ⊆ A, (#A : ℝ) ≤ 12 * K * #A' ∧ (#A : ℝ) ≤ 8 * K * #B' ∧
      (#(A' + B') : ℝ) ≤ 786432 * K ^ 8 * #A := by
  classical
  have ha : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  set S := {x ∈ A + A | (#A : ℝ) / (2 * K) ≤ rep A x}
  set r : G → G → Prop := fun a b => a + b ∈ S
  -- the popular sums carry many edges
  have hedges : (edges r A A : ℝ) = ∑ x ∈ S, (rep A x : ℝ) := by
    have h := card_eq_sum_card_fiberwise (f := fun p : G × G => p.1 + p.2)
      (s := {p ∈ A ×ˢ A | r p.1 p.2}) (t := S) (fun p hp => by
        rw [mem_coe, mem_filter] at hp; exact hp.2)
    simp only [edges]
    rw [h]; push_cast
    refine sum_congr rfl fun x hx => ?_
    simp only [rep, filter_filter, r]
    congr 2
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ hx, h2⟩
  have hEsum : (Finset.addEnergy A A : ℝ) = ∑ x ∈ A + A, (rep A x : ℝ) ^ 2 := by
    rw [Finset.addEnergy_eq_sum_sq']; push_cast; rfl
  have hsplit := sum_filter_add_sum_filter_not (A + A) (fun x => (#A : ℝ) / (2 * K) ≤ rep A x)
    (fun x => (rep A x : ℝ) ^ 2)
  have hin : ∑ x ∈ S, (rep A x : ℝ) ^ 2 ≤ #A * ∑ x ∈ S, (rep A x : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast rep_le A x) (Nat.cast_nonneg _)
  have hout : ∑ x ∈ A + A with ¬ ((#A : ℝ) / (2 * K) ≤ rep A x), (rep A x : ℝ) ^ 2 ≤
      (#A : ℝ) / (2 * K) * (#A : ℝ) ^ 2 := by
    calc _ ≤ ∑ x ∈ A + A with ¬ ((#A : ℝ) / (2 * K) ≤ rep A x), (#A : ℝ) / (2 * K) * rep A x := by
          refine sum_le_sum fun x hx => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (not_le.mp (mem_filter.mp hx).2).le (Nat.cast_nonneg _)
      _ ≤ ∑ x ∈ A + A, (#A : ℝ) / (2 * K) * rep A x :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (#A : ℝ) / (2 * K) * (#A : ℝ) ^ 2 := by rw [← mul_sum, sum_rep]
  have hedge : (#A : ℝ) ^ 2 / (2 * K) ≤ edges r A A := by
    rw [hedges]
    have h1 : (#A : ℝ) ^ 3 / K ≤ Finset.addEnergy A A := by
      rw [div_le_iff₀ hK]; linarith
    have e1 : (#A : ℝ) / (2 * K) * (#A : ℝ) ^ 2 = (#A : ℝ) ^ 3 / K / 2 := by field_simp
    have e2 : (#A : ℝ) ^ 3 / K = #A * ((#A : ℝ) ^ 2 / K) := by ring
    have h2 : (#A : ℝ) * ((#A : ℝ) ^ 2 / (2 * K)) ≤ #A * ∑ x ∈ S, (rep A x : ℝ) := by
      have : (#A : ℝ) ^ 3 / K / 2 ≤ #A * ∑ x ∈ S, (rep A x : ℝ) := by
        rw [hEsum] at h1; linarith
      have e3 : (#A : ℝ) * ((#A : ℝ) ^ 2 / (2 * K)) = (#A : ℝ) ^ 3 / K / 2 := by
        field_simp
      linarith
    exact le_of_mul_le_mul_left h2 ha
  -- the popular set is small
  have hS : (#S : ℝ) ≤ 2 * K * #A := by
    have h1 : (#S : ℝ) * ((#A : ℝ) / (2 * K)) ≤ (#A : ℝ) ^ 2 := by
      calc (#S : ℝ) * ((#A : ℝ) / (2 * K)) = ∑ x ∈ S, (#A : ℝ) / (2 * K) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S, (rep A x : ℝ) := sum_le_sum fun x hx => (mem_filter.mp hx).2
        _ ≤ ∑ x ∈ A + A, (rep A x : ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _)
        _ = (#A : ℝ) ^ 2 := sum_rep A
    have e : (#A : ℝ) ^ 2 = (2 * K * #A) * ((#A : ℝ) / (2 * K)) := by field_simp
    rw [e] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)
  -- paths of length three
  set δ := 1 / (2 * K)
  have hδ0 : 0 < δ := by positivity
  have hδ : δ * #A * #A ≤ edges r A A := by
    have : δ * #A * #A = (#A : ℝ) ^ 2 / (2 * K) := by simp only [δ]; field_simp
    rw [this]; exact hedge
  obtain ⟨A', hA'A, B', hB'A, hA', hB', hpath⟩ := path_three r A A hA hA hδ0 hδ
  refine ⟨A', hA'A, B', hB'A, ?_, ?_, ?_⟩
  · have : δ * #A / 6 = (#A : ℝ) / (12 * K) := by simp only [δ]; field_simp; ring
    rw [this, div_le_iff₀ (by positivity)] at hA'
    linarith
  · have : δ * #A / 4 = (#A : ℝ) / (8 * K) := by simp only [δ]; field_simp; ring
    rw [this, div_le_iff₀ (by positivity)] at hB'
    linarith
  -- every `s ∈ A' + B'` has many representations `x - y + z` with `x, y, z ∈ S`
  have hsAB : ∀ s ∈ A' + B', ∃ p : G × G, (p.1 ∈ A' ∧ p.2 ∈ B') ∧ p.1 + p.2 = s := by
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hs
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  choose! f hf using hsAB
  set P := {q ∈ (A' + B') ×ˢ (A ×ˢ A) |
    r (f q.1).1 q.2.1 ∧ r q.2.2 q.2.1 ∧ r q.2.2 (f q.1).2}
  have hPcard : (#P : ℝ) = ∑ s ∈ A' + B', (paths r A A (f s).1 (f s).2 : ℝ) := by
    simp only [P, paths]
    rw [card_filter_prod_left (A' + B') (A ×ˢ A)
      (fun s q => r (f s).1 q.1 ∧ r q.2 q.1 ∧ r q.2 (f s).2)]
    push_cast; rfl
  have hPle : #P ≤ #((S ×ˢ S) ×ˢ S) := by
    refine card_le_card_of_injOn
      (fun q => (((f q.1).1 + q.2.1, q.2.2 + q.2.1), q.2.2 + (f q.1).2)) ?_ ?_
    · intro q hq
      simp only [P, coe_filter, Set.mem_ofPred_eq] at hq
      simp only [coe_product, Set.mem_prod, mem_coe]
      exact ⟨⟨hq.2.1, hq.2.2.1⟩, hq.2.2.2⟩
    · intro q hq q' hq' h
      simp only [P, coe_filter, Set.mem_ofPred_eq, mem_product] at hq hq'
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have hs : q.1 = q'.1 := by
        have e1 := (hf q.1 hq.1.1).2
        have e2 := (hf q'.1 hq'.1.1).2
        have : (f q.1).1 + q.2.1 - (q.2.2 + q.2.1) + (q.2.2 + (f q.1).2) =
            (f q'.1).1 + q'.2.1 - (q'.2.2 + q'.2.1) + (q'.2.2 + (f q'.1).2) := by
          rw [h1, h2, h3]
        rw [← e1, ← e2]
        calc (f q.1).1 + (f q.1).2 = (f q.1).1 + q.2.1 - (q.2.2 + q.2.1) +
              (q.2.2 + (f q.1).2) := by abel
          _ = (f q'.1).1 + q'.2.1 - (q'.2.2 + q'.2.1) + (q'.2.2 + (f q'.1).2) := this
          _ = (f q'.1).1 + (f q'.1).2 := by abel
      rw [hs] at h1
      have hb1 : q.2.1 = q'.2.1 := add_left_cancel h1
      rw [hb1] at h2
      have ha1 : q.2.2 = q'.2.2 := add_right_cancel h2
      exact Prod.ext hs (Prod.ext hb1 ha1)
  have hlow : (#(A' + B') : ℝ) * (δ ^ 5 * #A * #A / 3072) ≤ #P := by
    rw [hPcard]
    calc (#(A' + B') : ℝ) * (δ ^ 5 * #A * #A / 3072) = ∑ s ∈ A' + B', δ ^ 5 * #A * #A / 3072 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun s hs => hpath _ (hf s hs).1.1 _ (hf s hs).1.2
  have hup : (#P : ℝ) ≤ (2 * K * #A) ^ 3 := by
    have h1 : (#P : ℝ) ≤ (#S : ℝ) ^ 3 := by
      have := hPle
      rw [card_product, card_product] at this
      have h' : (#P : ℝ) ≤ ((#S * #S * #S : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'; nlinarith
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hS 3)
  have hη : 0 < δ ^ 5 * #A * #A / 3072 := by positivity
  have e : δ ^ 5 * #A * #A / 3072 * (786432 * K ^ 8 * #A) = (2 * K * #A) ^ 3 := by
    simp only [δ]; field_simp; ring
  have : (#(A' + B') : ℝ) * (δ ^ 5 * #A * #A / 3072) ≤
      (786432 * K ^ 8 * #A) * (δ ^ 5 * #A * #A / 3072) := by
    rw [mul_comm (786432 * K ^ 8 * (#A : ℝ)), e]; linarith
  exact le_of_mul_le_mul_right this hη

/-- **Balog–Szemerédi–Gowers**, symmetric form: if `E(A) ≥ |A|³ / K`, some `A' ⊆ A` with
`|A'| ≥ |A| / (12 K)` has `|A' - A'| ≤ 8 · 786432² K¹⁷ |A|`. -/
theorem bsg_sub (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (hE : (#A : ℝ) ^ 3 ≤ K * Finset.addEnergy A A) :
    ∃ A' ⊆ A, (#A : ℝ) ≤ 12 * K * #A' ∧
      (#(A' - A') : ℝ) ≤ 8 * 786432 ^ 2 * K ^ 17 * #A := by
  obtain ⟨A', hA'A, B', -, hA', hB', hsum⟩ := bsg A hA hK hE
  refine ⟨A', hA'A, hA', ?_⟩
  have ha : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hB'0 : (0 : ℝ) < #B' := by
    have : (0 : ℝ) < 8 * K * #B' := lt_of_lt_of_le ha hB'
    exact pos_of_mul_pos_right this (by positivity)
  have hR : (#(A' - A') : ℝ) * #B' ≤ (#(A' + B') : ℝ) ^ 2 := by
    have := Finset.ruzsa_triangle_inequality_sub_add_add A' B' A'
    have h' : ((#(A' - A') * #B' : ℕ) : ℝ) ≤ ((#(A' + B') * #(A' + B') : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'; nlinarith
  have h1 : (#(A' + B') : ℝ) ^ 2 ≤ (786432 * K ^ 8 * #A) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hsum 2
  have h2 : (#(A' - A') : ℝ) * #B' ≤ (8 * 786432 ^ 2 * K ^ 17 * #A) * #B' := by
    have e : (786432 * K ^ 8 * (#A : ℝ)) ^ 2 = (8 * 786432 ^ 2 * K ^ 17 * #A) * (#A / (8 * K)) := by
      field_simp
    have h3 : (#A : ℝ) / (8 * K) ≤ #B' := by rw [div_le_iff₀ (by positivity)]; linarith
    have h4 : (8 * 786432 ^ 2 * K ^ 17 * (#A : ℝ)) * (#A / (8 * K)) ≤
        (8 * 786432 ^ 2 * K ^ 17 * #A) * #B' := mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  exact le_of_mul_le_mul_right h2 hB'0

end Additive

end BSG
