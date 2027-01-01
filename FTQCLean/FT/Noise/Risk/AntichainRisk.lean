/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Risk.DisjointRisk

/-!
# When a local-stochastic union bound is exact

Consider an antichain `H` of fault sets. We want to assign the full
mass `p^|U|` to every `U ∈ H` simultaneously, subject to all nonempty
local-stochastic constraints. For a fixed nonempty prefix `R`, put
nonnegative weights on additional locations meeting every strict
extension in `H` with total weight at least one. If these weights
cost at most one at rate `p`, the desired bound for `R` follows from
the bounds for its one-element extensions.

The hypothesis is local. For example, if every member has at least
`t` locations, `(n-t+1)p ≤ 1` suffices for `t ≥ 2`. Sparse families
can use a different weighted cover at each prefix.
-/

open Finset

namespace IsLocalStochastic

variable {X : Type*} [Fintype X] [DecidableEq X] {H : Finset (Finset X)} {p : ℝ}

/-- A fractional cover of the possible continuations at each
nonempty prefix, at cost at most one. -/
def PrefixCovers (H : Finset (Finset X)) (p : ℝ) : Prop :=
  ∀ R : Finset X, R.Nonempty → ∃ a : X → ℝ,
    (∀ i, 0 ≤ a i) ∧ (∀ i ∈ R, a i = 0) ∧ (∑ i, a i) * p ≤ 1 ∧
      ∀ U ∈ H, R ⊂ U → 1 ≤ ∑ i ∈ U, a i

private theorem step_sum (R : Finset X) (a : X → ℝ) :
    ∑ i, a i * (∑ U ∈ H with insert i R ⊆ U, p ^ U.card) =
      ∑ U ∈ H with R ⊆ U, (∑ i ∈ U, a i) * p ^ U.card := by
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  by_cases hr : R ⊆ U
  · simp only [insert_subset_iff, hr, and_true, ↓reduceIte, mul_ite, mul_zero, ← sum_filter,
      filter_mem_eq_inter, univ_inter, sum_mul]
  simp [insert_subset_iff, hr]

/-- Each nonempty prefix receives at most its allowed mass,
even with every member of the antichain at its individual cap. -/
theorem PrefixCovers.mass (hc : PrefixCovers H p) (hp : 0 ≤ p)
    (ha : IsAntichain (· ⊆ ·) (H : Set (Finset X))) (R : Finset X) (hr : R.Nonempty) :
    ∑ U ∈ H with R ⊆ U, p ^ U.card ≤ p ^ R.card := by
  revert hr
  refine strongDownwardInductionOn R ?_ (card_le_univ R)
  intro R ih _ hr
  by_cases hm : R ∈ H
  · rw [sum_eq_single_of_mem R (mem_filter.mpr ⟨hm, Subset.rfl⟩)]
    intro U hU h
    obtain ⟨hu, hs⟩ := mem_filter.mp hU
    exact (ha hm hu h.symm hs).elim
  obtain ⟨a, h₁, h₂, h₃, h₄⟩ := hc R hr
  calc
    _ ≤ ∑ U ∈ H with R ⊆ U, (∑ i ∈ U, a i) * p ^ U.card := by
      refine sum_le_sum fun U hu => ?_
      obtain ⟨hU, hs⟩ := mem_filter.mp hu
      have ht : R ⊂ U := ⟨hs, fun h => hm ((Subset.antisymm hs h).symm ▸ hU)⟩
      exact le_mul_of_one_le_left (by positivity) (h₄ U hU ht)
    _ = _ := (step_sum R a).symm
    _ ≤ ∑ i, a i * p ^ (R.card + 1) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ R
      · simp [h₂ i hi]
      have ht := ih (card_le_univ (insert i R)) (ssubset_insert hi) (insert_nonempty _ _)
      rw [card_insert_of_notMem hi] at ht
      exact mul_le_mul_of_nonneg_left ht (h₁ i)
    _ ≤ p ^ R.card := by
      rw [← sum_mul, pow_succ', ← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) h₃

/-- A simple test counting possible additional locations. The set
`D` can be different at each prefix and may ignore irrelevant sites. -/
theorem PrefixCovers.of_counts
    (h : ∀ R : Finset X, R.Nonempty → ∃ D : Finset X, Disjoint R D ∧
      ∃ d : ℕ, 1 ≤ d ∧ D.card * p ≤ d ∧ ∀ U ∈ H, R ⊂ U → d ≤ #(U ∩ D)) :
    PrefixCovers H p := by
  intro R hr
  obtain ⟨D, hd, d, hp, ha, hu⟩ := h R hr
  have ht : 0 < (d : ℝ) := by positivity
  refine ⟨fun i => if i ∈ D then 1 / d else 0,
    fun i => by dsimp; split <;> positivity,
    fun i hi => ite_eq_right (disjoint_left.mp hd hi), ?_, ?_⟩
  · rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      ← mul_div_assoc, mul_one, div_mul_eq_mul_div, div_le_one ht]
    exact ha
  intro U hU hR
  rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, ← mul_div_assoc,
    mul_one, le_div_iff₀ ht, one_mul]
  exact_mod_cast hu U hU hR

omit [DecidableEq X] in
/-- On `n` locations, nonempty prefixes of size `r` have at most
`n-r` possible continuations. Each member containing the prefix
strictly has at least `max(1,t-r)` of them. -/
theorem PrefixCovers.of_size {t : ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : ∀ U ∈ H, t ≤ U.card)
    (h : ((Fintype.card X - (t - 1) : ℕ) : ℝ) * p ≤ 1) : PrefixCovers H p := by
  classical
  refine of_counts fun R _ => ⟨Rᶜ, disjoint_compl_right, max 1 (t - R.card),
    le_max_left _ _, ?_, ?_⟩
  · rw [card_compl]
    let m := Fintype.card X - (t - 1)
    let a := max 1 (t - R.card)
    have hn : Fintype.card X - R.card ≤ m + (a - 1) := by unfold m a; omega
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn) hp).trans ?_
    rw [Nat.cast_add, add_mul, Nat.cast_sub (show 1 ≤ a by unfold a; omega), Nat.cast_one]
    have hm : (m : ℝ) * p ≤ 1 := h
    have hi : (1 : ℝ) ≤ a := by exact_mod_cast (le_max_left 1 (t - R.card))
    nlinarith
  intro U hu hs
  rw [← sdiff_eq_inter_compl, card_sdiff_of_subset hs.1]
  exact max_le (by have := card_lt_card hs; omega) (Nat.sub_le_sub_right (ht U hu) _)

omit [DecidableEq X] in
/-- No size information is needed if `(n-1)p ≤ 1`. This form
also allows rates above one when there is just one site. -/
theorem PrefixCovers.of_small (hp : 0 ≤ p)
    (h : ((Fintype.card X - 1 : ℕ) : ℝ) * p ≤ 1) : PrefixCovers H p := by
  classical
  refine of_counts fun R hr => ⟨Rᶜ, disjoint_compl_right, 1, le_rfl, ?_, ?_⟩
  · rw [card_compl, Nat.cast_one]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Nat.sub_le_sub_left (card_pos.mpr hr) _)) hp).trans h
  intro U _ hs
  rw [← sdiff_eq_inter_compl, card_sdiff_of_subset hs.1]
  have := card_lt_card hs
  omega

end IsLocalStochastic
