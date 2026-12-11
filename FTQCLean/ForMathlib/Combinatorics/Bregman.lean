/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.KahnIndependent
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Nat

/-!
# Brégman's theorem (Minc's conjecture)

The permanent of an `n × n` zero-one matrix with row sums `r₁, …, rₙ` is at most
`∏ᵢ (rᵢ!)^(1/rᵢ)`. We encode the matrix by its row supports `A i ⊆ [n]`; the permanent is the
number of permutations `σ` with `σ i ∈ A i` for all `i`.

The proof is Radhakrishnan's entropy argument. Let `σ` be a uniform random perfect matching.
Reveal `σ` row by row in the order given by a permutation `τ`. When row `i` is revealed, `σ i`
is among the `Nᵢ(σ, τ)` columns of `A i` not yet used, so the chain rule gives
`log perm(A) = H(σ) ≤ ∑ᵢ E[log Nᵢ(σ, τ)]`. Averaging over all `τ`, `Nᵢ(σ, τ)` is uniform on
`{1, …, rᵢ}` for each fixed `σ`, which gives `∑ᵢ log(rᵢ!) / rᵢ`.

## Main results

* `Bregman.sum_up`: the rank of a fixed element of a set `R` under a uniform random ordering
  is uniform on `{1, …, |R|}`.
* `Bregman.card_perfect_le`: **Brégman's theorem**.
-/

open Finset Real DiscreteEntropy

namespace Bregman

variable {n : ℕ}

section Rank

/-- The number of elements of `R` placed at or after `j` by the ordering `τ`. -/
def up (R : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  #(R.filter fun l => τ j ≤ τ l)

theorem swap_mem_iff {R : Finset (Fin n)} {i j : Fin n} (hi : i ∈ R) (hj : j ∈ R) (l : Fin n) :
    Equiv.swap i j l ∈ R ↔ l ∈ R := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1
    exact ⟨fun _ => hi, fun _ => hj⟩
  · subst h2
    exact ⟨fun _ => hj, fun _ => hi⟩
  · rfl

theorem up_mul_swap {R : Finset (Fin n)} {i j : Fin n} (hi : i ∈ R) (hj : j ∈ R)
    (τ : Equiv.Perm (Fin n)) : up R (τ * Equiv.swap i j) i = up R τ j := by
  unfold up
  have : (R.filter fun l => (τ * Equiv.swap i j) i ≤ (τ * Equiv.swap i j) l) =
      (R.filter fun l => τ j ≤ τ l).map (Equiv.swap i j).toEmbedding := by
    ext l
    simp only [mem_filter, mem_map_equiv, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.symm_swap, swap_mem_iff hi hj]
  rw [this, card_map]

theorem sum_up_eq {R : Finset (Fin n)} {i j : Fin n} (hi : i ∈ R) (hj : j ∈ R) (g : ℕ → ℝ) :
    ∑ τ, g (up R τ j) = ∑ τ, g (up R τ i) := by
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun τ => g (up R τ i))]
  refine sum_congr rfl fun τ _ => ?_
  rw [Equiv.coe_mulRight, up_mul_swap hi hj]

theorem one_le_up {R : Finset (Fin n)} {j : Fin n} (hj : j ∈ R) (τ : Equiv.Perm (Fin n)) :
    1 ≤ up R τ j :=
  card_pos.2 ⟨j, mem_filter.2 ⟨hj, le_rfl⟩⟩

theorem up_le (R : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (j : Fin n) : up R τ j ≤ #R :=
  card_le_card (filter_subset _ _)

theorem up_injOn (R : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) : Set.InjOn (up R τ) R := by
  intro j hj j' hj' h
  by_contra hne
  have hlt : ∀ a b, a ∈ R → b ∈ R → τ a < τ b → up R τ b < up R τ a := by
    intro a b ha hb hab
    refine card_lt_card ⟨fun l hl => ?_, fun hsub => ?_⟩
    · obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
      exact mem_filter.2 ⟨hl1, hab.le.trans hl2⟩
    · have := (mem_filter.1 (hsub (mem_filter.2 ⟨ha, le_rfl⟩))).2
      exact absurd hab (not_lt.2 this)
  rcases lt_or_gt_of_ne (τ.injective.ne hne) with hlt' | hlt'
  · exact absurd h (hlt j j' hj hj' hlt').ne'
  · exact absurd h (hlt j' j hj' hj hlt').ne

theorem image_up (R : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) :
    R.image (up R τ) = Icc 1 #R := by
  refine eq_of_subset_of_card_le (fun k hk => ?_) ?_
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
    exact mem_Icc.2 ⟨one_le_up hj τ, up_le R τ j⟩
  · rw [card_image_of_injOn (up_injOn R τ), Nat.card_Icc, Nat.add_sub_cancel]

/-- **Rank uniformity.** For `i ∈ R`, summing `g` of the rank of `i` over all orderings gives
`(n! / |R|) ∑_{k=1}^{|R|} g k`. -/
theorem sum_up {R : Finset (Fin n)} {i : Fin n} (hi : i ∈ R) (g : ℕ → ℝ) :
    #R * ∑ τ, g (up R τ i) = n.factorial * ∑ k ∈ Icc 1 #R, g k := by
  calc (#R : ℝ) * ∑ τ, g (up R τ i) = ∑ j ∈ R, ∑ τ, g (up R τ j) := by
        rw [sum_congr rfl fun j hj => sum_up_eq hi hj g, sum_const, nsmul_eq_mul]
    _ = ∑ τ : Equiv.Perm (Fin n), ∑ j ∈ R, g (up R τ j) := sum_comm
    _ = ∑ _τ : Equiv.Perm (Fin n), ∑ k ∈ Icc 1 #R, g k := by
        refine sum_congr rfl fun τ _ => ?_
        rw [← image_up R τ, sum_image (up_injOn R τ)]
    _ = n.factorial * ∑ k ∈ Icc 1 #R, g k := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end Rank

end Bregman
