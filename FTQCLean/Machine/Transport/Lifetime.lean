/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CutClocks

/-!
# Integrating a coherence constraint over a schedule

Every site contributes one interval at the start, and one more at
each change of basis. An interval of length `t` and contribution
`w t` per unit time can supply at most `sup_t t * w t` in total.
A potential proof counts intervals intersecting an arbitrary window,
including those that cross its endpoints.
-/

open Finset

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {D K : ℝ}

/-- Number of (layer, atom) pairs undergoing a basis change.
By `mem_changes`, these are the individual Hadamards on a legal array. -/
def basisChanges (σ : List (Op A)) : ℕ := (σ.map fun o => (changes o).card).sum

private noncomputable def reserve (w : ℕ → ℝ) (u v : A → ℕ) : ℝ :=
  ∑ i, (u i : ℝ) * w (u i + v i)

private theorem reserve_step (w : ℕ → ℝ) (hcap : ∀ t : ℕ, t * w t ≤ K)
    (u v : A → ℕ) (B : Finset A) (t : ℕ) :
    reserve w u (carry B ((fun _ => t) + v)) +
        t * ∑ i, w ((carry B u + (fun _ => t) : A → ℕ) i + v i) ≤
      B.card * K + reserve w (carry B u + (fun _ => t)) v := by
  have he : B.card * K = ∑ i, if i ∈ B then K else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  rw [reserve, reserve, he, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ B
  · simp only [carry, hi, ↓reduceIte, Pi.add_apply, add_zero, zero_add]
    exact add_le_add (hcap (u i)) le_rfl
  simp only [carry, hi, ↓reduceIte, Pi.add_apply, zero_add, Nat.cast_add, Nat.add_assoc]
  exact le_of_eq (add_mul _ _ _).symm

private theorem accumulate (τ : Op A → ℕ) (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hcap : ∀ t : ℕ, t * w t ≤ K)
    (l σ r : List (Op A))
    (h : ∀ u v, l ++ σ ++ r = u ++ v → D ≤ ∑ i, w (past τ u i + future τ v i)) :
    reserve w (past τ l) (future τ (σ ++ r)) + ((σ.map τ).sum : ℝ) * D ≤
      (Fintype.card A + (basisChanges σ : ℝ)) * K := by
  induction σ generalizing l with
  | nil =>
    simp only [basisChanges, List.map_nil, List.sum_nil, Nat.cast_zero, zero_mul, add_zero]
    refine (sum_le_sum (g := fun _ => K) (fun i _ => ?_)).trans_eq ?_
    · exact le_trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_add_right _ _)) (hw _)) (hcap _)
    rw [sum_const, card_univ, nsmul_eq_mul]
  | cons o σ ih =>
    have hc := h (l ++ [o]) (σ ++ r) (by simp)
    have ha := ih (l ++ [o]) (fun u v he => h u v (by simpa using he))
    rw [past_snoc] at hc ha
    rw [List.cons_append, future_cons, List.map_cons, List.sum_cons, Nat.cast_add,
      show basisChanges (o :: σ) = (changes o).card + basisChanges σ by simp [basisChanges],
      Nat.cast_add]
    have hb := reserve_step w hcap (past τ l) (future τ (σ ++ r)) (changes o) (τ o)
    linarith only [ha, hb, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (τ o))]

/-- Integral of any additive cut constraint. This counts the basis changes
inside the specified window only. Weights may be shifted by a constant,
allowing an affine upper bound on the contribution of an interval. -/
theorem basis_budget (τ : Op A → ℕ) (w : ℕ → ℝ) (hcap : ∀ t : ℕ, t * w t ≤ K)
    (l σ r : List (Op A))
    (h : ∀ u v, l ++ σ ++ r = u ++ v → D ≤ ∑ i, w (past τ u i + future τ v i)) :
    ((σ.map τ).sum : ℝ) * D ≤ (Fintype.card A + (basisChanges σ : ℝ)) * K := by
  let f := fun t => max 0 (w t)
  have hf (t : ℕ) : 0 ≤ f t := le_max_left _ _
  have hk (t : ℕ) : t * f t ≤ K := by
    dsimp [f]
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg t), mul_zero]
    exact max_le (by simpa using hcap 0) (hcap t)
  refine le_trans (le_add_of_nonneg_left ?_) (accumulate τ f hf hk l σ r ?_)
  · exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (hf _)
  exact fun u v he => (h u v he).trans (sum_le_sum fun _ _ => le_max_right _ _)

end AtomArray.Transport
