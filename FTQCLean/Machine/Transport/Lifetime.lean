/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CutClocks

/-!
# Integrating a coherence constraint over a schedule

Every site contributes one interval at the start, and one more at
each specified event. An interval of length `t` and contribution
`w t` per unit time can supply at most `sup_t t * w t` in total.
A potential proof counts intervals intersecting an arbitrary window,
including those that cross its endpoints.
-/

open Finset

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {D K : ℝ}

/-- Number of specified (layer, atom) events. -/
def countEvents (B : Op A → Finset A) (σ : List (Op A)) : ℕ := (σ.map fun o => (B o).card).sum

private noncomputable def reserve (w : ℕ → ℝ) (u v : A → ℕ) : ℝ :=
  ∑ i, (u i : ℝ) * w (u i + v i)

private theorem reserve_step
    (w : ℕ → ℝ) (hcap : ∀ t : ℕ, t * w t ≤ K)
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

private theorem accumulate (B : Op A → Finset A) (τ : Op A → ℕ)
    (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hcap : ∀ t : ℕ, t * w t ≤ K)
    (l σ r : List (Op A))
    (h : ∀ u v, l ++ σ ++ r = u ++ v → D ≤ ∑ i, w (elapsed B τ u i + remaining B τ v i)) :
    reserve w (elapsed B τ l) (remaining B τ (σ ++ r)) + ((σ.map τ).sum : ℝ) * D ≤
      (Fintype.card A + (countEvents B σ : ℝ)) * K := by
  induction σ generalizing l with
  | nil =>
    simp only [countEvents, List.map_nil, List.sum_nil, Nat.cast_zero, zero_mul, add_zero]
    refine (sum_le_sum (g := fun _ => K) (fun i _ => ?_)).trans_eq ?_
    · exact le_trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_add_right _ _)) (hw _)) (hcap _)
    rw [sum_const, card_univ, nsmul_eq_mul]
  | cons o σ ih =>
    have hc := h (l ++ [o]) (σ ++ r) (by simp)
    have ha := ih (l ++ [o]) (fun u v he => h u v (by simpa using he))
    rw [elapsed_snoc] at hc ha
    rw [List.cons_append, remaining_cons, List.map_cons, List.sum_cons, Nat.cast_add,
      show countEvents B (o :: σ) = (B o).card + countEvents B σ by simp [countEvents],
      Nat.cast_add]
    have hb := reserve_step w hcap (elapsed B τ l) (remaining B τ (σ ++ r)) (B o) (τ o)
    linarith only [ha, hb, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (τ o))]

/-- Integral of any additive cut constraint. This counts the site events
inside the specified window only. Weights may be shifted by a constant,
allowing an affine upper bound on the contribution of an interval. -/
theorem event_budget (B : Op A → Finset A) (τ : Op A → ℕ) (w : ℕ → ℝ) (hcap : ∀ t : ℕ, t * w t ≤ K)
    (l σ r : List (Op A))
    (h : ∀ u v, l ++ σ ++ r = u ++ v → D ≤ ∑ i, w (elapsed B τ u i + remaining B τ v i)) :
    ((σ.map τ).sum : ℝ) * D ≤ (Fintype.card A + (countEvents B σ : ℝ)) * K := by
  let f := fun t => max 0 (w t)
  have hf (t : ℕ) : 0 ≤ f t := le_max_left _ _
  have hk (t : ℕ) : t * f t ≤ K := by
    dsimp [f]
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg t), mul_zero]
    exact max_le (by simpa using hcap 0) (hcap t)
  refine le_trans (le_add_of_nonneg_left ?_) (accumulate B τ f hf hk l σ r ?_)
  · exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (hf _)
  exact fun u v he => (h u v he).trans (sum_le_sum fun _ _ => le_max_right _ _)

/-- Integrated bound in units of the physical coherence time. The
function `w` and its affine upper bound need only hold on nonnegative
normalized durations. This works for either basis changes or couplings. -/
theorem event_time (B : Op A → Finset A) (τ : Op A → ℕ) {T₂ b : ℝ}
    (hT : 0 < T₂) (w : ℝ → ℝ) (l σ r : List (Op A))
    (hcap : ∀ x : ℝ, 0 ≤ x → x * w x ≤ K + x * b)
    (hcut : ∀ u v, l ++ σ ++ r = u ++ v →
      D ≤ ∑ i, w ((elapsed B τ u i + remaining B τ v i : ℕ) / T₂)) :
    ((σ.map τ).sum : ℝ) * (D - Fintype.card A * b) ≤
      (Fintype.card A + (countEvents B σ : ℝ)) * (T₂ * K) := by
  refine event_budget B τ (fun t => w (t / T₂) - b) ?_ l σ r ?_
  · intro t
    have ht := mul_le_mul_of_nonneg_left (hcap (t / T₂) (by positivity)) hT.le
    have he : T₂ * (t / T₂) = t := mul_div_cancel₀ _ hT.ne'
    rw [mul_add, ← mul_assoc, he, ← mul_assoc, he] at ht
    linarith only [ht]
  intro u v he
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  exact sub_le_sub (hcut u v he) le_rfl

/-- Number of (layer, atom) pairs undergoing a basis change.
By `mem_changes`, these are the individual Hadamards on a legal array. -/
def basisChanges (σ : List (Op A)) : ℕ := countEvents changes σ

/-- Integral of any additive cut constraint. This counts the basis changes
inside the specified window only. Weights may be shifted by a constant,
allowing an affine upper bound on the contribution of an interval. -/
theorem basis_budget (τ : Op A → ℕ) (w : ℕ → ℝ) (hcap : ∀ t : ℕ, t * w t ≤ K)
    (l σ r : List (Op A))
    (h : ∀ u v, l ++ σ ++ r = u ++ v → D ≤ ∑ i, w (past τ u i + future τ v i)) :
    ((σ.map τ).sum : ℝ) * D ≤ (Fintype.card A + (basisChanges σ : ℝ)) * K :=
  event_budget changes τ w hcap l σ r h

end AtomArray.Transport
