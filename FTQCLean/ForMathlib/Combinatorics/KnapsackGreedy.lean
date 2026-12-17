/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The greedy ½-approximation for knapsack

Items `i : Fin n` have weights `w i > 0`, values `v i ≥ 0` and are sorted by nonincreasing
density `v i / w i`; the knapsack has capacity `W ≥ w i` for every item. Greedy packs items in
order until the first item `k` that does not fit.

* `KnapsackGreedy.frac_bound` (fractional relaxation): if the items before `k` fit but
  together with `k` they do not, every feasible set `S` has `v(S) ≤ v(items < k) + v k`.
* `KnapsackGreedy.knapsack_half`: hence the better of the greedy prefix and the single item `k`
  achieves at least half of the optimum.

**Proof of the bound.** With threshold density `d = v k / w k`, items `≤ k` have density
`≥ d` and items `> k` density `≤ d`. So the items of `S` beyond `k` are worth at most
`d · (W - w(S ∩ [0, k])) ≤ d · w([0, k] ∖ S) ≤ v([0, k] ∖ S)`.

## References

* G. B. Dantzig, *Discrete-variable extremum problems*, Oper. Res. 5 (1957).
* V. V. Vazirani, *Approximation Algorithms*, Springer (2001), §8.
-/

open Finset

namespace KnapsackGreedy

variable {n : ℕ} (w v : Fin n → ℝ)

/-- Items sorted by nonincreasing density `v / w`. -/
def Sorted : Prop := ∀ i j, i ≤ j → v j * w i ≤ v i * w j

/-- **Fractional relaxation bound.** -/
theorem frac_bound (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 ≤ v i) (hsort : Sorted w v) {W : ℝ} (k : Fin n)
    (hover : W ≤ ∑ i ∈ univ.filter (· ≤ k), w i) (S : Finset (Fin n))
    (hS : ∑ i ∈ S, w i ≤ W) :
    ∑ i ∈ S, v i ≤ ∑ i ∈ univ.filter (· < k), v i + v k := by
  set d := v k / w k
  have hwk := hw k
  set K := univ.filter (· ≤ k)
  -- densities around the threshold
  have hhi : ∀ i, i ≤ k → d * w i ≤ v i := by
    intro i hi
    have := hsort i k hi
    rw [div_mul_eq_mul_div, div_le_iff₀ hwk]; linarith
  have hlo : ∀ i, k < i → v i ≤ d * w i := by
    intro i hi
    have := hsort k i hi.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hwk]; linarith
  -- split `S` at `k`
  have hsplit_v := sum_filter_add_sum_filter_not S (· ≤ k) v
  have hsplit_w := sum_filter_add_sum_filter_not S (· ≤ k) w
  have hK_v := sum_filter_add_sum_filter_not K (· ∈ S) v
  have hK_w := sum_filter_add_sum_filter_not K (· ∈ S) w
  have hKS : K.filter (· ∈ S) = S.filter (· ≤ k) := by
    ext i; simp [K, and_comm]
  rw [hKS] at hK_v hK_w
  -- the items of `S` beyond `k`
  have h1 : ∑ i ∈ S.filter (¬ · ≤ k), v i ≤ d * ∑ i ∈ S.filter (¬ · ≤ k), w i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => hlo i (not_le.mp (mem_filter.1 hi).2)
  have h2 : d * ∑ i ∈ K.filter (· ∉ S), w i ≤ ∑ i ∈ K.filter (· ∉ S), v i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => hhi i (mem_filter.1 (mem_filter.1 hi).1).2
  have h3 : ∑ i ∈ S.filter (¬ · ≤ k), w i ≤ ∑ i ∈ K.filter (· ∉ S), w i := by linarith
  have hd0 : 0 ≤ d := div_nonneg (hv k) hwk.le
  have h4 := mul_le_mul_of_nonneg_left h3 hd0
  have hKsplit : ∑ i ∈ K, v i = ∑ i ∈ univ.filter (· < k), v i + v k := by
    have : K = insert k (univ.filter (· < k)) := by
      ext i; simp [K, le_iff_lt_or_eq, or_comm]
    rw [this, sum_insert (by simp), add_comm]
  linarith

/-- The greedy prefix. -/
def pre (k : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < k

/-- **Greedy knapsack is a ½-approximation.** Some feasible set (the greedy prefix or a single
item) is worth at least half of any feasible set. -/
theorem knapsack_half (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 ≤ v i) (hsort : Sorted w v) {W : ℝ}
    (hW : 0 ≤ W) (hfit : ∀ i, w i ≤ W) :
    ∃ A : Finset (Fin n), ∑ i ∈ A, w i ≤ W ∧
      ∀ S : Finset (Fin n), ∑ i ∈ S, w i ≤ W → ∑ i ∈ S, v i ≤ 2 * ∑ i ∈ A, v i := by
  classical
  by_cases hall : ∑ i, w i ≤ W
  · -- everything fits
    refine ⟨univ, hall, fun S _ => ?_⟩
    have := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => hv i
    have : 0 ≤ ∑ i, v i := sum_nonneg fun i _ => hv i
    linarith
  -- the first item that does not fit
  have hex : ∃ k, W < ∑ i ∈ pre (n := n) (k + 1), w i := by
    refine ⟨n, ?_⟩
    have : pre (n := n) (n + 1) = univ := by ext i; simp [pre]; omega
    rw [this]; linarith
  set k := Nat.find hex
  have hk : W < ∑ i ∈ pre (k + 1), w i := Nat.find_spec hex
  have hkpre : ∑ i ∈ pre k, w i ≤ W := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · have : pre (n := n) k = ∅ := by ext i; simp [pre, h0]
      rw [this, sum_empty]; exact hW
    · have := Nat.find_min hex (show k - 1 < k by omega)
      rw [Nat.sub_add_cancel hpos] at this
      exact not_lt.mp this
  have hkn : k < n := by
    by_contra hkn
    have : pre (n := n) k = univ := by ext i; simp [pre]; omega
    rw [this] at hkpre
    exact hall hkpre
  set k' : Fin n := ⟨k, hkn⟩
  have hpre1 : pre (k + 1) = univ.filter (· ≤ k') := by
    ext i; simp only [pre, k', Fin.le_def, mem_filter, mem_univ, true_and]; omega
  have hpre0 : pre k = univ.filter (· < k') := by
    ext i; simp [pre, k', Fin.lt_def]
  have hbound := frac_bound w v hw hv hsort (W := W) k' (by rw [← hpre1]; exact hk.le)
  rw [← hpre0] at hbound
  by_cases hcmp : v k' ≤ ∑ i ∈ pre k, v i
  · refine ⟨pre k, hkpre, fun S hS => ?_⟩
    have := hbound S hS; linarith
  · refine ⟨{k'}, by simpa using hfit k', fun S hS => ?_⟩
    have := hbound S hS
    rw [sum_singleton]; linarith

end KnapsackGreedy
