/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Flatten
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# The distinct-parsing lemma behind Lempel–Ziv

LZ78 parses a binary string into **distinct** phrases. Its universality rests on a counting
lemma: distinct phrases cannot all be short.

* `LempelZiv.code`: the injection `w ↦ 1w` (read in binary) of binary words into `ℕ`, with
  `code w < 2 ^ (|w| + 1)`;
* `LempelZiv.card_short_le`: a set of distinct words has at most `2 ^ (j + 1) - 1` members of
  length `≤ j`;
* `LempelZiv.sum_length_ge`: `c` distinct words have total length `≥ k c + k + 2 - 2 ^ (k+1)`
  for every `k` (layer-cake counting);
* `LempelZiv.distinct_parsing`: if a string of length `n` is the concatenation of `c` distinct
  phrases then `c (log₂ c - 2) ≤ n`, i.e. `c = O(n / log n)`.

## References

* J. Ziv, A. Lempel, *Compression of individual sequences via variable-rate coding*, IEEE
  Trans. Inf. Theory 24 (1978).
* T. M. Cover, J. A. Thomas, *Elements of Information Theory*, Lemma 13.5.3.
-/

open Finset

namespace LempelZiv

/-- Binary words, encoded injectively as numbers with a leading `1` bit. -/
def code : List Bool → ℕ
  | [] => 1
  | b :: w => 2 * code w + (if b then 1 else 0)

theorem one_le_code (w : List Bool) : 1 ≤ code w := by
  induction w with
  | nil => simp [code]
  | cons b w ih => simp only [code]; split_ifs <;> omega

theorem code_lt (w : List Bool) : code w < 2 ^ (w.length + 1) := by
  induction w with
  | nil => simp [code]
  | cons b w ih => simp only [code, List.length_cons, pow_succ]; split_ifs <;> omega

theorem code_injective : Function.Injective code := by
  intro u
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons b v => have := one_le_code v; simp only [code] at h; split_ifs at h <;> omega
  | cons a u ih =>
    intro v h
    cases v with
    | nil => have := one_le_code u; simp only [code] at h; split_ifs at h <;> omega
    | cons b v =>
      simp only [code] at h
      have hab : a = b := by
        cases a <;> cases b <;> first | rfl | (simp at h; omega)
      subst hab
      have : code u = code v := by
        cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
      rw [ih this]

/-- **Few short words**: at most `2 ^ (j + 1) - 1` distinct words have length `≤ j`. -/
theorem card_short_le (S : Finset (List Bool)) (j : ℕ) :
    (S.filter fun w => w.length ≤ j).card ≤ 2 ^ (j + 1) - 1 := by
  have h : (S.filter fun w => w.length ≤ j).card ≤ (Icc 1 (2 ^ (j + 1) - 1)).card := by
    refine card_le_card_of_injOn code (fun w hw => ?_) code_injective.injOn
    have hw := (mem_filter.mp hw).2
    have h1 := code_lt w
    have h2 : 2 ^ (w.length + 1) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right Nat.two_pos (by omega)
    simp only [mem_coe, mem_Icc]
    exact ⟨one_le_code w, by omega⟩
  rw [Nat.card_Icc] at h
  omega

/-- **Layer cake**: `∑_w |w| ≥ ∑_{j<k} #{w : |w| > j}`. -/
theorem sum_length_ge_layers (S : Finset (List Bool)) (k : ℕ) :
    ∑ j ∈ range k, (S.filter fun w => j < w.length).card ≤ ∑ w ∈ S, w.length := by
  calc ∑ j ∈ range k, (S.filter fun w => j < w.length).card
      = ∑ w ∈ S, ((range k).filter fun j => j < w.length).card := by
        simp only [card_eq_sum_ones, sum_filter]
        exact sum_comm
    _ ≤ ∑ w ∈ S, w.length := sum_le_sum fun w _ => by
        calc ((range k).filter fun j => j < w.length).card ≤ (range w.length).card :=
              card_le_card fun j hj => by simp only [mem_filter] at hj; simp [hj.2]
          _ = w.length := card_range _

theorem sum_pow_two (k : ℕ) : ∑ j ∈ range k, (2 ^ (j + 1) - 1) + k + 2 = 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    rw [pow_succ 2 (k + 1)]
    omega

/-- **Total length of distinct words**: `k c + k + 2 ≤ ∑ |w| + 2 ^ (k + 1)`. -/
theorem sum_length_ge (S : Finset (List Bool)) (k : ℕ) :
    k * S.card + k + 2 ≤ ∑ w ∈ S, w.length + 2 ^ (k + 1) := by
  have h1 := sum_length_ge_layers S k
  have h2 : ∀ j, S.card ≤ (S.filter fun w => j < w.length).card + (2 ^ (j + 1) - 1) :=
    fun j => by
      have := card_short_le S j
      have e := card_filter_add_card_filter_not (s := S) (fun w => j < w.length)
      have : (S.filter fun w => ¬ j < w.length) = S.filter fun w => w.length ≤ j := by
        congr 1; ext w; omega
      rw [this] at e
      omega
  have h3 : k * S.card ≤ ∑ j ∈ range k, (S.filter fun w => j < w.length).card +
      ∑ j ∈ range k, (2 ^ (j + 1) - 1) := by
    rw [← sum_add_distrib]
    calc k * S.card = ∑ _j ∈ range k, S.card := by
          rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
      _ ≤ _ := sum_le_sum fun j _ => h2 j
  have h4 := sum_pow_two k
  omega

/-- **Distinct parsing lemma**: if a string of length `n` is the concatenation of `c` distinct
phrases, then `c (⌊log₂ c⌋ - 2) ≤ n`. -/
theorem distinct_parsing (ws : List (List Bool)) (hd : ws.Nodup) :
    ws.length * (Nat.log 2 ws.length - 2) ≤ ws.flatten.length := by
  set c := ws.length
  have hsum : ∑ w ∈ ws.toFinset, w.length = ws.flatten.length := by
    rw [List.sum_toFinset _ hd, List.length_flatten]
  have hcard : ws.toFinset.card = c := List.toFinset_card_of_nodup hd
  by_cases hc : Nat.log 2 c < 2
  · have : Nat.log 2 c - 2 = 0 := by omega
    rw [this, mul_zero]; exact Nat.zero_le _
  · set k := Nat.log 2 c - 1
    have hk : 2 ^ (k + 1) ≤ c := by
      have := Nat.pow_log_le_self 2 (show c ≠ 0 by
        intro h0; rw [h0] at hc; simp at hc)
      rwa [show k + 1 = Nat.log 2 c by omega]
    have := sum_length_ge ws.toFinset k
    rw [hcard, hsum] at this
    have e : c * (Nat.log 2 c - 2) + c = k * c := by
      rw [show k = Nat.log 2 c - 2 + 1 by omega]; ring
    omega

end LempelZiv
