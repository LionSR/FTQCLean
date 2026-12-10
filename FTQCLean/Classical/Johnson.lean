/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Linear
import FTQCLean.Binary.F2
import Mathlib.Algebra.Order.Chebyshev
import FTQCLean.ForMathlib.Combinatorics.BinomialEntropy

/-!
# The Johnson bound

A binary code of length `n` and minimum distance `d` has few codewords in any Hamming ball of
radius `e` below the *Johnson radius*: if `2 e (n - e) < d n`, a ball of radius `e ≤ n / 2`
contains at most `d n / (d n - 2 e (n - e))` codewords (`Johnson.card_mul_le`). So every code is
list-decodable with lists of size at most `d n` up to the radius `(n / 2)(1 - √(1 - 2 d / n))`,
whatever its structure, which exceeds half the distance `d / 2`.

**Proof.** Let `L` be the codewords in the ball around `y` and `a t` the number of them that
differ from `y` at position `t`. Two binary words differ at `t` exactly when one of them agrees
with `y` there and the other does not, so the sum of the distances over ordered pairs of
codewords is `∑_t 2 a t (|L| - a t)` (`Johnson.sum_sum_hammingDist`). It is at least
`|L| (|L| - 1) d`. On the other side `∑_t a t ≤ |L| e`, and by Cauchy–Schwarz
`∑_t a t² ≥ (∑_t a t)² / n`; since `2 |L| S - 2 S² / n` increases for `S ≤ |L| n / 2`,

`|L| (|L| - 1) d ≤ 2 |L|² e - 2 |L|² e² / n`,

which rearranges to `|L| (d n - 2 e (n - e)) ≤ d n`.

The Johnson bound turns into the **Elias–Bassalygo** upper bound on the size of a code: the balls
of radius `e` around the codewords cover each word at most `d n / (d n - 2 e (n - e))` times,
so `|C| V(n, e) (d n - 2 e (n - e)) ≤ d n 2^n` (`Johnson.card_mul_hammingBallCard_le`), and with
the entropy estimate of the ball volume the rate of a code of relative distance `δ` is at most
`1 - H(J(δ)) + o(1)` (`Johnson.card_mul_exp_entropy_le`).

## References

* L. A. Bassalygo, *New upper bounds for error correcting codes*, Probl. Inf. Transm. 1, 32
  (1965).
* S. M. Johnson, *A new upper bound for error-correcting codes*, IRE Trans. Inf. Theory 8, 203
  (1962).
* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, §7.3.
-/

open Finset

namespace Johnson

variable {ι : Type*} [Fintype ι]

/-- Binary words differ at a position exactly when exactly one of them differs from a third. -/
theorem ne_iff_xor (a b c : F2) : a ≠ b ↔ ¬ (a ≠ c ↔ b ≠ c) := by
  revert a b c; decide

omit [Fintype ι] in
/-- The number of ordered pairs of `L` that differ at a position. -/
theorem card_pairs_ne (L : Finset (ι → F2)) (y : ι → F2) (t : ι) :
    #{p ∈ L ×ˢ L | p.1 t ≠ p.2 t} =
      2 * (#{c ∈ L | c t ≠ y t} * #{c ∈ L | ¬ c t ≠ y t}) := by
  classical
  set A := ({c ∈ L | c t ≠ y t} : Finset _)
  set B := ({c ∈ L | ¬ c t ≠ y t} : Finset _)
  have hsplit : ({p ∈ L ×ˢ L | p.1 t ≠ p.2 t} : Finset _) = A ×ˢ B ∪ B ×ˢ A := by
    ext ⟨c, c'⟩
    simp only [mem_filter, mem_product, mem_union, A, B, ne_iff_xor (c t) (c' t) (y t)]
    tauto
  have hdisj : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    rw [disjoint_left]
    rintro ⟨c, c'⟩ h1 h2
    simp only [mem_product, mem_filter, A, B] at h1 h2
    exact h2.1.2 h1.1.2
  rw [hsplit, card_union_of_disjoint hdisj, card_product, card_product]
  ring

/-- **The sum of pairwise distances** is `∑_t 2 a t (|L| - a t)`. -/
theorem sum_sum_hammingDist (L : Finset (ι → F2)) (y : ι → F2) :
    ∑ c ∈ L, ∑ c' ∈ L, hammingDist c c' =
      ∑ t, 2 * (#{c ∈ L | c t ≠ y t} * #{c ∈ L | ¬ c t ≠ y t}) := by
  calc ∑ c ∈ L, ∑ c' ∈ L, hammingDist c c' = ∑ p ∈ L ×ˢ L, hammingDist p.1 p.2 :=
        (sum_product L L fun p => hammingDist p.1 p.2).symm
    _ = ∑ p ∈ L ×ˢ L, ∑ t, if p.1 t ≠ p.2 t then 1 else 0 := by
        simp only [hammingDist, card_filter]
    _ = ∑ t, ∑ p ∈ L ×ˢ L, if p.1 t ≠ p.2 t then 1 else 0 := sum_comm
    _ = ∑ t, #{p ∈ L ×ˢ L | p.1 t ≠ p.2 t} := by simp only [card_filter]
    _ = _ := sum_congr rfl fun t _ => card_pairs_ne L y t

/-- The disagreements with `y`, counted by position, add up to the distances to `y`. -/
theorem sum_card_ne (L : Finset (ι → F2)) (y : ι → F2) :
    ∑ t, #{c ∈ L | c t ≠ y t} = ∑ c ∈ L, hammingDist c y := by
  simp only [hammingDist, card_filter]
  exact sum_comm

/-- **The Johnson bound.** If the codewords of `L` are pairwise at distance at least `d` and all
lie within distance `e ≤ n / 2` of `y`, then `|L| (d n - 2 e (n - e)) ≤ d n`. -/
theorem card_mul_le (L : Finset (ι → F2)) (y : ι → F2) {e d : ℕ}
    (hd : ∀ c ∈ L, ∀ c' ∈ L, c ≠ c' → d ≤ hammingDist c c')
    (he : ∀ c ∈ L, hammingDist c y ≤ e) (he2 : 2 * e ≤ Fintype.card ι) :
    (#L : ℝ) * (d * Fintype.card ι - 2 * e * (Fintype.card ι - e)) ≤ d * Fintype.card ι := by
  classical
  set n := Fintype.card ι
  set a : ι → ℕ := fun t => #{c ∈ L | c t ≠ y t}
  have hab : ∀ t, #{c ∈ L | ¬ c t ≠ y t} = #L - a t := fun t => by
    have := card_filter_add_card_filter_not (s := L) (fun c => c t ≠ y t)
    simp only [a]; omega
  have hale : ∀ t, a t ≤ #L := fun t => card_filter_le _ _
  -- lower bound on the pair sum
  have hlow : #L * ((#L - 1) * d) ≤ ∑ c ∈ L, ∑ c' ∈ L, hammingDist c c' := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun c hc => ?_
    calc (#L - 1) * d = ∑ _c' ∈ L.erase c, d := by
          rw [sum_const, card_erase_of_mem hc, smul_eq_mul]
      _ ≤ ∑ c' ∈ L.erase c, hammingDist c c' :=
          sum_le_sum fun c' hc' => hd c hc c' (mem_of_mem_erase hc') (ne_of_mem_erase hc').symm
      _ ≤ ∑ c' ∈ L, hammingDist c c' := sum_le_sum_of_subset (erase_subset _ _)
  rw [sum_sum_hammingDist L y] at hlow
  -- the sum of the `a t`
  have hS : ∑ t, a t ≤ #L * e := by
    rw [sum_card_ne]
    calc ∑ c ∈ L, hammingDist c y ≤ ∑ _c ∈ L, e := sum_le_sum he
      _ = #L * e := by rw [sum_const, smul_eq_mul]
  -- pass to the reals
  set l : ℝ := (#L : ℝ)
  set S : ℝ := ∑ t, (a t : ℝ)
  set Q : ℝ := ∑ t, (a t : ℝ) ^ 2
  have hlow' : l * ((l - 1) * d) ≤ 2 * l * S - 2 * Q := by
    have h1 : ((#L * ((#L - 1) * d) : ℕ) : ℝ) ≤
        ((∑ t, 2 * (a t * #{c ∈ L | ¬ c t ≠ y t}) : ℕ) : ℝ) := by exact_mod_cast hlow
    simp only [hab] at h1
    push_cast at h1
    rcases Nat.eq_zero_or_pos #L with h0 | hpos
    · simp only [l, S, Q, h0, Nat.cast_zero, zero_mul]
      have : ∀ t, a t = 0 := fun t => by have := hale t; omega
      simp [this]
    · rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
      have h2 : ∑ t, (2 : ℝ) * ((a t : ℝ) * ((#L : ℝ) - (a t : ℝ))) = 2 * l * S - 2 * Q := by
        simp only [S, Q, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun t _ => by ring
      have h3 : ∀ t, (((#L - a t : ℕ)) : ℝ) = (#L : ℝ) - a t := fun t => by
        rw [Nat.cast_sub (hale t)]
      simp only [h3] at h1
      rw [h2] at h1
      exact h1
  have hS' : S ≤ l * e := by
    have : ((∑ t, a t : ℕ) : ℝ) ≤ ((#L * e : ℕ) : ℝ) := by exact_mod_cast hS
    push_cast at this; exact this
  have hS0 : 0 ≤ S := sum_nonneg fun t _ => by positivity
  have hCS : S ^ 2 ≤ n * Q := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun t => (a t : ℝ))
    simpa [card_univ] using this
  have hn : (2 * e : ℝ) ≤ n := by exact_mod_cast he2
  have hl0 : 0 ≤ l := by positivity
  have he0 : (0 : ℝ) ≤ e := by positivity
  -- combine
  have key : l * ((l - 1) * d) * n ≤ 2 * l * l * e * (n - e) := by
    have h1 : l * ((l - 1) * d) * n ≤ 2 * l * S * n - 2 * S ^ 2 := by nlinarith
    have h2 : 2 * l * S * n - 2 * S ^ 2 ≤ 2 * l * (l * e) * n - 2 * (l * e) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hS') (by nlinarith : (0 : ℝ) ≤ l * n - l * e - S)]
    nlinarith
  rcases eq_or_lt_of_le hl0 with h | hpos
  · rw [← h]; simp only [zero_mul, ge_iff_le]; positivity
  · have : (l - 1) * d * n ≤ 2 * l * e * (n - e) := by
      have := key
      have e1 : l * ((l - 1) * d) * n = l * ((l - 1) * d * n) := by ring
      have e2 : 2 * l * l * e * (n - e) = l * (2 * l * e * (n - e)) := by ring
      rw [e1, e2] at this
      exact le_of_mul_le_mul_left this hpos
    nlinarith

/-! ### The Elias–Bassalygo bound -/

/-- **The Elias–Bassalygo bound.** A binary code `C` of length `n` and minimum distance `d`
satisfies `|C| V(n, e) (d n - 2 e (n - e)) ≤ d n 2^n` for every `e ≤ n / 2`, where `V(n, e)` is
the volume of the Hamming ball of radius `e`: the balls of radius `e` around the codewords cover
every word at most `d n / (d n - 2 e (n - e))` times, by the Johnson bound. -/
theorem card_mul_hammingBallCard_le (C : Finset (ι → F2)) {e d : ℕ}
    (hd : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → d ≤ hammingDist c c') (he2 : 2 * e ≤ Fintype.card ι) :
    (#C : ℝ) * hammingBallCard 2 (Fintype.card ι) e *
        (d * Fintype.card ι - 2 * e * (Fintype.card ι - e)) ≤
      d * Fintype.card ι * 2 ^ Fintype.card ι := by
  classical
  have hcount : ∑ y : ι → F2, #{c ∈ C | hammingDist c y ≤ e} =
      #C * hammingBallCard 2 (Fintype.card ι) e := by
    simp only [card_filter]
    rw [sum_comm]
    calc ∑ c ∈ C, ∑ y : ι → F2, (if hammingDist c y ≤ e then 1 else 0)
        = ∑ _c ∈ C, hammingBallCard 2 (Fintype.card ι) e := by
          refine sum_congr rfl fun c _ => ?_
          rw [← card_filter, card_hammingDist_le c e, ZMod.card]
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hJ : ∀ y : ι → F2, (#{c ∈ C | hammingDist c y ≤ e} : ℝ) *
      (d * Fintype.card ι - 2 * e * (Fintype.card ι - e)) ≤ d * Fintype.card ι := fun y =>
    card_mul_le _ y (fun c hc c' hc' h => hd c (mem_filter.1 hc).1 c' (mem_filter.1 hc').1 h)
      (fun c hc => (mem_filter.1 hc).2) he2
  have hsum := sum_le_sum fun y (_ : y ∈ (univ : Finset (ι → F2))) => hJ y
  rw [← sum_mul, sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul] at hsum
  have hcount' : (∑ y : ι → F2, (#{c ∈ C | hammingDist c y ≤ e} : ℝ)) =
      (#C : ℝ) * hammingBallCard 2 (Fintype.card ι) e := by exact_mod_cast hcount
  rw [hcount'] at hsum
  calc (#C : ℝ) * hammingBallCard 2 (Fintype.card ι) e *
        (d * Fintype.card ι - 2 * e * (Fintype.card ι - e)) ≤ ((2 ^ Fintype.card ι : ℕ) : ℝ) *
          ((d : ℝ) * Fintype.card ι) := hsum
    _ = _ := by push_cast; ring

/-- **The Elias–Bassalygo bound with entropy**:
`|C| exp(n H(e / n)) (d n - 2 e (n - e)) ≤ (n + 1) d n 2^n` for `e ≤ n / 2`, so the rate of a
binary code of relative distance `δ` is at most `1 - H(J(δ)) + o(1)`, with
`J(δ) = (1 - √(1 - 2 δ)) / 2` the Johnson radius. -/
theorem card_mul_exp_entropy_le (C : Finset (ι → F2)) {e d : ℕ}
    (hd : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → d ≤ hammingDist c c') (he2 : 2 * e ≤ Fintype.card ι)
    (hden : 2 * e * (Fintype.card ι - e) ≤ d * Fintype.card ι) :
    (#C : ℝ) * Real.exp (Fintype.card ι * Real.qaryEntropy 2 (e / Fintype.card ι)) *
        (d * Fintype.card ι - 2 * e * (Fintype.card ι - e)) ≤
      (Fintype.card ι + 1) * (d * Fintype.card ι * 2 ^ Fintype.card ι) := by
  have h1 := card_mul_hammingBallCard_le C hd he2
  have h2 := exp_qaryEntropy_le_succ_mul_hammingBallCard (q := 2) (n := Fintype.card ι) (t := e)
    le_rfl (by omega)
  have hden' : (0 : ℝ) ≤ d * Fintype.card ι - 2 * e * (Fintype.card ι - e) := by
    have : ((2 * e * (Fintype.card ι - e) : ℕ) : ℝ) ≤ ((d * Fintype.card ι : ℕ) : ℝ) := by
      exact_mod_cast hden
    push_cast [Nat.cast_sub (by omega : e ≤ Fintype.card ι)] at this
    linarith
  have hC : (0 : ℝ) ≤ #C := by positivity
  calc (#C : ℝ) * Real.exp (Fintype.card ι * Real.qaryEntropy 2 (e / Fintype.card ι)) *
        (d * Fintype.card ι - 2 * e * (Fintype.card ι - e))
      ≤ (#C : ℝ) * ((Fintype.card ι + 1) * hammingBallCard 2 (Fintype.card ι) e) *
        (d * Fintype.card ι - 2 * e * (Fintype.card ι - e)) := by
        gcongr
    _ = (Fintype.card ι + 1) * ((#C : ℝ) * hammingBallCard 2 (Fintype.card ι) e *
        (d * Fintype.card ι - 2 * e * (Fintype.card ι - e))) := by ring
    _ ≤ _ := by gcongr

end Johnson
