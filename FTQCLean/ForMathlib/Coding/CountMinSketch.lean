/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.LeftoverHash

/-!
# The Count–Min sketch

A frequency vector `f : X → ℝ≥0` over a large universe `X` is summarised by hashing `X` into a
small set `Y` of buckets with a seed `h` drawn from a 2-universal family
(`LeftoverHash.IsUniversal`): bucket `b` stores `∑_{hash h y = b} f y`, and the estimate of
`f x` is the content of `x`'s bucket, `est f h x = f x + err f h x`, where the overcount
`err f h x` collects the items colliding with `x`.

* `CountMinSketch.est_eq`: the estimate never undercounts.
* `CountMinSketch.sum_err_le`: on average over the seed the overcount is at most `‖f‖₁ / |Y|`.
* `CountMinSketch.card_bad_le` (Markov): the fraction of seeds with overcount `> t` is at most
  `‖f‖₁ / (t |Y|)`.
* `CountMinSketch.count_min`: with `d` independent rows (seeds `hs : Fin d → H`) and the
  minimum estimate, the overcount exceeds `t` for a fraction of at most `(‖f‖₁ / (t |Y|))^d`
  of the seed tuples — with `|Y| = ⌈e/ε⌉`, `t = ε ‖f‖₁` and `d = ⌈ln(1/δ)⌉`, the error is
  `ε ‖f‖₁` with probability `1 - δ`.

Instances: the random `𝔽₂`-linear maps `LeftoverHash.linHash` (`CountMinSketch.count_min_linear`).

## References

* G. Cormode and S. Muthukrishnan, *An improved data stream summary: the count-min sketch and
  its applications*, J. Algorithms 55 (2005).
-/

open Finset LeftoverHash

namespace CountMinSketch

variable {H X Y : Type*} [Fintype H] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  (hash : H → X → Y) (f : X → ℝ)

/-- The content of `x`'s bucket. -/
def est (h : H) (x : X) : ℝ := ∑ y ∈ univ.filter (fun y => hash h y = hash h x), f y

/-- The overcount: the frequencies of the items colliding with `x`. -/
def err (h : H) (x : X) : ℝ := ∑ y, if y ≠ x ∧ hash h y = hash h x then f y else 0

omit [Fintype H] [Fintype Y] in
theorem est_eq (h : H) (x : X) : est hash f h x = f x + err hash f h x := by
  rw [est, err, sum_filter, ← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_univ x)]
  simp only [ite_true, ne_eq, not_true_eq_false, false_and, ite_false, zero_add]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  simp [ne_of_mem_erase hy]

omit [Fintype H] [Fintype Y] in
theorem err_nonneg (hf : ∀ x, 0 ≤ f x) (h : H) (x : X) : 0 ≤ err hash f h x :=
  sum_nonneg fun y _ => by split_ifs <;> simp [hf]

omit [Fintype H] [Fintype Y] [DecidableEq X] in
/-- The estimate never undercounts. -/
theorem le_est (hf : ∀ x, 0 ≤ f x) (h : H) (x : X) : f x ≤ est hash f h x := by
  classical
  rw [est_eq]; linarith [err_nonneg hash f hf h x]

/-- **Expected overcount.** `E_h[err] ≤ ‖f‖₁ / |Y|`. -/
theorem sum_err_le (hu : IsUniversal hash) (hf : ∀ x, 0 ≤ f x) (x : X) :
    ∑ h, err hash f h x ≤ Fintype.card H * (∑ y, f y) / Fintype.card Y := by
  rcases isEmpty_or_nonempty H with hH | hH
  · simp
  have hHpos : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have : Nonempty Y := ⟨hash (Classical.arbitrary H) x⟩
  have hYpos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  unfold err
  rw [sum_comm]
  have key : ∀ y, ∑ h, (if y ≠ x ∧ hash h y = hash h x then f y else 0) ≤
      Fintype.card H * f y / Fintype.card Y := by
    intro y
    by_cases hyx : y = x
    · subst hyx
      simp only [ne_eq, not_true_eq_false, false_and, ite_false, sum_const_zero]
      exact div_nonneg (mul_nonneg hHpos.le (hf y)) (Nat.cast_nonneg _)
    · simp only [ne_eq, hyx, not_false_eq_true, true_and]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have := hu y x hyx
      unfold collide at this
      rw [div_le_div_iff₀ hHpos hYpos] at this
      rw [le_div_iff₀ hYpos]
      nlinarith [hf y]
  calc ∑ y, ∑ h, (if y ≠ x ∧ hash h y = hash h x then f y else 0)
      ≤ ∑ y, Fintype.card H * f y / Fintype.card Y := sum_le_sum fun y _ => key y
    _ = Fintype.card H * (∑ y, f y) / Fintype.card Y := by rw [← sum_div, ← mul_sum]

/-- Seeds on which the overcount exceeds `t`. -/
noncomputable def bad (t : ℝ) (x : X) : Finset H := univ.filter fun h => t < err hash f h x

/-- **Markov's inequality.** At most a `‖f‖₁ / (t |Y|)` fraction of seeds overcount by more than
`t`. -/
theorem card_bad_le (hu : IsUniversal hash) (hf : ∀ x, 0 ≤ f x) (t : ℝ) (x : X) :
    (#(bad hash f t x) : ℝ) * t * Fintype.card Y ≤ Fintype.card H * ∑ y, f y := by
  have h1 : (#(bad hash f t x) : ℝ) * t ≤ ∑ h, err hash f h x := by
    calc (#(bad hash f t x) : ℝ) * t = ∑ h ∈ bad hash f t x, t := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ bad hash f t x, err hash f h x :=
          sum_le_sum fun h hh => (mem_filter.1 hh).2.le
      _ ≤ ∑ h, err hash f h x :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun h _ _ => err_nonneg hash f hf h x
  have h2 := sum_err_le hash f hu hf x
  rcases isEmpty_or_nonempty Y with hY | hY
  · simpa using mul_nonneg (Nat.cast_nonneg (Fintype.card H)) (sum_nonneg fun y _ => hf y)
  have hYpos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hYpos] at h2
  nlinarith

/-- **Count–Min.** With `d` independent rows, the minimum estimate overcounts by more than `t`
only if every row does, which happens for at most a `(‖f‖₁ / (t |Y|))^d` fraction of the seed
tuples. -/
theorem count_min (hu : IsUniversal hash) (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) (x : X)
    (d : ℕ) :
    (#(univ.filter fun hs : Fin d → H => ∀ i, t < err hash f (hs i) x) : ℝ) *
      (t * Fintype.card Y) ^ d ≤ (Fintype.card H * ∑ y, f y) ^ d := by
  have hset : (univ.filter fun hs : Fin d → H => ∀ i, t < err hash f (hs i) x) =
      Fintype.piFinset fun _ => bad hash f t x := by
    ext hs
    simp [bad]
  rw [hset, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow,
    ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  have := card_bad_le hash f hu hf t x
  linarith

/-- Count–Min with random `𝔽₂`-linear hashing of `{0,1}^n` into `{0,1}^m`. -/
theorem count_min_linear {m n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (hf : ∀ x, 0 ≤ f x) {t : ℝ}
    (ht : 0 < t) (x : Fin n → ZMod 2) (d : ℕ) :
    (#(univ.filter fun hs : Fin d → (Fin m → Fin n → ZMod 2) =>
        ∀ i, t < err (linHash m n) f (hs i) x) : ℝ) * (t * 2 ^ m) ^ d ≤
      (2 ^ (n * m) * ∑ y, f y) ^ d := by
  have := count_min (linHash m n) f (linear_isUniversal m n) hf ht x d
  simpa [Fintype.card_fun, ZMod.card, pow_mul] using this

end CountMinSketch
