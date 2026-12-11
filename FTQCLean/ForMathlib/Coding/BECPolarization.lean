/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib

/-!
# Polarization of the binary erasure channel

Arıkan's polar transform turns `2ⁿ` copies of the binary erasure channel `BEC(ε)` into `2ⁿ`
synthetic erasure channels.  Their erasure probabilities obey the recursion

  `z ↦ 2z - z²`  (the "minus" channel, even index),   `z ↦ z²`  (the "plus" channel, odd index),

started at `z = ε`; this is `PolarBEC.zf ε n i` for `i < 2ⁿ`.  This file proves that these
numbers polarize fast enough to achieve capacity.

**Theorem** (`PolarBEC.exists_good`).  For `R < 1 - ε` and `η > 0`, for all large `n` there is
a set `A` of at least `R 2ⁿ` indices with `∑_{i ∈ A} z_i ≤ η`.

*Proof.*
1. *Martingale* (`sum_zf`): `(2z - z²) + z² = 2z`, so the average of the `z_i` is `ε`.
2. *Potential* (`pot_step`, `sum_pot_zf`): with `g(z) = √(z(1-z))` one has
   `g(2z - z²) + g(z²) ≤ √3 g(z)`, so `∑ g(z_i) ≤ (√3)ⁿ`: all but an exponentially small
   fraction of the `z_i` lie within `δ` of `0` or `1`, and at most a fraction `ε / (1-δ)` near
   `1` (`card_high_le`).
3. *Fast phase* (`zf_le_pow`): starting from `z ≤ 2^{-L}`, a minus step at most doubles `z` and
   a plus step squares it, so after `m ≤ L` steps containing `k` plus steps,
   `z ≤ 2^{-(L - m) 2ᵏ}`.
4. *Few plus steps are rare* (`card_low_pc`): `∑_b x^{#ones(b)} = (1 + x)^m`.
Run the first phase for `n - m ≥ 10 m` steps with `δ = 4^{-m}` and the second for `m` steps.

## References

* E. Arıkan, *Channel polarization*, IEEE Trans. Inform. Theory 55 (2009).
* E. Arıkan and E. Telatar, *On the rate of channel polarization*, ISIT 2009.
-/

open Finset Real Filter Topology

namespace PolarBEC

/-- `zf z₀ n i`: erasure probability of the `i`-th synthetic channel after `n` polarization
steps, starting from erasure probability `z₀`.  The lowest bit of `i` is the last step. -/
noncomputable def zf (z₀ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => z₀
  | n + 1, i =>
    if i % 2 = 1 then zf z₀ n (i / 2) ^ 2 else 2 * zf z₀ n (i / 2) - zf z₀ n (i / 2) ^ 2

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ i ∈ range (2 * N), f i = ∑ j ∈ range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

theorem sum_range_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (p q : ℕ) :
    ∑ i ∈ range (p * q), f i = ∑ a ∈ range p, ∑ b ∈ range q, f (a * q + b) := by
  induction p with
  | zero => simp
  | succ p ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem zf_even (z₀ : ℝ) (n j : ℕ) :
    zf z₀ (n + 1) (2 * j) = 2 * zf z₀ n j - zf z₀ n j ^ 2 := by
  simp only [zf, show ¬ (2 * j % 2 = 1) by omega, show 2 * j / 2 = j by omega, ↓reduceIte]

theorem zf_odd (z₀ : ℝ) (n j : ℕ) : zf z₀ (n + 1) (2 * j + 1) = zf z₀ n j ^ 2 := by
  simp only [zf, show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega,
    ↓reduceIte]

theorem zf_mem {z₀ : ℝ} (h0 : 0 ≤ z₀) (h1 : z₀ ≤ 1) (n i : ℕ) :
    0 ≤ zf z₀ n i ∧ zf z₀ n i ≤ 1 := by
  induction n generalizing i with
  | zero => exact ⟨h0, h1⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (i / 2)
    simp only [zf]
    split_ifs
    · exact ⟨by positivity, by nlinarith⟩
    · constructor <;> nlinarith

/-- The erasure probabilities form a martingale: their average is `z₀`. -/
theorem sum_zf (z₀ : ℝ) (n : ℕ) : ∑ i ∈ range (2 ^ n), zf z₀ n i = 2 ^ n * z₀ := by
  induction n with
  | zero => simp [zf]
  | succ n ih =>
    rw [pow_succ' (2 : ℕ), sum_range_two_mul]
    simp only [zf_even, zf_odd, sub_add_cancel]
    rw [← mul_sum, ih, pow_succ']
    ring

/-- The potential `√(z (1 - z))`. -/
noncomputable def pot (z : ℝ) : ℝ := √(z * (1 - z))

theorem pot_step {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    pot (2 * z - z ^ 2) + pot (z ^ 2) ≤ √3 * pot z := by
  have ht : 0 ≤ z * (1 - z) := by nlinarith
  have e1 : (2 * z - z ^ 2) * (1 - (2 * z - z ^ 2)) = z * (1 - z) * ((2 - z) * (1 - z)) := by
    ring
  have e2 : z ^ 2 * (1 - z ^ 2) = z * (1 - z) * (z * (1 + z)) := by ring
  unfold pot
  rw [e1, e2, sqrt_mul ht, sqrt_mul ht]
  have ha : 0 ≤ √(z * (1 + z)) := sqrt_nonneg _
  have hb : 0 ≤ √((2 - z) * (1 - z)) := sqrt_nonneg _
  have ha2 : √(z * (1 + z)) ^ 2 = z * (1 + z) := sq_sqrt (by nlinarith)
  have hb2 : √((2 - z) * (1 - z)) ^ 2 = (2 - z) * (1 - z) := sq_sqrt (by nlinarith)
  set a := √(z * (1 + z))
  set b := √((2 - z) * (1 - z))
  have hab : 2 * (a * b) ≤ 1 + 2 * (z * (1 - z)) := by
    have hsq : (2 * (a * b)) ^ 2 ≤ (1 + 2 * (z * (1 - z))) ^ 2 := by
      have : (2 * (a * b)) ^ 2 = 4 * (a ^ 2 * b ^ 2) := by ring
      rw [this, ha2, hb2]
      nlinarith [sq_nonneg (1 - 2 * z)]
    nlinarith [mul_nonneg ha hb]
  have hsum : a + b ≤ √3 := by
    rw [show a + b = √((a + b) ^ 2) from (sqrt_sq (by positivity)).symm]
    exact sqrt_le_sqrt (by nlinarith)
  have hs : 0 ≤ √(z * (1 - z)) := sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hsum hs]

/-- The potential contracts by `√3 / 2` per step on average. -/
theorem sum_pot_zf {z₀ : ℝ} (h0 : 0 ≤ z₀) (h1 : z₀ ≤ 1) (n : ℕ) :
    ∑ i ∈ range (2 ^ n), pot (zf z₀ n i) ≤ √3 ^ n * pot z₀ := by
  induction n with
  | zero => simp [zf]
  | succ n ih =>
    rw [pow_succ' (2 : ℕ), sum_range_two_mul]
    simp only [zf_even, zf_odd]
    calc ∑ j ∈ range (2 ^ n), (pot (2 * zf z₀ n j - zf z₀ n j ^ 2) + pot (zf z₀ n j ^ 2))
        ≤ ∑ j ∈ range (2 ^ n), √3 * pot (zf z₀ n j) :=
          sum_le_sum fun j _ => pot_step (zf_mem h0 h1 n j).1 (zf_mem h0 h1 n j).2
      _ = √3 * ∑ j ∈ range (2 ^ n), pot (zf z₀ n j) := by rw [mul_sum]
      _ ≤ √3 * (√3 ^ n * pot z₀) := mul_le_mul_of_nonneg_left ih (sqrt_nonneg _)
      _ = √3 ^ (n + 1) * pot z₀ := by ring

/-- Splitting the recursion after `m` steps. -/
theorem zf_add (z₀ : ℝ) (m n i : ℕ) :
    zf z₀ (m + n) i = zf (zf z₀ m (i / 2 ^ n)) n (i % 2 ^ n) := by
  induction n generalizing i with
  | zero => simp [zf]
  | succ n ih =>
    have h1 : i % 2 ^ (n + 1) % 2 = i % 2 := by rw [pow_succ', Nat.mod_mul_right_mod]
    have h2 : i % 2 ^ (n + 1) / 2 = i / 2 % 2 ^ n := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have h3 : i / 2 / 2 ^ n = i / 2 ^ (n + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ']
    change zf z₀ (m + n + 1) i = zf _ (n + 1) _
    simp only [zf]
    rw [ih, h1, h2, h3]

/-- The number of one bits of a natural number. -/
def pc : ℕ → ℕ
  | 0 => 0
  | b + 1 => (b + 1) % 2 + pc ((b + 1) / 2)
decreasing_by omega

theorem pc_eq (b : ℕ) : pc b = b % 2 + pc (b / 2) := by
  rcases b with _ | b
  · simp [pc]
  · rw [pc]

theorem pc_two_mul (j : ℕ) : pc (2 * j) = pc j := by
  rw [pc_eq (2 * j), show 2 * j % 2 = 0 by omega, show 2 * j / 2 = j by omega, zero_add]

theorem pc_two_mul_add_one (j : ℕ) : pc (2 * j + 1) = pc j + 1 := by
  rw [pc_eq (2 * j + 1), show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega,
    add_comm]

theorem sum_pow_pc (x : ℝ) (m : ℕ) : ∑ b ∈ range (2 ^ m), x ^ pc b = (1 + x) ^ m := by
  induction m with
  | zero => simp [pc]
  | succ m ih =>
    rw [pow_succ' (2 : ℕ), sum_range_two_mul]
    simp only [pc_two_mul, pc_two_mul_add_one]
    rw [pow_succ, ← ih, sum_mul]
    exact sum_congr rfl fun j _ => by ring

/-- Few plus steps are rare: at most `(337/192)^m` of the `2^m` strings have fewer than `m/4`
ones. -/
theorem card_low_pc (m : ℕ) :
    (#((range (2 ^ m)).filter fun b => 4 * pc b < m) : ℝ) ≤ (337 / 192) ^ m := by
  set s := (range (2 ^ m)).filter fun b => 4 * pc b < m
  have h1 : (#s : ℝ) * (3 / 4) ^ m ≤ ∑ b ∈ s, ((3 / 4 : ℝ) ^ 4) ^ pc b := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun b hb => ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
      have := (mem_filter.1 hb).2
      omega)
  have h2 : ∑ b ∈ s, ((3 / 4 : ℝ) ^ 4) ^ pc b ≤ (337 / 256) ^ m := by
    calc ∑ b ∈ s, ((3 / 4 : ℝ) ^ 4) ^ pc b ≤ ∑ b ∈ range (2 ^ m), ((3 / 4 : ℝ) ^ 4) ^ pc b :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = (337 / 256) ^ m := by rw [sum_pow_pc]; norm_num
  have h3 : (337 / 256 : ℝ) ^ m = (337 / 192) ^ m * (3 / 4) ^ m := by
    rw [← mul_pow]; norm_num
  exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < (3 / 4) ^ m)

/-- **Fast phase.**  From `z ≤ 2^{-L}`, after `m ≤ L` steps with `pc b` plus steps,
`z ≤ 2^{-(L - m) 2^{pc b}}`. -/
theorem zf_le_pow {c : ℝ} {L : ℕ} (hc0 : 0 ≤ c) (hc : c ≤ (1 / 2) ^ L) :
    ∀ m b, m ≤ L → b < 2 ^ m → zf c m b ≤ (1 / 2) ^ ((L - m) * 2 ^ pc b) := by
  have hc1 : c ≤ 1 := hc.trans (pow_le_one₀ (by norm_num) (by norm_num))
  intro m
  induction m with
  | zero =>
    intro b _ hb
    obtain rfl : b = 0 := by simpa using hb
    simpa [zf, pc] using hc
  | succ m ih =>
    intro b hmL hb
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' b
    · have hj : j < 2 ^ m := by rw [pow_succ] at hb; omega
      have hz := ih j (by omega) hj
      obtain ⟨hz0, hz1⟩ := zf_mem hc0 hc1 m j
      rw [zf_even, pc_two_mul]
      set p := pc j
      set K := (L - m) * 2 ^ p
      have hp : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      have hK : (L - (m + 1)) * 2 ^ p + 1 ≤ K := by
        have : L - m = L - (m + 1) + 1 := by omega
        simp only [K, this, add_mul, one_mul]
        omega
      have hK1 : K = (K - 1) + 1 := by omega
      calc 2 * zf c m j - zf c m j ^ 2 ≤ 2 * (1 / 2) ^ K := by nlinarith
        _ = (1 / 2) ^ (K - 1) := by rw [hK1, pow_succ, Nat.add_sub_cancel]; ring
        _ ≤ (1 / 2) ^ ((L - (m + 1)) * 2 ^ p) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    · have hj : j < 2 ^ m := by rw [pow_succ] at hb; omega
      have hz := ih j (by omega) hj
      obtain ⟨hz0, hz1⟩ := zf_mem hc0 hc1 m j
      rw [zf_odd, pc_two_mul_add_one]
      calc zf c m j ^ 2 ≤ ((1 / 2) ^ ((L - m) * 2 ^ pc j)) ^ 2 := pow_le_pow_left₀ hz0 hz 2
        _ = (1 / 2) ^ ((L - m) * 2 ^ pc j * 2) := by rw [← pow_mul]
        _ ≤ (1 / 2) ^ ((L - (m + 1)) * 2 ^ (pc j + 1)) := by
          refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
          rw [pow_succ, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

/-- **Slow phase.**  At most `2ⁿ ε / (1 - δ) + (√3)ⁿ / √(δ/2)` indices have `z_i > δ`. -/
theorem card_high_le {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (n : ℕ) :
    (#((range (2 ^ n)).filter fun a => δ < zf ε n a) : ℝ) ≤
      2 ^ n * ε / (1 - δ) + √3 ^ n / √(δ / 2) := by
  have hδ1 : 0 < 1 - δ := by linarith
  have hsd : 0 < √(δ / 2) := sqrt_pos.2 (by linarith)
  have hpt : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      (if δ < z then (1 : ℝ) else 0) ≤ z / (1 - δ) + pot z / √(δ / 2) := by
    intro z hz0 hz1
    split_ifs with h
    · rcases le_or_gt z (1 - δ) with h' | h'
      · have h3 : √(δ / 2) ≤ pot z := by
          change √(δ / 2) ≤ √(z * (1 - z))
          exact sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 h')])
        have : 1 ≤ pot z / √(δ / 2) := by rw [le_div_iff₀ hsd]; linarith
        have : 0 ≤ z / (1 - δ) := div_nonneg hz0 hδ1.le
        linarith
      · have : 1 ≤ z / (1 - δ) := by rw [le_div_iff₀ hδ1]; linarith
        have : 0 ≤ pot z / √(δ / 2) := div_nonneg (sqrt_nonneg _) hsd.le
        linarith
    · exact add_nonneg (div_nonneg hz0 hδ1.le) (div_nonneg (sqrt_nonneg _) hsd.le)
  have hpotε : pot ε ≤ 1 :=
    (sqrt_le_sqrt (show ε * (1 - ε) ≤ 1 by nlinarith)).trans_eq sqrt_one
  rw [card_filter]
  push_cast
  calc ∑ a ∈ range (2 ^ n), (if δ < zf ε n a then (1 : ℝ) else 0)
      ≤ ∑ a ∈ range (2 ^ n), (zf ε n a / (1 - δ) + pot (zf ε n a) / √(δ / 2)) :=
        sum_le_sum fun a _ => hpt _ (zf_mem hε0 hε1 n a).1 (zf_mem hε0 hε1 n a).2
    _ = (∑ a ∈ range (2 ^ n), zf ε n a) / (1 - δ) +
          (∑ a ∈ range (2 ^ n), pot (zf ε n a)) / √(δ / 2) := by
        rw [sum_add_distrib, sum_div, sum_div]
    _ ≤ 2 ^ n * ε / (1 - δ) + √3 ^ n / √(δ / 2) := by
        rw [sum_zf]
        gcongr
        calc ∑ a ∈ range (2 ^ n), pot (zf ε n a) ≤ √3 ^ n * pot ε := sum_pot_zf hε0 hε1 n
          _ ≤ √3 ^ n * 1 := by gcongr
          _ = √3 ^ n := mul_one _

/-- Combining the phases: an index is bad only if its ancestor after `n₁` steps is bad, or its
last `m` steps contain fewer than `m / 4` plus steps. -/
theorem card_bad_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n₁ m : ℕ) :
    (#((range (2 ^ (n₁ + m))).filter fun i =>
        (1 / 2 : ℝ) ^ (m * 2 ^ (m / 4)) < zf ε (n₁ + m) i) : ℝ) ≤
      2 ^ m * #((range (2 ^ n₁)).filter fun a => (1 / 4 : ℝ) ^ m < zf ε n₁ a) +
      2 ^ n₁ * #((range (2 ^ m)).filter fun b => 4 * pc b < m) := by
  have hpt : ∀ a ∈ range (2 ^ n₁), ∀ b ∈ range (2 ^ m),
      (if (1 / 2 : ℝ) ^ (m * 2 ^ (m / 4)) < zf ε (n₁ + m) (a * 2 ^ m + b) then (1 : ℝ) else 0)
        ≤ (if (1 / 4 : ℝ) ^ m < zf ε n₁ a then 1 else 0) + (if 4 * pc b < m then 1 else 0) := by
    intro a _ b hb
    have hb' : b < 2 ^ m := mem_range.1 hb
    have e1 : (a * 2 ^ m + b) / 2 ^ m = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hb',
        zero_add]
    have e2 : (a * 2 ^ m + b) % 2 ^ m = b := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb']
    rw [zf_add, e1, e2]
    rcases lt_or_ge ((1 / 4 : ℝ) ^ m) (zf ε n₁ a) with h1 | h1
    · simp only [h1, ↓reduceIte]
      split_ifs <;> norm_num
    rcases lt_or_ge (4 * pc b) m with h2 | h2
    · simp only [h2, ↓reduceIte]
      split_ifs <;> norm_num
    · have hza := (zf_mem hε0 hε1 n₁ a).1
      have hδ : zf ε n₁ a ≤ (1 / 2) ^ (2 * m) := by
        rw [pow_mul]; norm_num; exact h1
      have hz := zf_le_pow hza hδ m b (by omega) hb'
      have hle : zf (zf ε n₁ a) m b ≤ (1 / 2 : ℝ) ^ (m * 2 ^ (m / 4)) := by
        refine hz.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_)
        rw [show 2 * m - m = m by omega]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp only [not_lt.2 hle, ↓reduceIte]
      split_ifs <;> norm_num
  simp only [card_filter]
  push_cast
  rw [pow_add, sum_range_mul]
  calc _ ≤ ∑ a ∈ range (2 ^ n₁), ∑ b ∈ range (2 ^ m),
        ((if (1 / 4 : ℝ) ^ m < zf ε n₁ a then (1 : ℝ) else 0) +
          (if 4 * pc b < m then 1 else 0)) :=
        sum_le_sum fun a ha => sum_le_sum fun b hb => hpt a ha b hb
    _ = _ := by
        simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
        push_cast
        ring

theorem inv_sqrt (m : ℕ) : 1 / √((1 / 4 : ℝ) ^ m / 2) = √2 * 2 ^ m := by
  have h4 : ((1 : ℝ) / 4) ^ m = ((1 / 2) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4, sqrt_div (by positivity), sqrt_sq (by positivity), one_div_div, div_eq_mul_inv,
    ← inv_pow, one_div, inv_inv]

theorem mid_le {n₁ m : ℕ} (h : 10 * m ≤ n₁) :
    √3 ^ n₁ * 2 ^ m ≤ 2 ^ n₁ * (243 / 512 : ℝ) ^ m := by
  have hs0 : 0 ≤ √3 / 2 := by positivity
  have hs1 : √3 / 2 ≤ 1 := by
    rw [div_le_one (by norm_num)]
    exact (sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 4)).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)])
  have hsq : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have h1 : (√3 / 2) ^ n₁ ≤ (243 / 1024 : ℝ) ^ m := by
    calc (√3 / 2) ^ n₁ ≤ (√3 / 2) ^ (2 * (5 * m)) :=
          pow_le_pow_of_le_one hs0 hs1 (by omega)
      _ = (243 / 1024) ^ m := by rw [pow_mul, hsq, pow_mul]; norm_num
  have h2 : √3 ^ n₁ = (√3 / 2) ^ n₁ * 2 ^ n₁ := by
    rw [← mul_pow, div_mul_cancel₀ _ (by norm_num)]
  rw [h2]
  calc (√3 / 2) ^ n₁ * 2 ^ n₁ * 2 ^ m ≤ (243 / 1024) ^ m * 2 ^ n₁ * 2 ^ m := by gcongr
    _ = 2 ^ n₁ * (243 / 512) ^ m := by
        rw [show (243 / 512 : ℝ) = 243 / 1024 * 2 by norm_num, mul_pow]; ring

/-- **Polarization of the BEC.**  For every rate `R < 1 - ε` and `η > 0`, for all large `n`
there is a set `A` of at least `R 2ⁿ` synthetic channels whose erasure probabilities sum to at
most `η`. -/
theorem exists_good {ε R η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hR : R < 1 - ε) (hη : 0 < η) :
    ∃ n₀, ∀ n ≥ n₀, ∃ A ⊆ range (2 ^ n), R * 2 ^ n ≤ #A ∧ ∑ i ∈ A, zf ε n i ≤ η := by
  have hF : Tendsto (fun m : ℕ => ε / (1 - (1 / 4 : ℝ) ^ m) + √2 * (243 / 512 : ℝ) ^ m +
      (337 / 384 : ℝ) ^ m) atTop (𝓝 ε) := by
    have h1 : Tendsto (fun m : ℕ => (1 / 4 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun m : ℕ => (243 / 512 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 : Tendsto (fun m : ℕ => (337 / 384 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have := (((tendsto_const_nhds (x := ε)).div (tendsto_const_nhds.sub h1)
      (by norm_num : (1 : ℝ) - 0 ≠ 0)).add ((tendsto_const_nhds (x := √2)).mul h2)).add h3
    simpa using this
  have hh : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1
    ((hF.eventually (gt_mem_nhds (by linarith : ε < 1 - R))).and
      (hh.eventually (gt_mem_nhds hη)))
  refine ⟨11 * (m₀ + 16), fun n hn => ?_⟩
  set m := n / 11 with hm_def
  have hm : m₀ + 16 ≤ m := by omega
  set n₁ := n - m with hn₁_def
  have hn₁ : 10 * m ≤ n₁ := by omega
  have hn : n = n₁ + m := by omega
  have hnle : n ≤ 11 * m + 10 := by omega
  obtain ⟨hFm, hhm⟩ := hm₀ m (by omega)
  refine ⟨(range (2 ^ n)).filter fun i => zf ε n i ≤ (1 / 2 : ℝ) ^ (m * 2 ^ (m / 4)),
    filter_subset _ _, ?_, ?_⟩
  · -- the rate
    have hδ0 : (0 : ℝ) < (1 / 4) ^ m := by positivity
    have hδ : ((1 : ℝ) / 4) ^ m ≤ 1 / 2 :=
      (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)).trans (by norm_num)
    have hB1 := card_high_le hε0 hε1 hδ0 hδ n₁
    have hB2 := card_low_pc m
    have hbad := card_bad_le hε0 hε1 n₁ m
    rw [← hn] at hbad
    have hsplit := card_filter_add_card_filter_not (s := range (2 ^ n))
      (fun i => zf ε n i ≤ (1 / 2 : ℝ) ^ (m * 2 ^ (m / 4)))
    simp only [not_le, card_range] at hsplit
    have hsplitR := congrArg (Nat.cast : ℕ → ℝ) hsplit
    push_cast at hsplitR
    have hinv := inv_sqrt m
    have hmid := mid_le hn₁
    have h337 : (337 / 192 : ℝ) ^ m = 2 ^ m * (337 / 384) ^ m := by
      rw [← mul_pow]; norm_num
    have h2n : (2 : ℝ) ^ n = 2 ^ n₁ * 2 ^ m := by rw [hn, pow_add]
    have hdiv : √3 ^ n₁ / √((1 / 4 : ℝ) ^ m / 2) = √3 ^ n₁ * (√2 * 2 ^ m) := by
      rw [div_eq_mul_one_div, hinv]
    rw [hdiv] at hB1
    have hx : (0 : ℝ) < 2 ^ n₁ := by positivity
    have hy : (0 : ℝ) < 2 ^ m := by positivity
    have hδ1 : 0 < 1 - ((1 : ℝ) / 4) ^ m := by linarith
    have hεd : 2 ^ n₁ * ε / (1 - (1 / 4 : ℝ) ^ m) = 2 ^ n₁ * (ε / (1 - (1 / 4) ^ m)) := by
      ring
    rw [hεd] at hB1
    have t1 := mul_le_mul_of_nonneg_left hB1 hy.le
    have t2 := mul_le_mul_of_nonneg_left hB2 hx.le
    have t3 := mul_le_mul_of_nonneg_left hmid (by positivity : (0 : ℝ) ≤ √2 * 2 ^ m)
    have t4 := mul_le_mul_of_nonneg_left hFm.le (by positivity : (0 : ℝ) ≤ 2 ^ n₁ * 2 ^ m)
    rw [h337] at t2
    rw [h2n] at hsplitR ⊢
    nlinarith
  · -- the error
    have hE : n + m ≤ m * 2 ^ (m / 4) := by
      have : 2 ^ 4 ≤ 2 ^ (m / 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this
      nlinarith
    calc ∑ i ∈ (range (2 ^ n)).filter (fun i => zf ε n i ≤ (1 / 2 : ℝ) ^ (m * 2 ^ (m / 4))),
          zf ε n i
        ≤ ∑ i ∈ (range (2 ^ n)).filter (fun i => zf ε n i ≤ (1 / 2 : ℝ) ^ (m * 2 ^ (m / 4))),
          (1 / 2 : ℝ) ^ (m * 2 ^ (m / 4)) := sum_le_sum fun i hi => (mem_filter.1 hi).2
      _ ≤ ∑ i ∈ range (2 ^ n), (1 / 2 : ℝ) ^ (m * 2 ^ (m / 4)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = 2 ^ n * (1 / 2 : ℝ) ^ (m * 2 ^ (m / 4)) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ n * (1 / 2) ^ (n + m) := by
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hE) (by positivity)
      _ = (1 / 2) ^ m := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
      _ ≤ η := hhm.le

end PolarBEC
