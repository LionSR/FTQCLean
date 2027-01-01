/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingBound.Stage2

/-!
# The parity sums of the crude route to the quantum Hamming bound

Stage 2 (`QHBStage2.P`) bounds the crude count with the parity sum
`P(s, q) = ∑_{r ≤ s} (s choose r) q^{⌈(s+r)/2⌉ − ⌈s/2⌉}`. Here it is written as
`A_s(q) = ∑_r (s choose r) q^{⌈r/2⌉}` for even `s` and `B_s(q) = ∑_r (s choose r) q^{⌊r/2⌋}` for odd
`s` (`QHBParity.P_even`, `QHBParity.P_odd`), with Pascal's rules `A_{k+1} = A_k + q B_k`,
`B_{k+1} = A_k + B_k` and the invariant `A_k² − q B_k² = (1 − q)^{k+1}` (`QHBParity.A_sq_sub`).
These give the step `s → s + 2` without square roots: for `0 ≤ q ≤ 1` and any `u ≥ 0` with
`u² ≥ q` (even `s`) or `u² ≥ q + 1/(s + 1)²` (odd `s`),
`P(s + 2, q) ≤ (1 + q + 2u) P(s, q)` (`QHBParity.P_two_le_even`, `QHBParity.P_two_le_odd`).
-/

open Finset

namespace QHBParity

/-- `A_k(q) = ∑_{r ≤ k} (k choose r) q^{⌈r/2⌉}`. -/
noncomputable def A (k : ℕ) (q : ℝ) : ℝ := ∑ r ∈ range (k + 1), (k.choose r : ℝ) * q ^ ((r + 1) / 2)

/-- `B_k(q) = ∑_{r ≤ k} (k choose r) q^{⌊r/2⌋}`. -/
noncomputable def B (k : ℕ) (q : ℝ) : ℝ := ∑ r ∈ range (k + 1), (k.choose r : ℝ) * q ^ (r / 2)

/-- Pascal's rule under a sum. -/
theorem sum_choose_succ (f : ℕ → ℝ) (k : ℕ) :
    ∑ r ∈ range (k + 2), ((k + 1).choose r : ℝ) * f r =
      ∑ r ∈ range (k + 1), (k.choose r : ℝ) * f r +
        ∑ r ∈ range (k + 1), (k.choose r : ℝ) * f (r + 1) := by
  rw [sum_range_succ' (fun r => ((k + 1).choose r : ℝ) * f r)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right]
  rw [sum_range_succ (fun x => (k.choose (x + 1) : ℝ) * f (x + 1)), Nat.choose_succ_self,
    sum_range_succ' (fun r => (k.choose r : ℝ) * f r), Nat.choose_zero_right]
  push_cast
  ring

theorem A_succ (k : ℕ) (q : ℝ) : A (k + 1) q = A k q + q * B k q := by
  rw [A, sum_choose_succ, ← A, B, mul_sum]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [show (r + 1 + 1) / 2 = r / 2 + 1 by omega, pow_succ]
  ring

theorem B_succ (k : ℕ) (q : ℝ) : B (k + 1) q = A k q + B k q := by
  rw [B, sum_choose_succ, ← B, A, add_comm]

@[simp] theorem A_zero (q : ℝ) : A 0 q = 1 := by simp [A]

@[simp] theorem B_zero (q : ℝ) : B 0 q = 1 := by simp [B]

/-- The invariant `A_k² − q B_k² = (1 − q)^{k+1}`. -/
theorem A_sq_sub (k : ℕ) (q : ℝ) : A k q ^ 2 - q * B k q ^ 2 = (1 - q) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [A_succ, B_succ, pow_succ (1 - q) (k + 1), ← ih]; ring

theorem A_two (k : ℕ) (q : ℝ) : A (k + 2) q = (1 + q) * A k q + 2 * q * B k q := by
  rw [A_succ, A_succ, B_succ]; ring

theorem B_two (k : ℕ) (q : ℝ) : B (k + 2) q = 2 * A k q + (1 + q) * B k q := by
  rw [B_succ, B_succ, A_succ]; ring

theorem A_nonneg (k : ℕ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ A k q :=
  sum_nonneg fun _ _ => by positivity

theorem B_nonneg (k : ℕ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ B k q :=
  sum_nonneg fun _ _ => by positivity

/-- `B_k(q) ≥ k + 1`: the terms `r = 0, 1` have exponent `0`. -/
theorem B_ge (k : ℕ) {q : ℝ} (hq : 0 ≤ q) : (k : ℝ) + 1 ≤ B k q := by
  rcases k with _ | k
  · simp
  · rw [B, sum_range_succ', sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.choose_one_right, zero_add, Nat.reduceDiv, pow_zero,
      mul_one, Nat.cast_one]
    have : 0 ≤ ∑ r ∈ range k, ((k + 1).choose (r + 1 + 1) : ℝ) * q ^ ((r + 1 + 1) / 2) :=
      sum_nonneg fun _ _ => by positivity
    push_cast
    linarith

/-- `QHBStage2.P s q = A_s(q)` for even `s`. -/
theorem P_even (m : ℕ) (q : ℝ) : QHBStage2.P (2 * m) q = A (2 * m) q := by
  unfold QHBStage2.P A
  refine sum_congr rfl fun r _ => ?_
  congr 2
  omega

/-- `QHBStage2.P s q = B_s(q)` for odd `s`. -/
theorem P_odd (m : ℕ) (q : ℝ) : QHBStage2.P (2 * m + 1) q = B (2 * m + 1) q := by
  unfold QHBStage2.P B
  refine sum_congr rfl fun r _ => ?_
  congr 2
  omega

/-- **The step `s → s + 2` of the parity sum, even `s`.** If `0 ≤ q ≤ 1`, `0 ≤ u` and
`q ≤ u²` (so `u ≥ √q`), then `P(s + 2, q) ≤ (1 + q + 2u) P(s, q)`. -/
theorem P_two_le_even (m : ℕ) {q u : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hu : 0 ≤ u)
    (hqu : q ≤ u ^ 2) :
    QHBStage2.P (2 * m + 2) q ≤ (1 + q + 2 * u) * QHBStage2.P (2 * m) q := by
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, P_even, P_even, show 2 * (m + 1) = 2 * m + 2 by ring,
    A_two]
  have hinv := A_sq_sub (2 * m) q
  have hA := A_nonneg (2 * m) hq
  have hB := B_nonneg (2 * m) hq
  have h1 : 0 ≤ (1 - q) ^ (2 * m + 1) := pow_nonneg (by linarith) _
  -- `q B ≤ u A`, from `q² B² ≤ q A² ≤ u² A²`
  have hsq : (q * B (2 * m) q) ^ 2 ≤ (u * A (2 * m) q) ^ 2 := by
    have : q * B (2 * m) q ^ 2 ≤ A (2 * m) q ^ 2 := by linarith
    calc (q * B (2 * m) q) ^ 2 = q * (q * B (2 * m) q ^ 2) := by ring
      _ ≤ q * A (2 * m) q ^ 2 := mul_le_mul_of_nonneg_left this hq
      _ ≤ u ^ 2 * A (2 * m) q ^ 2 := mul_le_mul_of_nonneg_right hqu (sq_nonneg _)
      _ = (u * A (2 * m) q) ^ 2 := by ring
  have hle : q * B (2 * m) q ≤ u * A (2 * m) q := (sq_le_sq₀ (by positivity) (by positivity)).1 hsq
  linarith

/-- **The step `s → s + 2` of the parity sum, odd `s = 2m + 1`.** If `0 ≤ q ≤ 1`, `0 ≤ u` and
`q + 1/(s + 1)² ≤ u²`, then `P(s + 2, q) ≤ (1 + q + 2u) P(s, q)`. -/
theorem P_two_le_odd (m : ℕ) {q u : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hu : 0 ≤ u)
    (hqu : q + 1 / ((2 * m + 1 : ℕ) + 1 : ℝ) ^ 2 ≤ u ^ 2) :
    QHBStage2.P (2 * m + 1 + 2) q ≤ (1 + q + 2 * u) * QHBStage2.P (2 * m + 1) q := by
  rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, P_odd, P_odd,
    show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, B_two]
  set k := 2 * m + 1
  have hinv := A_sq_sub k q
  have hA := A_nonneg k hq
  have hB := B_nonneg k hq
  have hBk := B_ge k hq
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : (1 - q) ^ (k + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  -- `1 ≤ B²/(k + 1)²`
  have h2 : 1 ≤ B k q ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ hk.le hBk 2
  have hsq : A k q ^ 2 ≤ (u * B k q) ^ 2 := by
    calc A k q ^ 2 = q * B k q ^ 2 + (1 - q) ^ (k + 1) := by linarith
      _ ≤ q * B k q ^ 2 + B k q ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by linarith
      _ = (q + 1 / ((k : ℝ) + 1) ^ 2) * B k q ^ 2 := by ring
      _ ≤ u ^ 2 * B k q ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hqu) (sq_nonneg _)
      _ = (u * B k q) ^ 2 := by ring
  have hle : A k q ≤ u * B k q := (sq_le_sq₀ hA (by positivity)).1 hsq
  linarith

/-- `P(s, ·)` is nonnegative on `q ≥ 0`. -/
theorem P_nonneg (s : ℕ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ QHBStage2.P s q :=
  sum_nonneg fun _ _ => by positivity

end QHBParity
