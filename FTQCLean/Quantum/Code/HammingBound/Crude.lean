/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingBound.Small

/-!
# The Lloyd values of the quantum Hamming bound: closed form and ratio bound

This file is Stage 1 of the route `docs/research/quantum-hamming/qhb_crude_route.md` (§§1–3) to the
quantum Hamming bound of Zhang and Chen (*Degeneracy Cannot Violate the Quantum Hamming Bound*,
arXiv:2606.15558, Theorem 1) for every `t` and every length `n ≥ 6 t − 1`. The reduction
`QCode.hamming_bound_of_lloyd` needs `V_t(n) B_t(n, s) ≤ L_t(s)²` for `1 ≤ s ≤ 2 t`, where
`L_t(s) = ∑_{k ≤ t} K_k(s)` is `QCode.lloyd`. Here we prove the facts about `L_t(s)` that the
route uses.

Write `kp a b k = [X^k] (1 + 3X)^a (1 − X)^b`; it equals `krawtchouk 3 (a + b) k b`.

* `QHBCrude.lloyd_eq_kp` (closed form (1.1) of the note): `L_t(s) = kp (n − s) (s − 1) t` for
  `1 ≤ s ≤ n`. Summing coefficients up to `t` divides by `1 − X`.
* `QHBCrude.lloyd_sub_lloyd_succ` (Lemma 2): `L_t(s) − L_t(s + 1) = 4 M(s)` with
  `M(s) = kp (n − 1 − s) (s − 1) (t − 1)`, from `(1 + 3X) − (1 − X) = 4X`.
* `QHBCrude.kp_recurrence` (the three-term Krawtchouk recurrence): with `P_k = kp a b k`,
  `(k + 1) P_{k+1} = (3a − b − 2k) P_k − 3(a + b − k + 1) P_{k−1}`, from
  `(1 + 3X)(1 − X) f' = ((3a − b) − 3(a + b) X) f` for `f = (1 + 3X)^a (1 − X)^b`.
* `QHBCrude.kp_ratio` (Lemma 3, by induction): `P_k > 0` and `k P_k ≥ G_k P_{k−1}` with
  `G_k = 3a − 2b − 3k + 3`, as long as `3a − 2b + 3 > 3t` and `3a − 2b + 3 ≥ 8(t − 1)`.
* `QHBCrude.lloyd_pos`, `QHBCrude.M_mul_le` (Lemma 3 for the Lloyd values): for `t ≥ 1`,
  `n ≥ 6t − 1` and `1 ≤ s ≤ 2t`, `L_t(s) > 0` and `(3n − 5s + 2) M(s) ≤ t L_t(s)`; that is,
  `M(s)/L_t(s) ≤ t/(3n − 5s + 2)`.
* `QHBCrude.lloyd_ge_prod` (Corollary 3): `L_t(s) ≥ 3^t (n − 1 choose t) ∏_{σ=1}^{s−1}
  (1 − 4t/(3n − 5σ + 2))`, each factor being at least `1/2`.

Nothing here depends on Rains' bound; the later stages (the crude count `B_t`, the closing
estimates and the finite checks) are not in this file.
-/

open Finset Polynomial

namespace QHBCrude

/-- `kp a b k = [X^k] (1 + 3X)^a (1 − X)^b`. -/
noncomputable def kp (a b k : ℕ) : ℤ := ((1 + C (3 : ℤ) * X) ^ a * (1 - X) ^ b).coeff k

theorem kp_eq_krawtchouk (a b k : ℕ) : kp a b k = krawtchouk 3 (a + b) k b := by
  rw [krawtchouk_eq_coeff, Nat.add_sub_cancel]
  rfl

theorem coeff_mul_one_add (p : ℤ[X]) (c : ℤ) (k : ℕ) :
    (p * (1 + C c * X)).coeff (k + 1) = p.coeff (k + 1) + c * p.coeff k := by
  rw [mul_add, mul_one, coeff_add, ← mul_assoc, mul_comm p (C c), mul_assoc, coeff_C_mul,
    coeff_mul_X]

theorem coeff_mul_one_sub (p : ℤ[X]) (k : ℕ) :
    (p * (1 - X)).coeff (k + 1) = p.coeff (k + 1) - p.coeff k := by
  rw [mul_sub, mul_one, coeff_sub, coeff_mul_X]

theorem coeff_mul_one_add_zero (p : ℤ[X]) (c : ℤ) : (p * (1 + C c * X)).coeff 0 = p.coeff 0 := by
  simp [mul_add]

theorem coeff_mul_one_sub_zero (p : ℤ[X]) : (p * (1 - X)).coeff 0 = p.coeff 0 := by
  simp [mul_sub]

theorem coeff_mul_lin (p : ℤ[X]) (c d : ℤ) (k : ℕ) :
    (p * (C c - C d * X)).coeff (k + 1) = c * p.coeff (k + 1) - d * p.coeff k := by
  rw [mul_sub, coeff_sub, mul_comm p (C c), coeff_C_mul, ← mul_assoc, mul_comm p (C d), mul_assoc,
    coeff_C_mul, coeff_mul_X]

theorem coeff_mul_lin_zero (p : ℤ[X]) (c d : ℤ) :
    (p * (C c - C d * X)).coeff 0 = c * p.coeff 0 := by
  rw [mul_sub, coeff_sub, mul_comm p (C c), coeff_C_mul, ← mul_assoc, coeff_mul_X_zero, sub_zero]

@[simp] theorem kp_zero (a b : ℕ) : kp a b 0 = 1 := by
  simp [kp, coeff_zero_eq_eval_zero]

/-- `kp (a + 1) b (k + 1) = kp a b (k + 1) + 3 kp a b k`. -/
theorem kp_succ_left (a b k : ℕ) : kp (a + 1) b (k + 1) = kp a b (k + 1) + 3 * kp a b k := by
  have : (1 + C (3 : ℤ) * X) ^ (a + 1) * (1 - X) ^ b =
      ((1 + C (3 : ℤ) * X) ^ a * (1 - X) ^ b) * (1 + C 3 * X) := by ring
  rw [kp, this, coeff_mul_one_add]
  rfl

/-- `kp a (b + 1) (k + 1) = kp a b (k + 1) - kp a b k`. -/
theorem kp_succ_right (a b k : ℕ) : kp a (b + 1) (k + 1) = kp a b (k + 1) - kp a b k := by
  have : (1 + C (3 : ℤ) * X) ^ a * (1 - X) ^ (b + 1) =
      ((1 + C (3 : ℤ) * X) ^ a * (1 - X) ^ b) * (1 - X) := by ring
  rw [kp, this, coeff_mul_one_sub]
  rfl

/-- `kp a 0 k = 3^k (a choose k)`. -/
theorem kp_zero_right (a k : ℕ) : kp a 0 k = 3 ^ k * (a.choose k : ℤ) := by
  rw [kp, pow_zero, mul_one, coeff_one_add_C_mul_X_pow]

/-- Summing the coefficients up to `t` divides by `1 − X`:
`∑_{k ≤ t} kp a (b + 1) k = kp a b t`. -/
theorem sum_kp_succ_right (a b t : ℕ) : ∑ k ∈ range (t + 1), kp a (b + 1) k = kp a b t := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih, kp_succ_right]; ring

/-! ### The Lloyd values -/

/-- **Closed form (1.1).** `L_t(s) = [z^t] (1 + 3z)^{n−s} (1 − z)^{s−1}` for `1 ≤ s ≤ n`. -/
theorem lloyd_eq_kp (t n s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) :
    QCode.lloyd t n s = kp (n - s) (s - 1) t := by
  rw [QCode.lloyd, ← sum_kp_succ_right]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  rw [kp_eq_krawtchouk]
  congr 2 <;> omega

/-- `L_t(1) = 3^t (n − 1 choose t)`. -/
theorem lloyd_one (t n : ℕ) (hn : 1 ≤ n) :
    QCode.lloyd t n 1 = 3 ^ t * ((n - 1).choose t : ℝ) := by
  rw [lloyd_eq_kp t n 1 le_rfl hn, Nat.sub_self, kp_zero_right]
  push_cast
  ring

/-- **Lemma 2.** `L_t(s) − L_t(s + 1) = 4 M(s)`, with `M(s) = kp (n − 1 − s) (s − 1) (t − 1)`. -/
theorem lloyd_sub_lloyd_succ (t n s : ℕ) (ht : 1 ≤ t) (hs : 1 ≤ s) (hsn : s + 1 ≤ n) :
    QCode.lloyd t n s - QCode.lloyd t n (s + 1) = 4 * kp (n - 1 - s) (s - 1) (t - 1) := by
  rw [lloyd_eq_kp t n s hs (by omega), lloyd_eq_kp t n (s + 1) (by omega) hsn]
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a, n - s = a + 1 := ⟨n - 1 - s, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, s = b + 1 := ⟨s - 1, by omega⟩
  have h1 : n - (b + 1 + 1) = a := by omega
  have h2 : n - 1 - (b + 1) = a := by omega
  rw [ha, h1, h2, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, kp_succ_left,
    kp_succ_right]
  push_cast
  ring

/-- `L_t(s) = P_t + 3 P_{t−1}` with `P = kp (n − 1 − s) (s − 1)`. -/
theorem lloyd_eq_P (t n s : ℕ) (ht : 1 ≤ t) (hs : 1 ≤ s) (hsn : s + 1 ≤ n) :
    QCode.lloyd t n s =
      kp (n - 1 - s) (s - 1) t + 3 * kp (n - 1 - s) (s - 1) (t - 1) := by
  rw [lloyd_eq_kp t n s hs (by omega)]
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  have : n - s = n - 1 - s + 1 := by omega
  rw [this, kp_succ_left, Nat.add_sub_cancel]
  push_cast
  ring

/-! ### The three-term recurrence -/

theorem mul_derivative_pow_one_add (a : ℕ) :
    (1 + C (3 : ℤ) * X) * derivative ((1 + C (3 : ℤ) * X) ^ a) =
      C (3 * (a : ℤ)) * (1 + C (3 : ℤ) * X) ^ a := by
  rcases a with _ | a
  · simp
  · rw [derivative_pow]
    simp only [derivative_add, derivative_one, derivative_mul, derivative_C, derivative_X,
      zero_mul, zero_add, mul_one, Nat.add_sub_cancel]
    rw [pow_succ]
    simp only [C_mul, map_natCast]
    push_cast
    ring

theorem mul_derivative_pow_one_sub (b : ℕ) :
    (1 - X : ℤ[X]) * derivative ((1 - X : ℤ[X]) ^ b) = C (-(b : ℤ)) * (1 - X) ^ b := by
  rcases b with _ | b
  · simp
  · rw [derivative_pow]
    simp only [derivative_sub, derivative_one, derivative_X, zero_sub, Nat.add_sub_cancel]
    rw [pow_succ]
    simp only [C_neg, map_natCast]
    push_cast
    ring

/-- The differential equation `(1 + 3X)(1 − X) f' = ((3a − b) − 3(a + b) X) f` for
`f = (1 + 3X)^a (1 − X)^b`. -/
theorem derivative_identity (a b : ℕ) :
    ((1 + C (3 : ℤ) * X) ^ a * (1 - X) ^ b).derivative * (1 - X) * (1 + C 3 * X) =
      ((1 + C (3 : ℤ) * X) ^ a * (1 - X) ^ b) *
        (C (3 * (a : ℤ) - b) - C (3 * ((a : ℤ) + b)) * X) := by
  have hA := mul_derivative_pow_one_add a
  have hB := mul_derivative_pow_one_sub b
  rw [derivative_mul]
  have : (derivative ((1 + C (3 : ℤ) * X) ^ a) * (1 - X) ^ b +
      (1 + C 3 * X) ^ a * derivative ((1 - X) ^ b)) * (1 - X) * (1 + C 3 * X) =
      ((1 + C (3 : ℤ) * X) * derivative ((1 + C (3 : ℤ) * X) ^ a)) * (1 - X) ^ b * (1 - X) +
      ((1 - X) * derivative ((1 - X : ℤ[X]) ^ b)) * (1 + C 3 * X) ^ a * (1 + C 3 * X) := by
    ring
  rw [this, hA, hB]
  simp only [C_sub, C_mul, C_add, map_natCast, C_neg]
  ring

/-- **The three-term recurrence** (the Krawtchouk recurrence), with `P_k = kp a b k`:
`(k + 2) P_{k+2} = (3a − b − 2(k + 1)) P_{k+1} − 3(a + b − k) P_k`. -/
theorem kp_recurrence (a b k : ℕ) :
    ((k : ℤ) + 2) * kp a b (k + 2) =
      (3 * (a : ℤ) - b - 2 * (k + 1)) * kp a b (k + 1) - 3 * ((a : ℤ) + b - k) * kp a b k := by
  have h := congrArg (fun p : ℤ[X] => p.coeff (k + 1)) (derivative_identity a b)
  set f := (1 + C (3 : ℤ) * X) ^ a * (1 - X) ^ b with hf
  simp only [coeff_mul_one_add, coeff_mul_one_sub, coeff_mul_lin] at h
  unfold kp
  rw [← hf]
  rcases k with _ | m
  · rw [coeff_mul_one_sub_zero, coeff_derivative, coeff_derivative] at h
    push_cast at h ⊢
    linear_combination h
  · rw [coeff_mul_one_sub, coeff_derivative, coeff_derivative, coeff_derivative] at h
    simp only [Nat.add_assoc, Nat.reduceAdd] at h ⊢
    push_cast at h ⊢
    linear_combination h

/-- The first step of the recurrence: `P_1 = 3a − b`. -/
theorem kp_one (a b : ℕ) : kp a b 1 = 3 * (a : ℤ) - b := by
  have h := congrArg (fun p : ℤ[X] => p.coeff 0) (derivative_identity a b)
  set f := (1 + C (3 : ℤ) * X) ^ a * (1 - X) ^ b with hf
  rw [coeff_mul_one_add_zero, coeff_mul_one_sub_zero, coeff_derivative] at h
  rw [coeff_mul_lin_zero] at h
  have h0 : f.coeff 0 = 1 := kp_zero a b
  unfold kp
  rw [← hf]
  rw [h0] at h
  push_cast at h
  linear_combination h

/-! ### Lemma 3: the ratio bound -/

/-- `G_k = 3a − 2b − 3k + 3`. -/
def G (a b k : ℕ) : ℤ := 3 * (a : ℤ) - 2 * b - 3 * k + 3

/-- **Lemma 3, generic form.** If `3a − 2b + 3 > 3t` and `3a − 2b + 3 ≥ 8(t − 1)`, then for
`1 ≤ k ≤ t`: `P_k > 0`, `P_{k−1} > 0` and `k P_k ≥ G_k P_{k−1}`, with `P = kp a b`. -/
theorem kp_ratio (a b t : ℕ) (h1 : 3 * (t : ℤ) < 3 * a - 2 * b + 3)
    (h2 : 8 * ((t : ℤ) - 1) ≤ 3 * a - 2 * b + 3) :
    ∀ k, 1 ≤ k → k ≤ t →
      0 < kp a b k ∧ 0 < kp a b (k - 1) ∧ G a b k * kp a b (k - 1) ≤ k * kp a b k := by
  intro k hk hkt
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · -- base case `k = 1`
      simp only [zero_add, Nat.sub_self, kp_zero, kp_one, G, Nat.cast_one, one_mul, mul_one]
      refine ⟨by omega, one_pos, by omega⟩
    · obtain ⟨hPk, hPk1, hrat⟩ := ih hk0 (by omega)
      have hGk : 0 < G a b k := by
        simp only [G]; omega
      -- the recurrence at index `k − 1`
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hrec := kp_recurrence a b j
      simp only [Nat.add_sub_cancel] at hPk1 hrat ⊢
      have hc : 0 ≤ (a : ℤ) + b - j := by omega
      have hb : (0 : ℤ) ≤ b := by positivity
      have hH : 0 ≤ 3 * (a : ℤ) - 2 * b - 8 * (j + 1) + 3 := by omega
      -- `D = (k + 1) P_{k+1} − G_{k+1} P_k = (b + k) P_k − 3(a + b − k + 1) P_{k−1}`
      have hD : G a b (j + 1) * ((((j + 1 + 1 : ℕ) : ℤ)) * kp a b (j + 2) -
          G a b (j + 1 + 1) * kp a b (j + 1)) ≥ 0 := by
        have hkey : G a b (j + 1) * kp a b j ≤ (j + 1 : ℤ) * kp a b (j + 1) := by
          exact_mod_cast hrat
        simp only [G] at hkey hGk ⊢
        push_cast at hkey hGk hrec ⊢
        nlinarith [mul_nonneg hc (sub_nonneg.2 hkey), mul_nonneg hb hH,
          mul_nonneg (mul_nonneg hb hH) hPk.le]
      have hD' : G a b (j + 1 + 1) * kp a b (j + 1) ≤ ((j + 1 + 1 : ℕ) : ℤ) * kp a b (j + 2) := by
        have := nonneg_of_mul_nonneg_right (ge_iff_le.mp hD) hGk
        linarith
      refine ⟨?_, hPk, hD'⟩
      have hGk1 : 0 < G a b (j + 1 + 1) := by simp only [G]; push_cast at h1 ⊢; omega
      have : 0 < ((j + 1 + 1 : ℕ) : ℤ) * kp a b (j + 2) :=
        lt_of_lt_of_le (mul_pos hGk1 hPk) hD'
      exact pos_of_mul_pos_right this (by positivity)

/-- The conclusion of Lemma 3 in generic form:
`(3a − 2b + 3) P_{t−1} ≤ t (P_t + 3 P_{t−1})`. -/
theorem kp_ratio_top (a b t : ℕ) (ht : 1 ≤ t) (h1 : 3 * (t : ℤ) < 3 * a - 2 * b + 3)
    (h2 : 8 * ((t : ℤ) - 1) ≤ 3 * a - 2 * b + 3) :
    0 < kp a b t ∧ 0 < kp a b (t - 1) ∧
      (3 * (a : ℤ) - 2 * b + 3) * kp a b (t - 1) ≤ t * (kp a b t + 3 * kp a b (t - 1)) := by
  obtain ⟨hP, hP1, hr⟩ := kp_ratio a b t h1 h2 t ht le_rfl
  refine ⟨hP, hP1, ?_⟩
  simp only [G] at hr
  linarith

/-- The hypotheses of Lemma 3 hold for `a = n − 1 − s`, `b = s − 1` when `t ≥ 1`,
`n ≥ 6t − 1` and `1 ≤ s ≤ 2t`; then `3a − 2b + 3 = 3n − 5s + 2`. -/
theorem hyps (t n s : ℕ) (hn : 6 * t ≤ n + 1) (hs : 1 ≤ s) (hst : s ≤ 2 * t) :
    3 * ((n - 1 - s : ℕ) : ℤ) - 2 * ((s - 1 : ℕ) : ℤ) + 3 = 3 * (n : ℤ) - 5 * s + 2 ∧
      3 * (t : ℤ) < 3 * ((n - 1 - s : ℕ) : ℤ) - 2 * ((s - 1 : ℕ) : ℤ) + 3 ∧
      8 * ((t : ℤ) - 1) ≤ 3 * ((n - 1 - s : ℕ) : ℤ) - 2 * ((s - 1 : ℕ) : ℤ) + 3 := by
  have e1 : ((n - 1 - s : ℕ) : ℤ) = n - 1 - s := by omega
  have e2 : ((s - 1 : ℕ) : ℤ) = s - 1 := by omega
  rw [e1, e2]
  refine ⟨by ring, by omega, by omega⟩

/-- **Lemma 3** (positivity): `L_t(s) > 0` for `t ≥ 1`, `n ≥ 6t − 1`, `1 ≤ s ≤ 2t`. -/
theorem lloyd_pos (t n s : ℕ) (ht : 1 ≤ t) (hn : 6 * t ≤ n + 1) (hs : 1 ≤ s) (hst : s ≤ 2 * t) :
    0 < QCode.lloyd t n s := by
  obtain ⟨-, h1, h2⟩ := hyps t n s hn hs hst
  obtain ⟨hP, hP1, -⟩ := kp_ratio_top _ _ t ht h1 h2
  rw [lloyd_eq_P t n s ht hs (by omega)]
  have : (0 : ℤ) < kp (n - 1 - s) (s - 1) t + 3 * kp (n - 1 - s) (s - 1) (t - 1) := by linarith
  exact_mod_cast this

/-- **Lemma 3** (the ratio bound): `(3n − 5s + 2) M(s) ≤ t L_t(s)`, that is
`u_s = M(s)/L_t(s) ≤ t/(3n − 5s + 2)`, for `t ≥ 1`, `n ≥ 6t − 1`, `1 ≤ s ≤ 2t`; here
`M(s) = kp (n − 1 − s) (s − 1) (t − 1) > 0`. -/
theorem M_mul_le (t n s : ℕ) (ht : 1 ≤ t) (hn : 6 * t ≤ n + 1) (hs : 1 ≤ s) (hst : s ≤ 2 * t) :
    0 < kp (n - 1 - s) (s - 1) (t - 1) ∧
      (3 * (n : ℝ) - 5 * s + 2) * kp (n - 1 - s) (s - 1) (t - 1) ≤ t * QCode.lloyd t n s := by
  obtain ⟨he, h1, h2⟩ := hyps t n s hn hs hst
  obtain ⟨-, hP1, hr⟩ := kp_ratio_top _ _ t ht h1 h2
  refine ⟨hP1, ?_⟩
  rw [lloyd_eq_P t n s ht hs (by omega)]
  rw [he] at hr
  exact_mod_cast hr

/-! ### Corollary 3 -/

/-- The factor `1 − 4ū_σ = 1 − 4t/(3n − 5σ + 2)` of Corollary 3. -/
noncomputable def fac (t n σ : ℕ) : ℝ := 1 - 4 * t / (3 * (n : ℝ) - 5 * σ + 2)

/-- `ū_σ = t/(3n − 5σ + 2)`, the bound of Lemma 3 on `u_σ = M(σ)/L_t(σ)`. -/
noncomputable def ubar (t n σ : ℕ) : ℝ := t / (3 * (n : ℝ) - 5 * σ + 2)

theorem fac_eq (t n σ : ℕ) : fac t n σ = 1 - 4 * ubar t n σ := by
  rw [fac, ubar, mul_div_assoc]

/-- `Λ(s) = ∏_{σ=1}^{s−1} (1 − 4t/(3n − 5σ + 2))`. -/
noncomputable def Λ (t n s : ℕ) : ℝ := ∏ σ ∈ Ico 1 s, fac t n σ

/-- Each factor is at least `1/2` for `t ≥ 1`, `n ≥ 6t − 1` and `σ ≤ 2t − 1`, since then
`3n − 5σ + 2 ≥ 8t + 4`. -/
theorem half_le_fac (t n σ : ℕ) (ht : 1 ≤ t) (hn : 6 * t ≤ n + 1) (hσ : σ + 1 ≤ 2 * t) :
    1 / 2 ≤ fac t n σ := by
  have h : (8 * t + 4 : ℝ) ≤ 3 * n - 5 * σ + 2 := by
    have : (8 * t + 4 : ℤ) ≤ 3 * n - 5 * σ + 2 := by omega
    exact_mod_cast this
  have hpos : (0 : ℝ) < 3 * n - 5 * σ + 2 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  rw [fac, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hpos]
  have : (1 : ℝ) ≤ t := by exact_mod_cast ht
  nlinarith

/-- One step of Corollary 3: `L_t(σ + 1) ≥ L_t(σ) (1 − 4ū_σ)`. -/
theorem lloyd_succ_ge (t n σ : ℕ) (ht : 1 ≤ t) (hn : 6 * t ≤ n + 1) (hσ : 1 ≤ σ)
    (hσt : σ + 1 ≤ 2 * t) :
    QCode.lloyd t n σ * fac t n σ ≤ QCode.lloyd t n (σ + 1) := by
  obtain ⟨-, hM⟩ := M_mul_le t n σ ht hn hσ (by omega)
  have hsub := lloyd_sub_lloyd_succ t n σ ht hσ (by omega)
  have hpos : (0 : ℝ) < 3 * n - 5 * σ + 2 := by
    have : (0 : ℤ) < 3 * n - 5 * σ + 2 := by omega
    exact_mod_cast this
  set M : ℝ := (kp (n - 1 - σ) (σ - 1) (t - 1) : ℝ)
  have hM' : M ≤ t * QCode.lloyd t n σ / (3 * n - 5 * σ + 2) := by
    rw [le_div_iff₀ hpos]; linarith
  have hsub' : QCode.lloyd t n (σ + 1) = QCode.lloyd t n σ - 4 * M := by linarith
  rw [hsub', fac]
  have : QCode.lloyd t n σ * (4 * t / (3 * n - 5 * σ + 2)) =
      4 * (t * QCode.lloyd t n σ / (3 * n - 5 * σ + 2)) := by ring
  rw [mul_sub, mul_one, this]
  linarith

/-- **Corollary 3.** For `t ≥ 1`, `n ≥ 6t − 1` and `1 ≤ s ≤ 2t`,
`L_t(s) ≥ 3^t (n − 1 choose t) Λ(s)` with `Λ(s) = ∏_{σ=1}^{s−1} (1 − 4t/(3n − 5σ + 2))`. -/
theorem lloyd_ge_prod (t n s : ℕ) (ht : 1 ≤ t) (hn : 6 * t ≤ n + 1) (hs : 1 ≤ s)
    (hst : s ≤ 2 * t) :
    3 ^ t * ((n - 1).choose t : ℝ) * Λ t n s ≤ QCode.lloyd t n s := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp [Λ, lloyd_one t n (by omega)]
    · have ih' := ih hs0 (by omega)
      rw [Λ, prod_Ico_succ_top (by omega), ← Λ, ← mul_assoc]
      have hf : 0 ≤ fac t n s := le_trans (by norm_num) (half_le_fac t n s ht hn (by omega))
      exact (mul_le_mul_of_nonneg_right ih' hf).trans (lloyd_succ_ge t n s ht hn hs0 (by omega))

/-- `Λ(s) > 0`: every factor is at least `1/2`. -/
theorem Λ_pos (t n s : ℕ) (ht : 1 ≤ t) (hn : 6 * t ≤ n + 1) (hst : s ≤ 2 * t) : 0 < Λ t n s :=
  prod_pos fun σ hσ => lt_of_lt_of_le (by norm_num)
    (half_le_fac t n σ ht hn (by simp only [mem_Ico] at hσ; omega))

end QHBCrude
