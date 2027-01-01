/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingBound.Crude

/-!
# The Lloyd values for an alphabet of `c + 1` letters

The `c`-ary form of the Lloyd-value facts of `FTQCLean.Quantum.Code.HammingBound.Crude` (where
`c = 3`), for the crude route to the qudit quantum Hamming bound (`c = d² − 1`;
`docs/research/quantum-hamming/qhb_qudit_uniform.md` §1). With `L_t(s) = ∑_{k ≤ t} K_k(s)`, the
Krawtchouk polynomials `K_k = krawtchouk c n k` and `P_k = [z^k] (1 + cz)^a (1 − z)^b`:

* `QuditLloyd.lloyd_eq_kpc`: `L_t(s) = [z^t] (1 + cz)^{n−s} (1 − z)^{s−1}` for `1 ≤ s ≤ n`.
* `QuditLloyd.lloyd_one`: `L_t(1) = c^t (n − 1 choose t)`.
* `QuditLloyd.lloyd_sub_lloyd_succ`: `L_t(s) − L_t(s+1) = (c + 1) M(s)`,
  `M(s) = [z^{t−1}] (1 + cz)^{n−1−s} (1 − z)^{s−1}`.
* `QuditLloyd.kpc_recurrence`: the three-term recurrence
  `(k+2) P_{k+2} = (ca − b − (c−1)(k+1)) P_{k+1} − c(a + b − k) P_k`.
* `QuditLloyd.lloyd_pos`, `QuditLloyd.M_mul_le` (**Lemma 3_c**, `qhb_qudit_uniform.md` §1): for
  `c ≥ 20`, `t ≥ 1`, `n ≥ 4t + 1` and `1 ≤ s ≤ 2t`, `L_t(s) > 0`, `M(s) > 0` and
  `(2cn − (2c + 5)s + 5) M(s) ≤ 2t L_t(s)`, that is `M(s)/L_t(s) ≤ t/(cn − (c + 5/2)s + 5/2)`.

The rest of the analysis of `qhb_qudit_uniform.md` (the bound `s = 1`, the step inequality and
the region checks) is not in Lean.
-/

open Finset Polynomial QHBCrude

namespace QuditLloyd

/-- `kpc c a b k = [X^k] (1 + cX)^a (1 − X)^b`. -/
noncomputable def kpc (c a b k : ℕ) : ℤ := ((1 + C (c : ℤ) * X) ^ a * (1 - X) ^ b).coeff k

/-- The Lloyd value `L_t(s) = ∑_{k ≤ t} K_k(s)` for `c + 1` letters. -/
def lloyd (c t n s : ℕ) : ℤ := ∑ k ∈ range (t + 1), krawtchouk c n k s

theorem kpc_eq_krawtchouk (c a b k : ℕ) : kpc c a b k = krawtchouk c (a + b) k b := by
  rw [krawtchouk_eq_coeff, Nat.add_sub_cancel]
  rfl

@[simp] theorem kpc_zero (c a b : ℕ) : kpc c a b 0 = 1 := by
  simp [kpc, coeff_zero_eq_eval_zero]

theorem kpc_succ_left (c a b k : ℕ) :
    kpc c (a + 1) b (k + 1) = kpc c a b (k + 1) + c * kpc c a b k := by
  have : (1 + C (c : ℤ) * X) ^ (a + 1) * (1 - X) ^ b =
      ((1 + C (c : ℤ) * X) ^ a * (1 - X) ^ b) * (1 + C (c : ℤ) * X) := by ring
  rw [kpc, this, coeff_mul_one_add]
  rfl

theorem kpc_succ_right (c a b k : ℕ) :
    kpc c a (b + 1) (k + 1) = kpc c a b (k + 1) - kpc c a b k := by
  have : (1 + C (c : ℤ) * X) ^ a * (1 - X) ^ (b + 1) =
      ((1 + C (c : ℤ) * X) ^ a * (1 - X) ^ b) * (1 - X) := by ring
  rw [kpc, this, coeff_mul_one_sub]
  rfl

theorem kpc_zero_right (c a k : ℕ) : kpc c a 0 k = c ^ k * (a.choose k : ℤ) := by
  rw [kpc, pow_zero, mul_one, coeff_one_add_C_mul_X_pow]

theorem sum_kpc_succ_right (c a b t : ℕ) :
    ∑ k ∈ range (t + 1), kpc c a (b + 1) k = kpc c a b t := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih, kpc_succ_right]; ring

/-- `L_t(s) = [z^t] (1 + cz)^{n−s} (1 − z)^{s−1}` for `1 ≤ s ≤ n`. -/
theorem lloyd_eq_kpc (c t n s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) :
    lloyd c t n s = kpc c (n - s) (s - 1) t := by
  rw [lloyd, ← sum_kpc_succ_right]
  refine sum_congr rfl fun k _ => ?_
  rw [kpc_eq_krawtchouk]
  congr 2 <;> omega

/-- `L_t(1) = c^t (n − 1 choose t)`. -/
theorem lloyd_one (c t n : ℕ) (hn : 1 ≤ n) : lloyd c t n 1 = c ^ t * ((n - 1).choose t : ℤ) := by
  rw [lloyd_eq_kpc c t n 1 le_rfl hn, Nat.sub_self, kpc_zero_right]

/-- `L_t(s) − L_t(s + 1) = (c + 1) M(s)`, `M(s) = kpc c (n − 1 − s) (s − 1) (t − 1)`. -/
theorem lloyd_sub_lloyd_succ (c t n s : ℕ) (ht : 1 ≤ t) (hs : 1 ≤ s) (hsn : s + 1 ≤ n) :
    lloyd c t n s - lloyd c t n (s + 1) = (c + 1) * kpc c (n - 1 - s) (s - 1) (t - 1) := by
  rw [lloyd_eq_kpc c t n s hs (by omega), lloyd_eq_kpc c t n (s + 1) (by omega) hsn]
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a, n - s = a + 1 := ⟨n - 1 - s, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, s = b + 1 := ⟨s - 1, by omega⟩
  have h1 : n - (b + 1 + 1) = a := by omega
  have h2 : n - 1 - (b + 1) = a := by omega
  rw [ha, h1, h2, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, kpc_succ_left,
    kpc_succ_right]
  ring

/-- `L_t(s) = P_t + c P_{t−1}` with `P = kpc c (n − 1 − s) (s − 1)`. -/
theorem lloyd_eq_P (c t n s : ℕ) (ht : 1 ≤ t) (hs : 1 ≤ s) (hsn : s + 1 ≤ n) :
    lloyd c t n s = kpc c (n - 1 - s) (s - 1) t + c * kpc c (n - 1 - s) (s - 1) (t - 1) := by
  rw [lloyd_eq_kpc c t n s hs (by omega)]
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  have : n - s = n - 1 - s + 1 := by omega
  rw [this, kpc_succ_left, Nat.add_sub_cancel]

/-! ### The three-term recurrence -/

theorem mul_derivative_pow_one_add (c a : ℕ) :
    (1 + C (c : ℤ) * X) * derivative ((1 + C (c : ℤ) * X) ^ a) =
      C ((c : ℤ) * a) * (1 + C (c : ℤ) * X) ^ a := by
  rcases a with _ | a
  · simp
  · rw [derivative_pow]
    simp only [derivative_add, derivative_one, derivative_mul, derivative_C, derivative_X,
      zero_mul, zero_add, mul_one, Nat.add_sub_cancel]
    rw [pow_succ]
    simp only [C_mul, map_natCast]
    push_cast
    ring

/-- `(1 + cX)(1 − X) f' = ((ca − b) − c(a + b) X) f` for `f = (1 + cX)^a (1 − X)^b`. -/
theorem derivative_identity (c a b : ℕ) :
    ((1 + C (c : ℤ) * X) ^ a * (1 - X) ^ b).derivative * (1 - X) * (1 + C (c : ℤ) * X) =
      ((1 + C (c : ℤ) * X) ^ a * (1 - X) ^ b) *
        (C ((c : ℤ) * a - b) - C ((c : ℤ) * ((a : ℤ) + b)) * X) := by
  have hA := mul_derivative_pow_one_add c a
  have hB := mul_derivative_pow_one_sub b
  rw [derivative_mul]
  have : (derivative ((1 + C (c : ℤ) * X) ^ a) * (1 - X) ^ b +
      (1 + C (c : ℤ) * X) ^ a * derivative ((1 - X) ^ b)) * (1 - X) * (1 + C (c : ℤ) * X) =
      ((1 + C (c : ℤ) * X) * derivative ((1 + C (c : ℤ) * X) ^ a)) * (1 - X) ^ b * (1 - X) +
      ((1 - X) * derivative ((1 - X : ℤ[X]) ^ b)) * (1 + C (c : ℤ) * X) ^ a *
        (1 + C (c : ℤ) * X) := by
    ring
  rw [this, hA, hB]
  simp only [C_sub, C_mul, C_add, map_natCast, C_neg]
  ring

/-- **The three-term recurrence**, `P_k = kpc c a b k`:
`(k + 2) P_{k+2} = (ca − b − (c − 1)(k + 1)) P_{k+1} − c(a + b − k) P_k`. -/
theorem kpc_recurrence (c a b k : ℕ) :
    ((k : ℤ) + 2) * kpc c a b (k + 2) =
      ((c : ℤ) * a - b - ((c : ℤ) - 1) * (k + 1)) * kpc c a b (k + 1) -
        c * ((a : ℤ) + b - k) * kpc c a b k := by
  have h := congrArg (fun p : ℤ[X] => p.coeff (k + 1)) (derivative_identity c a b)
  set f := (1 + C (c : ℤ) * X) ^ a * (1 - X) ^ b with hf
  simp only [coeff_mul_one_add, coeff_mul_one_sub, coeff_mul_lin] at h
  unfold kpc
  rw [← hf]
  rcases k with _ | m
  · rw [coeff_mul_one_sub_zero, coeff_derivative, coeff_derivative] at h
    push_cast at h ⊢
    linear_combination h
  · rw [coeff_mul_one_sub, coeff_derivative, coeff_derivative, coeff_derivative] at h
    simp only [Nat.add_assoc, Nat.reduceAdd] at h ⊢
    push_cast at h ⊢
    linear_combination h

/-- `P_1 = ca − b`. -/
theorem kpc_one (c a b : ℕ) : kpc c a b 1 = c * (a : ℤ) - b := by
  have h := congrArg (fun p : ℤ[X] => p.coeff 0) (derivative_identity c a b)
  set f := (1 + C (c : ℤ) * X) ^ a * (1 - X) ^ b with hf
  rw [coeff_mul_one_add_zero, coeff_mul_one_sub_zero, coeff_derivative, coeff_mul_lin_zero] at h
  have h0 : f.coeff 0 = 1 := kpc_zero c a b
  unfold kpc
  rw [← hf]
  rw [h0] at h
  push_cast at h
  linear_combination h

/-! ### Lemma 3_c: the ratio bound -/

/-- `H^B_k = 2ca − Bb − 2ck + 2c`, twice the `G_k` of `qhb_qudit_uniform.md` §1 with
`β = B/2`. -/
def HB (B c a b k : ℕ) : ℤ := 2 * (c : ℤ) * a - B * b - 2 * c * k + 2 * c

/-- `H_k = 2ca − 5b − 2ck + 2c`, twice the `G_k` of `qhb_qudit_uniform.md` §1 (`β = 5/2`). -/
def H (c a b k : ℕ) : ℤ := HB 5 c a b k

/-- **Lemma 3_c, generic form, any `β = B/2 ≥ 1`.** If `H^B_t > 0`,
`(B − 2) H^B_{t−1} ≥ 2(t − 1)(2c + B)` and `a + b + 1 ≥ t`, then for `1 ≤ k ≤ t`: `P_k > 0`,
`P_{k−1} > 0` and `H^B_k P_{k−1} ≤ 2k P_k`. -/
theorem kpc_ratioB (B c a b t : ℕ) (hB : 2 ≤ B) (h1 : 0 < HB B c a b t)
    (h2 : 2 * ((t : ℤ) - 1) * (2 * c + B) ≤ ((B : ℤ) - 2) * HB B c a b (t - 1))
    (h3 : t ≤ a + b + 1) :
    ∀ k, 1 ≤ k → k ≤ t →
      0 < kpc c a b k ∧ 0 < kpc c a b (k - 1) ∧
        HB B c a b k * kpc c a b (k - 1) ≤ 2 * k * kpc c a b k := by
  have hB' : (2 : ℤ) ≤ B := by exact_mod_cast hB
  intro k hk hkt
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have hH1 : 0 < HB B c a b 1 := lt_of_lt_of_le h1 (by
        simp only [HB, Nat.cast_one]; have : (1 : ℤ) ≤ t := by exact_mod_cast hkt
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ c from by positivity) (sub_nonneg.2 this)])
      simp only [zero_add, Nat.sub_self, kpc_zero, kpc_one, Nat.cast_one]
      simp only [HB, Nat.cast_one] at hH1 ⊢
      have hb : (0 : ℤ) ≤ b := by positivity
      have hBb : 2 * (b : ℤ) ≤ B * b := mul_le_mul_of_nonneg_right hB' hb
      refine ⟨by linarith, one_pos, by linarith⟩
    · obtain ⟨hPk, hPk1, hrat⟩ := ih hk0 (by omega)
      have hc0 : (0 : ℤ) ≤ c := by positivity
      have hHk : 0 < HB B c a b k := lt_of_lt_of_le h1 (by
        simp only [HB]; have : (k : ℤ) ≤ t := by exact_mod_cast (show k ≤ t by omega)
        nlinarith)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hrec := kpc_recurrence c a b j
      simp only [Nat.add_sub_cancel] at hPk1 hrat ⊢
      have hCc : 0 ≤ (c : ℤ) * ((a : ℤ) + b - j) := mul_nonneg hc0 (by omega)
      have hb : (0 : ℤ) ≤ b := by positivity
      -- `(B − 2) H_{j+1} ≥ 2(j + 1)(2c + B)`, by monotonicity from `t − 1`
      have hcond : 0 ≤ ((B : ℤ) - 2) * HB B c a b (j + 1) - 2 * ((j : ℤ) + 1) * (2 * c + B) := by
        have hjt : (j : ℤ) + 1 ≤ t - 1 := by omega
        have e : HB B c a b (j + 1) =
            HB B c a b (t - 1) + 2 * c * ((t - 1 : ℕ) - ((j + 1 : ℕ) : ℤ)) := by
          simp only [HB]; ring
        rw [e]
        have : ((t - 1 : ℕ) : ℤ) = t - 1 := by omega
        rw [this]; push_cast
        have hd : (0 : ℤ) ≤ t - 1 - (j + 1) := by linarith
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hB') hc0) hd,
          mul_nonneg (show (0 : ℤ) ≤ 2 * c + B by positivity) hd]
      have key : HB B c a b (j + 1) * (2 * ((j : ℤ) + 2) * kpc c a b (j + 2) -
          HB B c a b (j + 1 + 1) * kpc c a b (j + 1)) =
          2 * ((c : ℤ) * ((a : ℤ) + b - j)) *
            (2 * ((j : ℤ) + 1) * kpc c a b (j + 1) - HB B c a b (j + 1) * kpc c a b j) +
          kpc c a b (j + 1) * b *
            (((B : ℤ) - 2) * HB B c a b (j + 1) - 2 * ((j : ℤ) + 1) * (2 * c + B)) := by
        simp only [HB] at *
        push_cast at *
        linear_combination (2 * (2 * (c : ℤ) * a - B * b - 2 * c * (j + 1) + 2 * c)) * hrec
      have hnn : 0 ≤ HB B c a b (j + 1) * (2 * ((j : ℤ) + 2) * kpc c a b (j + 2) -
          HB B c a b (j + 1 + 1) * kpc c a b (j + 1)) := by
        rw [key]
        have hr : 0 ≤ 2 * ((j : ℤ) + 1) * kpc c a b (j + 1) - HB B c a b (j + 1) * kpc c a b j := by
          push_cast at hrat; linarith
        exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCc) hr)
          (mul_nonneg (mul_nonneg hPk.le hb) hcond)
      have hD : HB B c a b (j + 1 + 1) * kpc c a b (j + 1) ≤
          2 * ((j + 1 + 1 : ℕ) : ℤ) * kpc c a b (j + 2) := by
        have := nonneg_of_mul_nonneg_right hnn hHk
        push_cast; linarith
      refine ⟨?_, hPk, hD⟩
      have hHk1 : 0 < HB B c a b (j + 1 + 1) := lt_of_lt_of_le h1 (by
        simp only [HB]; have : ((j + 1 + 1 : ℕ) : ℤ) ≤ t := by exact_mod_cast hkt
        push_cast at this ⊢; nlinarith)
      have : 0 < 2 * ((j + 1 + 1 : ℕ) : ℤ) * kpc c a b (j + 2) :=
        lt_of_lt_of_le (mul_pos hHk1 hPk) hD
      exact pos_of_mul_pos_right this (by positivity)

/-- **Lemma 3_c, generic form** (`β = 5/2`). -/
theorem kpc_ratio (c a b t : ℕ) (h1 : 0 < H c a b t)
    (h2 : 2 * ((t : ℤ) - 1) * (2 * c + 5) ≤ 3 * H c a b (t - 1)) (h3 : t ≤ a + b + 1) :
    ∀ k, 1 ≤ k → k ≤ t →
      0 < kpc c a b k ∧ 0 < kpc c a b (k - 1) ∧
        H c a b k * kpc c a b (k - 1) ≤ 2 * k * kpc c a b k :=
  kpc_ratioB 5 c a b t (by norm_num) h1 (by simp only [H] at h2; push_cast; linarith) h3

/-- The hypotheses of Lemma 3_c hold for `a = n − 1 − s`, `b = s − 1` when `c ≥ 20`, `t ≥ 1`,
`n ≥ 4t + 1` and `1 ≤ s ≤ 2t`; then `H_t + 2ct = 2cn − (2c + 5)s + 5`. -/
theorem hyps (c t n s : ℕ) (hc : 20 ≤ c) (ht : 1 ≤ t) (hn : 4 * t + 1 ≤ n) (hs : 1 ≤ s)
    (hst : s ≤ 2 * t) :
    H c (n - 1 - s) (s - 1) t + 2 * c * t = 2 * (c : ℤ) * n - (2 * c + 5) * s + 5 ∧
      0 < H c (n - 1 - s) (s - 1) t ∧
      2 * ((t : ℤ) - 1) * (2 * c + 5) ≤ 3 * H c (n - 1 - s) (s - 1) (t - 1) ∧
      t ≤ n - 1 - s + (s - 1) + 1 := by
  have e1 : ((n - 1 - s : ℕ) : ℤ) = n - 1 - s := by omega
  have e2 : ((s - 1 : ℕ) : ℤ) = s - 1 := by omega
  have e3 : ((t - 1 : ℕ) : ℤ) = t - 1 := by omega
  simp only [H, HB, e1, e2, e3]
  push_cast
  have hc' : (20 : ℤ) ≤ c := by exact_mod_cast hc
  have hn' : (4 : ℤ) * t + 1 ≤ n := by exact_mod_cast hn
  have hst' : (s : ℤ) ≤ 2 * t := by exact_mod_cast hst
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  refine ⟨by ring, by nlinarith, by nlinarith, by omega⟩

/-- **Lemma 3_c** (positivity): `L_t(s) > 0` for `c ≥ 20`, `t ≥ 1`, `n ≥ 4t + 1`,
`1 ≤ s ≤ 2t`. -/
theorem lloyd_pos (c t n s : ℕ) (hc : 20 ≤ c) (ht : 1 ≤ t) (hn : 4 * t + 1 ≤ n) (hs : 1 ≤ s)
    (hst : s ≤ 2 * t) : 0 < lloyd c t n s := by
  obtain ⟨-, h1, h2, h3⟩ := hyps c t n s hc ht hn hs hst
  obtain ⟨hP, hP1, -⟩ := kpc_ratio c _ _ t h1 h2 h3 t ht le_rfl
  rw [lloyd_eq_P c t n s ht hs (by omega)]
  have : (0 : ℤ) ≤ c := by positivity
  nlinarith

/-- **Lemma 3_c** (the ratio bound): `(2cn − (2c + 5)s + 5) M(s) ≤ 2t L_t(s)` with
`M(s) = kpc c (n − 1 − s) (s − 1) (t − 1) > 0`, for `c ≥ 20`, `t ≥ 1`, `n ≥ 4t + 1`,
`1 ≤ s ≤ 2t`. -/
theorem M_mul_le (c t n s : ℕ) (hc : 20 ≤ c) (ht : 1 ≤ t) (hn : 4 * t + 1 ≤ n) (hs : 1 ≤ s)
    (hst : s ≤ 2 * t) :
    0 < kpc c (n - 1 - s) (s - 1) (t - 1) ∧
      (2 * (c : ℤ) * n - (2 * c + 5) * s + 5) * kpc c (n - 1 - s) (s - 1) (t - 1) ≤
        2 * t * lloyd c t n s := by
  obtain ⟨he, h1, h2, h3⟩ := hyps c t n s hc ht hn hs hst
  obtain ⟨-, hP1, hr⟩ := kpc_ratio c _ _ t h1 h2 h3 t ht le_rfl
  refine ⟨hP1, ?_⟩
  rw [lloyd_eq_P c t n s ht hs (by omega), ← he]
  nlinarith

/-! ### Lemma 3_c with `β = 3`, for `c ≥ 15` -/

/-- The hypotheses of Lemma 3_c with `β = 3` (`B = 6`) hold for `a = n − 1 − s`, `b = s − 1`
when `c ≥ 15`, `t ≥ 1`, `n ≥ 4t + 1` and `1 ≤ s ≤ 2t`; then
`H^6_t + 2ct = 2cn − (2c + 6)s + 6`. -/
theorem hyps6 (c t n s : ℕ) (hc : 15 ≤ c) (ht : 1 ≤ t) (hn : 4 * t + 1 ≤ n) (hs : 1 ≤ s)
    (hst : s ≤ 2 * t) :
    HB 6 c (n - 1 - s) (s - 1) t + 2 * c * t = 2 * (c : ℤ) * n - (2 * c + 6) * s + 6 ∧
      0 < HB 6 c (n - 1 - s) (s - 1) t ∧
      2 * ((t : ℤ) - 1) * (2 * c + (6 : ℕ)) ≤ ((6 : ℕ) - 2) * HB 6 c (n - 1 - s) (s - 1) (t - 1) ∧
      t ≤ n - 1 - s + (s - 1) + 1 := by
  have e1 : ((n - 1 - s : ℕ) : ℤ) = n - 1 - s := by omega
  have e2 : ((s - 1 : ℕ) : ℤ) = s - 1 := by omega
  have e3 : ((t - 1 : ℕ) : ℤ) = t - 1 := by omega
  simp only [HB, e1, e2, e3]
  push_cast
  have hc' : (15 : ℤ) ≤ c := by exact_mod_cast hc
  have hn' : (4 : ℤ) * t + 1 ≤ n := by exact_mod_cast hn
  have hst' : (s : ℤ) ≤ 2 * t := by exact_mod_cast hst
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  refine ⟨by ring, by nlinarith, by nlinarith, by omega⟩

/-- **Lemma 3_c with `β = 3`** (the ratio bound): `(2cn − (2c + 6)s + 6) M(s) ≤ 2t L_t(s)`,
`M(s) > 0`, for `c ≥ 15`, `t ≥ 1`, `n ≥ 4t + 1`, `1 ≤ s ≤ 2t`. -/
theorem M_mul_le6 (c t n s : ℕ) (hc : 15 ≤ c) (ht : 1 ≤ t) (hn : 4 * t + 1 ≤ n) (hs : 1 ≤ s)
    (hst : s ≤ 2 * t) :
    0 < kpc c (n - 1 - s) (s - 1) (t - 1) ∧
      (2 * (c : ℤ) * n - (2 * c + 6) * s + 6) * kpc c (n - 1 - s) (s - 1) (t - 1) ≤
        2 * t * lloyd c t n s := by
  obtain ⟨he, h1, h2, h3⟩ := hyps6 c t n s hc ht hn hs hst
  obtain ⟨hP, hP1, hr⟩ := kpc_ratioB 6 c _ _ t (by norm_num) h1 h2 h3 t ht le_rfl
  refine ⟨hP1, ?_⟩
  rw [lloyd_eq_P c t n s ht hs (by omega), ← he]
  nlinarith

end QuditLloyd
