/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingBound.Stage2

/-!
# The quantum Hamming bound, crude route: `E(s)` decreases in `n` (Step 1)

Step 1 of §7 of `docs/research/quantum-hamming/qhb_crude_route.md`, for the integer form
`QHBStage2.E` of the ratio bound `E(s)` (Lemma 5 split by the parity of `s`, with `b = ⌈s/2⌉`):

* `QHBStep1.E_succ_le`: `E_t(n + 1, s) ≤ E_t(n, s)` for `t ≥ 1`, `n ≥ 6t − 1` and `1 ≤ s ≤ 2t`;
* `QHBStep1.E_le_E_n0`: hence `E_t(n, s) ≤ E_t(6t − 1, s)`, so the closing estimates only need
  `n₀ = 6t − 1`.

`QHBStep1.E_eq` writes `E(s)` as `2^s t^{(b)}` times six factors, each monotone in `n`:
* `w_t(n)/w_t(n − 1) = n/(n − t)` decreases (`X1_anti`);
* `R₀/(R₀ − t)` and `R/(R − t)` decrease, with `R₀ = 3(n − t + 1)`, `R = 3(n − s − t + 1)`
  (`ratio_anti`);
* `P(s, q)` decreases because `q = (t − b)/R` does and `P` has nonnegative coefficients
  (`P_mono`);
* `1/Λ(s)²` decreases because every factor `1 − 4t/(3n − 5σ + 2)` of `Λ` increases (`Λ_mono`);
* the pairing factor `X₅ = w_t(n − s)/(w_t(n − 1) R^b)` decreases (`X5_anti`). This replaces the
  real-variable pairing of the note. With `M = n − s − t + 1`,
  `X₅(n + 1)/X₅(n) = (n − s + 1)(n − t) M^{b−1}/(n (M + 1)^b)`. This is at most `1` because
  `(M + 1)^b ≥ M^{b−1}(M + b)` (`pow_succ_ge`) and `n b ≥ t(s − 1)`.
-/

open Finset

namespace QHBStep1

open QHBStage2 QHBCrude

/-- `(M + 1)^(b + 1) ≥ M^b (M + b + 1)` for `M ≥ 0`. -/
theorem pow_succ_ge (M : ℝ) (hM : 0 ≤ M) (b : ℕ) :
    M ^ b * (M + b + 1) ≤ (M + 1) ^ (b + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hMb : 0 ≤ M ^ b := pow_nonneg hM b
    calc M ^ (b + 1) * (M + (b + 1 : ℕ) + 1)
        = M * (M ^ b * (M + b + 1)) + M ^ (b + 1) := by push_cast; ring
      _ ≤ M * (M ^ b * (M + b + 1)) + M ^ b * (M + b + 1) := by
          have : M ^ (b + 1) ≤ M ^ b * (M + b + 1) := by
            rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) hMb
          linarith
      _ = (M + 1) * (M ^ b * (M + b + 1)) := by ring
      _ ≤ (M + 1) * (M + 1) ^ (b + 1) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (M + 1) ^ (b + 1 + 1) := by ring

/-- `w_t(m + 1) (m + 1 − t) = (m + 1) w_t(m)`. -/
theorem w_succ_mul (m t : ℕ) :
    w (m + 1) t * ((m + 1 - t : ℕ) : ℝ) = (m + 1 : ℕ) * w m t := by
  unfold w
  have h := Nat.choose_mul_succ_eq m t
  have h' : ((m + 1).choose t : ℝ) * ((m + 1 - t : ℕ) : ℝ) = (m.choose t : ℝ) * (m + 1 : ℕ) := by
    exact_mod_cast h.symm
  rw [mul_assoc, h']
  ring

/-- `R/(R − t)` decreases in `R > t`. -/
theorem ratio_anti {t R R' : ℝ} (ht : 0 ≤ t) (hR : t < R) (hRR : R ≤ R') :
    R' / (R' - t) ≤ R / (R - t) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- `P(s, q)` is monotone in `q ≥ 0`. -/
theorem P_mono (s : ℕ) {q q' : ℝ} (hq : 0 ≤ q') (hqq : q' ≤ q) : P s q' ≤ P s q :=
  sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqq _) (by positivity)

/-- `Λ(s)` increases in `n`. -/
theorem Λ_mono (t n s : ℕ) (ht : 1 ≤ t) (hn : 6 * t ≤ n + 1) (hst : s ≤ 2 * t) :
    Λ t n s ≤ Λ t (n + 1) s := by
  unfold Λ
  refine Finset.prod_le_prod₀ (fun σ hσ => ?_) fun σ hσ => ?_
  · simp only [mem_Ico] at hσ
    exact le_trans (by norm_num) (half_le_fac t n σ ht hn (by omega))
  · simp only [mem_Ico] at hσ
    have hd : (0 : ℝ) < 3 * n - 5 * σ + 2 := by
      have : (0 : ℤ) < 3 * n - 5 * σ + 2 := by omega
      exact_mod_cast this
    have ht0 : (0 : ℝ) ≤ 4 * t := by positivity
    rw [fac, fac, sub_le_sub_iff_left]
    push_cast
    exact div_le_div_of_nonneg_left ht0 hd (by linarith)

/-- The factor `X₅ = w_t(n − s)/(w_t(n − 1) R^b)` of `E(s)`, with `R = 3(n − s − t + 1)` and
`b = ⌈s/2⌉`. -/
noncomputable def X5 (t n s : ℕ) : ℝ :=
  w (n - s) t / (w (n - 1) t * (3 * ((n - s - t + 1 : ℕ) : ℝ)) ^ ((s + 1) / 2))

/-- `E(s)` as a product of factors, each monotone in `n`. -/
theorem E_eq (t n s : ℕ) :
    E t n s = 2 ^ s * (t.descFactorial ((s + 1) / 2) : ℝ) * (w n t / w (n - 1) t) *
      ((3 * (n - t + 1 : ℕ)) / ((3 * (n - t + 1 : ℕ)) - t)) *
      ((3 * (n - s - t + 1 : ℕ)) / ((3 * (n - s - t + 1 : ℕ)) - t)) *
      P s ((t - (s + 1) / 2 : ℕ) / (3 * (n - s - t + 1 : ℕ))) * X5 t n s / Λ t n s ^ 2 := by
  unfold E Bb F X5
  ring

theorem w_pos (m t : ℕ) (h : t ≤ m) : 0 < w m t := by
  unfold w
  have : (0 : ℝ) < m.choose t := by exact_mod_cast Nat.choose_pos h
  positivity

/-- `w_t(m + 1)/w_t(m) = (m + 1)/(m + 1 − t)` for `t ≤ m`. -/
theorem w_ratio (m t : ℕ) (h : t ≤ m) :
    w (m + 1) t / w m t = ((m + 1 : ℕ) : ℝ) / ((m + 1 - t : ℕ) : ℝ) := by
  have hd : (0 : ℝ) < ((m + 1 - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1 - t)
  rw [div_eq_div_iff (w_pos m t h).ne' hd.ne', w_succ_mul]

/-- The factor `w_t(n)/w_t(n − 1) = n/(n − t)` decreases in `n`. -/
theorem X1_anti (n t : ℕ) (h : t + 1 ≤ n) :
    w (n + 1) t / w n t ≤ w n t / w (n - 1) t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, w_ratio (m + 1) t (by omega), w_ratio m t (by omega),
    div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < m + 1 + 1 - t))
      (by exact_mod_cast (by omega : 0 < m + 1 - t))]
  have e1 : ((m + 1 + 1 - t : ℕ) : ℝ) = (m : ℝ) + 2 - t := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((m + 1 - t : ℕ) : ℝ) = (m : ℝ) + 1 - t := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1, e2]
  push_cast
  nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]

/-- The pairing factor `X₅` decreases in `n` (Step 1 of the note, in integer form): with
`M = n − s − t + 1` and `b = ⌈s/2⌉ ≥ 1`, the ratio `X₅(n + 1)/X₅(n)` is
`(n − s + 1)(n − t) M^{b−1} / (n (M + 1)^b) ≤ 1`, because `(M + 1)^b ≥ M^{b−1}(M + b)` and
`n b ≥ t (s − 1)`. -/
theorem X5_anti (t n s : ℕ) (hs : 1 ≤ s) (hst : s + t ≤ n) (hn2 : 2 * t ≤ n) :
    X5 t (n + 1) s ≤ X5 t n s := by
  unfold X5
  set b := (s + 1) / 2 with hb
  obtain ⟨c, hc⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, n - s = N := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, N - t + 1 = M := ⟨_, rfl⟩
  have e1 : n + 1 - s = N + 1 := by omega
  have e2 : n + 1 - s - t + 1 = M + 1 := by omega
  rw [e2, e1, hN, hM, Nat.add_sub_cancel, hc]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have htN : t ≤ N := by omega
  have hM1 : 1 ≤ M := by omega
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hwN := w_pos N t htN
  have hwk := w_pos k t (by omega)
  have hwk1 := w_pos (k + 1) t (by omega)
  -- the two `w`-identities
  have i1 := w_succ_mul N t
  have i2 := w_succ_mul k t
  have eM : ((N + 1 - t : ℕ) : ℝ) = M := by congr 1; omega
  rw [eM] at i1
  have eK : ((k + 1 - t : ℕ) : ℝ) = (M : ℝ) + s - 1 := by
    have : k + 1 - t = M + s - 1 := by omega
    rw [this, Nat.cast_sub (by omega)]; push_cast; ring
  rw [eK] at i2
  have eN : ((N + 1 : ℕ) : ℝ) = (k : ℝ) + 2 - s := by
    have : N + 1 = k + 2 - s := by omega
    rw [this, Nat.cast_sub (by omega)]; push_cast; ring
  rw [eN] at i1
  have hks : (k : ℝ) + 1 = (M : ℝ) + s + t - 1 := by
    have h : k + 1 + 1 = M + s + t := by omega
    have := congrArg (fun x : ℕ => (x : ℝ)) h
    push_cast at this
    linarith
  have hb2 : (s : ℝ) ≤ 2 * (c + 1) := by
    have : s ≤ 2 * (c + 1) := by omega
    exact_mod_cast this
  have hn2' : 2 * (t : ℝ) ≤ k + 1 := by exact_mod_cast hn2
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  push_cast at i2 ⊢
  -- the Bernoulli step
  have hB := pow_succ_ge (M : ℝ) (by positivity) c
  have hMc : 0 ≤ (M : ℝ) ^ c := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  -- reduce to `(N+1)(n−t) M^{b} ≤ n M (M+1)^{b}` times `w_N w_{n−1} 3^b`
  have key : ((k : ℝ) + 2 - s) * ((M : ℝ) + s - 1) * (M : ℝ) ^ (c + 1) ≤
      ((k : ℝ) + 1) * M * ((M : ℝ) + 1) ^ (c + 1) := by
    have h1 : ((k : ℝ) + 2 - s) * ((M : ℝ) + s - 1) ≤ ((k : ℝ) + 1) * (M + c + 1) := by
      nlinarith
    calc ((k : ℝ) + 2 - s) * ((M : ℝ) + s - 1) * (M : ℝ) ^ (c + 1)
        ≤ ((k : ℝ) + 1) * (M + c + 1) * (M : ℝ) ^ (c + 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((k : ℝ) + 1) * M * ((M : ℝ) ^ c * (M + c + 1)) := by ring
      _ ≤ ((k : ℝ) + 1) * M * ((M : ℝ) + 1) ^ (c + 1) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
  have hpos : (0 : ℝ) < M * ((M : ℝ) + s - 1) := by
    have : (0 : ℝ) < (M : ℝ) + s - 1 := by linarith
    positivity
  refine le_of_mul_le_mul_right ?_ hpos
  have h3 : (0 : ℝ) ≤ w N t * w k t * 3 ^ (c + 1) := by positivity
  calc w (N + 1) t * (w k t * (3 * (M : ℝ)) ^ (c + 1)) * (M * ((M : ℝ) + s - 1))
      = (w (N + 1) t * M) * w k t * ((M : ℝ) + s - 1) * 3 ^ (c + 1) * (M : ℝ) ^ (c + 1) := by
        ring
    _ = w N t * w k t * 3 ^ (c + 1) *
          (((k : ℝ) + 2 - s) * ((M : ℝ) + s - 1) * (M : ℝ) ^ (c + 1)) := by rw [i1]; ring
    _ ≤ w N t * w k t * 3 ^ (c + 1) * (((k : ℝ) + 1) * M * ((M : ℝ) + 1) ^ (c + 1)) :=
        mul_le_mul_of_nonneg_left key h3
    _ = w N t * (w (k + 1) t * ((M : ℝ) + s - 1)) * M * 3 ^ (c + 1) *
          ((M : ℝ) + 1) ^ (c + 1) := by rw [i2]; ring
    _ = w N t * (w (k + 1) t * (3 * ((M : ℝ) + 1)) ^ (c + 1)) * (M * ((M : ℝ) + s - 1)) := by
        rw [mul_pow]; ring

/-- **Step 1.** `E(s)` decreases in `n`: `E_t(n + 1, s) ≤ E_t(n, s)` for `t ≥ 1`, `n ≥ 6t − 1` and
`1 ≤ s ≤ 2t`. Each factor of `E_eq` is monotone: `n/(n − t)` (`X1_anti`), `R₀/(R₀ − t)` and
`R/(R − t)` (`ratio_anti`), `P(s, q)` with `q = (t − b)/R` (`P_mono`), the pairing factor
`X₅` (`X5_anti`) and `1/Λ(s)²` (`Λ_mono`). -/
theorem E_succ_le (t n s : ℕ) (ht : 1 ≤ t) (hn : 6 * t ≤ n + 1) (hs : 1 ≤ s) (hst : s ≤ 2 * t) :
    E t (n + 1) s ≤ E t n s := by
  rw [E_eq, E_eq, Nat.add_sub_cancel]
  set b := (s + 1) / 2
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have e0 : ((n + 1 - t + 1 : ℕ) : ℝ) = ((n - t + 1 : ℕ) : ℝ) + 1 := by
    rw [show n + 1 - t + 1 = (n - t + 1) + 1 by omega]; push_cast; ring
  have e1 : ((n + 1 - s - t + 1 : ℕ) : ℝ) = ((n - s - t + 1 : ℕ) : ℝ) + 1 := by
    rw [show n + 1 - s - t + 1 = (n - s - t + 1) + 1 by omega]; push_cast; ring
  have hR0 : (t : ℝ) < 3 * ((n - t + 1 : ℕ) : ℝ) := by
    have : t < 3 * (n - t + 1) := by omega
    exact_mod_cast this
  have hR : (t : ℝ) < 3 * ((n - s - t + 1 : ℕ) : ℝ) := by
    have : t < 3 * (n - s - t + 1) := by omega
    exact_mod_cast this
  rw [e0, e1]
  -- the factors
  have f1 := X1_anti n t (by omega)
  have f2 := ratio_anti ht0 hR0 (by linarith : 3 * ((n - t + 1 : ℕ) : ℝ) ≤
    3 * (((n - t + 1 : ℕ) : ℝ) + 1))
  have f3 := ratio_anti ht0 hR (by linarith : 3 * ((n - s - t + 1 : ℕ) : ℝ) ≤
    3 * (((n - s - t + 1 : ℕ) : ℝ) + 1))
  have hq0 : (0 : ℝ) ≤ ((t - b : ℕ) : ℝ) / (3 * (((n - s - t + 1 : ℕ) : ℝ) + 1)) := by positivity
  have f4 := P_mono s hq0 (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith)
    (by linarith : 3 * ((n - s - t + 1 : ℕ) : ℝ) ≤ 3 * (((n - s - t + 1 : ℕ) : ℝ) + 1)))
  have f5 := X5_anti t n s hs (by omega) (by omega)
  have hΛ := Λ_mono t n s ht hn hst
  have hΛ0 := Λ_pos t n s ht hn hst
  -- nonnegativity of the factors at `n + 1`
  have p1 : 0 ≤ w (n + 1) t / w n t := div_nonneg (w_nonneg _ _) (w_nonneg _ _)
  have p2 : 0 ≤ 3 * (((n - t + 1 : ℕ) : ℝ) + 1) / (3 * (((n - t + 1 : ℕ) : ℝ) + 1) - t) :=
    div_nonneg (by positivity) (by linarith)
  have p3 : 0 ≤ 3 * (((n - s - t + 1 : ℕ) : ℝ) + 1) /
      (3 * (((n - s - t + 1 : ℕ) : ℝ) + 1) - t) := div_nonneg (by positivity) (by linarith)
  have p4 : 0 ≤ P s (((t - b : ℕ) : ℝ) / (3 * (((n - s - t + 1 : ℕ) : ℝ) + 1))) :=
    sum_nonneg fun r _ => by positivity
  have p5 : 0 ≤ X5 t (n + 1) s := by
    unfold X5; exact div_nonneg (w_nonneg _ _) (mul_nonneg (w_nonneg _ _) (by positivity))
  have p2' : 0 ≤ 3 * ((n - t + 1 : ℕ) : ℝ) / (3 * ((n - t + 1 : ℕ) : ℝ) - t) :=
    div_nonneg (by positivity) (by linarith)
  have p3' : 0 ≤ 3 * ((n - s - t + 1 : ℕ) : ℝ) / (3 * ((n - s - t + 1 : ℕ) : ℝ) - t) :=
    div_nonneg (by positivity) (by linarith)
  have p4' := p4.trans f4
  have p1' := p1.trans f1
  have p5' := p5.trans f5
  have hK : (0 : ℝ) ≤ 2 ^ s * (t.descFactorial b : ℝ) := by positivity
  refine div_le_div₀ ?_ ?_ (by positivity) (pow_le_pow_left₀ hΛ0.le hΛ 2)
  · have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK p1') p2') p3') p4') p5'
    simpa only [mul_assoc] using this
  · gcongr

/-- **Step 1, iterated**: `E_t(n, s) ≤ E_t(6t − 1, s)` for every `n ≥ 6t − 1`. -/
theorem E_le_E_n0 (t n s : ℕ) (ht : 1 ≤ t) (hn : 6 * t ≤ n + 1) (hs : 1 ≤ s)
    (hst : s ≤ 2 * t) : E t n s ≤ E t (6 * t - 1) s := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 6 * t - 1 + k := ⟨n - (6 * t - 1), by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc]
    exact (E_succ_le t _ s ht (by omega) hs hst).trans (ih (by omega))

end QHBStep1
