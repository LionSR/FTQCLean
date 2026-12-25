/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingSmall

/-!
# Stage 2 of the quantum Hamming bound for every `t`: the crude count and the ratio `E(s)`

Test.
-/

open Finset

namespace QHBStage2

/-- `w_k(N) = 3^k (N choose k)`. -/
def w (N k : ℕ) : ℝ := 3 ^ k * N.choose k

/-- `F(k) = t (t-1) ⋯ (t-k+1) / R^k`. -/
noncomputable def F (t : ℕ) (R : ℝ) (k : ℕ) : ℝ := (t.descFactorial k : ℝ) / R ^ k

theorem w_nonneg (N k : ℕ) : 0 ≤ w N k := by unfold w; positivity

theorem F_nonneg (t : ℕ) {R : ℝ} (hR : 0 < R) (k : ℕ) : 0 ≤ F t R k := by
  unfold F; positivity

theorem F_succ (t : ℕ) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    F t R (k + 1) = F t R k * ((t - k : ℕ) / R) := by
  unfold F
  rw [Nat.descFactorial_succ, pow_succ]
  push_cast
  field_simp

/-- `F(k + i) ≤ F(k) ((t - k)/R)^i`. -/
theorem F_add_le (t : ℕ) {R : ℝ} (hR : 0 < R) (k i : ℕ) :
    F t R (k + i) ≤ F t R k * ((t - k : ℕ) / R) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, F_succ t hR, pow_succ, ← mul_assoc]
    refine mul_le_mul ih ?_ (by positivity) (by
      exact mul_nonneg (F_nonneg t hR k) (by positivity))
    refine div_le_div_of_nonneg_right ?_ hR.le
    exact_mod_cast Nat.sub_le_sub_left (Nat.le_add_right k i) t

/-- `w_{j-1}(N) · 3 (N - j + 1) = w_j(N) · j`. -/
theorem w_pred_mul (N j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N) :
    w N (j - 1) * (3 * (N - j + 1 : ℕ)) = w N j * j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [w, Nat.add_sub_cancel]
  have h := Nat.choose_succ_right_eq N i
  have h' : ((N.choose (i + 1) : ℕ) : ℝ) * (i + 1 : ℕ) = (N.choose i : ℝ) * (N - i : ℕ) := by
    exact_mod_cast h
  have hNi : N - (i + 1) + 1 = N - i := by omega
  rw [hNi, pow_succ]
  push_cast at h' ⊢
  linear_combination (-(3 ^ i * 3) : ℝ) * h'

/-- `w_{t-h}(N) ≤ w_t(N) F(h)`, with `R = 3 (N - t + 1)`. -/
theorem w_sub_le (N t : ℕ) (htN : t ≤ N) (h : ℕ) (hh : h ≤ t) :
    w N (t - h) ≤ w N t * F t (3 * (N - t + 1 : ℕ)) h := by
  have hR : (0 : ℝ) < 3 * (N - t + 1 : ℕ) := by positivity
  induction h with
  | zero => simp [F]
  | succ h ih =>
    have ih := ih (by omega)
    set j := t - h with hj
    have hj1 : 1 ≤ j := by omega
    have hjN : j ≤ N := by omega
    have key := w_pred_mul N j hj1 hjN
    have hpos : (0 : ℝ) < 3 * (N - j + 1 : ℕ) := by positivity
    have hle : (3 * (N - t + 1 : ℕ) : ℝ) ≤ 3 * (N - j + 1 : ℕ) := by
      have : N - t + 1 ≤ N - j + 1 := by omega
      exact_mod_cast Nat.mul_le_mul_left 3 this
    have hsub : t - (h + 1) = j - 1 := by omega
    rw [hsub, F_succ t hR, show (t - h : ℕ) = j from rfl]
    -- w (j-1) = w j * j / (3 (N - j + 1)) ≤ w j * j / R
    have h1 : w N (j - 1) = w N j * j / (3 * (N - j + 1 : ℕ)) := by
      rw [eq_div_iff hpos.ne']; exact key
    rw [h1]
    calc w N j * j / (3 * (N - j + 1 : ℕ))
        ≤ w N j * j / (3 * (N - t + 1 : ℕ)) :=
          div_le_div_of_nonneg_left (by have := w_nonneg N j; positivity) hR hle
      _ ≤ w N t * F t (3 * (N - t + 1 : ℕ)) h * j / (3 * (N - t + 1 : ℕ)) := by
          gcongr
      _ = _ := by ring

/-- The geometric tail. For `x ∈ [0, 1)`, `∑_{i < m} x^i ≤ 1/(1 - x)`. -/
theorem geom_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    ∑ i ∈ range m, x ^ i ≤ 1 / (1 - x) := by
  rw [geom_sum_eq hx1.ne, le_div_iff₀ (by linarith)]
  have : 0 ≤ x ^ m := pow_nonneg hx0 m
  rw [div_mul_eq_mul_div, div_le_one_of_neg (by linarith)]
  nlinarith

/-- **The tail of the volume.** With `R = 3 (N - t + 1) > t`:
`∑_{j + k ≤ t} w_j(N) ≤ w_t(N) F(k) R/(R - t)`. -/
theorem tail_le (N t k : ℕ) (htN : t ≤ N) (hρ : (t : ℝ) < 3 * (N - t + 1 : ℕ)) :
    ∑ j ∈ range (N + 1), (if j + k ≤ t then w N j else 0) ≤
      w N t * F t (3 * (N - t + 1 : ℕ)) k *
        ((3 * (N - t + 1 : ℕ)) / ((3 * (N - t + 1 : ℕ)) - t)) := by
  set R : ℝ := 3 * (N - t + 1 : ℕ) with hRdef
  have hR : 0 < R := by rw [hRdef]; positivity
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hRt : 0 < R - t := by linarith
  have hc : 0 ≤ R / (R - t) := div_nonneg hR.le hRt.le
  have hwF : 0 ≤ w N t * F t R k := mul_nonneg (w_nonneg N t) (F_nonneg t hR k)
  by_cases hk : t < k
  · rw [sum_eq_zero fun j _ => by rw [ite_eq_right (by omega)]]
    exact mul_nonneg hwF hc
  push Not at hk
  set x : ℝ := t / R with hx
  have hx0 : 0 ≤ x := div_nonneg ht0 hR.le
  have hx1 : x < 1 := by rw [hx, div_lt_one hR]; exact hρ
  have hterm : ∀ j ∈ range (N + 1), (if j + k ≤ t then w N j else 0) ≤
      (if j + k ≤ t then w N t * F t R k * x ^ (t - k - j) else 0) := by
    intro j _
    split_ifs with hjk
    · have h1 := w_sub_le N t htN (t - j) (Nat.sub_le t j)
      rw [show t - (t - j) = j by omega] at h1
      refine h1.trans ?_
      have h2 := F_add_le t hR k (t - k - j)
      rw [show k + (t - k - j) = t - j by omega] at h2
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (h2.trans ?_) (w_nonneg N t)
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
        (F_nonneg t hR k)
      refine div_le_div_of_nonneg_right ?_ hR.le
      exact_mod_cast Nat.sub_le t k
    · exact le_rfl
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter]
  have hfilt : (range (N + 1)).filter (fun j => j + k ≤ t) = range (t - k + 1) := by
    ext j; simp only [mem_filter, mem_range]; omega
 
  have hrefl : ∑ i ∈ range (t - k + 1), x ^ (t - k - i) = ∑ i ∈ range (t - k + 1), x ^ i := by
    rw [← sum_range_reflect (fun i => x ^ i) (t - k + 1)]
    exact sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel]
  rw [hfilt, ← mul_sum, hrefl]
  refine mul_le_mul_of_nonneg_left ?_ hwF
  refine (geom_le x hx0 hx1 _).trans (le_of_eq ?_)
  rw [hx]; field_simp

/-- The parity sum `P(s, q) = ∑_{r ≤ s} (s choose r) q^{⌈(s+r)/2⌉ - ⌈s/2⌉}`. For even
`s` it is `∑_j (s+1 choose 2j) q^j`, for odd `s` it is `∑_j (s+1 choose 2j+1) q^j`. -/
noncomputable def P (s : ℕ) (q : ℝ) : ℝ :=
  ∑ r ∈ range (s + 1), (s.choose r : ℝ) * q ^ ((s + r + 1) / 2 - (s + 1) / 2)

/-- **Lemma 5 in integer form**: the bound on `B_t(n, s)`, with `N = n - s`,
`R = 3 (N - t + 1)` and `b = ⌈s/2⌉`. -/
noncomputable def Bb (t n s : ℕ) : ℝ :=
  2 ^ s * w (n - s) t * ((3 * (n - s - t + 1 : ℕ)) / ((3 * (n - s - t + 1 : ℕ)) - t)) *
    F t (3 * (n - s - t + 1 : ℕ)) ((s + 1) / 2) *
      P s ((t - (s + 1) / 2 : ℕ) / (3 * (n - s - t + 1 : ℕ)))

/-- **Lemma 5** (integer form): `B_t(n, s) ≤ Bb`. -/
theorem B_le (t n s : ℕ) (htN : t ≤ n - s)
    (hρ : (t : ℝ) < 3 * (n - s - t + 1 : ℕ)) : (QHBGen.B t n s : ℝ) ≤ Bb t n s := by
  set N := n - s
  set R : ℝ := 3 * (N - t + 1 : ℕ) with hRdef
  have hR : 0 < R := by rw [hRdef]; positivity
  have hRt : 0 < R - t := by linarith
  set c : ℝ := R / (R - t)
  have hc : 0 ≤ c := div_nonneg hR.le hRt.le
  set b := (s + 1) / 2
  set q : ℝ := (t - b : ℕ) / R
  -- regroup the double sum by `r`
  have hB : (QHBGen.B t n s : ℝ) = ∑ r ∈ range (s + 1), (s.choose r : ℝ) * 2 ^ s *
      ∑ j ∈ range (N + 1), (if j + (s + r + 1) / 2 ≤ t then w N j else 0) := by
    rw [QHBGen.B]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hiff : s + r + 2 * j ≤ 2 * t ↔ j + (s + r + 1) / 2 ≤ t := by omega
    by_cases h : s + r + 2 * j ≤ 2 * t
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h), w]; ring
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h'))]; simp
  rw [hB, Bb]
  calc ∑ r ∈ range (s + 1), (s.choose r : ℝ) * 2 ^ s *
        ∑ j ∈ range (N + 1), (if j + (s + r + 1) / 2 ≤ t then w N j else 0)
      ≤ ∑ r ∈ range (s + 1), (s.choose r : ℝ) * 2 ^ s *
          (w N t * F t R b * q ^ ((s + r + 1) / 2 - b) * c) := by
        refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (tail_le N t _ htN hρ).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ hc
        rw [mul_assoc (w N t)]
        refine mul_le_mul_of_nonneg_left ?_ (w_nonneg N t)
        have h := F_add_le t hR b ((s + r + 1) / 2 - b)
        rwa [show b + ((s + r + 1) / 2 - b) = (s + r + 1) / 2 by omega] at h
    _ = _ := by
        simp only [P, mul_sum]
        refine sum_congr rfl fun r _ => by ring

/-- `V_t(n) ≤ w_t(n) R₀/(R₀ - t)`, with `R₀ = 3 (n - t + 1)`. -/
theorem volume_le (t n : ℕ) (htn : t ≤ n) (hρ : (t : ℝ) < 3 * (n - t + 1 : ℕ)) :
    (QCode.volume t n : ℝ) ≤ w n t * ((3 * (n - t + 1 : ℕ)) / ((3 * (n - t + 1 : ℕ)) - t)) := by
  have h := tail_le n t 0 htn hρ
  simp only [add_zero, F, Nat.descFactorial_zero, pow_zero, Nat.cast_one, div_one,
    mul_one] at h
  refine le_of_eq_of_le ?_ h
  rw [QCode.volume, ← sum_filter]
  have hfilt : (range (n + 1)).filter (fun j => j ≤ t) = range (t + 1) := by
    ext j; simp only [mem_filter, mem_range]; omega
  rw [hfilt]
  push_cast
  exact sum_congr rfl fun j _ => by rw [w]

end QHBStage2
