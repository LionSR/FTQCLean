/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.DoobWeak

/-!
# Doob's upcrossing inequality, pathwise

For a real sequence `f` and levels `a < b` (the inequalities hold trivially otherwise), run
the two-state machine that waits for `f ≤ a` and then for `f ≥ b`; each completed passage is
an *upcrossing*. Let `U_t` count upcrossings up to time `t` and let `H_t ∈ {0, 1}` indicate
that the machine is waiting for `f ≥ b` after time `t`.

* `pathwise`: `(b - a) U_N ≤ ∑_{t < N} H_t (f_{t+1} - f_t) + (a - f_N)⁺`;
* `upcrossing`: **Doob's upcrossing inequality** for partial sums `S_k` of independent centred
  summands under a product law, `(b - a) 𝔼 U_N ≤ 𝔼 (a - S_N)⁺`.

**Proof of `upcrossing`.** `H_t` depends only on `S_0, …, S_t`, hence on the coordinates `< t`,
while `S_{t+1} - S_t = φ_t(x_t)` is centred and independent of them: the "gambling" sum has
expectation `0`.
-/

open Finset EfronStein KolmogorovMaximal HoffmannJorgensen

namespace Upcrossing

/-- The upcrossing machine: (waiting for `f ≥ b`?, number of upcrossings so far). -/
noncomputable def st (a b : ℝ) (f : ℕ → ℝ) : ℕ → Bool × ℕ
  | 0 => (decide (f 0 ≤ a), 0)
  | t + 1 =>
    if (st a b f t).1 then
      (if b ≤ f (t + 1) then (false, (st a b f t).2 + 1) else (true, (st a b f t).2))
    else (decide (f (t + 1) ≤ a), (st a b f t).2)

/-- The number of upcrossings of `[a, b]` by `f` up to time `t`. -/
noncomputable def U (a b : ℝ) (f : ℕ → ℝ) (t : ℕ) : ℕ := (st a b f t).2

/-- The predictable indicator: waiting for `f ≥ b` after time `t`. -/
noncomputable def H (a b : ℝ) (f : ℕ → ℝ) (t : ℕ) : ℝ := if (st a b f t).1 then 1 else 0

/-- The machine at time `t` depends only on `f 0, …, f t`. -/
theorem st_congr (a b : ℝ) {f g : ℕ → ℝ} (t : ℕ) (h : ∀ k ≤ t, f k = g k) :
    st a b f t = st a b g t := by
  induction t with
  | zero => simp only [st, h 0 le_rfl]
  | succ t ih =>
    simp only [st, ih fun k hk => h k (by omega), h (t + 1) le_rfl]

theorem st_succ_true_ge {a b : ℝ} {f : ℕ → ℝ} {t : ℕ} (hs : (st a b f t).1 = true)
    (hb : b ≤ f (t + 1)) : st a b f (t + 1) = (false, (st a b f t).2 + 1) := by
  simp [st, hs, hb]

theorem st_succ_true_lt {a b : ℝ} {f : ℕ → ℝ} {t : ℕ} (hs : (st a b f t).1 = true)
    (hb : f (t + 1) < b) : st a b f (t + 1) = (true, (st a b f t).2) := by
  simp [st, hs, not_le.mpr hb]

theorem st_succ_false {a b : ℝ} {f : ℕ → ℝ} {t : ℕ} (hs : (st a b f t).1 = false) :
    st a b f (t + 1) = (decide (f (t + 1) ≤ a), (st a b f t).2) := by
  simp [st, hs]

/-- The invariant behind the pathwise inequality. -/
theorem invariant (a b : ℝ) (f : ℕ → ℝ) (t : ℕ) :
    (b - a) * U a b f t + (if (st a b f t).1 then f t - a else 0) ≤
      ∑ s ∈ range t, H a b f s * (f (s + 1) - f s) := by
  induction t with
  | zero =>
    simp only [U, st, Nat.cast_zero, mul_zero, zero_add, range_zero, sum_empty]
    by_cases h : f 0 ≤ a
    · simp only [h, decide_true, ↓reduceIte]; linarith
    · simp [h]
  | succ t ih =>
    rw [sum_range_succ]
    simp only [U, H] at ih ⊢
    cases hs : (st a b f t).1 with
    | true =>
      simp only [hs, ↓reduceIte] at ih
      simp only [↓reduceIte, one_mul]
      rcases le_or_gt b (f (t + 1)) with hb | hb
      · rw [st_succ_true_ge hs hb]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        push_cast; nlinarith
      · rw [st_succ_true_lt hs hb]
        simp only [↓reduceIte]
        linarith
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte, add_zero] at ih
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
      rw [st_succ_false hs]
      by_cases ha : f (t + 1) ≤ a
      · simp only [ha, decide_true, ↓reduceIte]; linarith
      · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]; linarith

/-- **Pathwise upcrossing inequality.** -/
theorem pathwise (a b : ℝ) (f : ℕ → ℝ) (N : ℕ) :
    (b - a) * U a b f N ≤ ∑ t ∈ range N, H a b f t * (f (t + 1) - f t) + max (a - f N) 0 := by
  have := invariant a b f N
  split_ifs at this with h
  · have : -(max (a - f N) 0) ≤ f N - a := by
      have := le_max_left (a - f N) 0; linarith
    linarith
  · have := le_max_right (a - f N) 0; linarith

variable {α : Type*} [Fintype α] {r : α → ℝ} {n : ℕ}

/-- **Doob's upcrossing inequality**: `(b - a) 𝔼 U_n ≤ 𝔼 (a - S_n)⁺`. -/
theorem upcrossing (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) (a b : ℝ) :
    (b - a) * E r (fun x => (U a b (fun k => S φ k x) n : ℝ)) ≤
      E r (fun x => max (a - S φ n x) 0) := by
  -- the gambling sum has expectation zero
  have hzero : ∀ t ∈ range n, E r (fun x => H a b (fun k => S φ k x) t *
      (S φ (t + 1) x - S φ t x)) = 0 := by
    intro t ht
    have htn : t < n := mem_range.mp ht
    have e : (fun x => H a b (fun k => S φ k x) t * (S φ (t + 1) x - S φ t x)) =
        fun x => H a b (fun k => S φ k x) t * φ ⟨t, htn⟩ (x ⟨t, htn⟩) := by
      funext x; rw [S_succ φ htn]; ring
    rw [e, E_mul_coord hr1 ⟨t, htn⟩ _ ?_ (φ ⟨t, htn⟩), hφ, mul_zero]
    intro x c
    simp only [H]
    rw [st_congr a b t fun k hk =>
      S_update φ (show k ≤ ((⟨t, htn⟩ : Fin n) : ℕ) from hk) x c]
  have h := E_mono hr0 fun x => pathwise a b (fun k => S φ k x) n
  rw [E_add, E_sum, sum_eq_zero hzero, zero_add, DoobWeak.E_smul] at h
  exact h

end Upcrossing
