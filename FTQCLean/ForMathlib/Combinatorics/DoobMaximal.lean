/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.HajekRenyi

/-!
# Doob's `L²` maximal inequality, pathwise

* `pathwise`: for every real sequence `f` with running maximum `M_t = max_{u ≤ t} f_u`,
  `M_T² + (M_T - 2 f_T)² ≤ 4 f_T² - 4 ∑_{t < T} M_t (f_{t+1} - f_t)`
  (a trajectorial form of Doob's inequality, after Acciaio–Beiglböck–Penkner–Schachermayer–
  Temme).
* `doob_L2`: for partial sums of independent centred summands under a product law,
  `𝔼[(max_{k ≤ n} |S_k|)²] ≤ 4 𝔼[S_n²]`.

**Proof of `doob_L2`.** Apply `pathwise` to `f_t = |S_t|`. The correction term has
nonnegative expectation: `M_t (|S_{t+1}| - |S_t|) ≥ M_t σ_t (S_{t+1} - S_t)` with
`σ_t = sign S_t`, and `M_t σ_t` depends only on the coordinates `< t`, so the right side has
expectation `0`.

## References
* B. Acciaio, M. Beiglböck, F. Penkner, W. Schachermayer, J. Temme, *A trajectorial
  interpretation of Doob's martingale inequalities*, Ann. Appl. Probab. 23 (2013).
-/

open Finset EfronStein KolmogorovMaximal HoffmannJorgensen

namespace DoobMaximal

/-- The running maximum `M_t = max_{u ≤ t} f_u`. -/
def runMax (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | t + 1 => max (runMax f t) (f (t + 1))

theorem le_runMax (f : ℕ → ℝ) {k t : ℕ} (hk : k ≤ t) : f k ≤ runMax f t := by
  induction t with
  | zero => obtain rfl : k = 0 := by omega
            exact le_rfl
  | succ t ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with h | h
    · exact (ih (by omega)).trans (le_max_left _ _)
    · subst h; exact le_max_right _ _

theorem exists_runMax_eq (f : ℕ → ℝ) (t : ℕ) : ∃ k ≤ t, runMax f t = f k := by
  induction t with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ t ih =>
    obtain ⟨k, hk, he⟩ := ih
    simp only [runMax]
    rcases le_total (runMax f t) (f (t + 1)) with h | h
    · exact ⟨t + 1, le_rfl, max_eq_right h⟩
    · exact ⟨k, by omega, (max_eq_left h).trans he⟩

/-- **Pathwise Doob inequality.** -/
theorem pathwise (f : ℕ → ℝ) (T : ℕ) :
    runMax f T ^ 2 + (runMax f T - 2 * f T) ^ 2 ≤
      4 * f T ^ 2 - 4 * ∑ t ∈ range T, runMax f t * (f (t + 1) - f t) := by
  induction T with
  | zero => simp only [runMax, range_zero, sum_empty]; nlinarith [sq_nonneg (f 0)]
  | succ T ih =>
    rw [sum_range_succ]
    simp only [runMax]
    set m := runMax f T
    set a := f T
    set b := f (T + 1)
    rcases le_total b m with h | h
    · rw [max_eq_left h]
      nlinarith
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (m - b)]

variable {α : Type*} [Fintype α] {r : α → ℝ} {n : ℕ}

/-- **Doob's `L²` maximal inequality**: `𝔼[(max_{k ≤ n} |S_k|)²] ≤ 4 𝔼[S_n²]`. -/
theorem doob_L2 (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) :
    E r (fun x => runMax (fun k => |S φ k x|) n ^ 2) ≤ 4 * E r (fun x => S φ n x ^ 2) := by
  set M : ℕ → (Fin n → α) → ℝ := fun t x => runMax (fun k => |S φ k x|) t
  -- each correction term has nonnegative expectation
  have hterm : ∀ t ∈ range n, 0 ≤ E r (fun x => M t x * (|S φ (t + 1) x| - |S φ t x|)) := by
    intro t ht
    have htn : t < n := mem_range.mp ht
    set σ : (Fin n → α) → ℝ := fun x => if 0 ≤ S φ t x then 1 else -1
    have hM0 : ∀ x, 0 ≤ M t x := fun x =>
      (abs_nonneg (S φ 0 x)).trans (le_runMax (fun k => |S φ k x|) (Nat.zero_le t))
    have hpt : ∀ x, M t x * σ x * φ ⟨t, htn⟩ (x ⟨t, htn⟩) ≤
        M t x * (|S φ (t + 1) x| - |S φ t x|) := by
      intro x
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hM0 x)
      rw [S_succ φ htn]
      simp only [σ]
      split_ifs with h
      · rw [abs_of_nonneg h]
        have := le_abs_self (S φ t x + φ ⟨t, htn⟩ (x ⟨t, htn⟩))
        linarith
      · push Not at h
        rw [abs_of_neg h]
        have := neg_le_abs (S φ t x + φ ⟨t, htn⟩ (x ⟨t, htn⟩))
        linarith
    have hdep : ∀ x c, M t (Function.update x ⟨t, htn⟩ c) * σ (Function.update x ⟨t, htn⟩ c) =
        M t x * σ x := by
      intro x c
      have hS : ∀ u ≤ t, S φ u (Function.update x ⟨t, htn⟩ c) = S φ u x := fun u hu =>
        S_update φ (show u ≤ ((⟨t, htn⟩ : Fin n) : ℕ) from hu) x c
      have hMeq : ∀ u ≤ t, M u (Function.update x ⟨t, htn⟩ c) = M u x := by
        intro u hu
        induction u with
        | zero => simp only [M, runMax, hS 0 (Nat.zero_le _)]
        | succ u ih =>
          have := ih (by omega)
          simp only [M, runMax] at this ⊢
          rw [this, hS (u + 1) hu]
      simp only [σ, hMeq t le_rfl, hS t le_rfl]
    have h0 := E_mul_coord hr1 ⟨t, htn⟩ (fun x => M t x * σ x) hdep (φ ⟨t, htn⟩)
    rw [hφ, mul_zero] at h0
    rw [← h0]
    exact E_mono hr0 hpt
  have hpath : ∀ x, M n x ^ 2 ≤ 4 * S φ n x ^ 2 -
      4 * ∑ t ∈ range n, M t x * (|S φ (t + 1) x| - |S φ t x|) := by
    intro x
    have := pathwise (fun k => |S φ k x|) n
    simp only [sq_abs] at this
    nlinarith [sq_nonneg (runMax (fun k => |S φ k x|) n - 2 * |S φ n x|)]
  have hsum : 0 ≤ E r (fun x => ∑ t ∈ range n, M t x * (|S φ (t + 1) x| - |S φ t x|)) := by
    rw [E_sum]; exact sum_nonneg hterm
  have h := E_mono hr0 hpath
  have e : E r (fun x => 4 * S φ n x ^ 2 -
      4 * ∑ t ∈ range n, M t x * (|S φ (t + 1) x| - |S φ t x|)) =
      4 * E r (fun x => S φ n x ^ 2) -
        4 * E r (fun x => ∑ t ∈ range n, M t x * (|S φ (t + 1) x| - |S φ t x|)) := by
    have E_smul : ∀ (c : ℝ) (g : (Fin n → α) → ℝ), E r (fun x => c * g x) = c * E r g :=
      fun c g => by simp only [E, mul_sum]; exact sum_congr rfl fun x _ => by ring
    have : (fun x => 4 * S φ n x ^ 2 -
        4 * ∑ t ∈ range n, M t x * (|S φ (t + 1) x| - |S φ t x|)) = fun x =>
          4 * S φ n x ^ 2 + (-4) * ∑ t ∈ range n, M t x * (|S φ (t + 1) x| - |S φ t x|) := by
      funext x; ring
    rw [this, E_add, E_smul, E_smul (-4)]
    ring
  rw [e] at h
  linarith

omit [Fintype α] in
/-- The running maximum is the maximum: `max_{k ≤ n} |S_k|`. -/
theorem abs_S_le_runMax (φ : Fin n → α → ℝ) (x : Fin n → α) {k : ℕ} (hk : k ≤ n) :
    |S φ k x| ≤ runMax (fun k => |S φ k x|) n :=
  le_runMax (fun k => |S φ k x|) hk

end DoobMaximal
