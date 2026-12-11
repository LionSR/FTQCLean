/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.GradientDescent

/-!
# Adaptive step sizes: AdaGrad-norm

Online gradient descent with a fixed step needs the horizon `T` and a gradient bound `G` in
advance to reach regret `D G √T`. The adaptive (AdaGrad-norm) step size
`ηₜ = D / √(∑_{s ≤ t} ‖g_s‖²)` needs neither, and adapts to the observed gradients.

**Theorem** (`AdaGrad.regret_le`; McMahan–Streeter 2010, Duchi–Hazan–Singer 2011). Let `C` be
a set with `‖x - u‖ ≤ D` for all `x ∈ C`, `P` a map into `C` with `‖P y - u‖ ≤ ‖y - u‖`, and
`x_{t+1} = P(xₜ - ηₜ gₜ)` for arbitrary vectors `gₜ`. Then
`∑_{t<T} ⟪gₜ, xₜ - u⟫ ≤ (3/2) D √(∑_{t<T} ‖gₜ‖²)`.
For convex losses with subgradients `gₜ` the left side bounds the regret against `u`.

**Proof.** With `rₜ = 1/ηₜ`, nondecreasing, the one-step inequality
`⟪gₜ, xₜ - u⟫ ≤ rₜ/2 (‖xₜ - u‖² - ‖x_{t+1} - u‖²) + ‖gₜ‖²/(2rₜ)` holds. Abel summation bounds
the first sum by `r_{T-1} D²/2`, and the key inequality `∑ₜ aₜ / √(∑_{s≤t} a_s) ≤
2 √(∑ₜ aₜ)` (`AdaGrad.sum_div_sqrt_le`) bounds the second.

## References

* H. B. McMahan and M. Streeter, *Adaptive bound optimization for online convex optimization*,
  COLT 2010.
* J. Duchi, E. Hazan and Y. Singer, *Adaptive subgradient methods for online learning and
  stochastic optimization*, J. Mach. Learn. Res. 12 (2011).
* F. Orabona, *A Modern Introduction to Online Learning*, arXiv:1912.13213, Section 4.2.
-/

open Finset

namespace AdaGrad

/-- The partial sums `S_t = ∑_{s ≤ t} a_s`. -/
def S (a : ℕ → ℝ) (t : ℕ) : ℝ := ∑ s ∈ range (t + 1), a s

/-- **The key inequality**: `∑_{t<T} aₜ / √S_t ≤ 2 √(∑_{t<T} aₜ)` for `aₜ ≥ 0`. -/
theorem sum_div_sqrt_le {a : ℕ → ℝ} (ha : ∀ t, 0 ≤ a t) (T : ℕ) :
    ∑ t ∈ range T, a t / Real.sqrt (S a t) ≤ 2 * Real.sqrt (∑ t ∈ range T, a t) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ]
    set S' := ∑ t ∈ range T, a t
    have hS' : 0 ≤ S' := sum_nonneg fun t _ => ha t
    have hST : S a T = S' + a T := by simp [S, sum_range_succ, S']
    rw [show ∑ t ∈ range (T + 1), a t = S' + a T by rw [sum_range_succ], ← hST]
    have hS0 : 0 ≤ S a T := by rw [hST]; linarith [ha T]
    suffices a T / Real.sqrt (S a T) ≤ 2 * Real.sqrt (S a T) - 2 * Real.sqrt S' by linarith
    rcases eq_or_lt_of_le hS0 with h0 | hpos
    · have hz : S' = 0 := by linarith [ha T]
      rw [← h0, hz]; simp
    · have hsq := Real.sqrt_pos.mpr hpos
      rw [div_le_iff₀ hsq]
      have e1 := Real.mul_self_sqrt hS0
      have e2 := Real.mul_self_sqrt hS'
      nlinarith [sq_nonneg (Real.sqrt (S a T) - Real.sqrt S'), Real.sqrt_nonneg S']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The AdaGrad-norm step size `ηₜ = D / √(∑_{s≤t} ‖g_s‖²)`. -/
noncomputable def η (D : ℝ) (g : ℕ → E) (t : ℕ) : ℝ :=
  D / Real.sqrt (S (fun s => ‖g s‖ ^ 2) t)

/-- The AdaGrad-norm iterates. -/
noncomputable def iter (P : E → E) (D : ℝ) (g : ℕ → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => P (iter P D g x₀ t - η D g t • g t)

/-- **AdaGrad-norm regret bound**: `∑_{t<T} ⟪gₜ, xₜ - u⟫ ≤ (3/2) D √(∑_{t<T} ‖gₜ‖²)`. -/
theorem regret_le {D : ℝ} (hD : 0 < D) (P : E → E) (g : ℕ → E) (x₀ u : E)
    (hP : ∀ y, ‖P y - u‖ ≤ ‖y - u‖) (hdiam : ∀ t, ‖iter P D g x₀ t - u‖ ≤ D) (T : ℕ) :
    ∑ t ∈ range T, inner ℝ (g t) (iter P D g x₀ t - u) ≤
      3 / 2 * D * Real.sqrt (∑ t ∈ range T, ‖g t‖ ^ 2) := by
  set a : ℕ → ℝ := fun s => ‖g s‖ ^ 2
  have ha : ∀ t, 0 ≤ a t := fun t => sq_nonneg _
  set r : ℕ → ℝ := fun t => Real.sqrt (S a t) / D
  set d : ℕ → ℝ := fun t => ‖iter P D g x₀ t - u‖ ^ 2
  have hd0 : ∀ t, 0 ≤ d t := fun t => sq_nonneg _
  have hdD : ∀ t, d t ≤ D ^ 2 := fun t => pow_le_pow_left₀ (norm_nonneg _) (hdiam t) 2
  have hr0 : ∀ t, 0 ≤ r t := fun t => div_nonneg (Real.sqrt_nonneg _) hD.le
  have hrmono : ∀ t, r t ≤ r (t + 1) := fun t => by
    have : S a t ≤ S a (t + 1) := by
      simp only [S]; rw [sum_range_succ _ (t + 1)]; linarith [ha (t + 1)]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt this) hD.le
  -- the one-step inequality
  have hstep : ∀ t, inner ℝ (g t) (iter P D g x₀ t - u) ≤
      r t / 2 * (d t - d (t + 1)) + D / 2 * (a t / Real.sqrt (S a t)) := by
    intro t
    have hP' := hP (iter P D g x₀ t - η D g t • g t)
    have hsub : iter P D g x₀ t - η D g t • g t - u =
        (iter P D g x₀ t - u) - η D g t • g t := by abel
    rw [hsub] at hP'
    have hP2 := pow_le_pow_left₀ (norm_nonneg _) hP' 2
    rw [norm_sub_smul_sq] at hP2
    change d (t + 1) ≤ d t - 2 * η D g t * inner ℝ (iter P D g x₀ t - u) (g t) +
      η D g t ^ 2 * a t at hP2
    rw [real_inner_comm] at hP2
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (S a t)) with h0 | hpos
    · -- `S_t = 0` forces `g_t = 0`
      have hSt : S a t = 0 := by
        have := Real.sqrt_eq_zero'.mp h0.symm
        have hS0 : 0 ≤ S a t := sum_nonneg fun s _ => ha s
        linarith
      have hat : a t = 0 := by
        have := single_le_sum (fun s _ => ha s) (mem_range.mpr (Nat.lt_succ_self t))
        simp only [S] at hSt
        linarith [ha t]
      have hg : g t = 0 := by
        have : ‖g t‖ ^ 2 = 0 := hat
        exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)
      have hrt : r t = 0 := by simp only [r, ← h0, zero_div]
      rw [hg, inner_zero_left, hrt, hat]
      simp
    · have hη : η D g t = 1 / r t := by
        simp only [η, r]; rw [one_div_div]
      have hrpos : 0 < r t := div_pos hpos hD
      rw [hη] at hP2
      have e : a t / Real.sqrt (S a t) * (D / 2) = a t / (2 * r t) := by
        simp only [r]; field_simp
      have h2 : r t / 2 * (d t - d (t + 1)) ≥
          inner ℝ (g t) (iter P D g x₀ t - u) - (1 / r t) ^ 2 * a t * (r t / 2) := by
        have := mul_le_mul_of_nonneg_left hP2 (by positivity : (0 : ℝ) ≤ r t / 2)
        have e2 : r t / 2 * (2 * (1 / r t)) = 1 := by field_simp
        have expand : r t / 2 * (d t - 2 * (1 / r t) * inner ℝ (g t) (iter P D g x₀ t - u) +
            (1 / r t) ^ 2 * a t) = r t / 2 * d t - (r t / 2 * (2 * (1 / r t))) *
              inner ℝ (g t) (iter P D g x₀ t - u) + (1 / r t) ^ 2 * a t * (r t / 2) := by ring
        rw [expand, e2] at this
        linarith
      have e3 : (1 / r t) ^ 2 * a t * (r t / 2) = a t / (2 * r t) := by field_simp
      rw [e3] at h2
      rw [mul_comm (D / 2), e]
      linarith
  -- Abel summation for the first sum
  have habel : ∀ T, ∑ t ∈ range (T + 1), r t / 2 * (d t - d (t + 1)) + r T / 2 * d (T + 1) ≤
      r T / 2 * D ^ 2 := by
    intro T
    induction T with
    | zero =>
      simp only [zero_add, range_one, sum_singleton]
      nlinarith [hdD 0, hr0 0]
    | succ T ih =>
      rw [sum_range_succ]
      have h1 := hrmono T
      have : (r (T + 1) - r T) / 2 * d (T + 1) ≤ (r (T + 1) - r T) / 2 * D ^ 2 :=
        mul_le_mul_of_nonneg_left (hdD _) (by linarith)
      nlinarith
  have hsum := sum_le_sum fun t (_ : t ∈ range T) => hstep t
  rw [sum_add_distrib, ← mul_sum] at hsum
  have hkey := sum_div_sqrt_le ha T
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    have hab := habel T'
    have hdT : 0 ≤ r T' / 2 * d (T' + 1) := mul_nonneg (by linarith [hr0 T']) (hd0 _)
    have hrT : r T' * D ^ 2 = D * Real.sqrt (∑ t ∈ range (T' + 1), a t) := by
      simp only [r, S]; field_simp
    have : D / 2 * ∑ t ∈ range (T' + 1), a t / Real.sqrt (S a t) ≤
        D / 2 * (2 * Real.sqrt (∑ t ∈ range (T' + 1), a t)) :=
      mul_le_mul_of_nonneg_left hkey (by positivity)
    nlinarith

end AdaGrad
