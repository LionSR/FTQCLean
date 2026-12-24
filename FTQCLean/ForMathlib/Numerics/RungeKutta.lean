/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Runge–Kutta methods on the linear test equation

For an autonomous scalar ODE `y' = f(y)`, the explicit midpoint (RK2) and classical
fourth-order (RK4) Runge–Kutta steps are
`rk2 f h y = y + h f(y + h/2 f y)` and
`rk4 f h y = y + h/6 (k₁ + 2k₂ + 2k₃ + k₄)`.

* `rk2_linear`, `rk4_linear`: on `y' = λy`, one step multiplies by the **stability function**
  `R₂(z) = 1 + z + z²/2` resp. `R₄(z) = 1 + z + z²/2 + z³/6 + z⁴/24` at `z = hλ`, the
  Taylor polynomials of `exp`;
* `abs_exp_sub_R₄_le`: for `|z| ≤ 1`, `|e^z - R₄(z)| ≤ |z|⁵/100` (**local error of order 5**,
  hence global order 4);
* `R₂_stable`, `R₄_stable`: `|R(z)| ≤ 1` on `[-2, 0]` (**real stability intervals**);
  `R₂_unstable`, `R₄_unstable`: `R₂(-3) > 1`, `R₄(-3) > 1`;
* `R₄_pos`: `R₄ > 0` on `ℝ` (no sign oscillation);
* `abs_pow_sub_pow_le`: `|aⁿ - bⁿ| ≤ n |a - b|` for `|a|, |b| ≤ 1` (Lady Windermere's fan);
* `abs_R₄_pow_sub_exp_le` (**global error**): for `-1 ≤ z ≤ 0`,
  `|R₄(z)ⁿ - e^{nz}| ≤ n |z|⁵/100`; with `z = hλ`, `n = T/h`, the error is `O(h⁴)`.

## References

* E. Hairer, S. P. Nørsett, G. Wanner, *Solving Ordinary Differential Equations I*, §II.1.
* E. Hairer, G. Wanner, *Solving ODEs II*, §IV.2.
-/

open Real Finset

namespace RungeKutta

/-- Explicit midpoint rule (RK2). -/
noncomputable def rk2 (f : ℝ → ℝ) (h y : ℝ) : ℝ := y + h * f (y + h / 2 * f y)

/-- The classical fourth-order Runge–Kutta step. -/
noncomputable def rk4 (f : ℝ → ℝ) (h y : ℝ) : ℝ :=
  let k₁ := f y
  let k₂ := f (y + h / 2 * k₁)
  let k₃ := f (y + h / 2 * k₂)
  let k₄ := f (y + h * k₃)
  y + h / 6 * (k₁ + 2 * k₂ + 2 * k₃ + k₄)

/-- Stability function of RK2. -/
noncomputable def R₂ (z : ℝ) : ℝ := 1 + z + z ^ 2 / 2

/-- Stability function of RK4. -/
noncomputable def R₄ (z : ℝ) : ℝ := 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24

theorem rk2_linear (μ h y : ℝ) : rk2 (fun x => μ * x) h y = R₂ (h * μ) * y := by
  simp only [rk2, R₂]; ring

theorem rk4_linear (μ h y : ℝ) : rk4 (fun x => μ * x) h y = R₄ (h * μ) * y := by
  simp only [rk4, R₄]; ring

theorem R₄_eq_sum (z : ℝ) : R₄ z = ∑ m ∈ range 5, z ^ m / m.factorial := by
  simp [R₄, sum_range_succ, Nat.factorial]

/-- **Local error of RK4**. -/
theorem abs_exp_sub_R₄_le {z : ℝ} (hz : |z| ≤ 1) : |exp z - R₄ z| ≤ |z| ^ 5 / 100 := by
  have h := Real.exp_bound hz (n := 5) (by norm_num)
  rw [← R₄_eq_sum] at h
  refine h.trans ?_
  have : ((Nat.succ 5 : ℕ) : ℝ) / ((Nat.factorial 5 : ℕ) * (5 : ℕ)) ≤ 1 / 100 := by
    simp [Nat.factorial]; norm_num
  have h5 : 0 ≤ |z| ^ 5 := by positivity
  calc _ ≤ |z| ^ 5 * (1 / 100) := mul_le_mul_of_nonneg_left (by exact_mod_cast this) h5
    _ = _ := by ring

theorem R₂_stable {z : ℝ} (h1 : -2 ≤ z) (h2 : z ≤ 0) : |R₂ z| ≤ 1 := by
  rw [abs_le]; unfold R₂; constructor <;> nlinarith [sq_nonneg (1 + z)]

theorem R₂_unstable : 1 < R₂ (-3) := by norm_num [R₂]

theorem R₄_pos (z : ℝ) : 0 < R₄ z := by
  have : 24 * R₄ z = (z ^ 2 + 2 * z) ^ 2 + 8 * (z + 3 / 2) ^ 2 + 6 := by unfold R₄; ring
  nlinarith [sq_nonneg (z ^ 2 + 2 * z), sq_nonneg (z + 3 / 2)]

theorem R₄_stable {z : ℝ} (h1 : -2 ≤ z) (h2 : z ≤ 0) : |R₄ z| ≤ 1 := by
  rw [abs_of_pos (R₄_pos z)]
  have hq : 0 ≤ 1 + z / 2 + z ^ 2 / 6 + z ^ 3 / 24 := by
    nlinarith [mul_nonneg (neg_nonneg.mpr h2) (by linarith : (0 : ℝ) ≤ z + 2), sq_nonneg z,
      mul_nonneg (mul_nonneg (neg_nonneg.mpr h2) (by linarith : (0 : ℝ) ≤ z + 2))
        (neg_nonneg.mpr h2)]
  have : R₄ z = 1 + z * (1 + z / 2 + z ^ 2 / 6 + z ^ 3 / 24) := by unfold R₄; ring
  rw [this]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg h2 hq]

theorem R₄_unstable : 1 < R₄ (-3) := by norm_num [R₄]

/-- **Lady Windermere's fan**: `|aⁿ - bⁿ| ≤ n |a - b|` for `|a|, |b| ≤ 1`. -/
theorem abs_pow_sub_pow_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (n : ℕ) :
    |a ^ n - b ^ n| ≤ n * |a - b| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + b ^ n * (a - b) := by ring
    have hbn : |b ^ n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hb
    rw [e]
    calc _ ≤ |a * (a ^ n - b ^ n)| + |b ^ n * (a - b)| := abs_add_le _ _
      _ = |a| * |a ^ n - b ^ n| + |b ^ n| * |a - b| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * (n * |a - b|) + 1 * |a - b| := by
          gcongr
      _ = _ := by push_cast; ring

/-- **Global error of RK4** on `y' = λy`. -/
theorem abs_R₄_pow_sub_exp_le {z : ℝ} (h1 : -1 ≤ z) (h2 : z ≤ 0) (n : ℕ) :
    |R₄ z ^ n - exp (n * z)| ≤ n * (|z| ^ 5 / 100) := by
  have hz : |z| ≤ 1 := abs_le.mpr ⟨h1, by linarith⟩
  have hR := R₄_stable (by linarith) h2
  have he : |exp z| ≤ 1 := by
    rw [abs_of_pos (exp_pos z)]; exact exp_le_one_iff.mpr h2
  rw [show exp (n * z) = exp z ^ n by rw [← exp_natCast_mul]]
  calc _ ≤ n * |R₄ z - exp z| := abs_pow_sub_pow_le hR he n
    _ ≤ n * (|z| ^ 5 / 100) := by
        gcongr; rw [abs_sub_comm]; exact abs_exp_sub_R₄_le hz

end RungeKutta
