/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Superlinear convergence of the secant method

The secant method for a root `ξ` of `f : ℝ → ℝ` iterates
`x_{n+2} = x_{n+1} - f(x_{n+1}) (x_{n+1} - x_n) / (f(x_{n+1}) - f(x_n))`.

**Error identity** (`step_sub_eq`). With the divided differences `f[a,b] = (f a - f b)/(a - b)`
and `f[b, ξ] = f b / (b - ξ)`,
`step(a, b) - ξ = (b - ξ) (f[a,b] - f[b,ξ]) / f[a,b]`, and `f[a,b] - f[b,ξ] = (a - ξ) f[a,b,ξ]`.

**Hypotheses** on the interval `I = [ξ - r, ξ + r]`, standard consequences of `|f'| ≥ m` and
`|f''| ≤ 2K`:
* `m |a - b| ≤ |f a - f b|` (`hm`), and
* `|f[a,b] - f[b,ξ]| ≤ K |a - ξ|` (`hK`).

**Theorem** (`secant_error`). If `K r < m` and `x₀, x₁ ∈ I`, then with `q = K r / m < 1`,
`|xₙ - ξ| ≤ (m / K) q^{F_{n+1}}`, where `F` is the Fibonacci sequence. Since
`F_n ~ φⁿ/√5`, the order of convergence is the golden ratio `φ ≈ 1.618`.

The combinatorial core is `fib_bound`: `d_{n+2} ≤ d_{n+1} d_n` with `d₀, d₁ ≤ q` gives
`dₙ ≤ q^{F_{n+1}}`.

## References

* A. M. Ostrowski, *Solution of Equations and Systems of Equations*, Academic Press (1966), Ch. 3.
* K. E. Atkinson, *An Introduction to Numerical Analysis*, 2nd ed., Wiley (1989), §2.3.
-/

namespace SecantMethod

/-- **Fibonacci exponents**: `d_{n+2} ≤ d_{n+1} d_n` and `d₀, d₁ ≤ q` imply
`dₙ ≤ q^{F_{n+1}}`. -/
theorem fib_bound {d : ℕ → ℝ} {q : ℝ} (hd : ∀ n, 0 ≤ d n) (h0 : d 0 ≤ q) (h1 : d 1 ≤ q)
    (hrec : ∀ n, d (n + 2) ≤ d (n + 1) * d n) (n : ℕ) : d n ≤ q ^ Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simpa using h0
    | 1, _ => simpa using h1
    | k + 2, ih =>
      have a := ih k (by omega)
      have b := ih (k + 1) (by omega)
      rw [show k + 2 + 1 = (k + 1) + 2 by ring, Nat.fib_add_two, pow_add]
      calc d (k + 2) ≤ d (k + 1) * d k := hrec k
        _ ≤ q ^ Nat.fib (k + 1 + 1) * q ^ Nat.fib (k + 1) :=
          mul_le_mul b a (hd k) ((hd _).trans b)
        _ = q ^ Nat.fib (k + 1) * q ^ Nat.fib (k + 1 + 1) := mul_comm _ _

/-- One secant step. -/
noncomputable def step (f : ℝ → ℝ) (a b : ℝ) : ℝ := b - f b * (b - a) / (f b - f a)

/-- The secant iterates. -/
noncomputable def seq (f : ℝ → ℝ) (x₀ x₁ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | 1 => x₁
  | n + 2 => step f (seq f x₀ x₁ n) (seq f x₀ x₁ (n + 1))

/-- **Error identity** for one secant step. -/
lemma step_sub_eq (f : ℝ → ℝ) {a b ξ : ℝ} (hab : a ≠ b) (hfab : f a ≠ f b) (hb : b ≠ ξ) :
    step f a b - ξ = (b - ξ) * ((f a - f b) / (a - b) - f b / (b - ξ)) /
      ((f a - f b) / (a - b)) := by
  have h1 : a - b ≠ 0 := sub_ne_zero.2 hab
  have h2 : f a - f b ≠ 0 := sub_ne_zero.2 hfab
  have h3 : b - ξ ≠ 0 := sub_ne_zero.2 hb
  have h4 : f b - f a ≠ 0 := sub_ne_zero.2 hfab.symm
  unfold step
  field_simp
  ring

variable {f : ℝ → ℝ} {ξ r m K : ℝ}

section Hyp

variable (hξ : f ξ = 0) (hm0 : 0 < m)
  (hm : ∀ a b, |a - ξ| ≤ r → |b - ξ| ≤ r → m * |a - b| ≤ |f a - f b|)
  (hK : ∀ a b, |a - ξ| ≤ r → |b - ξ| ≤ r → a ≠ b → b ≠ ξ →
    |(f a - f b) / (a - b) - f b / (b - ξ)| ≤ K * |a - ξ|)
include hξ hm0 hm

lemma eq_of_f_eq_zero {b : ℝ} (hb : |b - ξ| ≤ r) (hfb : f b = 0) : b = ξ := by
  by_contra hne
  have h := hm b ξ hb (by simp; linarith [abs_nonneg (b - ξ)])
  rw [hfb, hξ, sub_zero, abs_zero] at h
  have : 0 < |b - ξ| := abs_pos.2 (sub_ne_zero.2 hne)
  nlinarith

omit hξ in
lemma f_ne {a b : ℝ} (ha : |a - ξ| ≤ r) (hb : |b - ξ| ≤ r) (hab : a ≠ b) : f a ≠ f b := by
  intro h
  have := hm a b ha hb
  rw [h, sub_self, abs_zero] at this
  have : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  nlinarith

include hK in
/-- **One-step error bound**: `m |step(a,b) - ξ| ≤ K |a - ξ| |b - ξ|`. -/
lemma step_err {a b : ℝ} (ha : |a - ξ| ≤ r) (hb : |b - ξ| ≤ r) (hab : a ≠ b ∨ f b = 0) :
    m * |step f a b - ξ| ≤ K * |a - ξ| * |b - ξ| := by
  by_cases hfb : f b = 0
  · have hbξ := eq_of_f_eq_zero hξ hm0 hm hb hfb
    have hs : step f a b = b := by simp [step, hfb]
    rw [hs, hbξ, sub_self, abs_zero]
    simp
  · have hab' : a ≠ b := hab.resolve_right hfb
    have hbξ : b ≠ ξ := fun h => hfb (h ▸ hξ)
    have hfab := f_ne hm0 hm ha hb hab'
    rw [step_sub_eq f hab' hfab hbξ, abs_div, abs_mul]
    have hg : m ≤ |(f a - f b) / (a - b)| := by
      rw [abs_div, le_div_iff₀ (abs_pos.2 (sub_ne_zero.2 hab'))]
      exact hm a b ha hb
    have hgpos : 0 < |(f a - f b) / (a - b)| := hm0.trans_le hg
    rw [mul_div_assoc', div_le_iff₀ hgpos]
    have hk := hK a b ha hb hab' hbξ
    calc m * (|b - ξ| * |(f a - f b) / (a - b) - f b / (b - ξ)|)
        ≤ |(f a - f b) / (a - b)| * (|b - ξ| * (K * |a - ξ|)) :=
          mul_le_mul hg (mul_le_mul_of_nonneg_left hk (abs_nonneg _)) (by positivity)
            (abs_nonneg _)
      _ = K * |a - ξ| * |b - ξ| * |(f a - f b) / (a - b)| := by ring

omit hξ in
/-- The non-degeneracy invariant is preserved. -/
lemma step_invariant {a b : ℝ} (ha : |a - ξ| ≤ r) (hb : |b - ξ| ≤ r) (hab : a ≠ b ∨ f b = 0) :
    b ≠ step f a b ∨ f (step f a b) = 0 := by
  by_cases hfb : f b = 0
  · right; simp [step, hfb]
  · left
    have hab' : a ≠ b := hab.resolve_right hfb
    have hfab := f_ne hm0 hm ha hb hab'
    intro h
    have h' : f b * (b - a) / (f b - f a) = 0 := by unfold step at h; linarith
    rcases div_eq_zero_iff.1 h' with h0 | h0
    · rcases mul_eq_zero.1 h0 with h1 | h1
      · exact hfb h1
      · exact hab' (by linarith)
    · exact hfab (by linarith)

include hK in
/-- **Superlinear convergence of the secant method**: with `q = K r / m < 1`,
`K |xₙ - ξ| ≤ m q^{F_{n+1}}`. -/
theorem secant_error (hK0 : 0 < K) (hKr : K * r < m) {x₀ x₁ : ℝ} (h₀ : |x₀ - ξ| ≤ r)
    (h₁ : |x₁ - ξ| ≤ r) (h01 : x₀ ≠ x₁) (n : ℕ) :
    K / m * |seq f x₀ x₁ n - ξ| ≤ (K * r / m) ^ Nat.fib (n + 1) := by
  set q := K * r / m
  have hq1 : q < 1 := by rw [div_lt_one hm0]; exact hKr
  have hr0 : 0 ≤ r := (abs_nonneg _).trans h₀
  have hq0 : 0 ≤ q := by positivity
  set d : ℕ → ℝ := fun n => K / m * |seq f x₀ x₁ n - ξ|
  -- `d ≤ q` keeps the iterate in the interval
  have hin : ∀ n, d n ≤ q → |seq f x₀ x₁ n - ξ| ≤ r := fun n h => by
    simp only [d, q] at h
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm0] at h
    exact le_of_mul_le_mul_left h hK0
  have hd0 : ∀ n, 0 ≤ d n := fun n => by positivity
  -- joint induction
  have key : ∀ n, d n ≤ q ^ Nat.fib (n + 1) ∧ d (n + 1) ≤ q ^ Nat.fib (n + 2) ∧
      (seq f x₀ x₁ n ≠ seq f x₀ x₁ (n + 1) ∨ f (seq f x₀ x₁ (n + 1)) = 0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, Or.inl h01⟩
      · simp only [d, q, zero_add, Nat.fib_one, pow_one, seq]
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ hK0.le) hm0.le
      · simp only [d, q, zero_add, Nat.fib_two, pow_one, seq]
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hK0.le) hm0.le
    | succ k ih =>
      obtain ⟨ihk, ihk1, hinv⟩ := ih
      have hfibk : q ^ Nat.fib (k + 1) ≤ q := pow_le_of_le_one hq0 hq1.le
        (Nat.fib_pos.2 (by omega)).ne'
      have hfibk1 : q ^ Nat.fib (k + 2) ≤ q := pow_le_of_le_one hq0 hq1.le
        (Nat.fib_pos.2 (by omega)).ne'
      have hak := hin k (ihk.trans hfibk)
      have hak1 := hin (k + 1) (ihk1.trans hfibk1)
      have hstep := step_err hξ hm0 hm hK hak hak1 hinv
      have hseq : seq f x₀ x₁ (k + 2) = step f (seq f x₀ x₁ k) (seq f x₀ x₁ (k + 1)) := rfl
      refine ⟨ihk1, ?_, ?_⟩
      · have hrec : d (k + 2) ≤ d (k + 1) * d k := by
          simp only [d]
          rw [hseq]
          have : K / m * |step f (seq f x₀ x₁ k) (seq f x₀ x₁ (k + 1)) - ξ| ≤
              K / m * (K / m * |seq f x₀ x₁ k - ξ| * |seq f x₀ x₁ (k + 1) - ξ|) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hm0, ← mul_assoc]
            linarith [hstep]
          linarith [this]
        rw [show k + 1 + 1 = k + 2 by ring, show k + 2 + 1 = k + 3 by ring,
          show Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) from Nat.fib_add_two,
          pow_add]
        calc d (k + 2) ≤ d (k + 1) * d k := hrec
          _ ≤ q ^ Nat.fib (k + 2) * q ^ Nat.fib (k + 1) :=
            mul_le_mul ihk1 ihk (hd0 k) ((hd0 _).trans ihk1)
          _ = q ^ Nat.fib (k + 1) * q ^ Nat.fib (k + 2) := mul_comm _ _
      · rw [show k + 1 + 1 = k + 2 by ring, hseq]
        exact step_invariant hm0 hm hak hak1 hinv
  exact (key n).1

end Hyp

end SecantMethod
