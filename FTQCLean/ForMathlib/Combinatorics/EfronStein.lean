/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Efron–Stein inequality

Let `x = (x₀, …, x_{n-1})` have independent coordinates with law `r` on a finite set `α`, and
let `f : αⁿ → ℝ`. Write `Varᵢ f (x)` for the variance of `f` in the `i`-th coordinate with the
others frozen at `x`.

**Theorem** (`EfronStein.var_le`; Efron–Stein 1981, Steele 1986). `Var f ≤ ∑ᵢ 𝔼 [Varᵢ f]`.

Equivalently `Var f ≤ ½ ∑ᵢ 𝔼 (f(x) - f(x⁽ⁱ⁾))²`, where `x⁽ⁱ⁾` resamples coordinate `i`. With
bounded differences `|f(x) - f(x⁽ⁱ⁾)| ≤ cᵢ` this gives `Var f ≤ ¼ ∑ cᵢ²`, the variance version
of McDiarmid's inequality (`EfronStein.var_le_bounded_differences`, via Popoviciu's inequality
`EfronStein.var1_le`); on the uniform cube it is the Poincaré inequality
`Var f ≤ ∑ᵢ Infᵢ(f)`.

**Proof**, by induction on `n`. Split off the first coordinate: with `g = 𝔼_{x₀} f`, the law
of total variance gives `Var f = 𝔼[Var₀ f] + Var g`. By induction
`Var g ≤ ∑_{j ≥ 1} 𝔼[Varⱼ g]`, and `Varⱼ g = Varⱼ 𝔼_{x₀} f ≤ 𝔼_{x₀} Varⱼ f` because variance is
convex (`EfronStein.var_avg_le`).

## References

* B. Efron and C. Stein, *The jackknife estimate of variance*, Ann. Statist. 9 (1981).
* J. M. Steele, *An Efron–Stein inequality for nonsymmetric statistics*, Ann. Statist. 14
  (1986).
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Theorem 3.1.
-/

open Finset

namespace EfronStein

variable {α : Type*} [Fintype α] (r : α → ℝ)

/-! ### Variance on one coordinate -/

/-- The variance `∑ r w² - (∑ r w)²` of `w : α → ℝ` under `r`. -/
def var1 (w : α → ℝ) : ℝ := ∑ c, r c * w c ^ 2 - (∑ c, r c * w c) ^ 2

variable {r}

/-- Variance as a centred second moment. -/
theorem var1_eq (hr1 : ∑ c, r c = 1) (w : α → ℝ) :
    var1 r w = ∑ c, r c * (w c - ∑ d, r d * w d) ^ 2 := by
  set m := ∑ d, r d * w d
  have e : ∀ c, r c * (w c - m) ^ 2 = r c * w c ^ 2 - 2 * m * (r c * w c) + m ^ 2 * r c :=
    fun c => by ring
  rw [sum_congr rfl fun c _ => e c, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hr1,
    var1]
  ring

theorem var1_nonneg (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (w : α → ℝ) : 0 ≤ var1 r w := by
  rw [var1_eq hr1]
  exact sum_nonneg fun c _ => mul_nonneg (hr0 c) (sq_nonneg _)

/-- **Variance is convex**: the variance of an average is at most the average of variances. -/
theorem var_avg_le (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (u : α → α → ℝ) :
    var1 r (fun c => ∑ b, r b * u b c) ≤ ∑ b, r b * var1 r (u b) := by
  set m : α → ℝ := fun b => ∑ c, r c * u b c
  have hmean : ∑ d, r d * ∑ b, r b * u b d = ∑ b, r b * m b := by
    simp only [m, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun d _ => by ring
  rw [var1_eq hr1, hmean]
  simp only [var1_eq hr1]
  -- pointwise Jensen: `(∑ r_b v_b)² ≤ ∑ r_b v_b²`
  have jensen : ∀ v : α → ℝ, (∑ b, r b * v b) ^ 2 ≤ ∑ b, r b * v b ^ 2 := fun v => by
    have := var1_nonneg hr0 hr1 v
    rw [var1] at this; linarith
  calc ∑ c, r c * (∑ b, r b * u b c - ∑ b, r b * m b) ^ 2
      = ∑ c, r c * (∑ b, r b * (u b c - m b)) ^ 2 := by
        refine sum_congr rfl fun c _ => ?_
        rw [← sum_sub_distrib]
        congr 2
        exact sum_congr rfl fun b _ => by ring
    _ ≤ ∑ c, r c * ∑ b, r b * (u b c - m b) ^ 2 :=
        sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (jensen _) (hr0 c)
    _ = ∑ b, r b * ∑ c, r c * (u b c - m b) ^ 2 := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

/-! ### Product measures -/

variable (r)

/-- The expectation under the product law `rⁿ`. -/
def E {n : ℕ} (f : (Fin n → α) → ℝ) : ℝ := ∑ x, (∏ i, r (x i)) * f x

/-- The variance under the product law. -/
def Var {n : ℕ} (f : (Fin n → α) → ℝ) : ℝ := E r (fun x => f x ^ 2) - E r f ^ 2

/-- The variance in coordinate `i` with the other coordinates frozen at `x`. -/
def condVar {n : ℕ} (i : Fin n) (f : (Fin n → α) → ℝ) (x : Fin n → α) : ℝ :=
  var1 r fun c => f (Function.update x i c)

variable {r}

theorem E_cons {n : ℕ} (f : (Fin (n + 1) → α) → ℝ) :
    E r f = ∑ b, r b * E r (fun y => f (Fin.cons b y)) := by
  simp only [E]
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem E_add {n : ℕ} (f g : (Fin n → α) → ℝ) : E r (fun x => f x + g x) = E r f + E r g := by
  simp only [E, mul_add, sum_add_distrib]

theorem E_const {n : ℕ} (hr1 : ∑ c, r c = 1) (c : ℝ) : E r (fun _ : Fin n → α => c) = c := by
  simp only [E, ← sum_mul]
  rw [← Fintype.prod_sum (fun _ b => r b)]
  simp [hr1]

theorem E_mono {n : ℕ} (hr0 : ∀ c, 0 ≤ r c) {f g : (Fin n → α) → ℝ} (h : ∀ x, f x ≤ g x) :
    E r f ≤ E r g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (prod_nonneg fun _ _ => hr0 _)

theorem E_smul {n : ℕ} (a : ℝ) (g : (Fin n → α) → ℝ) : E r (fun x => a * g x) = a * E r g := by
  simp only [E, mul_sum]; exact sum_congr rfl fun x _ => by ring

theorem E_nonneg {n : ℕ} (hr0 : ∀ c, 0 ≤ r c) {f : (Fin n → α) → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ E r f :=
  sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => hr0 _) (h x)

theorem E_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → α) → ℝ) :
    E r (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, E r (f i) := by
  simp only [E, mul_sum]
  exact sum_comm

/-- **The Efron–Stein inequality**: `Var f ≤ ∑ᵢ 𝔼[Varᵢ f]`. -/
theorem var_le (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) :
    ∀ {n : ℕ} (f : (Fin n → α) → ℝ), Var r f ≤ ∑ i, E r (condVar r i f)
  | 0, f => by
    have : ∀ x : Fin 0 → α, f x = f Fin.elim0 := fun x => congrArg f (Subsingleton.elim _ _)
    rw [show f = fun _ => f Fin.elim0 from funext this]
    simp [Var, E_const hr1]
  | n + 1, f => by
    set h : α → (Fin n → α) → ℝ := fun b y => f (Fin.cons b y)
    set g : (Fin n → α) → ℝ := fun y => ∑ b, r b * h b y
    have ih := var_le hr0 hr1 g
    -- the law of total variance
    have hEf : E r f = E r g := by
      rw [E_cons]
      simp only [g, E, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun b _ => by ring
    have hEf2 : E r (fun x => f x ^ 2) = E r (fun y => ∑ b, r b * h b y ^ 2) := by
      rw [E_cons]
      simp only [h, E, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun b _ => by ring
    have htot : Var r f = E r (fun y => var1 r fun b => h b y) + Var r g := by
      simp only [Var, var1, hEf, hEf2]
      have : E r (fun y => ∑ b, r b * h b y ^ 2 - (∑ b, r b * h b y) ^ 2) =
          E r (fun y => ∑ b, r b * h b y ^ 2) - E r (fun y => g y ^ 2) := by
        simp only [E, g, mul_sub, sum_sub_distrib]
      rw [this]; ring
    -- the first coordinate
    have h0 : E r (condVar r 0 f) = E r (fun y => var1 r fun b => h b y) := by
      rw [E_cons]
      have : ∀ b, E r (fun y => condVar r 0 f (Fin.cons b y)) =
          E r (fun y => var1 r fun c => h c y) := fun b => by
        simp only [condVar, Fin.update_cons_zero, h]
      simp only [this, ← sum_mul, hr1, one_mul]
    -- the other coordinates: convexity of variance
    have hj : ∀ j : Fin n, E r (condVar r j g) ≤ E r (condVar r j.succ f) := fun j => by
      rw [E_cons (condVar r j.succ f)]
      have hcons : ∀ b y, condVar r j.succ f (Fin.cons b y) = condVar r j (h b) y := by
        intro b y
        simp only [condVar, h, ← Fin.cons_update]
      simp only [hcons]
      calc E r (condVar r j g) ≤ E r (fun y => ∑ b, r b * condVar r j (h b) y) := by
            refine E_mono hr0 fun y => ?_
            exact var_avg_le hr0 hr1 (fun b c => h b (Function.update y j c))
        _ = ∑ b, r b * E r (condVar r j (h b)) := by
            rw [E_sum]
            simp only [E, mul_sum]
            exact sum_congr rfl fun b _ => sum_congr rfl fun y _ => by ring
    rw [htot, Fin.sum_univ_succ, h0]
    have := sum_le_sum fun j (_ : j ∈ univ) => hj j
    linarith

/-- **Popoviciu's inequality**: a function with oscillation at most `K` has variance at most
`K²/4`. -/
theorem var1_le (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) {w : α → ℝ} {K : ℝ}
    (hw : ∀ c d, |w c - w d| ≤ K) : var1 r w ≤ K ^ 2 / 4 := by
  have hne : (univ : Finset α).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hr1
    exact zero_ne_one hr1
  set lo := univ.inf' hne w
  set t := lo + K / 2
  have hlo : ∀ c, lo ≤ w c := fun c => inf'_le _ (mem_univ c)
  obtain ⟨c₀, -, hc₀⟩ := exists_mem_eq_inf' hne w
  have hhi : ∀ c, w c ≤ lo + K := fun c => by
    have := hw c c₀; rw [abs_le] at this; rw [← hc₀] at *; linarith
  have hdev : ∀ c, (w c - t) ^ 2 ≤ (K / 2) ^ 2 := fun c => by
    have h1 := hlo c; have h2 := hhi c
    have ht : t = lo + K / 2 := rfl
    have ha : 0 ≤ K / 2 - (w c - t) := by rw [ht]; linarith
    have hb : 0 ≤ K / 2 + (w c - t) := by rw [ht]; linarith
    nlinarith [mul_nonneg ha hb]
  -- the mean minimizes the mean squared deviation
  have hmin : var1 r w ≤ ∑ c, r c * (w c - t) ^ 2 := by
    rw [var1]
    set m := ∑ c, r c * w c
    have e : ∀ c, r c * (w c - t) ^ 2 = r c * w c ^ 2 - 2 * t * (r c * w c) + t ^ 2 * r c :=
      fun c => by ring
    rw [sum_congr rfl fun c _ => e c, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      hr1]
    nlinarith [sq_nonneg (t - m)]
  calc var1 r w ≤ ∑ c, r c * (w c - t) ^ 2 := hmin
    _ ≤ ∑ c, r c * (K / 2) ^ 2 := sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hdev c)
        (hr0 c)
    _ = K ^ 2 / 4 := by rw [← sum_mul, hr1]; ring

/-- **Bounded differences** (variance form of McDiarmid's inequality): if changing coordinate
`i` changes `f` by at most `cᵢ`, then `Var f ≤ ∑ᵢ cᵢ² / 4`. -/
theorem var_le_bounded_differences (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) {n : ℕ}
    (f : (Fin n → α) → ℝ) (c : Fin n → ℝ)
    (hf : ∀ i x a b, |f (Function.update x i a) - f (Function.update x i b)| ≤ c i) :
    Var r f ≤ ∑ i, c i ^ 2 / 4 := by
  refine (var_le hr0 hr1 f).trans (sum_le_sum fun i _ => ?_)
  calc E r (condVar r i f) ≤ E r (fun _ => c i ^ 2 / 4) :=
        E_mono hr0 fun x => var1_le hr0 hr1 fun a b => hf i x a b
    _ = c i ^ 2 / 4 := E_const hr1 _

end EfronStein
