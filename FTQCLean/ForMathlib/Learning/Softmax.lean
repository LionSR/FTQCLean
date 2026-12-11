/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.MaxEntropy
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Softmax, log-sum-exp and the cross-entropy loss

For logits `x : X → ℝ` over a finite nonempty set of classes,
`softmax x = exp x / ∑ exp x` and `lse x = log ∑ₓ exp (x i)` (the Gibbs distribution and log
partition function of `MaxEntropy`).

* `Softmax.softmax_pos`, `Softmax.sum_softmax`, `Softmax.softmax_add_const`: softmax is a
  probability vector, invariant under shifting the logits.
* `Softmax.le_lse`, `Softmax.lse_le`: `max x ≤ lse x ≤ max x + log |X|` — log-sum-exp is a
  smooth maximum; with temperature, `Softmax.lse_temp_le` gives `lse (β x) / β ≤ max + log |X| / β`.
* `Softmax.lse_variational`: `lse x = max_q (⟨q, x⟩ + H(q))`, attained at `softmax x`.
* `Softmax.convexOn_lse`: log-sum-exp is **convex** (a supremum of affine functions).
* `Softmax.abs_lse_sub_le`: log-sum-exp is 1-Lipschitz for the sup norm.
* `Softmax.hasDerivAt_lse`: the directional derivative of `lse` is `⟨softmax x, v⟩`, so
  `∇ lse = softmax`; `Softmax.hasDerivAt_ce`: the cross-entropy loss
  `ce x y = lse x - x y = -log softmax x y` has gradient `softmax x - e_y`.

## References

* S. Boyd, L. Vandenberghe, *Convex Optimization*, Cambridge (2004), §3.1.5.
* I. Goodfellow, Y. Bengio, A. Courville, *Deep Learning*, MIT Press (2016), §6.2.2.
-/

open Finset Real DiscreteEntropy

namespace Softmax

variable {X : Type*} [Fintype X] [Nonempty X]

/-- The softmax of the logits `x`. -/
noncomputable def softmax (x : X → ℝ) : X → ℝ := MaxEntropy.gibbs x

/-- Log-sum-exp. -/
noncomputable def lse (x : X → ℝ) : ℝ := log (∑ i, exp (x i))

omit [Nonempty X] in
theorem softmax_apply (x : X → ℝ) (i : X) : softmax x i = exp (x i) / ∑ j, exp (x j) := rfl

theorem sum_exp_pos (x : X → ℝ) : 0 < ∑ i, exp (x i) := MaxEntropy.Z_pos x

theorem softmax_pos (x : X → ℝ) (i : X) : 0 < softmax x i := MaxEntropy.gibbs_pos x i

theorem sum_softmax (x : X → ℝ) : ∑ i, softmax x i = 1 := MaxEntropy.sum_gibbs x

theorem softmax_le_one (x : X → ℝ) (i : X) : softmax x i ≤ 1 :=
  sum_softmax x ▸ single_le_sum (fun j _ => (softmax_pos x j).le) (mem_univ i)

theorem log_softmax (x : X → ℝ) (i : X) : log (softmax x i) = x i - lse x :=
  MaxEntropy.log_gibbs x i

theorem lse_add_const (x : X → ℝ) (c : ℝ) : lse (fun i => x i + c) = lse x + c := by
  simp only [lse, exp_add, ← sum_mul]
  rw [log_mul (sum_exp_pos x).ne' (exp_pos c).ne', log_exp]

omit [Nonempty X] in
/-- Softmax is invariant under shifting all logits. -/
theorem softmax_add_const (x : X → ℝ) (c : ℝ) : softmax (fun i => x i + c) = softmax x := by
  funext i
  simp only [softmax_apply, exp_add, ← sum_mul]
  rw [mul_div_mul_right _ _ (exp_pos c).ne']

omit [Nonempty X] in
theorem le_lse (x : X → ℝ) (i : X) : x i ≤ lse x := by
  rw [lse, ← log_exp (x i)]
  exact log_le_log (exp_pos _) (single_le_sum (fun j _ => (exp_pos (x j)).le) (mem_univ i))

theorem lse_le {x : X → ℝ} {M : ℝ} (hM : ∀ i, x i ≤ M) :
    lse x ≤ M + log (Fintype.card X) := by
  have hcard : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have h : ∑ i, exp (x i) ≤ Fintype.card X * exp M := by
    calc ∑ i, exp (x i) ≤ ∑ _i : X, exp M := sum_le_sum fun i _ => exp_le_exp.2 (hM i)
      _ = Fintype.card X * exp M := by rw [sum_const, card_univ, nsmul_eq_mul]
  calc lse x ≤ log (Fintype.card X * exp M) := log_le_log (sum_exp_pos x) h
    _ = M + log (Fintype.card X) := by rw [log_mul hcard.ne' (exp_pos M).ne', log_exp, add_comm]

/-- With inverse temperature `β > 0`, `lse (β x) / β` approximates the maximum within
`log |X| / β`. -/
theorem lse_temp_le {x : X → ℝ} {M : ℝ} (hM : ∀ i, x i ≤ M) {β : ℝ} (hβ : 0 < β) :
    lse (fun i => β * x i) / β ≤ M + log (Fintype.card X) / β := by
  rw [div_le_iff₀ hβ, add_mul, div_mul_cancel₀ _ hβ.ne']
  exact (lse_le fun i => mul_le_mul_of_nonneg_left (hM i) hβ.le).trans (by rw [mul_comm])

theorem lse_mono {x y : X → ℝ} (h : ∀ i, x i ≤ y i) : lse x ≤ lse y :=
  log_le_log (sum_exp_pos x) (sum_le_sum fun i _ => exp_le_exp.2 (h i))

/-- Log-sum-exp is 1-Lipschitz for the sup norm. -/
theorem abs_lse_sub_le {x y : X → ℝ} {c : ℝ} (h : ∀ i, |x i - y i| ≤ c) :
    |lse x - lse y| ≤ c := by
  rw [abs_le]
  have h1 : lse x ≤ lse y + c := by
    rw [← lse_add_const]
    exact lse_mono fun i => by linarith [(abs_le.1 (h i)).2]
  have h2 : lse y ≤ lse x + c := by
    rw [← lse_add_const]
    exact lse_mono fun i => by linarith [(abs_le.1 (h i)).1]
  constructor <;> linarith

/-- **The variational formula** `lse x = max_q (⟨q, x⟩ + H(q))`. -/
theorem lse_variational (x : X → ℝ) {q : X → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    ∑ i, q i * x i + H q ≤ lse x :=
  MaxEntropy.variational x hq0 hq1

theorem lse_eq_softmax (x : X → ℝ) : ∑ i, softmax x i * x i + H (softmax x) = lse x :=
  MaxEntropy.variational_gibbs x

/-- **Log-sum-exp is convex.** -/
theorem convexOn_lse : ConvexOn ℝ Set.univ (lse : (X → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  set z := a • x + b • y
  set q := softmax z
  have hq0 : ∀ i, 0 ≤ q i := fun i => (softmax_pos z i).le
  have hq1 := sum_softmax z
  have hx := lse_variational x hq0 hq1
  have hy := lse_variational y hq0 hq1
  have hz : lse z = a * (∑ i, q i * x i + H q) + b * (∑ i, q i * y i + H q) := by
    rw [← lse_eq_softmax z]
    have : ∑ i, q i * z i = a * ∑ i, q i * x i + b * ∑ i, q i * y i := by
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
        mul_sum]
      congr 1 <;> exact sum_congr rfl fun i _ => by ring
    rw [this]
    linear_combination (H q) * hab.symm
  rw [hz, smul_eq_mul, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- **The gradient of log-sum-exp is softmax**: the derivative of `t ↦ lse (x + t v)` at `0`
is `⟨softmax x, v⟩`. -/
theorem hasDerivAt_lse (x v : X → ℝ) :
    HasDerivAt (fun t => lse fun i => x i + t * v i) (∑ i, softmax x i * v i) 0 := by
  have hsum : HasDerivAt (fun t => ∑ i, exp (x i + t * v i)) (∑ i, exp (x i) * v i) 0 := by
    have := HasDerivAt.fun_sum (u := univ) (A := fun i t => exp (x i + t * v i))
      (A' := fun i => exp (x i) * v i) (x := 0) fun i _ => by
        have h := ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
        simpa using h.exp
    exact this
  have h := hsum.log (by simpa using (sum_exp_pos x).ne')
  simp only [zero_mul, add_zero] at h
  refine h.congr_deriv ?_
  rw [sum_div]
  exact sum_congr rfl fun i _ => by rw [softmax_apply]; ring

/-- The cross-entropy loss of logits `x` on the label `y`. -/
noncomputable def ce (x : X → ℝ) (y : X) : ℝ := lse x - x y

theorem ce_eq (x : X → ℝ) (y : X) : ce x y = -log (softmax x y) := by
  rw [ce, log_softmax]
  ring

omit [Nonempty X] in
theorem ce_nonneg (x : X → ℝ) (y : X) : 0 ≤ ce x y := by
  rw [ce]
  linarith [le_lse x y]

/-- **The gradient of the cross-entropy loss is `softmax x - e_y`.** -/
theorem hasDerivAt_ce (x v : X → ℝ) (y : X) :
    HasDerivAt (fun t => ce (fun i => x i + t * v i) y) (∑ i, softmax x i * v i - v y) 0 := by
  have h := (hasDerivAt_lse x v).sub (((hasDerivAt_id (0 : ℝ)).mul_const (v y)).const_add (x y))
  exact h.congr_deriv (by ring)

end Softmax
