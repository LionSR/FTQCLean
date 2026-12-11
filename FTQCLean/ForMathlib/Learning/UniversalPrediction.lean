/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Bool.Count

/-!
# Universal prediction under logarithmic loss

A *sequential probability assignment* `q : List α → α → ℝ` predicts the next symbol given the
history (most recent first). On a sequence `x` its cumulative log loss is `-log P_q(x)`, where
`P_q(x) = ∏ₜ q(x_{<t}, xₜ)` (`UniversalPrediction.joint`).

* `UniversalPrediction.joint_mix`: the Bayesian mixture predictor over experts `qᵢ` with prior
  `w` has joint probability `∑ᵢ wᵢ P_{qᵢ}(x)`. Hence (`UniversalPrediction.regret_mix`) its
  log loss exceeds that of every expert `i` by at most `log(1/wᵢ)`, and by at most `log N`
  under a uniform prior. No learning rate is needed: this is Hedge with `η = 1` on log loss,
  which is exp-concave.
* `UniversalPrediction.laplace_eq`: the Laplace rule of succession
  `P(next = b) = (#b + 1)/(t + 2)` assigns the binary sequence `x` with `k` ones and `n - k`
  zeros the probability `k! (n-k)! / (n+1)!`.
* `UniversalPrediction.laplace_regret` (universal coding of Bernoulli sources): for every
  `θ ∈ [0, 1]`, `θ^k (1-θ)^{n-k} ≤ (n+1) · P_Laplace(x)`. So the Laplace predictor's log loss
  is within `log(n+1)` of the best i.i.d. Bernoulli model chosen in hindsight.

## References

* N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge (2006), ch. 9.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed. (2006), §13.2.
-/

open Finset Real

namespace UniversalPrediction

variable {α : Type*}

/-- Joint probability of the sequence `x` (most recent symbol first) under the sequential
predictor `q`. -/
def joint (q : List α → α → ℝ) : List α → ℝ
  | [] => 1
  | a :: h => joint q h * q h a

theorem joint_pos {q : List α → α → ℝ} (hq : ∀ h a, 0 < q h a) : ∀ x, 0 < joint q x
  | [] => one_pos
  | a :: h => mul_pos (joint_pos hq h) (hq h a)

section Mixture

variable {ι : Type*} [Fintype ι] (w : ι → ℝ) (q : ι → List α → α → ℝ)

/-- The Bayesian mixture predictor: posterior-weighted average of the experts' predictions. -/
noncomputable def mix (h : List α) (a : α) : ℝ :=
  (∑ i, w i * joint (q i) h * q i h a) / ∑ i, w i * joint (q i) h

variable {w q}

/-- The mixture predictor's joint probability is the prior mixture of the experts' joint
probabilities. -/
theorem joint_mix [Nonempty ι] (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hq : ∀ i h a, 0 < q i h a) : ∀ x, joint (mix w q) x = ∑ i, w i * joint (q i) x
  | [] => by simp [joint, hw1]
  | a :: h => by
    have hpos : 0 < ∑ i, w i * joint (q i) h :=
      sum_pos (fun i _ => mul_pos (hw i) (joint_pos (hq i) h)) univ_nonempty
    rw [joint, joint_mix hw hw1 hq h, mix, mul_div_cancel₀ _ hpos.ne']
    exact sum_congr rfl fun i _ => by rw [joint]; ring

/-- **Regret of the Bayesian mixture** under log loss: at most `log(1/wᵢ)` against every expert
`i`, on every sequence. -/
theorem regret_mix [Nonempty ι] (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hq : ∀ i h a, 0 < q i h a) (x : List α) (i : ι) :
    -log (joint (mix w q) x) ≤ -log (joint (q i) x) + log (1 / w i) := by
  rw [joint_mix hw hw1 hq, one_div, log_inv]
  have hP := joint_pos (hq i) x
  have hle : w i * joint (q i) x ≤ ∑ j, w j * joint (q j) x :=
    single_le_sum (f := fun j => w j * joint (q j) x)
      (fun j _ => (mul_pos (hw j) (joint_pos (hq j) x)).le) (mem_univ i)
  have := log_le_log (mul_pos (hw i) hP) hle
  rw [log_mul (hw i).ne' hP.ne'] at this
  linarith

/-- With a uniform prior over `N` experts the mixture's regret is at most `log N`. -/
theorem regret_mix_uniform [Nonempty ι] (hq : ∀ i h a, 0 < q i h a) (x : List α) (i : ι) :
    -log (joint (mix (fun _ => 1 / (Fintype.card ι : ℝ)) q) x) ≤
      -log (joint (q i) x) + log (Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := regret_mix (w := fun _ => 1 / (Fintype.card ι : ℝ)) (fun _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp) hq x i
  simpa using h

end Mixture

section Laplace

/-- The **Laplace rule of succession**: predict `b` with probability `(#b + 1)/(t + 2)`. -/
noncomputable def laplace (h : List Bool) (b : Bool) : ℝ := (h.count b + 1) / (h.length + 2)

theorem laplace_pos (h : List Bool) (b : Bool) : 0 < laplace h b := by
  unfold laplace; positivity

theorem laplace_true_add_false (h : List Bool) : laplace h true + laplace h false = 1 := by
  have hc : (h.count true : ℝ) + h.count false = h.length := by
    exact_mod_cast List.count_true_add_count_false h
  rw [laplace, laplace, ← add_div, div_eq_one_iff_eq (by positivity)]
  linarith

/-- The Laplace predictor assigns probability `k! (n-k)! / (n+1)!` to a binary sequence of
length `n` with `k` ones. -/
theorem laplace_eq : ∀ x : List Bool, joint laplace x =
    ((x.count true).factorial * (x.count false).factorial : ℝ) / (x.length + 1).factorial
  | [] => by simp [joint]
  | b :: x => by
    rw [joint, laplace_eq x, laplace]
    have hc : (x.count true : ℝ) + x.count false = x.length := by
      exact_mod_cast List.count_true_add_count_false x
    cases b <;>
    · simp only [List.count_cons, List.length_cons, Nat.factorial_succ, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq]
      push_cast
      field_simp
      rw [← hc, add_zero]
      ring

/-- **Universal coding of Bernoulli sources**: for every `θ ∈ [0, 1]`, the Laplace predictor
assigns a binary sequence of length `n` with `k` ones at least `θ^k (1-θ)^{n-k} / (n+1)`. So its
log loss is within `log(n+1)` of the best i.i.d. model chosen in hindsight. -/
theorem laplace_regret {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (x : List Bool) :
    θ ^ x.count true * (1 - θ) ^ x.count false ≤ (x.length + 1) * joint laplace x := by
  set k := x.count true
  set m := x.count false
  have hn : x.length = k + m := (List.count_true_add_count_false x).symm
  rw [laplace_eq, hn]
  -- `C(k+m, k) θ^k (1-θ)^m ≤ 1`
  have hbin : θ ^ k * (1 - θ) ^ m * ((k + m).choose k : ℝ) ≤ 1 := by
    have hsum := add_pow θ (1 - θ) (k + m)
    rw [add_sub_cancel, one_pow] at hsum
    have hk : k ∈ range (k + m + 1) := mem_range.2 (by omega)
    have := single_le_sum (f := fun j => θ ^ j * (1 - θ) ^ (k + m - j) * ((k + m).choose j : ℝ))
      (fun j _ => by have : 0 ≤ 1 - θ := by linarith
                     positivity) hk
    simp only [show k + m - k = m by omega] at this
    exact this.trans_eq hsum.symm
  have hfac : ((k + m).choose k : ℝ) * k.factorial * m.factorial = (k + m).factorial := by
    have := Nat.add_choose_mul_factorial_mul_factorial m k
    rw [add_comm m k] at this
    have h2 : (k + m).choose k * k.factorial * m.factorial = (k + m).factorial := by
      rw [mul_right_comm]; exact this
    exact_mod_cast h2
  have hC : (0 : ℝ) < (k + m).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hF : (0 : ℝ) < (k + m).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [Nat.factorial_succ]
  push_cast
  rw [← hfac]
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos _
  have : ((k + m : ℕ) : ℝ) + 1 = (k : ℝ) + m + 1 := by push_cast; ring
  rw [show ((k : ℝ) + m + 1) * (k.factorial * m.factorial /
      ((k + m + 1) * (((k + m).choose k : ℝ) * k.factorial * m.factorial))) =
      1 / ((k + m).choose k : ℝ) by field_simp]
  rw [le_div_iff₀ hC]
  exact hbin

end Laplace

end UniversalPrediction
