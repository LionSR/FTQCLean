/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ChannelCoding

/-!
# The log-sum inequality and the data processing inequality

**Log-sum inequality.** For `aᵢ, bᵢ ≥ 0` with `bᵢ > 0` wherever `aᵢ > 0`,
`∑ᵢ aᵢ log (aᵢ / bᵢ) ≥ A log (A / B)`, where `A = ∑ aᵢ` and `B = ∑ bᵢ`. It follows from the
termwise bound `x log (x / y) ≥ x - y` with `y = bᵢ A / B`.

**Data processing for relative entropy.** Passing two distributions through the same channel
does not increase their relative entropy: `D(p K ‖ q K) ≤ D(p ‖ q)`. Apply the log-sum
inequality to each output letter.

**Data processing for mutual information.** For a Markov chain `X → Y → Z`, given by an input
distribution `P` and channels `W₁ : X → Y`, `W₂ : Y → Z`, we have `I(X; Z) ≤ I(X; Y)`. Indeed
`I(P; W) = ∑ₐ P(a) D(W(a, ·) ‖ P W)`, and the composite channel maps both arguments through `W₂`.

## Main results

* `DiscreteEntropy.log_sum`: the log-sum inequality.
* `DiscreteEntropy.kl_nonneg`: Gibbs' inequality for relative entropy.
* `DiscreteEntropy.kl_push_le`: data processing for relative entropy.
* `DiscreteEntropy.info_eq_sum_kl`: `I(P; W) = ∑ₐ P(a) D(W(a, ·) ‖ P W)`.
* `DiscreteEntropy.info_comp_le`: the data processing inequality `I(X; Z) ≤ I(X; Y)`.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, §2.7 and §2.8.
* I. Csiszár and J. Körner, *Information Theory*, Chapter 3.
-/

open Finset Real

namespace DiscreteEntropy

section LogSum

variable {ι : Type*}

/-- **The log-sum inequality.** -/
theorem log_sum (s : Finset ι) {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, 0 < a i → 0 < b i) :
    (∑ i ∈ s, a i) * (log (∑ i ∈ s, a i) - log (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * (log (a i) - log (b i)) := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  have hA0 : 0 ≤ A := sum_nonneg fun i _ => ha i
  rcases hA0.eq_or_lt with hA | hA
  · rw [← hA, zero_mul]
    have : ∀ i ∈ s, a i = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => ha i).1 hA.symm
    rw [sum_eq_zero fun i hi => by rw [this i hi, zero_mul]]
  obtain ⟨j, hj, hj0⟩ : ∃ j ∈ s, 0 < a j := by
    by_contra h
    push Not at h
    have : A = 0 := sum_eq_zero fun i hi => le_antisymm (h i hi) (ha i)
    linarith
  have hB : 0 < B := lt_of_lt_of_le (hab j hj0) (single_le_sum (fun i _ => hb i) hj)
  -- termwise: `aᵢ log aᵢ - aᵢ log (bᵢ A / B) ≥ aᵢ - bᵢ A / B`
  have hterm : ∀ i, a i - b i * A / B ≤
      a i * (log (a i) - log (b i)) - a i * (log A - log B) := by
    intro i
    rcases (ha i).eq_or_lt with h0 | h0
    · rw [← h0]
      simp only [zero_sub, zero_mul, sub_zero, neg_nonpos]
      exact div_nonneg (mul_nonneg (hb i) hA.le) hB.le
    · have hbi := hab i h0
      have hy : 0 < b i * A / B := div_pos (mul_pos hbi hA) hB
      have h := negMulLog_add_mul_log_le (ha i) hy.le fun _ => hy
      rw [log_div (mul_pos hbi hA).ne' hB.ne', log_mul hbi.ne' hA.ne', negMulLog] at h
      linarith
  have hsum := sum_le_sum fun i (_ : i ∈ s) => hterm i
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_div, ← sum_mul] at hsum
  have : B * A / B = A := by field_simp
  rw [this, sub_self] at hsum
  linarith

end LogSum

section KL

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The relative entropy `D(p ‖ q) = ∑ p log (p / q)`. -/
noncomputable def kl (p q : α → ℝ) : ℝ := ∑ a, p a * (log (p a) - log (q a))

/-- **Gibbs' inequality**: `D(p ‖ q) ≥ 0` when `∑ p = 1 ≥ ∑ q`. -/
theorem kl_nonneg {p q : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hq0 : ∀ a, 0 ≤ q a)
    (hq1 : ∑ a, q a ≤ 1) (hpq : ∀ a, 0 < p a → 0 < q a) : 0 ≤ kl p q := by
  have h := log_sum univ hp0 hq0 hpq
  rw [hp1, log_one, one_mul, zero_sub] at h
  have hq : 0 < ∑ a, q a := by
    obtain ⟨a, ha⟩ : ∃ a, 0 < p a := by
      by_contra h
      push Not at h
      have : ∑ a, p a = 0 := sum_eq_zero fun a _ => le_antisymm (h a) (hp0 a)
      linarith
    exact lt_of_lt_of_le (hpq a ha) (single_le_sum (fun a _ => hq0 a) (mem_univ a))
  have : log (∑ a, q a) ≤ 0 := log_nonpos hq.le hq1
  unfold kl
  linarith

theorem pos_and_pos_of_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x * y) :
    0 < x ∧ 0 < y :=
  ⟨lt_of_le_of_ne hx (by rintro rfl; simp at h), lt_of_le_of_ne hy (by rintro rfl; simp at h)⟩

/-- The push-forward of `p` through the channel `K`. -/
def push (K : α → β → ℝ) (p : α → ℝ) (b : β) : ℝ := ∑ a, p a * K a b

/-- **Data processing for relative entropy**: `D(p K ‖ q K) ≤ D(p ‖ q)`. -/
theorem kl_push_le {K : α → β → ℝ} (hK0 : ∀ a b, 0 ≤ K a b) (hK1 : ∀ a, ∑ b, K a b = 1)
    {p q : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a) (hpq : ∀ a, 0 < p a → 0 < q a) :
    kl (push K p) (push K q) ≤ kl p q := by
  have hb : ∀ b, push K p b * (log (push K p b) - log (push K q b)) ≤
      ∑ a, p a * K a b * (log (p a) - log (q a)) := by
    intro b
    have h := log_sum univ (a := fun a => p a * K a b) (b := fun a => q a * K a b)
      (fun a => mul_nonneg (hp0 a) (hK0 a b)) (fun a => mul_nonneg (hq0 a) (hK0 a b))
      (fun a h => by
        rcases pos_and_pos_of_mul (hp0 a) (hK0 a b) h with ⟨h1, h2⟩
        exact mul_pos (hpq a h1) h2)
    refine h.trans (le_of_eq (sum_congr rfl fun a _ => ?_))
    rcases (mul_nonneg (hp0 a) (hK0 a b)).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · rcases pos_and_pos_of_mul (hp0 a) (hK0 a b) h0 with ⟨h1, h2⟩
      rw [log_mul h1.ne' h2.ne', log_mul (hpq a h1).ne' h2.ne']
      ring
  calc kl (push K p) (push K q) ≤ ∑ b, ∑ a, p a * K a b * (log (p a) - log (q a)) :=
        sum_le_sum fun b _ => hb b
    _ = kl p q := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        simp only [mul_comm (p a), mul_assoc, ← sum_mul, hK1, one_mul]

end KL

section MutualInfo

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Mutual information as an average relative entropy:
`I(P; W) = ∑ₐ P(a) D(W(a, ·) ‖ P W)`. -/
theorem info_eq_sum_kl (W : α → β → ℝ) (P : α → ℝ) :
    info W P = ∑ a, P a * kl (W a) (out W P) := by
  rw [← sum_dens, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [kl, mul_sum]
  exact sum_congr rfl fun b _ => by rw [dens]; ring

/-- The composite channel `W₂ ∘ W₁`. -/
def compCh (W₁ : α → β → ℝ) (W₂ : β → γ → ℝ) (a : α) (c : γ) : ℝ := ∑ b, W₁ a b * W₂ b c

omit [Fintype γ] in
theorem out_compCh (W₁ : α → β → ℝ) (W₂ : β → γ → ℝ) (P : α → ℝ) :
    out (compCh W₁ W₂) P = push W₂ (out W₁ P) := by
  funext c
  simp only [out, compCh, push, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

/-- **Data processing inequality.** For a Markov chain `X → Y → Z`, `I(X; Z) ≤ I(X; Y)`. -/
theorem info_comp_le {W₁ : α → β → ℝ} {W₂ : β → γ → ℝ} (hW₁ : ∀ a b, 0 ≤ W₁ a b)
    (hW₂0 : ∀ b c, 0 ≤ W₂ b c) (hW₂1 : ∀ b, ∑ c, W₂ b c = 1) {P : α → ℝ}
    (hP0 : ∀ a, 0 ≤ P a) : info (compCh W₁ W₂) P ≤ info W₁ P := by
  rw [info_eq_sum_kl, info_eq_sum_kl, out_compCh]
  refine sum_le_sum fun a _ => ?_
  rcases (hP0 a).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  have hcomp : compCh W₁ W₂ a = push W₂ (W₁ a) := by
    funext c
    rfl
  rw [hcomp]
  refine kl_push_le hW₂0 hW₂1 (hW₁ a) (fun b => sum_nonneg fun a' _ =>
    mul_nonneg (hP0 a') (hW₁ a' b)) fun b hb => ?_
  exact lt_of_lt_of_le (mul_pos h0 hb)
    (single_le_sum (f := fun a' => P a' * W₁ a' b)
      (fun a' _ => mul_nonneg (hP0 a') (hW₁ a' b)) (mem_univ a))

end MutualInfo

end DiscreteEntropy
