/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Algebra.PiFinConsSum
import FTQCLean.ForMathlib.Coding.ChannelCoding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The bounded differences inequality (McDiarmid)

Let `x₁, …, xₙ` be independent samples from a distribution `r` on a finite set `α`, and let `f`
change by at most `cᵢ` when the `i`-th coordinate changes. The **bounded differences inequality**
(`BoundedDifferences.tail_le`) says

`Pr[f(x) - E f ≥ t] ≤ exp (-t² / (2 ∑ᵢ cᵢ²))`.

(McDiarmid's sharp constant is `2t² / ∑ cᵢ²`; the version here uses the simpler estimate
`E e^{λ Z} ≤ cosh (λ c) ≤ e^{λ² c² / 2}` for a centred `Z` with `|Z| ≤ c`.)

**Proof.** By induction on `n`, the moment generating function satisfies
`E e^{λ (f - E f)} ≤ e^{λ² ∑ cᵢ² / 2}` (`BoundedDifferences.mgf_le`). Write `x = (a, y)` and let
`g(a) = E_y f(a, y)`. Then `f - E f = (f(a, y) - g(a)) + (g(a) - E f)`. For fixed `a` the first
term is handled by the induction hypothesis; the second is centred and bounded by `c₀`, so
Hoeffding's lemma (`BoundedDifferences.sum_exp_le`) applies. Markov's inequality with
`λ = t / ∑ cᵢ²` finishes.

## Main results

* `BoundedDifferences.exp_le_cosh_add`: convexity of `exp` on `[-c, c]`.
* `BoundedDifferences.sum_exp_le`: Hoeffding's lemma (weak form).
* `BoundedDifferences.mgf_le`: the moment generating function bound.
* `BoundedDifferences.tail_le`: the bounded differences inequality.
* `BoundedDifferences.emptyBins_tail_le`: concentration of the number of empty bins.

## References

* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics (1989).
* N. Alon and J. Spencer, *The Probabilistic Method*, Chapter 7.
-/

open Finset DiscreteEntropy Real

namespace BoundedDifferences

/-- Convexity of `exp` on `[-c, c]`: `e^{l z} ≤ cosh (l c) + (z / c) sinh (l c)`. -/
theorem exp_le_cosh_add {c : ℝ} (hc : 0 < c) {z : ℝ} (hz : |z| ≤ c) (l : ℝ) :
    exp (l * z) ≤ cosh (l * c) + z / c * sinh (l * c) := by
  have hz' := abs_le.1 hz
  set s := (c - z) / (2 * c)
  set t := (z + c) / (2 * c)
  have hs : 0 ≤ s := div_nonneg (by linarith) (by positivity)
  have ht : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have hst : s + t = 1 := by
    simp only [s, t]
    field_simp
    ring
  have hlz : l * z = s * (-(l * c)) + t * (l * c) := by
    simp only [s, t]
    field_simp
    ring
  have h := convexOn_exp.2 (Set.mem_univ (-(l * c))) (Set.mem_univ (l * c)) hs ht hst
  simp only [smul_eq_mul] at h
  rw [hlz]
  refine h.trans (le_of_eq ?_)
  rw [cosh_eq, sinh_eq]
  simp only [s, t]
  field_simp
  ring

/-- **Hoeffding's lemma** (weak form): a centred random variable with `|Z| ≤ c` has
`E e^{l Z} ≤ e^{l² c² / 2}`. -/
theorem sum_exp_le {ι : Type*} [Fintype ι] {w Z : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hZ0 : ∑ i, w i * Z i = 0) {c : ℝ} (hc : ∀ i, |Z i| ≤ c) (l : ℝ) :
    ∑ i, w i * exp (l * Z i) ≤ exp (l ^ 2 * c ^ 2 / 2) := by
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw1
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc i₀)
  rcases hc0.eq_or_lt with h0 | hpos
  · have hZ : ∀ i, Z i = 0 := fun i => abs_nonpos_iff.1 (h0 ▸ hc i)
    simp [hZ, hw1, ← h0]
  calc ∑ i, w i * exp (l * Z i)
      ≤ ∑ i, w i * (cosh (l * c) + Z i / c * sinh (l * c)) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (exp_le_cosh_add hpos (hc i) l) (hw0 i)
    _ = cosh (l * c) := by
        have : ∑ i, w i * (cosh (l * c) + Z i / c * sinh (l * c)) =
            (∑ i, w i) * cosh (l * c) + (∑ i, w i * Z i) * (sinh (l * c) / c) := by
          rw [sum_mul, sum_mul, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
        rw [this, hw1, hZ0]
        ring
    _ ≤ exp ((l * c) ^ 2 / 2) := cosh_le_exp_half_sq _
    _ = exp (l ^ 2 * c ^ 2 / 2) := by rw [mul_pow]

variable {α : Type*} [Fintype α] {r : α → ℝ}

/-- `f` changes by at most `c i` when the `i`-th coordinate changes. -/
def BD {n : ℕ} (c : Fin n → ℝ) (f : (Fin n → α) → ℝ) : Prop :=
  ∀ x y : Fin n → α, ∀ i, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i

omit [Fintype α] in
theorem iid_cons {n : ℕ} (a : α) (y : Fin n → α) :
    iid r (Fin.cons a y : Fin (n + 1) → α) = r a * iid r y := by
  simp [iid, Fin.prod_univ_succ]

/-- A weighted mean of numbers of absolute value at most `c` has absolute value at most `c`. -/
theorem abs_sum_mul_le {ι : Type*} [Fintype ι] {w z : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {c : ℝ} (hz : ∀ i, |z i| ≤ c) : |∑ i, w i * z i| ≤ c :=
  calc |∑ i, w i * z i| ≤ ∑ i, w i * |z i| := (abs_sum_le_sum_abs _ _).trans_eq <|
        sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hw0 i)]
    _ ≤ ∑ i, w i * c := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i) (hw0 i)
    _ = c := by rw [← sum_mul, hw1, one_mul]

/-- **Tensorization of one-coordinate exponential bounds.**
Each coordinate can use its own directed bound on the change from
one symbol to another and its own bound on the log moment. Only the
law of an individual symbol appears in the one-coordinate hypothesis. -/
theorem mgf_le_of (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) :
    ∀ (n : ℕ) (c : Fin n → α → α → ℝ) (b : Fin n → ℝ) (f : (Fin n → α) → ℝ),
      (∀ x y i, (∀ j, j ≠ i → x j = y j) → f x - f y ≤ c i (x i) (y i)) → ∀ l : ℝ,
      (∀ i (g : α → ℝ), (∀ x y, g x - g y ≤ c i x y) →
        ∑ x, r x * exp (l * (g x - ∑ y, r y * g y)) ≤ exp (b i)) →
      ∑ x, iid r x * exp (l * (f x - ∑ y, iid r y * f y)) ≤ exp (∑ i, b i)
  | 0, c, b, f, _, l, _ => by
    have h1 : ∀ x : Fin 0 → α, iid r x = 1 := fun x => by simp [iid]
    simp [h1]
  | n + 1, c, b, f, hf, l, hstep => by
    set g : α → ℝ := fun a => ∑ y : Fin n → α, iid r y * f (Fin.cons a y)
    set Ef := ∑ y, iid r y * f y
    have hEf : Ef = ∑ a, r a * g a := by
      simp only [Ef, g, Fin.sum_univ_fun_cons, iid_cons, mul_sum, mul_assoc]
    have hfa (a : α) (x y : Fin n → α) (i : Fin n) (hxy : ∀ j, j ≠ i → x j = y j) :
        f (Fin.cons a x) - f (Fin.cons a y) ≤ c i.succ (x i) (y i) := by
      refine (hf _ _ i.succ ?_).trans_eq (by simp)
      intro j hj
      cases j using Fin.cases with
      | zero => rfl
      | succ k =>
        simp only [Fin.cons_succ]
        exact hxy k fun h => hj (by rw [h])
    have hg (a a' : α) : g a - g a' ≤ c 0 a a' := by
      rw [show g a - g a' = ∑ y : Fin n → α, iid r y * (f (Fin.cons a y) - f (Fin.cons a' y)) by
        simp only [g, mul_sub, sum_sub_distrib]]
      refine (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
        (show f (Fin.cons a y) - f (Fin.cons a' y) ≤ c 0 a a' from ?_)
          (iid_nonneg hr0 y))).trans_eq (by rw [← sum_mul, sum_iid hr1, one_mul])
      refine (hf _ _ 0 ?_).trans_eq (by simp)
      intro j hj
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
      simp
    have hZ := hstep 0 g hg
    rw [← hEf] at hZ
    have hIH : ∀ a, ∑ y : Fin n → α, iid r y * exp (l * (f (Fin.cons a y) - g a)) ≤
        exp (∑ i : Fin n, b i.succ) := fun a =>
      mgf_le_of hr0 hr1 n (fun i => c i.succ) (fun i => b i.succ) _ (hfa a) l
        (fun i => hstep i.succ)
    calc ∑ x, iid r x * exp (l * (f x - Ef))
        = ∑ a, r a * exp (l * (g a - Ef)) *
            ∑ y : Fin n → α, iid r y * exp (l * (f (Fin.cons a y) - g a)) := by
          rw [Fin.sum_univ_fun_cons]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [iid_cons]
          have : exp (l * (f (Fin.cons a y) - Ef)) =
              exp (l * (g a - Ef)) * exp (l * (f (Fin.cons a y) - g a)) := by
            rw [← exp_add]
            ring_nf
          rw [this]
          ring
      _ ≤ ∑ a, r a * exp (l * (g a - Ef)) * exp (∑ i : Fin n, b i.succ) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hIH a)
            (mul_nonneg (hr0 a) (exp_pos _).le)
      _ ≤ exp (b 0) * exp (∑ i : Fin n, b i.succ) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right hZ (exp_pos _).le
      _ = exp (∑ i, b i) := by
          rw [← exp_add, Fin.sum_univ_succ]

/-- **The moment generating function bound** `E e^{l (f - E f)} ≤ e^{l² ∑ cᵢ² / 2}`. -/
theorem mgf_le (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) :
    ∀ (n : ℕ) (c : Fin n → ℝ) (f : (Fin n → α) → ℝ), BD c f → ∀ l : ℝ,
      ∑ x, iid r x * exp (l * (f x - ∑ y, iid r y * f y)) ≤ exp (l ^ 2 * (∑ i, c i ^ 2) / 2) := by
  intro n c f hf l
  rw [mul_sum, sum_div]
  refine mgf_le_of hr0 hr1 n (fun i _ _ => c i) _ f
    (fun x y i hxy => (le_abs_self _).trans (hf _ _ _ hxy)) l ?_
  intro i g hg
  apply sum_exp_le hr0 hr1
  · simp only [mul_sub, sum_sub_distrib, ← sum_mul, hr1, one_mul, sub_self]
  intro a
  rw [show g a - ∑ y, r y * g y = ∑ y, r y * (g a - g y) by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hr1, one_mul]]
  exact abs_sum_mul_le hr0 hr1 fun y => abs_le.mpr ⟨by linarith [hg y a], hg a y⟩

/-- **The bounded differences inequality**:
`Pr[f - E f ≥ t] ≤ exp (-t² / (2 ∑ cᵢ²))`. -/
theorem tail_le (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) {n : ℕ} {c : Fin n → ℝ}
    {f : (Fin n → α) → ℝ} (hf : BD c f) (hc : 0 < ∑ i, c i ^ 2) {t : ℝ} (ht : 0 < t) :
    ∑ x, iid r x * (if t ≤ f x - ∑ y, iid r y * f y then 1 else 0) ≤
      exp (-(t ^ 2 / (2 * ∑ i, c i ^ 2))) := by
  have hmgf := mgf_le hr0 hr1 n c f hf (t / ∑ i, c i ^ 2)
  set S := ∑ i, c i ^ 2
  set Ef := ∑ y, iid r y * f y
  set l := t / S
  have hl : 0 ≤ l := div_nonneg ht.le hc.le
  calc ∑ x, iid r x * (if t ≤ f x - Ef then 1 else 0)
      ≤ ∑ x, iid r x * exp (l * (f x - Ef) - l * t) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (iid_nonneg hr0 x)
        split_ifs with h
        · exact one_le_exp (by nlinarith)
        · exact (exp_pos _).le
    _ = exp (-(l * t)) * ∑ x, iid r x * exp (l * (f x - Ef)) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [sub_eq_add_neg, exp_add]
        ring
    _ ≤ exp (-(l * t)) * exp (l ^ 2 * S / 2) :=
        mul_le_mul_of_nonneg_left hmgf (exp_pos _).le
    _ = exp (-(t ^ 2 / (2 * S))) := by
        rw [← exp_add]
        congr 1
        simp only [l]
        field_simp
        ring

section EmptyBins

variable [DecidableEq α]

/-- The number of values not hit by the sample. -/
def emptyBins {n : ℕ} (x : Fin n → α) : ℝ := #(univ.filter fun b => ∀ i, x i ≠ b)

theorem bd_emptyBins (n : ℕ) : BD (fun _ : Fin n => (1 : ℝ)) (emptyBins (α := α)) := by
  intro x y i hxy
  have key : ∀ x y : Fin n → α, (∀ j, j ≠ i → x j = y j) →
      emptyBins x ≤ emptyBins y + 1 := by
    intro x y hxy
    have hsub : univ.filter (fun b => ∀ j, x j ≠ b) ⊆
        insert (y i) (univ.filter fun b => ∀ j, y j ≠ b) := by
      intro b hb
      rw [mem_filter] at hb
      by_cases hb' : b = y i
      · exact mem_insert.2 (Or.inl hb')
      refine mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, fun j hj => ?_⟩)
      by_cases hji : j = i
      · exact hb' (hji ▸ hj).symm
      · exact hb.2 j (by rw [hxy j hji]; exact hj)
    have := (card_le_card hsub).trans (card_insert_le _ _)
    simp only [emptyBins]
    exact_mod_cast this
  rw [abs_le]
  constructor
  · linarith [key y x fun j hj => (hxy j hj).symm]
  · linarith [key x y hxy]

/-- **Concentration of empty bins**: throwing `n` balls independently into the bins `α`, the
number of empty bins exceeds its mean by `t` with probability at most `exp (-t² / (2n))`. -/
theorem emptyBins_tail_le (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) :
    ∑ x : Fin n → α, iid r x *
        (if t ≤ emptyBins x - ∑ y : Fin n → α, iid r y * emptyBins y then 1 else 0) ≤
      exp (-(t ^ 2 / (2 * n))) := by
  have h := tail_le hr0 hr1 (bd_emptyBins n) (by simp [hn]) ht
  simpa using h

end EmptyBins

end BoundedDifferences
