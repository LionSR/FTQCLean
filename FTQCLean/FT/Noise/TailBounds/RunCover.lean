/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.TailBounds.BernoulliLaplace

/-!
# Two Bernoulli streams hitting every interval

If (w + 1)p ≥ 1, two streams with iid Bernoulli(p) marginals can
jointly hit every w consecutive positions. We prove the dual statement
for arbitrary additive payoffs. It suffices for channel converses and
needs no enumeration of the joint law.

The state z is a counter in {0, ..., w−1}, initially uniform. Write
q = 1−p. At each slot, use the following joint transition.

* Mass q/w gives (1,0) and resets z to zero.
* Mass p−q/w gives (1,1) and refreshes z uniformly.
* Mass q gives (0,0) and increments z, except at the last state,
  where it gives (0,1) and refreshes z uniformly.

The first flag has probability p in every state. Starting with a uniform
counter, the second flag has probability p and the new counter is uniform
conditional on that flag. Neither stream needs to sacrifice independence
between its own coordinates. A run of w joint zeros is impossible.
-/

open Finset

namespace RunCover

variable {d n k : ℕ} {p : ℝ}

private noncomputable def avg (g : Fin (d + 1) → ℝ) : ℝ :=
  (∑ z, g z) / (d + 1 : ℝ)

private theorem avg_const (c : ℝ) :
    avg (fun _ : Fin (d + 1) => c) = c := by
  rw [avg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_div_cancel_left₀ _ (by positivity)

private theorem le_avg {a L : ℝ} {g : Fin (d + 1) → ℝ} (h : ∀ z, a + g z ≤ L) :
    a + avg g ≤ L := by
  rw [← le_sub_iff_add_le', ← avg_const (d := d) (L - a)]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun z _ => le_sub_iff_add_le'.2 (h z)) (by positivity)

private noncomputable def advance (g h : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  Fin.lastCases (motive := fun _ => ℝ) (avg h) fun i => g i.succ

private theorem avg_advance (g h : Fin (d + 1) → ℝ) :
    avg (advance g h) = avg g + (avg h - g 0) / (d + 1 : ℝ) := by
  rw [avg, avg, Fin.sum_univ_castSucc, Fin.sum_univ_succ g]
  simp only [advance, Fin.lastCases_castSucc, Fin.lastCases_last]
  ring

/-- Transition on a payoff of the second stream, with g for silence
and h for firing. -/
private noncomputable def step (p : ℝ) (g h : Fin (d + 1) → ℝ) (z : Fin (d + 1)) : ℝ :=
  (1 - p) / (d + 1) * g 0 + (p - (1 - p) / (d + 1)) * avg h +
    (1 - p) * advance g h z

private theorem avg_step (g h : Fin (d + 1) → ℝ) :
    avg (step p g h) = p * avg h + (1 - p) * avg g := by
  have he (t c : ℝ) (f : Fin (d + 1) → ℝ) :
      avg (fun z => c + t * f z) = c + t * avg f := by
    rw [avg, sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]
    exact congrArg (· + t * avg f) (avg_const (d := d) c)
  unfold step
  rw [he, avg_advance]
  ring

private theorem step_bound (hp : p ≤ 1) (hr : 1 ≤ ((d + 1 : ℝ) + 1) * p)
    {a b L : ℝ} {g h : Fin (d + 1) → ℝ} {z : Fin (d + 1)}
    (h₀ : a + g 0 ≤ L) (h₁ : ∀ t, a + h t ≤ L) (h₂ : b + advance g h z ≤ L) :
    p * a + (1 - p) * b + step p g h z ≤ L := by
  have hq := sub_nonneg.2 hp
  have he : 0 ≤ p - (1 - p) / (d + 1) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  unfold step
  linarith only [mul_le_mul_of_nonneg_left h₀ (div_nonneg hq (by positivity : (0 : ℝ) ≤ d + 1)),
    mul_le_mul_of_nonneg_left (le_avg h₁) he, mul_le_mul_of_nonneg_left h₂ hq]

/-- All completed windows are hit. The unfinished final run of
simultaneous zeros has length at most z. -/
private def Safe (k : ℕ) (A C : Finset (Fin n)) (z : Fin (d + 1)) : Prop :=
  ∀ a : ℕ, a + z.val < k → ∃ j ∈ A ∪ C, a ≤ j.val ∧ j.val < k ∧ j.val < a + (d + 1)

private theorem Safe.update {A C A' C' : Finset (Fin n)} {z z' : Fin (d + 1)}
    (h : Safe k A C z) (hk : k < n)
    (he : ∀ j ∈ A ∪ C, j.val < k → j ∈ A' ∪ C')
    (hc : (⟨k, hk⟩ : Fin n) ∈ A' ∪ C' ∨ z.val < z'.val) : Safe (k + 1) A' C' z' := by
  intro a ha
  by_cases hi : a + z.val < k
  · obtain ⟨j, hj, h₁, h₂, h₃⟩ := h a hi
    exact ⟨j, he j hj h₂, h₁, by omega, h₃⟩
  rcases hc with h' | h'
  · exact ⟨⟨k, hk⟩, h', by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  omega

private theorem advance_bound (hp : p ≤ 1) (hr : 1 ≤ ((d + 1 : ℝ) + 1) * p)
    (hk : k < n) {f : Finset (Fin n) → ℝ} {g : Finset (Fin n) → Fin (d + 1) → ℝ}
    {L : ℝ} (h : ∀ A C z, Safe (k + 1) A C z → f A + g C z ≤ L)
    (A C : Finset (Fin n)) (z : Fin (d + 1)) (he : Safe k A C z) :
    let j : Fin n := ⟨k, hk⟩
    (p * f (insert j A) + (1 - p) * f (A.erase j)) +
      step p (g (C.erase j)) (g (insert j C)) z ≤ L := by
  let j : Fin n := ⟨k, hk⟩
  have hn (i : Fin n) (hi : i.val < k) : i ≠ j := by
    intro h
    subst i
    exact lt_irrefl k hi
  refine step_bound hp hr (h _ _ _ (he.update hk ?_ ?_))
    (fun t => h _ _ _ (he.update hk ?_ ?_)) ?_
  · intro i hi hl
    have hne := hn i hl
    simp only [mem_union, mem_insert, mem_erase] at *
    tauto
  · exact Or.inl (mem_union_left _ (mem_insert_self _ _))
  · intro i hi _
    simp only [mem_union, mem_insert] at *
    tauto
  · exact Or.inl (mem_union_left _ (mem_insert_self _ _))
  · cases z using Fin.lastCases with
    | last =>
      rw [advance, Fin.lastCases_last]
      refine le_avg fun t => h _ _ _ (he.update hk ?_ ?_)
      · intro i hi hl
        have hne := hn i hl
        simp only [mem_union, mem_insert, mem_erase] at *
        tauto
      · exact Or.inl (mem_union_right _ (mem_insert_self _ _))
    | cast l =>
      rw [advance, Fin.lastCases_castSucc]
      refine h _ _ _ (he.update hk ?_ (.inr (by simp)))
      intro i hi hl
      have hne := hn i hl
      simp only [mem_union, mem_erase] at *
      tauto

private theorem payoff_le (hp : p ≤ 1) (hr : 1 ≤ ((d + 1 : ℝ) + 1) * p)
    (hk : k ≤ n) (f : Finset (Fin n) → ℝ) (g : Finset (Fin n) → Fin (d + 1) → ℝ)
    {L : ℝ} (h : ∀ A C z, Safe k A C z → f A + g C z ≤ L) :
    (∑ A, faultWeight (fun _ => p) A * f A) +
      (∑ C, faultWeight (fun _ => p) C * avg (g C)) ≤ L := by
  induction k generalizing f g with
  | zero =>
    have hp₀ : 0 ≤ p := by
      by_contra! hn
      exact (not_lt_of_ge hr) ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hn.le).trans_lt
        zero_lt_one)
    rw [← sum_add_distrib]
    refine le_trans (sum_le_sum fun A _ => ?_)
      (show ∑ A : Finset (Fin n), faultWeight (fun _ => p) A * L ≤ L by
        rw [← sum_mul, sum_faultWeight, one_mul])
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (le_avg fun z => h A A z (fun a ha => (Nat.not_lt_zero _ ha).elim))
      (faultWeight_nonneg (fun _ => hp₀) (fun _ => hp) _)
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    have hh := ih (by omega)
      (fun A => p * f (insert j A) + (1 - p) * f (A.erase j))
      (fun C => step p (g (C.erase j)) (g (insert j C)))
      (advance_bound hp hr hk h)
    rw [sum_faultWeight_resample _ j f, sum_faultWeight_resample _ j (fun C => avg (g C))]
    simp only [avg_step, mul_add, sum_add_distrib, mul_left_comm (faultWeight _ _) p,
      mul_left_comm (faultWeight _ _) (1 - p), ← mul_sum] at hh
    exact hh

/-- **Interval covering in dual form.** Any upper bound on the sum
of two payoffs for configurations jointly hitting all w-intervals is
also a bound on the sum of their separate Bernoulli expectations. -/
theorem sum_le {w : ℕ} (hw : 0 < w) (hp : p ≤ 1) (hr : 1 ≤ (w + 1 : ℝ) * p)
    (f g : Finset (Fin n) → ℝ) {L : ℝ}
    (h : ∀ A C, (∀ a : ℕ, a + w ≤ n →
      ∃ j ∈ A ∪ C, a ≤ j.val ∧ j.val < a + w) → f A + g C ≤ L) :
    (∑ A, faultWeight (fun _ => p) A * f A) +
      (∑ C, faultWeight (fun _ => p) C * g C) ≤ L := by
  obtain _ | d := w
  · omega
  push_cast at hr
  have he := payoff_le hp hr le_rfl f (fun C _ => g C) (L := L)
    (fun A C z hs => h A C fun a ha => by
      obtain ⟨j, hj, h₁, _, h₂⟩ := hs a (by omega)
      exact ⟨j, hj, h₁, h₂⟩)
  simpa only [avg_const] using he

end RunCover
