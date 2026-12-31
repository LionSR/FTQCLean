/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Access to a logical qubit on cyclic intervals

Use the periodic lift of a cyclic order on `n` regions. Starting at region `i`,
the first winning closed interval ends at `p i`. A singleton loses, and exactly
one of two complementary intervals wins. A rise of the first endpoint gives
a losing open interval which wins on adjoining either endpoint.

The estimate `width` sums these tests for many logical positions. Its input
is a lower bound for each increment of conditional entropy.
-/

open Finset

namespace Reliability.CyclicAccess

variable {n : ℕ} {p : ℕ → ℕ}

/-- The end of the first winning closed interval as a function of its start. -/
structure Rule (n : ℕ) (p : ℕ → ℕ) : Prop where
  lower (i : ℕ) : i < p i
  upper (i : ℕ) : p i + 1 < i + n
  period (i : ℕ) : p (i + n) = p i + n
  complementary (i j : ℕ) (hij : i ≤ j) (hji : j < i + n) :
    p i ≤ j ↔ i + n ≤ p (j + 1)

/-- The complement of `[i,i+t]` loses, and wins on adjoining either endpoint. -/
abbrev test (n : ℕ) (p : ℕ → ℕ) (i t : ℕ) : Prop :=
  p (i + t + 1) = i + n ∧ p (i + t) < i + n

theorem next (h : Rule n p) (i : ℕ) :
    p (p i) < i + n ∧ i + n ≤ p (p i + 1) := by
  have hl := h.lower i
  have hu := h.upper i
  refine ⟨?_, (h.complementary i (p i) hl.le (by omega)).mp le_rfl⟩
  have ha := h.complementary i (p i - 1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at ha
  omega

theorem jumps (h : Rule n p) :
    ∃ a b c, a < b ∧ b < c ∧ c < n ∧
      p a < p (a + 1) ∧ p b < p (b + 1) ∧ p c < p (c + 1) := by
  have aux (i : ℕ) : p (p i) < p (p i + 1) := lt_of_lt_of_le (next h i).1 (next h i).2
  have h₁ := (next h 0).1
  have h₂ := (next h (p 0)).1
  have h₃ := h.lower (p 0)
  have h₄ := h.lower (p (p 0))
  by_cases hh : p (p (p 0)) < n
  · exact ⟨p 0, p (p 0), p (p (p 0)), h₃, h₄, hh, aux 0, aux _, aux _⟩
  · let a := p (p (p 0)) - n
    have he : p (p (p 0)) = a + n := by unfold a; omega
    refine ⟨a, p 0, p (p 0), by omega, h₃, by omega, ?_, aux 0, aux _⟩
    have ha := aux (p (p 0))
    rw [he, h.period, show a + n + 1 = a + 1 + n by omega, h.period] at ha
    omega

theorem at_jump (h : Rule n p) {i : ℕ} (hi : p i < p (i + 1)) :
    p i - i ∈ Ico 1 n ∧ test n p i (p i - i) := by
  have hu := h.upper i
  have hl := h.lower i
  have he := h.complementary (i + 1) (p i) (by omega) (by omega)
  have ho := next h i
  rw [mem_Ico, test, Nat.add_sub_of_le hl.le]
  omega

/-- Each position contributes at least three ordered pairs of endpoints. -/
theorem three (h : Rule n p) :
    3 ≤ #{q ∈ range n ×ˢ Ico 1 n | test n p q.1 q.2} := by
  obtain ⟨a,b,c,hab,hbc,hc,ha,hb,hc'⟩ := jumps h
  let f (i : ℕ) := (i, p i - i)
  have mem (i : ℕ) (hi : i < n) (hj : p i < p (i + 1)) :
      f i ∈ {q ∈ range n ×ˢ Ico 1 n | test n p q.1 q.2} :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi, (at_jump h hj).1⟩, (at_jump h hj).2⟩
  have hsub : {f a, f b, f c} ⊆ {q ∈ range n ×ˢ Ico 1 n | test n p q.1 q.2} := by
    exact insert_subset (mem _ (by omega) ha)
      (insert_subset (mem _ (by omega) hb) (singleton_subset_iff.mpr (mem _ hc hc')))
  have he : #{f a, f b, f c} = 3 := by
    simp [f, hab.ne, hbc.ne, (hab.trans hbc).ne]
  exact he ▸ card_le_card hsub

/-- Strict majority on any odd cycle of length at least three. -/
theorem majority (k : ℕ) (hk : 0 < k) : Rule (2 * k + 1) (fun i ↦ i + k) where
  lower i := by omega
  upper i := by omega
  period i := by omega
  complementary i j _ _ := by omega

/-- At three regions the lower bound is attained. -/
theorem sharp : #{q ∈ range 3 ×ˢ Ico 1 3 | test 3 (fun i ↦ i + 1) q.1 q.2} = 3 := by
  decide

/-- The cost of the logical positions, allowing an error at each pair of
endpoints. In the entropy application, the increment in $H_i$ is the
conditional mutual information of the indicated pair given the open arc
from the second endpoint to the first. -/
theorem width {ι : Type*} [Fintype ι] (hn : 1 ≤ n) (p : ι → ℕ → ℕ)
    (hp : ∀ a, Rule n (p a)) (H : ℕ → ℕ → ℝ) (cost : ℕ → ℝ) (loss : ℕ × ℕ → ℝ)
    (hcost : ∀ i ∈ range n, H i n - H i 1 ≤ 2 * cost i)
    (hstep : ∀ q ∈ range n ×ˢ Ico 1 n,
      2 * (∑ a, if test n (p a) q.1 q.2 then (1 : ℝ) else 0) ≤
        (H q.1 (q.2 + 1) - H q.1 q.2) + loss q) :
    3 * (Fintype.card ι : ℝ) ≤
      (∑ i ∈ range n, cost i) + (∑ q ∈ range n ×ˢ Ico 1 n, loss q) / 2 := by
  let s := range n ×ˢ Ico 1 n
  let f (q : ℕ × ℕ) (a : ι) : ℝ := if test n (p a) q.1 q.2 then 1 else 0
  have hl : 3 * (Fintype.card ι : ℝ) ≤ ∑ q ∈ s, ∑ a, f q a := by
    rw [sum_comm]
    calc
      _ = ∑ _a : ι, (3 : ℝ) := by simp [mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun a _ ↦ ?_
        change 3 ≤ ∑ q ∈ s, if test n (p a) q.1 q.2 then (1 : ℝ) else 0
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast three (hp a)
  have hu : (∑ q ∈ s, (H q.1 (q.2 + 1) - H q.1 q.2)) ≤
      2 * ∑ i ∈ range n, cost i := by
    unfold s
    rw [sum_product, mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    rw [sum_Ico_sub (H i) hn]
    exact hcost i hi
  have hm : 2 * (∑ q ∈ s, ∑ a, f q a) ≤
      (∑ q ∈ s, (H q.1 (q.2 + 1) - H q.1 q.2)) + ∑ q ∈ s, loss q := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum hstep
  change _ ≤ _ + (∑ q ∈ s, loss q) / 2
  linarith only [hl, hu, hm]

end Reliability.CyclicAccess
