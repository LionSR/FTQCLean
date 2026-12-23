/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ZChannel
import Mathlib.Data.ZMod.Defs

/-!
# Capacity of weakly symmetric channels

A channel `W : α → β → ℝ` is *weakly symmetric* if all rows have the same entropy `h` and all
column sums `∑ₐ W(a, b)` are equal. Then (Cover–Thomas Thm. 7.2.1):

* `DiscreteEntropy.kl_uniform`: `D(q ‖ unif) = log |β| - H(q)`;
* `DiscreteEntropy.weaklySymmetric_info_le`: `I(P; W) ≤ log |β| - h` for every input;
* `DiscreteEntropy.weaklySymmetric_capacity`: the uniform input attains it, so
  `C = log |β| - h`;
* `DiscreteEntropy.typewriter_capacity`: the **noisy typewriter** on `ℤ/n` (each letter is
  received as itself or its successor with probability `1/2`) has capacity `log n - log 2`.
-/

open Finset Real

namespace DiscreteEntropy

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Relative entropy to the uniform distribution. -/
theorem kl_uniform (q : β → ℝ) (hq1 : ∑ b, q b = 1) :
    kl q (fun _ => 1 / (Fintype.card β : ℝ)) = log (Fintype.card β) - H q := by
  simp only [kl, H, negMulLog, one_div, log_inv, sub_neg_eq_add, mul_add, sum_add_distrib,
    ← sum_mul, hq1, neg_mul, sum_neg_distrib]
  ring

/-- Weak symmetry: equal row entropies `h` and equal column sums. -/
structure WeaklySymmetric (W : α → β → ℝ) (h : ℝ) : Prop where
  row : ∀ a, H (W a) = h
  col : ∀ b b', ∑ a, W a b = ∑ a, W a b'

theorem weaklySymmetric_info_le [Nonempty β] {W : α → β → ℝ} {h : ℝ} (hW : WeaklySymmetric W h)
    (hW0 : ∀ a b, 0 ≤ W a b) (hW1 : ∀ a, ∑ b, W a b = 1) {P : α → ℝ} (hP0 : ∀ a, 0 ≤ P a)
    (hP1 : ∑ a, P a = 1) : info W P ≤ log (Fintype.card β) - h := by
  have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  refine info_le_of_kl_le hW0 hW1 hP0 hP1 (R := fun _ => 1 / (Fintype.card β : ℝ))
    (fun _ => div_pos one_pos hβ) ?_ fun a => ?_
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hβ.ne']
  · rw [kl_uniform _ (hW1 a), hW.row a]

/-- **Capacity of a weakly symmetric channel**: the uniform input attains `log |β| - h`. -/
theorem weaklySymmetric_capacity [Nonempty α] [Nonempty β] {W : α → β → ℝ} {h : ℝ}
    (hW : WeaklySymmetric W h) (hW1 : ∀ a, ∑ b, W a b = 1) :
    info W (fun _ => 1 / (Fintype.card α : ℝ)) = log (Fintype.card β) - h := by
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  -- the output is uniform
  have hout : out W (fun _ => 1 / (Fintype.card α : ℝ)) = fun _ => 1 / (Fintype.card β : ℝ) := by
    obtain ⟨b₀⟩ := ‹Nonempty β›
    have htot : ∑ b, ∑ a, W a b = Fintype.card α := by
      rw [sum_comm]; simp [hW1]
    have hcol : ∀ b, ∑ a, W a b = Fintype.card α / Fintype.card β := fun b => by
      have : ∑ b', ∑ a, W a b' = Fintype.card β * ∑ a, W a b := by
        rw [sum_congr rfl fun b' _ => hW.col b' b, sum_const, card_univ, nsmul_eq_mul]
      rw [htot] at this
      field_simp; linarith
    funext b
    simp only [out, ← mul_sum, hcol]
    field_simp
  refine info_eq_of_kl_eq (by rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hα.ne'])
    fun a => ?_
  rw [hout, kl_uniform _ (hW1 a), hW.row a]

/-- The noisy typewriter on `ℤ/n`: `a ↦ a` or `a + 1`, each with probability `1/2`. -/
noncomputable def typewriter (n : ℕ) (a b : ZMod n) : ℝ :=
  (if b = a then 1 / 2 else 0) + (if b = a + 1 then 1 / 2 else 0)

theorem typewriter_sum {n : ℕ} [NeZero n] (a : ZMod n) : ∑ b, typewriter n a b = 1 := by
  simp only [typewriter, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]; norm_num

theorem typewriter_col {n : ℕ} [NeZero n] (b : ZMod n) : ∑ a, typewriter n a b = 1 := by
  simp only [typewriter, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [show (∑ a : ZMod n, if b = a + 1 then (1 / 2 : ℝ) else 0) =
      ∑ a : ZMod n, if a = b - 1 then (1 / 2 : ℝ) else 0 from
    sum_congr rfl fun a _ => by congr 1; exact propext ⟨fun h => by rw [h]; ring,
      fun h => by rw [h]; ring⟩]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]; norm_num

theorem typewriter_row {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : ZMod n) :
    H (typewriter n a) = log 2 := by
  have hne : a + 1 ≠ a := by
    intro h
    have : (1 : ZMod n) = 0 := by simpa using h
    have h1 := ZMod.val_one'' (n := n) (by omega)
    rw [this, ZMod.val_zero] at h1
    omega
  rw [H, ← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ (mem_erase.mpr ⟨hne, mem_univ _⟩)]
  have hz : ∀ b ∈ ((univ : Finset (ZMod n)).erase a).erase (a + 1),
      negMulLog (typewriter n a b) = 0 := fun b hb => by
      obtain ⟨h1, h2⟩ := (mem_erase.mp hb)
      have h2 := (mem_erase.mp h2).1
      simp [typewriter, h1, h2]
  rw [sum_eq_zero hz]
  simp only [typewriter, ↓reduceIte, hne, hne.symm, add_zero, zero_add, negMulLog,
    one_div, log_inv]
  ring

/-- **Capacity of the noisy typewriter**: `log n - log 2`, attained by the uniform input. -/
theorem typewriter_capacity {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    info (typewriter n) (fun _ => 1 / (n : ℝ)) = log n - log 2 := by
  have h := weaklySymmetric_capacity (W := typewriter n) (h := log 2)
    ⟨typewriter_row hn, fun b b' => by rw [typewriter_col, typewriter_col]⟩ typewriter_sum
  rwa [ZMod.card] at h

end DiscreteEntropy
