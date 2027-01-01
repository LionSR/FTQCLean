/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Graphs.GreedyColoring
import FTQCLean.ForMathlib.Probability.LocalEntropy

/-!
# Exponential moments from compatible colour classes

It suffices to control `a^(number of events)` on each compatible set
to control `2^⌊(total number of events)/(qD)⌋` on all coordinates, where
`D` bounds the closed conflict degree and `a^q ≥ 2`. There is no factor `D` in front.
Only a finite nonnegative measure is needed.
-/

open Finset Real

namespace Finset

private theorem pow_two_card_div {ι : Type*} {D q : ℕ} {a : ℝ}
    (ha : 1 ≤ a) (hq : 2 ≤ a ^ q) (c : ι → Fin D) (A : Finset ι) :
    (D : ℝ) * 2 ^ (A.card / (q * D)) ≤ ∑ i, a ^ #{j ∈ A | c j = i} := by
  let k := A.card / (q * D)
  let n (i : Fin D) := #{j ∈ A | c j = i}
  have he : A.card = ∑ i, n i := card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have hle : (D : ℝ) * ↑(q * k) ≤ ∑ i, (n i : ℝ) := by
    have ht : D * (q * k) ≤ ∑ i, n i := by
      rw [← he, ← Nat.mul_assoc, Nat.mul_comm D]
      exact Nat.mul_div_le _ _
    exact_mod_cast ht
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have h : (D : ℝ) * exp (↑(q * k) * log a) ≤ ∑ i, exp (n i * log a) := by
    have ht := mul_exp_le_sum_mul_exp univ (fun _ : Fin D => 1) (fun i => n i * log a)
      (fun _ _ => zero_le_one) (↑(q * k) * log a) (by
        simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          one_mul, ← mul_assoc, ← sum_mul] using mul_le_mul_of_nonneg_right hle (log_nonneg ha))
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul] using ht
  simp only [Real.exp_natCast_mul, exp_log ha'] at h
  refine le_trans ?_ h
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq _) (Nat.cast_nonneg _)

/-- Integral exponential moment bound via a greedy proper colouring. -/
theorem sum_pow_two_card_div_le {ι Ω : Type*} [Finite ι] [DecidableEq ι] [Fintype Ω]
    {D q : ℕ} {a : ℝ} (ha : 1 ≤ a) (hq : 2 ≤ a ^ q) (hd : 0 < D) (R : ι → ι → Prop)
    (hs : ∀ i j, R i j → R j i) (N : ι → Finset ι)
    (hi : ∀ i, i ∈ N i) (hn : ∀ i, (N i).card ≤ D) (hr : ∀ i j, j ∉ N i → R i j)
    (A : Ω → Finset ι) (μ : Ω → ℝ) (hμ : ∀ y, 0 ≤ μ y)
    {B : ℝ} (hb : ∀ S : Finset ι, (S : Set ι).Pairwise R →
      ∑ y, μ y * a ^ (A y ∩ S).card ≤ B) :
    ∑ y, μ y * 2 ^ ((A y).card / (q * D)) ≤ B := by
  classical
  let := Fintype.ofFinite ι
  obtain _ | m := D
  · omega
  have hD : 0 < (↑(m + 1) : ℝ) := by positivity
  have hdeg (i : ι) (_ : i ∈ univ) :
      #{j | j ≠ i ∧ ¬ R i j} ≤ m := by
    have hu : (univ.filter fun j => j ≠ i ∧ ¬ R i j) ⊆ (N i).erase i := by
      intro j hj
      obtain ⟨_, hj', hj''⟩ := mem_filter.mp hj
      exact mem_erase.mpr ⟨hj', by_contra fun h => hj'' (hr i j h)⟩
    refine (card_le_card hu).trans ?_
    rw [card_erase_of_mem (hi i)]
    have := hn i
    omega
  obtain ⟨c, hc⟩ := exists_coloring_of_card_filter_le univ (fun i j => ¬ R i j)
    (fun i j h => mt (hs j i) h) hdeg
  let S (i : Fin (m + 1)) := univ.filter fun j => c j = i
  have hS (i : Fin (m + 1)) : (S i : Set ι).Pairwise R := by
    intro j hj k hk hjk
    by_contra h
    exact hc j (mem_univ _) k (mem_univ _) hjk h
      ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm)
  refine (mul_le_mul_iff_right₀ hD).mp ?_
  rw [Finset.mul_sum]
  have he (y : Ω) (i : Fin (m + 1)) : A y ∩ S i = {j ∈ A y | c j = i} := by
    ext j
    simp [S]
  calc
    _ ≤ ∑ y, ∑ i, μ y * a ^ (A y ∩ S i).card := by
      refine sum_le_sum fun y _ => ?_
      simp only [he, ← Finset.mul_sum]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (pow_two_card_div ha hq c (A y)) (hμ y)
    _ ≤ ∑ _ : Fin (m + 1), B := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => hb _ (hS i)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Finset
