/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# An upper bound for the average of the `k`-fold divisor function

Let `dₖ(n) = #{(a₁, …, aₖ) : a₁ ⋯ aₖ = n}` (`Nat.finMulAntidiag`). Then for all `k` and `N`,

`∑_{n ≤ N} d_{k+1}(n) ≤ N (1 + log N)^k`.

## Proof

The sum counts tuples `(a, t) ∈ [1, N] × [1, N]ᵏ` with `a ∏ t ≤ N`. For fixed `t` there are at
most `N / ∏ t` choices of `a`, and `∑_{t ∈ [1, N]ᵏ} 1/∏ t = H_N^k ≤ (1 + log N)^k`.

## Main results

* `PiltzUpper.sum_dk_eq`: `∑_{n ≤ N} dₖ(n)` is the number of `k`-tuples with product `≤ N`.
* `PiltzUpper.card_tuples_succ_le`: the bound `N H_N^k`.
* `PiltzUpper.sum_dk_le`: `∑_{n ≤ N} d_{k+1}(n) ≤ N (1 + log N)^k`.
-/

open Finset Fintype

namespace PiltzUpper

/-- The `k`-fold divisor function: the number of ordered factorizations `n = a₁ ⋯ aₖ`. -/
def dk (k n : ℕ) : ℕ := #(Nat.finMulAntidiag k n)

/-- Tuples in `[1, N]ᵏ` with product at most `N`. -/
def tuples (k N : ℕ) : Finset (Fin k → ℕ) :=
  {f ∈ piFinset fun _ => Icc 1 N | ∏ i, f i ≤ N}

theorem sum_dk_eq (k N : ℕ) : ∑ n ∈ Icc 1 N, dk k n = #(tuples k N) := by
  unfold dk
  rw [← card_biUnion]
  · congr 1
    ext f
    simp only [mem_biUnion, mem_Icc, Nat.mem_finMulAntidiag, tuples, mem_filter, mem_piFinset]
    constructor
    · rintro ⟨n, ⟨h1, hN⟩, hf, hn⟩
      refine ⟨fun i => ⟨Nat.pos_of_ne_zero fun h0 => hn ?_, ?_⟩, hf ▸ hN⟩
      · rw [← hf]
        exact prod_eq_zero (mem_univ i) h0
      · exact (Nat.le_of_dvd (by omega) (hf ▸ dvd_prod_of_mem f (mem_univ i))).trans hN
    · rintro ⟨hf, hN⟩
      have h0 : ∏ i, f i ≠ 0 := prod_ne_zero_iff.2 fun i _ => by have := (hf i).1; omega
      exact ⟨_, ⟨Nat.pos_of_ne_zero h0, hN⟩, rfl, h0⟩
  · intro a _ b _ hab
    refine disjoint_left.2 fun f ha hb => hab ?_
    rw [Nat.mem_finMulAntidiag] at ha hb
    rw [← ha.1, ← hb.1]

theorem card_tuples_succ (k N : ℕ) :
    #(tuples (k + 1) N) =
      #{x ∈ Icc 1 N ×ˢ tuples k N | x.1 * ∏ i, x.2 i ≤ N} := by
  have h : (tuples (k + 1) N).map (Fin.consEquiv fun _ => ℕ).symm.toEmbedding =
      {x ∈ Icc 1 N ×ˢ tuples k N | x.1 * ∏ i, x.2 i ≤ N} := by
    ext ⟨a, t⟩
    simp only [tuples, mem_map, mem_filter, mem_piFinset, mem_product, Equiv.coe_toEmbedding]
    simp only [Equiv.symm_apply_eq, exists_eq_right, Fin.forall_fin_succ, Fin.prod_univ_succ,
      Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    constructor
    · rintro ⟨⟨ha, ht⟩, hN⟩
      exact ⟨⟨ha, ht, le_trans (Nat.le_mul_of_pos_left _ (mem_Icc.1 ha).1) hN⟩, hN⟩
    · rintro ⟨⟨ha, ht, -⟩, hN⟩
      exact ⟨⟨ha, ht⟩, hN⟩
  rw [← h, card_map]

theorem card_mul_le (N m : ℕ) (hm : 0 < m) : #{a ∈ Icc 1 N | a * m ≤ N} ≤ N / m := by
  calc #{a ∈ Icc 1 N | a * m ≤ N} ≤ #(Icc 1 (N / m)) := by
        refine card_le_card fun a ha => ?_
        simp only [mem_filter, mem_Icc] at ha ⊢
        exact ⟨ha.1.1, (Nat.le_div_iff_mul_le hm).2 ha.2⟩
    _ = N / m := by simp

theorem prod_pos_of_mem {k N : ℕ} {t : Fin k → ℕ} (ht : t ∈ piFinset fun _ => Icc 1 N) :
    0 < ∏ i, t i :=
  prod_pos fun i _ => (mem_Icc.1 (mem_piFinset.1 ht i)).1

theorem card_tuples_succ_le (k N : ℕ) :
    (#(tuples (k + 1) N) : ℝ) ≤ N * (∑ a ∈ Icc 1 N, (a : ℝ)⁻¹) ^ k := by
  rw [card_tuples_succ, card_filter, sum_product_right]
  push_cast
  have hT : tuples k N ⊆ piFinset fun _ => Icc 1 N := filter_subset _ _
  calc ∑ t ∈ tuples k N, ∑ a ∈ Icc 1 N, (if a * ∏ i, t i ≤ N then 1 else 0 : ℝ)
      ≤ ∑ t ∈ tuples k N, (N : ℝ) * ∏ i, (t i : ℝ)⁻¹ := by
        refine sum_le_sum fun t ht => ?_
        have hm := prod_pos_of_mem (hT ht)
        have h1 : ∑ a ∈ Icc 1 N, (if a * ∏ i, t i ≤ N then 1 else 0 : ℝ) =
            (#{a ∈ Icc 1 N | a * ∏ i, t i ≤ N} : ℝ) := by
          rw [card_filter]
          push_cast
          simp
        rw [h1, prod_inv_distrib, ← div_eq_mul_inv]
        calc (#{a ∈ Icc 1 N | a * ∏ i, t i ≤ N} : ℝ) ≤ ((N / ∏ i, t i : ℕ) : ℝ) := by
              exact_mod_cast card_mul_le N _ hm
          _ ≤ (N : ℝ) / ((∏ i, t i : ℕ) : ℝ) := Nat.cast_div_le
          _ = (N : ℝ) / ∏ i, (t i : ℝ) := by push_cast; rfl
    _ ≤ ∑ t ∈ piFinset fun _ => Icc 1 N, (N : ℝ) * ∏ i, (t i : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hT fun t _ _ => by positivity
    _ = N * (∑ a ∈ Icc 1 N, (a : ℝ)⁻¹) ^ k := by
        rw [← mul_sum, ← prod_univ_sum (fun _ => Icc 1 N) fun _ a => (a : ℝ)⁻¹, prod_const,
          card_univ, Fintype.card_fin]

/-- **Average order of `dₖ` (upper bound)**: `∑_{n ≤ N} d_{k+1}(n) ≤ N (1 + log N)^k`. -/
theorem sum_dk_le (k N : ℕ) :
    ∑ n ∈ Icc 1 N, (dk (k + 1) n : ℝ) ≤ N * (1 + Real.log N) ^ k := by
  have h := card_tuples_succ_le k N
  rw [← sum_dk_eq] at h
  push_cast at h
  refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k)
    (Nat.cast_nonneg _))
  have := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at this
  push_cast at this
  exact this

end PiltzUpper
