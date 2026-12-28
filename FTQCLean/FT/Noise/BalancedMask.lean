/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric masks for ambiguous readout records

A uniform subset of exactly half the time slots has the same law as its
complement. Its probability of covering a fixed nonempty `k`-subset is at
most `(5/4) q^k` for `q` just below a half. The constant is paid once per
nonempty group, not per readout. This is a counting lemma for a converse
under joint local stochastic noise. A uniform balanced mask by itself is
*not* local stochastic at a rate below a half.
-/

open Finset

namespace BalancedMask

variable {n m k : ℕ} {q : ℝ}

/-- A uniform draw from this finite type has exactly `n` selected out of
`2 n` slots. -/
abbrev Mask (n : ℕ) := ↥((univ : Finset (Fin (2 * n))).powersetCard n)

theorem size (a : Mask n) : a.val.card = n := (mem_powersetCard.mp a.property).2

def flip (a : Mask n) : Mask n :=
  ⟨a.valᶜ, mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_compl, Fintype.card_fin, size]
    omega⟩⟩

@[simp] theorem flip_flip (a : Mask n) : flip (flip a) = a := Subtype.ext (compl_compl _)

theorem card_mask : Fintype.card (Mask n) = (2 * n).choose n := by
  simp [Mask]

theorem card_pos (n : ℕ) : 0 < Fintype.card (Mask n) := by
  rw [card_mask]
  exact Nat.choose_pos (by omega)

/-- Number of masks covering prescribed slots. -/
private noncomputable def count (n k : ℕ) : ℝ := ((2 * n - k).choose (n - k) : ℝ)

private theorem nonneg (n k : ℕ) : 0 ≤ count n k := by unfold count; positivity

private theorem count_step (hk : k < n) :
    count n (k + 1) * (2 * (n : ℝ) - k) = count n k * (n - (k : ℝ)) := by
  have eq := Nat.choose_mul (n := 2 * n - k) (k := n - k) (s := 1) (by omega)
  rw [Nat.choose_one_right, Nat.choose_one_right, Nat.sub_sub, Nat.sub_sub] at eq
  unfold count
  rw [show 2 * (n : ℝ) = ↑(2 * n) by simp, ← Nat.cast_sub (by omega),
    ← Nat.cast_sub (by omega : k ≤ n)]
  exact_mod_cast (Nat.mul_comm _ _).trans eq.symm

private theorem count_step_le {r : ℝ} (hk : k < n)
    (hr : n - (k : ℝ) ≤ r * (2 * n - k)) :
    count n (k + 1) ≤ count n k * r := by
  have hkn : (k : ℝ) < n := by exact_mod_cast hk
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 2 * (n : ℝ) - k)
  rw [count_step hk, mul_assoc]
  exact mul_le_mul_of_nonneg_left hr (nonneg n k)

private theorem half_bound (hk : k ≤ n) :
    count n k ≤ count n 0 * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    refine (count_step_le (r := 1 / 2) hk ?_).trans
      (mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num))
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- The first `m` factors can cost at most `5/4` in total by Bernoulli's
inequality. Every subsequent conditional probability is already at most `q`. -/
private theorem count_bound (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hm : (1 / 2 - q) * m ≤ 1 / 10) (hn : 4 * n * (1 / 2 - q) ≤ m) (hk : k ≤ n) :
    count n k ≤ count n 0 * (5 / 4) * q ^ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases le_or_gt k m with h | h
    · have he : (1 / 2 - q) * k ≤ 1 / 10 :=
        le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by linarith)) hm
      have hb := one_add_mul_le_pow (a := 2 * q - 1) (by linarith) k
      rw [show 1 + (2 * q - 1) = 2 * q by ring, mul_pow] at hb
      have h' : (1 / 2 : ℝ) ^ k ≤ 5 / 4 * q ^ k := by
        rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
        nlinarith
      rw [mul_assoc]
      exact (half_bound hk).trans (mul_le_mul_of_nonneg_left h' (nonneg n 0))
    · obtain _ | k := k
      · omega
      have hmk : (m : ℝ) ≤ k := by exact_mod_cast (by omega : m ≤ k)
      rw [pow_succ, ← mul_assoc]
      refine (count_step_le (r := q) hk ?_).trans
        (mul_le_mul_of_nonneg_right (ih k (by omega) (by omega)) hq)
      nlinarith [mul_nonneg (sub_nonneg.mpr hq') (Nat.cast_nonneg (α := ℝ) k)]

theorem cover_le (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hm : (1 / 2 - q) * m ≤ 1 / 10) (hn : 4 * n * (1 / 2 - q) ≤ m)
    (R : Finset (Fin (2 * n))) :
    ((univ.filter fun a : Mask n => R ⊆ a.val).card : ℝ) ≤
      Fintype.card (Mask n) * (if R.Nonempty then 5 / 4 else 1) * q ^ R.card := by
  rcases R.eq_empty_or_nonempty with rfl | h
  · simp
  rw [ite_eq_left h]
  by_cases hk : R.card ≤ n
  · change (((univ.powersetCard n).attach.filter
      (fun a : Mask n => R ⊆ a.val)).card : ℝ) ≤ _
    rw [filter_attach (fun a => R ⊆ a), card_map, card_attach,
      card_filter_powersetCard_subset _ _ _ (subset_univ _) hk, card_univ, Fintype.card_fin,
      card_mask]
    simpa only [count, Nat.sub_zero] using count_bound hq hq' hm hn hk
  · have he : (univ.filter fun a : Mask n => R ⊆ a.val) = ∅ := by
      exact filter_eq_empty_iff.mpr fun a _ h' => hk ((card_le_card h').trans_eq (size a))
    rw [he, card_empty, Nat.cast_zero]
    positivity

/-- Independent masks at many sites. Only sites with a required bit cost
the constant factor. -/
theorem cover_pi_le {I : Type*} [Fintype I] [DecidableEq I] (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hm : (1 / 2 - q) * m ≤ 1 / 10) (hn : 4 * n * (1 / 2 - q) ≤ m)
    (R : I → Finset (Fin (2 * n))) :
    ((univ.filter fun a : I → Mask n => ∀ i, R i ⊆ (a i).val).card : ℝ) ≤
      Fintype.card (I → Mask n) * (5 / 4 : ℝ) ^ (univ.filter fun i => (R i).Nonempty).card *
        q ^ (∑ i, (R i).card) := by
  classical
  have eq : (univ.filter fun a : I → Mask n => ∀ i, R i ⊆ (a i).val) =
      Fintype.piFinset (fun i => univ.filter fun a : Mask n => R i ⊆ a.val) := by
    ext
    simp
  rw [eq, Fintype.card_piFinset, Nat.cast_prod]
  refine (prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
    (fun i _ => cover_le hq hq' hm hn (R i))).trans
    (le_of_eq ?_)
  rw [prod_mul_distrib, prod_mul_distrib, ← prod_filter, prod_const, prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow, prod_pow_eq_pow_sum]

end BalancedMask
