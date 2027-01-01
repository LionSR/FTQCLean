/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.CheckEntropy
import FTQCLean.Stabilizer.Bounds.DegenerateHamming
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Sqrt

/-!
# How much work must a subset of generators do?

At check count within a constant of the Hamming lower bound,
every subset of `u` basis rows meets at least `3nu/4 - O(n√u)`
sites counted with multiplicity. The subset can depend on a
circuit, for example the rows with few dedicated controls.
The estimates include degenerate codes.
-/

open Finset Real

namespace Symp.Checks

variable {k r v : ℕ} {g : Fin r → Symp (Fin k) F2}

/-- A small entropy deficit limits the total weight saving on *any*
selected set of rows, not only on the whole generating family. -/
theorem Separate.subset_cost (hg : Separate g) (hr : 2 ^ r ≤ 2 ^ 9 * (3 * k + 1))
    (U : Finset (Fin r)) (hv : 13 * #U ≤ v ^ 2) :
    (3 * k + 1) * #U ≤ 4 * ∑ j ∈ U, Symp.weight (g j) + (3 * k + 1) * v := by
  let A : ℝ := 3 * (k : ℝ) + 1
  let f := fun j => A - 4 * Symp.weight (g j)
  have hA : 0 < A := by unfold A; positivity
  have hh : 2 * (r * log 2 - log A) ≤ 13 := by
    have h : (2 : ℝ) ^ r ≤ 2 ^ 9 * A := by unfold A; exact_mod_cast hr
    have hl := log_le_log (by positivity) h
    rw [log_mul (by positivity) hA.ne', log_pow, log_pow] at hl
    norm_num at hl
    linarith [log_two_lt_d9]
  have hs : ∑ j, f j ^ 2 ≤ 13 * A ^ 2 := by
    have h := hg.deviation_sq
    rw [Fintype.card_fin, Fintype.card_fin] at h
    refine h.trans ?_
    change 2 * A ^ 2 * (r * log 2 - log A) ≤ _
    linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg A)]
  have hsub : ∑ j ∈ U, f j ^ 2 ≤ 13 * A ^ 2 :=
    (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans hs
  have hv' : (13 : ℝ) * #U ≤ (v : ℝ) ^ 2 := by exact_mod_cast hv
  have hw : (∑ j ∈ U, f j) ^ 2 ≤ (A * v) ^ 2 := by
    have ht := sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) f
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at ht
    refine ht.trans ?_
    linarith [mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg #U),
      mul_le_mul_of_nonneg_right hv' (sq_nonneg A)]
  have ht := le_sqrt_of_sq_le hw
  rw [sqrt_sq (by positivity)] at ht
  unfold f at ht
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at ht
  have he : A * #U ≤ 4 * ∑ j ∈ U, (Symp.weight (g j) : ℝ) + A * v := by linarith
  unfold A at he
  exact_mod_cast he

end Symp.Checks

namespace StabCode

variable {s n v : ℕ} {S : StabCode (Fin n)} {M : Fin S.rank → Pauli (Fin n)}

/-- The Hamming rank is pinned within eight integers in the
interval used for the low-load construction. -/
theorem packed_rank (hd : S.DistGE 3) (hk : n - (2 * s + 6) ≤ S.numLogical)
    (hs : 16 ≤ s) (hn : 16 * s ^ 2 + 24 * s ≤ n) (hn' : 4 ^ s ≤ 16 * n) :
    2 * s ≤ S.rank + 2 ∧ S.rank ≤ 2 * s + 6 := by
  have he := S.rank_add_numLogical
  rw [Fintype.card_fin] at he
  refine ⟨?_, by omega⟩
  have hh := hamming_bound_rank (S := S) (t := 1) (by omega) hd
  by_contra! h
  have hu : 2 ^ (S.rank + 3) ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) h
  rw [pow_add, pow_mul] at hu
  norm_num at hu
  simp [QCode.volume, sum_range_succ] at hh
  omega

/-- **A lower bound for every subfamily of an arbitrary basis.**
The restriction to free sites costs at most `n` in the displayed
normalization. -/
theorem IsBasis.partial_cost (hM : S.IsBasis M) (hd : S.DistGE 3)
    (hk : n - (2 * s + 6) ≤ S.numLogical)
    (hs : 16 ≤ s) (hn : 16 * s ^ 2 + 24 * s ≤ n) (hn' : 4 ^ s ≤ 16 * n)
    (U : Finset (Fin S.rank)) (hv : 13 * #U ≤ v ^ 2) :
    3 * n * #U ≤ 4 * ∑ j ∈ U, (M j).weight + (3 * v + 1) * n := by
  have ⟨hr, hr'⟩ := packed_rank hd hk hs hn hn'
  have he := S.rank_add_numLogical
  rw [Fintype.card_fin] at he
  have hh : 2 ^ S.rank ≤ 2 ^ 9 * (3 * S.numLogical + 1) := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) hr').trans ?_
    rw [pow_add, pow_mul]
    norm_num
    omega
  obtain ⟨g, hw, hg⟩ := hM.isGeneratedBy.exists_restricted_checks hd
  have h₁ := (Symp.Checks.separate_iff.mpr hg).subset_cost hh U hv
  have h₂ := sum_le_sum (s := U) fun j _ => hw j
  have hu : #U ≤ S.rank := (card_le_univ U).trans_eq (Fintype.card_fin _)
  have hc : 3 * S.rank * #U ≤ n := by
    have h : 3 * S.rank * #U ≤ 3 * (2 * s + 6) * (2 * s + 6) := by gcongr; omega
    nlinarith
  have h₃ := Nat.mul_le_mul_right v (show 3 * S.numLogical + 1 ≤ 3 * n by omega)
  have h₄ := congrArg (· * #U) he
  linarith

/-- All basis rows together. -/
theorem IsBasis.packed_cost (hM : S.IsBasis M) (hd : S.DistGE 3)
    (hk : n - (2 * s + 6) ≤ S.numLogical)
    (hs : 16 ≤ s) (hn : 16 * s ^ 2 + 24 * s ≤ n) (hn' : 4 ^ s ≤ 16 * n) :
    3 * s * n ≤ 2 * ∑ j, (M j).weight + (9 * s.sqrt + 8) * n := by
  have ⟨hr, hr'⟩ := packed_rank hd hk hs hn hn'
  have hv : 13 * #(univ : Finset (Fin S.rank)) ≤ (6 * s.sqrt + 3) ^ 2 := by
    rw [card_univ, Fintype.card_fin]
    have h : 4 ≤ s.sqrt := Nat.le_sqrt'.mpr hs
    nlinarith [Nat.sqrt_le_add s]
  have hh := hM.partial_cost hd hk hs hn hn' _ hv
  rw [card_univ, Fintype.card_fin] at hh
  linarith [Nat.mul_le_mul_right n hr]

end StabCode
