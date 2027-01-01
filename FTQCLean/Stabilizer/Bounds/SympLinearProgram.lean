/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Bounds.MacWilliams
import Mathlib.Basic.Real.Basic

/-!
# A Li–Xing bound for arbitrary binary check spaces

For a check space `U` we only need that the low-weight words of `Uᗮ`
belong to `U`. They need not exhaust the low-weight words of `U`. This
is useful for entanglement-assisted codes and below for puncturing
stabilizers. We keep the equality condition, and allow a rescaling by
the candidate ball volume `D` so the certificate can avoid divisions.

This is the binary symplectic version of the linear-programming argument
in `QCode.liXing`, with a possibly nonisotropic space and an additional
conclusion about equality.
-/

open Finset Module

namespace Symp

variable {ι : Type*} [Fintype ι]

/-- Count words of weight `j` in any binary symplectic subspace. -/
noncomputable def checkCount (U : Submodule F2 (Symp ι F2)) (j : ℕ) : ℕ :=
  {v : Symp ι F2 | v ∈ U ∧ weight v = j}.ncard

theorem checkCount_pos {U : Submodule F2 (Symp ι F2)} {v : Symp ι F2} (h : v ∈ U) :
    0 < checkCount U (weight v) :=
  (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, h, rfl⟩

/-- Dual transform for an arbitrary binary check space, in the orientation
needed when expanding a test function against its weight distribution. -/
theorem checkCount_dual (U : Submodule F2 (Symp ι F2)) (i : ℕ) :
    (2 : ℝ) ^ finrank F2 (dual U) * checkCount U i =
      ∑ j ∈ range (Fintype.card ι + 1),
        (checkCount (dual U) j : ℝ) * (krawtchouk 3 (Fintype.card ι) i j : ℝ) := by
  have h := StabCode.symp_macWilliams_int (dual U) i
  rw [dual_dual] at h
  have h' := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at h'
  exact h'

/-- **Li–Xing for a check space with arbitrary commutation relations.**
A feasible test proves a lower bound on the number of syndromes. At
equality, each check with a positive test coefficient has weight below
the distance and saturates the corresponding pointwise inequality. -/
theorem liXing (U : Submodule F2 (Symp ι F2)) {d : ℕ}
    (hd : ∀ v ∈ dual U, weight v < d → v ∈ U) (f F : ℕ → ℝ) (D : ℕ)
    (hf : ∀ i, 0 ≤ f i) (hf0 : 0 < f 0)
    (htrans : ∀ j ≤ Fintype.card ι, F j =
      ∑ i ∈ range (Fintype.card ι + 1), f i * (krawtchouk 3 (Fintype.card ι) i j : ℝ))
    (hhi : ∀ j ≤ Fintype.card ι, d ≤ j → F j ≤ 0)
    (hlo : ∀ j ≤ Fintype.card ι, j < d →
      D * F j ≤ (4 : ℝ) ^ Fintype.card ι * f j) :
    D ≤ 2 ^ finrank F2 U ∧
    (D = 2 ^ finrank F2 U → ∀ v ∈ U, 0 < f (weight v) →
      weight v < d ∧ D * F (weight v) = (4 : ℝ) ^ Fintype.card ι * f (weight v)) := by
  set n := Fintype.card ι
  let A := fun i => (checkCount U i : ℝ)
  let B := fun j => (checkCount (dual U) j : ℝ)
  let X := ∑ i ∈ range (n + 1), f i * A i
  have hX : 0 < X := by
    have hA : 0 < A 0 := by
      have h := checkCount_pos (U.zero_mem)
      rw [weight_zero] at h
      exact Nat.cast_pos.mpr h
    exact sum_pos' (fun i _ => mul_nonneg (hf i) (Nat.cast_nonneg _))
      ⟨0, mem_range.2 (Nat.succ_pos _), mul_pos hf0 hA⟩
  have hid : (2 : ℝ) ^ finrank F2 (dual U) * X =
      ∑ j ∈ range (n + 1), B j * F j := by
    calc (2 : ℝ) ^ finrank F2 (dual U) * X =
        ∑ i ∈ range (n + 1), f i * ((2 : ℝ) ^ finrank F2 (dual U) * A i) := by
          unfold X
          rw [mul_sum]
          exact sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = ∑ i ∈ range (n + 1), f i * ∑ j ∈ range (n + 1),
          B j * (krawtchouk 3 n i j : ℝ) := by
        exact sum_congr rfl fun i _ => congrArg (f i * ·) (checkCount_dual U i)
      _ = _ := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        rw [htrans j (by have := mem_range.mp hj; omega), mul_sum]
        exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have h4 : (4 : ℝ) ^ n = 2 ^ finrank F2 U * 2 ^ finrank F2 (dual U) := by
    rw [← pow_add, finrank_add_finrank_dual, pow_mul]
    norm_num [n]
  have hhi' : ∀ j ≤ n, d ≤ j → (D : ℝ) * (B j * F j) ≤ 0 :=
    fun j hj hjd => mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hhi j hj hjd))
  have hlow : ∀ j, j < d → B j ≤ A j := by
    intro j hj
    refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_)
    intro v hv
    exact ⟨hd v hv.1 (hv.2 ▸ hj), hv.2⟩
  have hle : ∀ j ∈ range (n + 1), (D : ℝ) * (B j * F j) ≤ 4 ^ n * (f j * A j) := by
    intro j hj
    have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
    rcases le_or_gt d j with hjd | hjd
    · exact (hhi' j hjn hjd).trans (mul_nonneg (by positivity)
        (mul_nonneg (hf j) (Nat.cast_nonneg _)))
    rw [mul_left_comm, mul_comm (f j), mul_left_comm ((4 : ℝ) ^ n)]
    exact mul_le_mul_of_nonneg_left (hlo j hjn hjd) (Nat.cast_nonneg _) |>.trans
      (mul_le_mul_of_nonneg_right (hlow j hjd) (mul_nonneg (by positivity) (hf j)))
  have hsum := sum_le_sum hle
  rw [← mul_sum, ← mul_sum, ← hid] at hsum
  constructor
  · rw [h4, mul_assoc] at hsum
    have hv := le_of_mul_le_mul_right hsum
      (mul_pos (by positivity) hX : 0 < (2 : ℝ) ^ finrank F2 (dual U) * X)
    exact_mod_cast hv
  intro heq v hv hfv
  let j := weight v
  have hj : j ≤ n := weight_le_card v
  have hpos : 0 < (4 : ℝ) ^ n * (f j * A j) :=
    mul_pos (by positivity) (mul_pos hfv (Nat.cast_pos.mpr (checkCount_pos hv)))
  have hjEq : (D : ℝ) * (B j * F j) = 4 ^ n * (f j * A j) := by
    by_contra h
    have hmem : j ∈ range (n + 1) := mem_range.mpr (by omega)
    have hlt := sum_lt_sum hle ⟨j, hmem, (hle j hmem).lt_of_ne h⟩
    rw [← mul_sum, ← mul_sum, ← hid, h4, heq, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] at hlt
    exact (lt_irrefl _) hlt
  have hjd : j < d := by
    by_contra! h
    exact hpos.not_ge (hjEq ▸ hhi' j hj h)
  refine ⟨hjd, (hlo j hj hjd).eq_of_not_lt ?_⟩
  intro hlt
  have hB : 0 < B j := by
    by_contra! hb
    have hb0 := le_antisymm hb (Nat.cast_nonneg _)
    rw [hb0, zero_mul, mul_zero] at hjEq
    exact hpos.ne hjEq
  have hh := (mul_lt_mul_of_pos_left hlt hB).trans_le
    (mul_le_mul_of_nonneg_right (hlow j hjd) (mul_nonneg (by positivity) (hf j)))
  rw [mul_left_comm, mul_left_comm (A j), mul_comm (A j)] at hh
  exact hh.ne hjEq

end Symp
