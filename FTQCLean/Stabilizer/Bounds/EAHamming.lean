/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.HammingKernel
import FTQCLean.Stabilizer.CodeFamilies.EAQECC
import FTQCLean.Stabilizer.Bounds.SympLinearProgram

/-!
# Sphere packing with noncommuting binary checks

Extend the binary Hamming estimate in the range `n ≥ 6t − 1` to
arbitrary symplectic check spaces, including degenerate
entanglement-assisted codes. A separate equality test shows that at
radii one and two all nonzero checks of a perfect code are roots of the
Lloyd polynomial. No lower bound on the number of logical qubits is used.
-/

open Finset Module

namespace QCode

/-- Krawtchouk transform of the squared Lloyd polynomial. -/
noncomputable def lloydTransform (t n j : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), lloyd t n i ^ 2 * (krawtchouk 3 n i j : ℝ)

theorem lloydTransform_eq_zero {t n j : ℕ} (hj : j ≤ n) (h : 2 * t < j) :
    lloydTransform t n j = 0 := by
  have hh := exists_lloyd_transform (ι := Fin n) t j (by simpa using hj)
  rw [Fintype.card_fin] at hh
  obtain ⟨c, hc, hc0, -⟩ := hh
  rw [lloydTransform, hc, hc0 h, Nat.cast_zero, mul_zero]

/-- The pointwise bound with strictness for positive weights at
radii one and two. At `(n,t,j) = (5,1,2)` the upper estimate `B` for
the intersection size does not give strictness, so we use the actual
transform. -/
theorem volume_mul_lloydTransform {t n j : ℕ} (ht : 1 ≤ t) (hn : 6 * t ≤ n + 1)
    (hj : j ≤ 2 * t) :
    (volume t n : ℝ) * lloydTransform t n j ≤ 4 ^ n * lloyd t n j ^ 2 ∧
    (t ≤ 2 → 0 < j →
      (volume t n : ℝ) * lloydTransform t n j < 4 ^ n * lloyd t n j ^ 2) := by
  have hh := exists_lloyd_transform (ι := Fin n) t j (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hh
  obtain ⟨c, hc, _, hc0, hcB⟩ := hh
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · refine ⟨?_, by omega⟩
    rw [lloydTransform, hc, hc0 rfl, lloyd_zero, mul_left_comm, sq]
  have hB := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr (hcB hj0)) (Nat.cast_nonneg (volume t n))
  constructor
  · rw [lloydTransform, hc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hB.trans (lloyd_poly_all t n j ht hn hj0 hj)) (by positivity)
  intro ht2 _
  by_cases h5 : n = 5
  · subst n
    obtain rfl : t = 1 := by omega
    interval_cases j <;> norm_num [volume, lloydTransform, lloyd, krawtchouk,
      sum_range_succ, Nat.choose]
  rw [lloydTransform, hc, mul_left_comm]
  refine mul_lt_mul_of_pos_left (hB.trans_lt ?_) (by positivity)
  rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    exact lloyd_poly_three_lt j hj0 hj m
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    exact lloyd_poly_five_lt j hj0 hj m

end QCode

namespace Symp

open QCode

variable {ι : Type*} [Fintype ι] {t : ℕ} {U : Submodule F2 (Symp ι F2)}

/-- **Binary check-space packing bound**, with the Lloyd root condition
at equality for `t ≤ 2`. A new consequence of the qubit Lloyd
inequalities and the MacWilliams identity. -/
theorem hamming_and_perfect (ht : 1 ≤ t) (hn : 6 * t ≤ Fintype.card ι + 1)
    (hd : ∀ v ∈ dual U, weight v < 2 * t + 1 → v ∈ U) :
    volume t (Fintype.card ι) ≤ 2 ^ finrank F2 U ∧
    (volume t (Fintype.card ι) = 2 ^ finrank F2 U → t ≤ 2 →
      ∀ v ∈ U, v ≠ 0 → lloyd t (Fintype.card ι) (weight v) = 0) := by
  set n := Fintype.card ι
  have h := liXing U hd (fun j => lloyd t n j ^ 2) (lloydTransform t n) (volume t n)
    (fun i => sq_nonneg _)
    (by rw [lloyd_zero]; exact pow_pos (Nat.cast_pos.mpr (volume_pos _ _)) _)
    (fun _ _ => rfl) (fun _ hj hhi => (lloydTransform_eq_zero hj hhi).le)
    (fun _ _ hj => (volume_mul_lloydTransform ht hn (Nat.le_of_lt_succ hj)).1)
  refine ⟨h.1, ?_⟩
  intro he ht2 v hv hv0
  by_contra h0
  obtain ⟨hw, heq⟩ := h.2 he v hv (sq_pos_of_ne_zero h0)
  have hpos : 0 < weight v := Nat.pos_of_ne_zero (mt weight_eq_zero.mp hv0)
  exact (volume_mul_lloydTransform ht hn (Nat.le_of_lt_succ hw)).2 ht2 hpos |>.ne <| heq

/-- Arbitrary check spaces including degenerate and nonisotropic spaces.
Radius zero is included. -/
theorem hamming_bound_binary (hn : 6 * t ≤ Fintype.card ι + 1)
    (hd : ∀ v ∈ dual U, weight v < 2 * t + 1 → v ∈ U) :
    volume t (Fintype.card ι) ≤ 2 ^ finrank F2 U := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simpa [volume] using Nat.one_le_pow (finrank F2 U) 2 (by decide)
  exact (hamming_and_perfect ht hn hd).1

end Symp

namespace EAQECC

variable {ι : Type*} [Fintype ι] {t : ℕ} {C : EAQECC ι}

/-- **Entanglement-assisted quantum Hamming bound**, valid also for
degenerate binary EA codes at every length `n ≥ 6t − 1`.
The right-hand side counts checks on Alice plus Bob's ebits. -/
theorem hamming_bound_of_six_mul_sub_one_le (hd : C.DistGE (2 * t + 1))
    (hn : 6 * t ≤ Fintype.card ι + 1) :
    2 ^ C.numLogical * QCode.volume t (Fintype.card ι) ≤ 2 ^ (Fintype.card ι + C.ebits) := by
  rw [← C.numLogical_add_finrank, pow_add]
  exact Nat.mul_le_mul_left _ (Symp.hamming_bound_binary hn (distGE_iff_mem_V.mp hd))

end EAQECC
