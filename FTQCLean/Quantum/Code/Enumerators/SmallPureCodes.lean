/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.LinearProgramming

/-!
# The weight enumerators of `((5, 2, 3))` and `((4, 4, 2))` qubit codes

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 8.2.2, p. 134, states that the five-qubit code is unique up to single-qubit unitaries.
The first step of the proof of that statement for general (not necessarily stabilizer) codes is
the linear program of Section 7.4: the quantum MacWilliams identity (Theorem 7.8) with
`A_j = B_j` below the distance and `A_j ≥ 0` (Theorem 7.7) determines the weight enumerator of
every `((5, 2, 3))` code, `A(x) = 1 + 15 x⁴`, and of every `((4, 4, 2))` code,
`A(x) = 1 + 3 x⁴`. In particular both kinds of codes are pure: no Pauli operator of positive
weight below the distance has a nonzero matrix element between code words.

## Main statements

* `QCode.IsPure.star_dotProduct_sigma_mulVec`: purity as the vanishing of matrix elements.
* `QCode.weightCoeff_eq_of_hasParams_five_two_three`, `QCode.isPure_of_hasParams_five_two_three`.
* `QCode.weightCoeff_eq_of_hasParams_four_four_two`, `QCode.isPure_of_hasParams_four_four_two`.
-/

open Matrix Finset Module

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- A Pauli coefficient `tr (σ_v Π)` of the projector vanishes when the coefficient `A_j` of
the weight enumerator at `j = wt v` does. -/
theorem trace_sigma_mul_projMatrix_eq_zero_of_weightCoeff {v : Symp ι F2}
    (h : Q.weightCoeff (Symp.weight v) = 0) : (Pauli.sigma v * Q.projMatrix).trace = 0 := by
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · rw [Submodule.projMatrix_bot, Matrix.mul_zero, Matrix.trace_zero]
  · by_contra hne
    exact (Q.weightCoeff_pos_of_trace_ne_zero hQ hne).ne' h

variable {Q} in
/-- In a code that is pure to distance `d`, a Pauli operator of positive weight below `d`
takes code words to vectors orthogonal to the code: `Π σ_v φ = 0`. -/
theorem IsPure.projMatrix_mulVec_sigma_mulVec {d : ℕ} (h : Q.IsPure d) {v : Symp ι F2}
    (hv0 : 0 < Symp.weight v) (hv : Symp.weight v < d) {φ : (ι → F2) → ℂ} (hφ : φ ∈ Q) :
    Q.projMatrix *ᵥ (Pauli.sigma v *ᵥ φ) = 0 := by
  have h0 := (Q.isPure_iff_projMatrix_mul_sigma_mul_projMatrix.1 h) v hv0 hv
  have h1 : Q.projMatrix *ᵥ (Pauli.sigma v *ᵥ (Q.projMatrix *ᵥ φ)) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
  rwa [Q.projMatrix_mulVec_of_mem hφ] at h1

variable {Q} in
/-- In a code that is pure to distance `d`, a Pauli operator of positive weight below `d` has
no matrix element between code words: `⟨ψ, σ_v φ⟩ = 0`. -/
theorem IsPure.star_dotProduct_sigma_mulVec {d : ℕ} (h : Q.IsPure d) {v : Symp ι F2}
    (hv0 : 0 < Symp.weight v) (hv : Symp.weight v < d) {ψ φ : (ι → F2) → ℂ} (hψ : ψ ∈ Q)
    (hφ : φ ∈ Q) : star ψ ⬝ᵥ (Pauli.sigma v *ᵥ φ) = 0 := by
  rw [← Q.star_dotProduct_projMatrix_mulVec hψ, h.projMatrix_mulVec_sigma_mulVec hv0 hv hφ,
    dotProduct_zero]

/-- The quaternary Krawtchouk polynomials `K_0`, `K_1`, `K_2` for `n = 5`. -/
private theorem krawtchouk_five :
    (krawtchouk 3 5 0 0 = 1 ∧ krawtchouk 3 5 0 1 = 1 ∧ krawtchouk 3 5 0 2 = 1 ∧
      krawtchouk 3 5 0 3 = 1 ∧ krawtchouk 3 5 0 4 = 1 ∧ krawtchouk 3 5 0 5 = 1) ∧
    (krawtchouk 3 5 1 0 = 15 ∧ krawtchouk 3 5 1 1 = 11 ∧ krawtchouk 3 5 1 2 = 7 ∧
      krawtchouk 3 5 1 3 = 3 ∧ krawtchouk 3 5 1 4 = -1 ∧ krawtchouk 3 5 1 5 = -5) ∧
    (krawtchouk 3 5 2 0 = 90 ∧ krawtchouk 3 5 2 1 = 42 ∧ krawtchouk 3 5 2 2 = 10 ∧
      krawtchouk 3 5 2 3 = -6 ∧ krawtchouk 3 5 2 4 = -6 ∧ krawtchouk 3 5 2 5 = 10) := by
  decide

/-- The quaternary Krawtchouk polynomials `K_0`, `K_1` for `n = 4`. -/
private theorem krawtchouk_four :
    (krawtchouk 3 4 0 0 = 1 ∧ krawtchouk 3 4 0 1 = 1 ∧ krawtchouk 3 4 0 2 = 1 ∧
      krawtchouk 3 4 0 3 = 1 ∧ krawtchouk 3 4 0 4 = 1) ∧
    (krawtchouk 3 4 1 0 = 12 ∧ krawtchouk 3 4 1 1 = 8 ∧ krawtchouk 3 4 1 2 = 4 ∧
      krawtchouk 3 4 1 3 = 0 ∧ krawtchouk 3 4 1 4 = -4) := by
  decide

/-- **The weight enumerator of a `((5, 2, 3))` code is `A(x) = 1 + 15 x⁴`** (the linear program
of Gottesman, Section 7.4, for the parameters of the five-qubit code of Section 8.2.2): the
MacWilliams identities for `B_0`, `B_1`, `B_2` with `A_1 = B_1`, `A_2 = B_2` and `A_j ≥ 0`
leave one solution. -/
theorem weightCoeff_eq_of_hasParams_five_two_three (hn : Fintype.card ι = 5)
    (h : HasParams (X := fun _ : ι => F2) Q 2 3) :
    Q.weightCoeff 1 = 0 ∧ Q.weightCoeff 2 = 0 ∧ Q.weightCoeff 3 = 0 ∧ Q.weightCoeff 4 = 15 ∧
      Q.weightCoeff 5 = 0 := by
  have hQ : Q ≠ ⊥ := by
    rintro rfl
    have := h.finrank_eq
    rw [finrank_bot] at this
    omega
  obtain ⟨⟨k00, k01, k02, k03, k04, k05⟩, ⟨k10, k11, k12, k13, k14, k15⟩,
    ⟨k20, k21, k22, k23, k24, k25⟩⟩ := krawtchouk_five
  have hK' : (finrank ℂ Q : ℝ) = 2 := by exact_mod_cast h.finrank_eq
  have hm := fun j => Q.macWilliams j
  simp only [hn, hK', sum_range_succ, sum_range_zero, zero_add] at hm
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  simp only [k00, k01, k02, k03, k04, k05, k10, k11, k12, k13, k14, k15, k20, k21, k22, k23,
    k24, k25] at h0 h1 h2
  push_cast at h0 h1 h2
  have hA0 := Q.weightCoeff_zero hQ
  have hB0 := Q.dualWeightCoeff_zero hQ
  have hB1 : Q.weightCoeff 1 = Q.dualWeightCoeff 1 := h.distGE.weightCoeff_eq (by norm_num)
  have hB2 : Q.weightCoeff 2 = Q.dualWeightCoeff 2 := h.distGE.weightCoeff_eq (by norm_num)
  have hA1 := Q.weightCoeff_nonneg 1
  have hA2 := Q.weightCoeff_nonneg 2
  have hA3 := Q.weightCoeff_nonneg 3
  have hA5 := Q.weightCoeff_nonneg 5
  have hA1' : Q.weightCoeff 1 = 0 := by linarith
  have hA5' : Q.weightCoeff 5 = 0 := by linarith
  have hA2' : Q.weightCoeff 2 = 0 := by linarith
  have hA3' : Q.weightCoeff 3 = 0 := by linarith
  exact ⟨hA1', hA2', hA3', by linarith, hA5'⟩

/-- **A `((5, 2, 3))` code is pure**: `Π E Π = 0` for every Pauli operator `E` of weight one
or two (`QCode.isPure_iff_projMatrix_mul_sigma_mul_projMatrix`). -/
theorem isPure_of_hasParams_five_two_three (hn : Fintype.card ι = 5)
    (h : HasParams (X := fun _ : ι => F2) Q 2 3) : Q.IsPure 3 := by
  obtain ⟨h1, h2, -⟩ := Q.weightCoeff_eq_of_hasParams_five_two_three hn h
  refine Q.isPure_iff_dualWeightCoeff.2 fun j hj hj3 => ?_
  have hB : Q.weightCoeff j = Q.dualWeightCoeff j := h.distGE.weightCoeff_eq hj3
  obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
  · rw [← hB, h1]
  · rw [← hB, h2]

/-- **The weight enumerator of a `((4, 4, 2))` code is `A(x) = 1 + 3 x⁴`**: the MacWilliams
identities for `B_0` and `B_1` with `A_1 = B_1` and `A_j ≥ 0` leave one solution. -/
theorem weightCoeff_eq_of_hasParams_four_four_two (hn : Fintype.card ι = 4)
    (h : HasParams (X := fun _ : ι => F2) Q 4 2) :
    Q.weightCoeff 1 = 0 ∧ Q.weightCoeff 2 = 0 ∧ Q.weightCoeff 3 = 0 ∧ Q.weightCoeff 4 = 3 := by
  have hQ : Q ≠ ⊥ := by
    rintro rfl
    have := h.finrank_eq
    rw [finrank_bot] at this
    omega
  obtain ⟨⟨k00, k01, k02, k03, k04⟩, ⟨k10, k11, k12, k13, k14⟩⟩ := krawtchouk_four
  have hK' : (finrank ℂ Q : ℝ) = 4 := by exact_mod_cast h.finrank_eq
  have hm := fun j => Q.macWilliams j
  simp only [hn, hK', sum_range_succ, sum_range_zero, zero_add] at hm
  have h0 := hm 0
  have h1 := hm 1
  simp only [k00, k01, k02, k03, k04, k10, k11, k12, k13, k14] at h0 h1
  push_cast at h0 h1
  have hA0 := Q.weightCoeff_zero hQ
  have hB0 := Q.dualWeightCoeff_zero hQ
  have hB1 : Q.weightCoeff 1 = Q.dualWeightCoeff 1 := h.distGE.weightCoeff_eq (by norm_num)
  have hA1 := Q.weightCoeff_nonneg 1
  have hA2 := Q.weightCoeff_nonneg 2
  have hA3 := Q.weightCoeff_nonneg 3
  have hA1' : Q.weightCoeff 1 = 0 := by linarith
  have hA2' : Q.weightCoeff 2 = 0 := by linarith
  have hA3' : Q.weightCoeff 3 = 0 := by linarith
  exact ⟨hA1', hA2', hA3', by linarith⟩

/-- **A `((4, 4, 2))` code is pure**: `Π E Π = 0` for every Pauli operator `E` of weight one
(`QCode.isPure_iff_projMatrix_mul_sigma_mul_projMatrix`). -/
theorem isPure_of_hasParams_four_four_two (hn : Fintype.card ι = 4)
    (h : HasParams (X := fun _ : ι => F2) Q 4 2) : Q.IsPure 2 := by
  obtain ⟨h1, -⟩ := Q.weightCoeff_eq_of_hasParams_four_four_two hn h
  refine Q.isPure_iff_dualWeightCoeff.2 fun j hj hj2 => ?_
  have hB : Q.weightCoeff j = Q.dualWeightCoeff j := h.distGE.weightCoeff_eq hj2
  obtain rfl : j = 1 := by omega
  rw [← hB, h1]

end QCode
