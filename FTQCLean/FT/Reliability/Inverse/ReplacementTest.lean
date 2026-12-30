/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Inverse.InverseBlocks

/-!
# Detecting replacement of an unknown qubit

The reference may include all the other input qubits. After a change
of basis on this reference the test annihilates the Bell projection.
Its mean is twice the total Pauli error probability. Replacing the
output qubit by a tracial state gives mean at least one, regardless
of the state left on the reference.
-/

open Matrix Reliability.Inverse
open scoped MatrixOrder ComplexOrder Kronecker

namespace Reliability.ReplacementTest

noncomputable section

variable {B : Type} [Fintype B] [DecidableEq B]

/-- Bell projection with identity on the spectator. -/
def bell (B : Type) [DecidableEq B] : Joint (Q × B) :=
  Matrix.of fun i j ↦
    if i.1 = i.2.1 ∧ j.1 = j.2.1 ∧ i.2.2 = j.2.2 then 1 / 2 else 0

omit [Fintype B] in
theorem bell_self : (bell B).IsHermitian := by
  ext ⟨i, j, b⟩ ⟨k, l, c⟩
  simp [bell, and_comm, and_left_comm, show c = b ↔ b = c from eq_comm, apply_ite]

theorem bell_mul : bell B * bell B = bell B := by
  ext ⟨i, j, b⟩ ⟨k, l, c⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Q, Fin.sum_univ_two]
  by_cases hi : i = j <;> by_cases hk : k = l <;>
    simp [bell, hi, hk, ite_mul, mul_ite]
  split <;> norm_num

omit [Fintype B] in
theorem bell_trace : (bell B).partialTraceLeft =
    (1 / 2 : ℂ) • (1 : Matrix (Q × B) (Q × B) ℂ) := by
  ext ⟨i, b⟩ ⟨k, c⟩
  fin_cases i <;> fin_cases k <;>
    simp [bell, partialTraceLeft_apply, Q, Fin.sum_univ_two, Matrix.one_apply]

omit [DecidableEq B] in
private theorem left (A : Matrix B B ℂ) (X : Joint B) :
    (firstId A * X).partialTraceLeft = A * X.partialTraceLeft := by
  ext i j
  simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    firstId, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  simp [mul_add, Finset.sum_comm]

omit [DecidableEq B] in
private theorem right (A : Matrix B B ℂ) (X : Joint B) :
    (X * firstId A).partialTraceLeft = X.partialTraceLeft * A := by
  ext i j
  simp [partialTraceLeft_apply, firstId, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, add_mul, Finset.sum_comm]

omit [DecidableEq B] [Fintype B] in
private theorem marg_sub (X Y : Joint B) :
    (X - Y).partialTraceLeft = X.partialTraceLeft - Y.partialTraceLeft := by
  ext i j
  simp [partialTraceLeft_apply, Finset.sum_sub_distrib]

private theorem corner (M : Joint B) (hm : M.IsHermitian)
    (ht : M.partialTraceLeft = (1 / 2 : ℂ) • (1 : Matrix B B ℂ))
    (X : Matrix B B ℂ) (hx : X.PosSemidef) :
    X ≤ ((1 - M) * firstId X * (1 - M)).partialTraceLeft := by
  have hp : (firstId X).PosSemidef := PosSemidef.one.kronecker hx
  have he := (hp.conjTranspose_mul_mul_same M).partialTraceLeft.nonneg
  rw [hm.eq] at he
  have h₁ : (firstId X).partialTraceLeft = (2 : ℂ) • X := by
    rw [firstId, partialTraceLeft_kronecker, trace_one]
    norm_num [Q]
  have h₂ : ((1 - M) * firstId X * (1 - M)).partialTraceLeft =
      X + (M * firstId X * M).partialTraceLeft := by
    rw [sub_mul, one_mul, mul_sub, mul_one, sub_mul]
    simp only [marg_sub, h₁, right, left, ht, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [h₂]
  exact le_add_of_nonneg_right he

/-- Half the observable of the replacement test. A is the filter on
the purifying reference and B' its inverse. -/
def halfCost (M : Joint B) (A B' : Matrix B B ℂ) : Joint B :=
  (firstId B')ᴴ * ((1 - M) * firstId (Aᴴ * A) * (1 - M)) * firstId B'

/-- The state after applying the qubit depolarizing channel, with u
the total probability of a nonidentity Pauli. -/
def output (M : Joint B) (A : Matrix B B ℂ) (u : ℂ) : Joint B :=
  firstId A * ((2 * (1 - 4 * u / 3)) • M + (2 * u / 3) • (1 : Joint B)) * (firstId A)ᴴ

omit [Fintype B] [DecidableEq B] in
private theorem lift_adj (A : Matrix B B ℂ) : (firstId A)ᴴ = firstId Aᴴ := by
  rw [firstId, conjTranspose_kronecker, conjTranspose_one]
  rfl

private theorem cancel (A B' : Matrix B B ℂ) (h : A * B' = 1) :
    firstId A * firstId B' = (1 : Joint B) := by
  rw [firstId, firstId, ← mul_kronecker_mul, h, one_mul, one_kronecker_one]

theorem halfCost_positive (M : Joint B) (hm : M.IsHermitian) (A B' : Matrix B B ℂ) :
    (halfCost M A B').PosSemidef := by
  have hx : (firstId (Aᴴ * A)).PosSemidef :=
    PosSemidef.one.kronecker (posSemidef_conjTranspose_mul_self A)
  have he := hx.conjTranspose_mul_mul_same (1 - M)
  rw [conjTranspose_sub, conjTranspose_one, hm.eq] at he
  exact he.conjTranspose_mul_mul_same _

/-- After replacing the qubit by the tracial state, the mean of
twice the cost is at least one for every reference input. -/
theorem replacement (M : Joint B) (hm : M.IsHermitian)
    (ht : M.partialTraceLeft = (1 / 2 : ℂ) • (1 : Matrix B B ℂ))
    (A B' : Matrix B B ℂ) (h : A * B' = 1) :
    1 ≤ (halfCost M A B').partialTraceLeft := by
  have hp := ((nonneg_iff_posSemidef.mp (sub_nonneg.mpr
    (corner M hm ht _ (posSemidef_conjTranspose_mul_self A)))).conjTranspose_mul_mul_same B').nonneg
  rw [mul_sub, sub_mul] at hp
  rw [halfCost, lift_adj, right, left]
  have he : B'ᴴ * (Aᴴ * A) * B' = 1 := by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_assoc, h, conjTranspose_one, one_mul]
  rw [he] at hp
  exact sub_nonneg.mp hp


private theorem trace_cancel (U V X Y : Joint B) (h : U * V = 1) :
    (Uᴴ * X * U * (V * Y * Vᴴ)).trace = (X * Y).trace := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ U, h, mul_one,
    trace_mul_comm _ Vᴴ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, h,
    conjTranspose_one, one_mul]

/-- On the filtered channel output, twice the cost has mean 2u. -/
theorem mean (M : Joint B) (hm : M * M = M)
    (ht : M.partialTraceLeft = (1 / 2 : ℂ) • (1 : Matrix B B ℂ))
    (A B' : Matrix B B ℂ) (h : B' * A = 1) (ha : (Aᴴ * A).trace = 1) (u : ℂ) :
    (halfCost M A B' * output M A u).trace = u := by
  let X := firstId (Aᴴ * A)
  have he : (1 - M) * (1 - M) = 1 - M := by
    rw [mul_sub, mul_one, sub_mul, hm, one_mul, sub_self, sub_zero]
  have hz : (1 - M) * M = 0 := by rw [sub_mul, one_mul, hm, sub_self]
  have ht₁ : X.trace = 2 := by
    unfold X firstId
    rw [trace_kronecker, ha, trace_one]
    norm_num [Q]
  have ht₂ : (M * X).trace = 1 / 2 := by
    unfold X firstId
    rw [← trace_partialTraceLeft_mul, ht, Matrix.smul_mul, one_mul, trace_smul,
      ha, smul_eq_mul, mul_one]
  rw [halfCost, output, trace_cancel _ _ _ _ (cancel B' A h)]
  change ((1 - M) * X * (1 - M) * _).trace = _
  rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc _ (1 - M), hz,
    mul_zero, smul_zero, zero_add, mul_one, trace_smul, smul_eq_mul,
    trace_mul_comm _ (1 - M), ← Matrix.mul_assoc, he, sub_mul, one_mul, trace_sub, ht₁, ht₂]
  ring

/-- The two inequalities for the actual Bell projection, on one
qubit and a reference consisting of its partner and an arbitrary spectator. -/
theorem witness (A B' : Matrix (Q × B) (Q × B) ℂ)
    (hl : B' * A = 1) (hr : A * B' = 1) (ha : (Aᴴ * A).trace = 1) (u : ℂ) :
    let C := halfCost (bell B) A B'
    C.PosSemidef ∧ 1 ≤ C.partialTraceLeft ∧ (C * output (bell B) A u).trace = u :=
  ⟨halfCost_positive _ bell_self _ _, replacement _ bell_self bell_trace _ _ hr,
    mean _ bell_mul bell_trace _ _ hl ha u⟩


end

end Reliability.ReplacementTest
