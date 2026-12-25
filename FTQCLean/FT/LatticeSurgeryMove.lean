/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LatticeSurgery

/-!
# Moving a logical qubit between surface-code patches by lattice surgery

This file formalizes "Moving and Rotating Surface Code Patches" in §17.3.4. A logical qubit
stored in a patch `D` is moved to an adjacent ancilla patch `A` that shares a rough boundary
with it. The ancilla is prepared in `|0̄⟩`, a merge and split measures `X̄_D X̄_A`, and one
patch is then measured in the `Z̄` basis.

## Main results

* `measProj_mulVec_of_eigen`: measuring a Pauli operator on one of its eigenvectors.
* `latticeSurgeryMove`: measuring `X̄_D X̄_A` with outcome `m₁` and then `Z̄_D` with outcome
  `m₂` leaves `D` in `|m̄₂⟩` and `A` in `Z̄^{m₁} X̄^{m₂} |ψ⟩`. Every outcome occurs with
  probability `1/4` (`latticeSurgeryMove_prob`), and the Pauli correction `X̄^{m₂} Z̄^{m₁}` on
  `A` completes the move (`latticeSurgeryMove_corrected`).
* `book_move_measures_ancilla`: the printed text says to measure the *ancilla* in the `Z̄`
  basis. Doing so leaves the logical state on `D` (up to a Pauli) and `A` in `|m̄₂⟩`, so
  nothing is moved: the patch that has to be measured is the data patch `D`.
* `latticeSurgeryMove_smooth`: the smooth-boundary variant, with a `|+̄⟩` ancilla, a
  `Z̄_D Z̄_A` measurement and an `X̄_D` measurement.

The merge and split operations themselves, and the three-patch CNOT of §17.3.4, are in
`FTQCLean.FT.LatticeSurgery`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.3–§17.3.4 ("Moving and Rotating Surface Code Patches").
-/

open Matrix

namespace LatticeSurgery

section Eigen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Measuring `P` with outcome `m` on an eigenvector of eigenvalue `(-1)^c` keeps it if
`c = m` and annihilates it otherwise. -/
theorem measProj_mulVec_of_eigen {P : Pauli ι} {v : (ι → F2) → ℂ} {c : F2}
    (h : Pauli.toMatrix P *ᵥ v = ((-1 : ℂ) ^ c.val) • v) (m : F2) :
    Pauli.measProj P m *ᵥ v = if c = m then v else 0 := by
  rw [Pauli.measProj, smul_mulVec, add_mulVec, one_mulVec]
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;> rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · rw [Pauli.signed_zero, h]
    ext t; simp; ring
  · rw [Pauli.signed_zero, h]
    ext t; simp [show (1 : F2).val = 1 from rfl]
  · rw [Pauli.signed_one, Pauli.toMatrix_neg, neg_mulVec, h]
    ext t; simp
  · rw [Pauli.signed_one, Pauli.toMatrix_neg, neg_mulVec, h]
    ext t; simp [show (1 : F2).val = 1 from rfl]; ring

/-- Pauli matrices preserve the squared norm. -/
theorem norm_toMatrix_mulVec (P : Pauli ι) (v : (ι → F2) → ℂ) :
    star (Pauli.toMatrix P *ᵥ v) ⬝ᵥ (Pauli.toMatrix P *ᵥ v) = star v ⬝ᵥ v := by
  have hU : (Pauli.toMatrix P)ᴴ * Pauli.toMatrix P = 1 :=
    Unitary.star_mul_self_of_mem (Pauli.toMatrix_mem_unitaryGroup P)
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]

end Eigen

section Move

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
variable (B₁ : LogicalBlock ι₁) (B₂ : LogicalBlock ι₂)

/-- The logical `Z̄` of the first block. -/
def zFirst : Pauli (ι₁ ⊕ ι₂) := blockPauli B₁.logZ 1

/-- The logical `Z̄` of the second block. -/
def zSecond : Pauli (ι₁ ⊕ ι₂) := blockPauli 1 B₂.logZ

/-- The logical `X̄` of the first block. -/
def xFirst : Pauli (ι₁ ⊕ ι₂) := blockPauli B₁.logX 1

theorem zFirst_mulVec (a : F2) (ψ : (ι₂ → F2) → ℂ) :
    Pauli.toMatrix (zFirst (ι₂ := ι₂) B₁) *ᵥ tensorSum (B₁.ket a) ψ =
      ((-1 : ℂ) ^ a.val) • tensorSum (B₁.ket a) ψ := by
  rw [zFirst, toMatrix_blockPauli_mulVec_tensorSum, B₁.logZ_mulVec_ket, map_one, one_mulVec,
    tensorSum_smul_left]

theorem zSecond_mulVec (b : F2) (ψ : (ι₁ → F2) → ℂ) :
    Pauli.toMatrix (zSecond (ι₁ := ι₁) B₂) *ᵥ tensorSum ψ (B₂.ket b) =
      ((-1 : ℂ) ^ b.val) • tensorSum ψ (B₂.ket b) := by
  rw [zSecond, toMatrix_blockPauli_mulVec_tensorSum, B₂.logZ_mulVec_ket, map_one, one_mulVec,
    tensorSum_smul_right]

theorem xFirst_mulVec (a : F2) (ψ : (ι₂ → F2) → ℂ) :
    Pauli.toMatrix (xFirst (ι₂ := ι₂) B₁) *ᵥ tensorSum (B₁.ketX a) ψ =
      ((-1 : ℂ) ^ a.val) • tensorSum (B₁.ketX a) ψ := by
  rw [xFirst, toMatrix_blockPauli_mulVec_tensorSum, B₁.logX_mulVec_ketX, map_one, one_mulVec,
    tensorSum_smul_left]

/-- **Moving a logical qubit across a rough boundary (§17.3.4).** Start with
`|ψ⟩ = α |0̄⟩ + β |1̄⟩` in the data patch `D` and `|0̄⟩` in the ancilla patch `A`. Measure
`X̄_D X̄_A` by a rough merge and split (outcome `m₁`), then `Z̄_D` (outcome `m₂`). The
unnormalized result is `½ |m̄₂⟩_D ⊗ Z̄_A^{m₁} X̄_A^{m₂} |ψ⟩_A`. -/
theorem latticeSurgeryMove (m₁ m₂ : F2) (α β : ℂ) :
    Pauli.measProj (zFirst (ι₂ := ι₂) B₁) m₂ *ᵥ (Pauli.measProj (xxOp B₁ B₂) m₁ *ᵥ
        tensorSum (α • B₁.ket 0 + β • B₁.ket 1) (B₂.ket 0)) =
      (1 / 2 : ℂ) • tensorSum (B₁.ket m₂) (Pauli.toMatrix (B₂.logZ ^ m₁.val) *ᵥ
        (Pauli.toMatrix (B₂.logX ^ m₂.val) *ᵥ (α • B₂.ket 0 + β • B₂.ket 1))) := by
  have hz : ∀ a b, Pauli.measProj (zFirst (ι₂ := ι₂) B₁) m₂ *ᵥ
      tensorSum (B₁.ket a) (B₂.ket b) = if a = m₂ then tensorSum (B₁.ket a) (B₂.ket b) else 0 :=
    fun a b => measProj_mulVec_of_eigen (zFirst_mulVec B₁ a (B₂.ket b)) m₂
  rcases F2.eq_zero_or_eq_one m₁ with rfl | rfl <;> rcases F2.eq_zero_or_eq_one m₂ with rfl | rfl
  all_goals
    simp only [tensorSum_add_left, tensorSum_smul_left, mulVec_add, mulVec_smul, xxMerge_on_ket,
      hz, map_one, one_mulVec, B₂.logX_mulVec_ket, B₂.logZ_mulVec_ket, zero_add, add_zero,
      ↓reduceIte, show (0 : F2) ≠ 1 by decide, show (1 : F2) ≠ 0 by decide,
      show (1 : F2) + 1 = 0 from rfl, show (0 : F2).val = 0 from rfl,
      show (1 : F2).val = 1 from rfl, pow_zero, pow_one, one_smul, smul_zero,
      tensorSum_add_right, tensorSum_smul_right]
    ext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem toMatrix_logX_mul_self (B : LogicalBlock ι₂) :
    Pauli.toMatrix B.logX * Pauli.toMatrix B.logX = 1 := by
  rw [← map_mul, B.logX_mul_logX, map_one]

private theorem toMatrix_logZ_mul_self (B : LogicalBlock ι₂) :
    Pauli.toMatrix B.logZ * Pauli.toMatrix B.logZ = 1 := by
  rw [← map_mul, B.logZ_mul_logZ, map_one]

/-- After the Pauli frame correction `X̄_A^{m₂} Z̄_A^{m₁}` the ancilla patch holds `|ψ⟩`. -/
theorem latticeSurgeryMove_corrected (m₁ m₂ : F2) (α β : ℂ) :
    Pauli.toMatrix (blockPauli 1 (B₂.logX ^ m₂.val * B₂.logZ ^ m₁.val)) *ᵥ
        (Pauli.measProj (zFirst (ι₂ := ι₂) B₁) m₂ *ᵥ (Pauli.measProj (xxOp B₁ B₂) m₁ *ᵥ
          tensorSum (α • B₁.ket 0 + β • B₁.ket 1) (B₂.ket 0))) =
      (1 / 2 : ℂ) • tensorSum (B₁.ket m₂) (α • B₂.ket 0 + β • B₂.ket 1) := by
  rw [latticeSurgeryMove, mulVec_smul, toMatrix_blockPauli_mulVec_tensorSum, map_one,
    one_mulVec]
  congr 2
  have hX : ∀ v : (ι₂ → F2) → ℂ,
      Pauli.toMatrix B₂.logX *ᵥ (Pauli.toMatrix B₂.logX *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, toMatrix_logX_mul_self, one_mulVec]
  have hZ : ∀ v : (ι₂ → F2) → ℂ,
      Pauli.toMatrix B₂.logZ *ᵥ (Pauli.toMatrix B₂.logZ *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, toMatrix_logZ_mul_self, one_mulVec]
  rcases F2.eq_zero_or_eq_one m₁ with rfl | rfl <;> rcases F2.eq_zero_or_eq_one m₂ with rfl | rfl
  · simp
  · simp [show (1 : F2).val = 1 from rfl, hX]
  · simp [show (1 : F2).val = 1 from rfl, hZ]
  · simp [show (1 : F2).val = 1 from rfl, ← mulVec_mulVec, hX, hZ]

/-- Every measurement record `(m₁, m₂)` of the move occurs with probability `1/4`. -/
theorem latticeSurgeryMove_prob (m₁ m₂ : F2) (α β : ℂ) :
    let ψ := α • B₁.ket 0 + β • B₁.ket 1
    let post := Pauli.measProj (zFirst (ι₂ := ι₂) B₁) m₂ *ᵥ
      (Pauli.measProj (xxOp B₁ B₂) m₁ *ᵥ tensorSum ψ (B₂.ket 0))
    star post ⬝ᵥ post = (1 / 4 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  intro ψ post
  simp only [post, ψ, latticeSurgeryMove]
  rw [star_smul, smul_dotProduct, dotProduct_smul, star_tensorSum_dotProduct,
    B₁.star_ket_dotProduct]
  simp only [↓reduceIte, one_mul]
  have h0 : ∀ (B : LogicalBlock ι₂) (a b : ℂ), star (a • B.ket 0 + b • B.ket 1) ⬝ᵥ
      (a • B.ket 0 + b • B.ket 1) = star a * a + star b * b := by
    intro B a b
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, B.star_ket_dotProduct, show (0 : F2) ≠ 1 by decide,
      show (1 : F2) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one]
    ring
  have h1 : ∀ (B : LogicalBlock ι₁) (a b : ℂ), star (a • B.ket 0 + b • B.ket 1) ⬝ᵥ
      (a • B.ket 0 + b • B.ket 1) = star a * a + star b * b := by
    intro B a b
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, B.star_ket_dotProduct, show (0 : F2) ≠ 1 by decide,
      show (1 : F2) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one]
    ring
  rw [h1, norm_toMatrix_mulVec, norm_toMatrix_mulVec, h0, smul_smul, smul_eq_mul]
  norm_num

/-- **The step printed in §17.3.4 does not move the qubit.** The text measures the *ancilla*
`A` in the `Z̄` basis after the `X̄_D X̄_A` measurement. The outcome `m₂` leaves `A` in
`|m̄₂⟩` and the logical state on `D`, up to the Pauli `X̄_D^{m₂}` and a sign: nothing has been
moved. The move needs `Z̄_D` instead (`latticeSurgeryMove`). -/
theorem book_move_measures_ancilla (m₁ m₂ : F2) (α β : ℂ) :
    Pauli.measProj (zSecond (ι₁ := ι₁) B₂) m₂ *ᵥ (Pauli.measProj (xxOp B₁ B₂) m₁ *ᵥ
        tensorSum (α • B₁.ket 0 + β • B₁.ket 1) (B₂.ket 0)) =
      ((1 / 2 : ℂ) * (-1 : ℂ) ^ (m₁ * m₂).val) • tensorSum
        (Pauli.toMatrix (B₁.logX ^ m₂.val) *ᵥ (α • B₁.ket 0 + β • B₁.ket 1)) (B₂.ket m₂) := by
  have hz : ∀ a b, Pauli.measProj (zSecond (ι₁ := ι₁) B₂) m₂ *ᵥ
      tensorSum (B₁.ket a) (B₂.ket b) = if b = m₂ then tensorSum (B₁.ket a) (B₂.ket b) else 0 :=
    fun a b => measProj_mulVec_of_eigen (zSecond_mulVec B₂ b (B₁.ket a)) m₂
  rcases F2.eq_zero_or_eq_one m₁ with rfl | rfl <;> rcases F2.eq_zero_or_eq_one m₂ with rfl | rfl
  all_goals
    simp only [tensorSum_add_left, tensorSum_smul_left, mulVec_add, mulVec_smul, xxMerge_on_ket,
      hz, map_one, one_mulVec, B₁.logX_mulVec_ket, zero_add, add_zero,
      ↓reduceIte, show (0 : F2) ≠ 1 by decide, show (1 : F2) ≠ 0 by decide,
      show (1 : F2) + 1 = 0 from rfl, show (0 : F2).val = 0 from rfl,
      show (1 : F2).val = 1 from rfl, pow_zero, pow_one, one_smul, smul_zero, mul_one, mul_zero]
    ext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- `Z̄₁ Z̄₂`-merge action on `X`-basis states. -/
theorem zzMerge_on_ketX (m a b : F2) :
    Pauli.measProj (zzOp B₁ B₂) m *ᵥ tensorSum (B₁.ketX a) (B₂.ketX b) =
      (1 / 2 : ℂ) • (tensorSum (B₁.ketX a) (B₂.ketX b) +
        ((-1 : ℂ) ^ m.val) • tensorSum (B₁.ketX (a + 1)) (B₂.ketX (b + 1))) := by
  rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  rcases F2.eq_zero_or_eq_one m with rfl | rfl
  · simp [Pauli.signed_zero, zzOp, toMatrix_blockPauli_mulVec_tensorSum,
      B₁.logZ_mulVec_ketX, B₂.logZ_mulVec_ketX]
  · simp [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, zzOp,
      toMatrix_blockPauli_mulVec_tensorSum, B₁.logZ_mulVec_ketX, B₂.logZ_mulVec_ketX,
      show (1 : F2).val = 1 from rfl]

/-- **Moving across a smooth boundary (§17.3.4).** With the data `α |+̄⟩ + β |−̄⟩` in `D`
and `|+̄⟩` in `A`, measure `Z̄_D Z̄_A` (outcome `m₁`) and then `X̄_D` (outcome `m₂`). The
unnormalized result is `½ |+̄_{m₂}⟩_D ⊗ X̄_A^{m₁} Z̄_A^{m₂} |ψ⟩_A`. -/
theorem latticeSurgeryMove_smooth (m₁ m₂ : F2) (α β : ℂ) :
    Pauli.measProj (xFirst (ι₂ := ι₂) B₁) m₂ *ᵥ (Pauli.measProj (zzOp B₁ B₂) m₁ *ᵥ
        tensorSum (α • B₁.ketX 0 + β • B₁.ketX 1) (B₂.ketX 0)) =
      (1 / 2 : ℂ) • tensorSum (B₁.ketX m₂) (Pauli.toMatrix (B₂.logX ^ m₁.val) *ᵥ
        (Pauli.toMatrix (B₂.logZ ^ m₂.val) *ᵥ (α • B₂.ketX 0 + β • B₂.ketX 1))) := by
  have hx : ∀ a b, Pauli.measProj (xFirst (ι₂ := ι₂) B₁) m₂ *ᵥ
      tensorSum (B₁.ketX a) (B₂.ketX b) =
        if a = m₂ then tensorSum (B₁.ketX a) (B₂.ketX b) else 0 :=
    fun a b => measProj_mulVec_of_eigen (xFirst_mulVec B₁ a (B₂.ketX b)) m₂
  rcases F2.eq_zero_or_eq_one m₁ with rfl | rfl <;> rcases F2.eq_zero_or_eq_one m₂ with rfl | rfl
  all_goals
    simp only [tensorSum_add_left, tensorSum_smul_left, mulVec_add, mulVec_smul,
      zzMerge_on_ketX, hx, map_one, one_mulVec, B₂.logX_mulVec_ketX, B₂.logZ_mulVec_ketX,
      zero_add, add_zero, ↓reduceIte, show (0 : F2) ≠ 1 by decide, show (1 : F2) ≠ 0 by decide,
      show (1 : F2) + 1 = 0 from rfl, show (0 : F2).val = 0 from rfl,
      show (1 : F2).val = 1 from rfl, pow_zero, pow_one, one_smul, smul_zero,
      tensorSum_add_right, tensorSum_smul_right]
    ext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

end Move

end LatticeSurgery
