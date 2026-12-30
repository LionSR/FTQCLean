/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Entropy.SymmetricEntropy
import FTQCLean.FT.Assumptions.DephasingStorage

/-!
# Entropy contraction for an involution

For the channel mixing a state with its conjugate by a Hermitian unitary
with probabilities (1+c)/2 and (1-c)/2, the relative entropy from the
pinched state contracts by a factor at most c². We use entropy differences
so singular matrices are included.
-/

open Matrix EntropyFresh DephasingStorage
open scoped ComplexOrder

namespace Reliability.Entropy

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem involution {A U : Matrix ι ι ℂ} (ha : A.PosSemidef) (hu : Uᴴ * U = 1)
    (hs : U.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (hd : c ≤ 1) :
    c ^ 2 * stateEntropy A + (1 - c ^ 2) * stateEntropy (mix 0 A (U * A * Uᴴ)) ≤
      stateEntropy (mix c A (U * A * Uᴴ)) := by
  let B := U * A * Uᴴ
  have hb : B.PosSemidef := ha.mul_mul_conjTranspose_same _
  have he : U * B * Uᴴ = A := by
    have hu' : U * U = 1 := by rwa [hs.eq] at hu
    simp only [B, hs.eq, ← Matrix.mul_assoc, hu', one_mul]
    rw [Matrix.mul_assoc, hu', mul_one]
  have hm : U * mix c A B * Uᴴ = mix c B A := by
    rw [mix, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, he]
    rfl
  have h := symmetric ha hb hc hd
  rw [← hm, stateEntropy_unitary_conj hu (mix_pos ha hb hc hd).isHermitian,
    show stateEntropy B = stateEntropy A from stateEntropy_unitary_conj hu ha.isHermitian] at h
  change _ + _ * stateEntropy (mix 0 A B) ≤ stateEntropy (mix c A B)
  linarith

variable {β : Type*} [Fintype β] [DecidableEq β]

private theorem mixed_z (c : ℝ) (A : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    mix c A (zFirst β * A * (zFirst β)ᴴ) = tensorMapId (qdeph c) A := by
  rw [zFirst, diagonal_conjTranspose]
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [mix, Matrix.add_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal, Pi.star_apply,
    tensorMapId_apply, qdeph, schur_apply, bipartiteSlice_apply, coef, Complex.real_smul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- One qubit, in the presence of an arbitrary spectator. -/
theorem one_site {A : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (ha : A.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (hd : c ≤ 1) :
    c ^ 2 * stateEntropy A + (1 - c ^ 2) * stateEntropy (tensorMapId (qdeph 0) A) ≤
      stateEntropy (tensorMapId (qdeph c) A) := by
  have hs : (zFirst β).IsHermitian := by
    rw [IsHermitian, zFirst, diagonal_conjTranspose]
    congr 1
    ext x
    simp only [Pi.star_apply]
    split <;> simp
  rw [← mixed_z, ← mixed_z]
  exact involution ha zFirst_unitary hs hc hd

end

end Reliability.Entropy
