/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckInstance
import FTQCLean.Codes.Quantum.CultivationColor

/-!
# The `[[7,1,3]]` color code with the `H_XY` check

The instance of `CheckInstance.check_rounds_bound` for the code `ColorCode2D.tri7` and the check
`U = H_XY^{⊗ 7}` (`Cultivation.hxyN`), whose `+1` eigenvector in the code is the encoded magic
state `Cultivation.magic`.
-/

open Matrix Finset Pauli

namespace CheckSteane

open Cultivation StabilizerSectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Conjugation of Pauli operators by `H_XY^{⊗ n}` -/

/-- **The conjugation by `H_XY^{⊗ n}`**: `X ↦ Y` and `Z ↦ -Z` on every qubit. -/
def hxyConj (P : Pauli ι) : Pauli ι :=
  ⟨P.x, P.x + P.z, P.phase + (hammingNorm P.x : ZMod 4) + 2 * (hammingNorm P.z : ZMod 4)⟩

omit [DecidableEq ι] in
theorem I_pow_hammingNorm (v : ι → F2) :
    Complex.I ^ hammingNorm v = ∏ i, (if v i = 0 then 1 else Complex.I) := by
  classical
  rw [prod_ite, prod_const_one, one_mul, prod_const, hammingNorm]

omit [DecidableEq ι] in
theorem neg_one_pow_dot (u v : ι → F2) :
    (-1 : ℂ) ^ (u ⬝ᵥ v).val = ∏ i, (-1 : ℂ) ^ (u i * v i).val := by
  classical
  simp_rw [← phaseChar_toPhase]
  rw [dotProduct, map_sum]
  generalize (univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem I_pow_natCast_val (m : ℕ) : Complex.I ^ ((m : ZMod 4).val) = Complex.I ^ m := by
  rw [← phaseChar_apply, ← nsmul_one, AddChar.map_nsmul_eq_pow, phaseChar_one]

/-- The entries of `H_XY^{⊗ n}`. -/
theorem hxyN_apply (r s : ι → F2) :
    hxyN ι r s = omega⁻¹ ^ Fintype.card ι * Complex.I ^ hammingNorm r *
      (if r + 1 = s then 1 else 0) := by
  have := hxyN_mulVec_apply (Pi.single s 1) r
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ↓reduceIte] at this
  rw [this]
  split_ifs <;> simp

/-- The site identity behind the conjugation. -/
theorem site (t x z : F2) :
    (if t = 0 then 1 else Complex.I) * (-1 : ℂ) ^ (z * (t + x + 1)).val =
      (if x = 0 then 1 else Complex.I) * ((if z = 0 then 1 else Complex.I) ^ 2 *
        ((-1 : ℂ) ^ ((x + z) * (t + x)).val * (if t + x = 0 then 1 else Complex.I))) := by
  rcases F2.eq_zero_or_eq_one t with rfl | rfl <;> rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one z with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 from rfl, show (1 : F2).val = 1 from rfl]

/-- **`H_XY^{⊗ n}` conjugates Pauli operators to Pauli operators.** -/
theorem hxyN_mul_toMatrix (P : Pauli ι) :
    hxyN ι * toMatrix P = toMatrix (hxyConj P) * hxyN ι := by
  ext t s
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_single (t + 1), sum_eq_single (t + P.x)]
  · simp only [hxyN_apply, toMatrix_apply, hxyConj, add_add_cancel, ↓reduceIte]
    by_cases hs : t + P.x + 1 = s
    · subst hs
      have hp : ∀ a b c : ZMod 4, Complex.I ^ (a + b + c).val =
          Complex.I ^ a.val * Complex.I ^ b.val * Complex.I ^ c.val := fun a b c => by
        simp only [← phaseChar_apply, AddChar.map_add_eq_mul]
      have h2 : ∀ m : ℕ, Complex.I ^ (2 * (m : ZMod 4)).val = (Complex.I ^ m) ^ 2 := fun m => by
        rw [show (2 * (m : ZMod 4)) = ((m * 2 : ℕ) : ZMod 4) by push_cast; ring,
          I_pow_natCast_val, pow_mul]
      have hc : t + 1 = t + P.x + 1 + P.x := by
        rw [add_right_comm t P.x 1, add_add_cancel]
      simp only [hc, ↓reduceIte, hp, h2, I_pow_natCast_val, mul_one]
      rw [I_pow_hammingNorm, I_pow_hammingNorm, I_pow_hammingNorm, I_pow_hammingNorm,
        neg_one_pow_dot, neg_one_pow_dot, ← prod_pow]
      have := prod_congr rfl fun i (_ : i ∈ univ) => site (t i) (P.x i) (P.z i)
      simp only [prod_mul_distrib, Pi.add_apply, Pi.one_apply] at this ⊢
      linear_combination (omega⁻¹ ^ Fintype.card ι * Complex.I ^ P.phase.val) * this
    · have h1 : ¬ t + 1 = s + P.x := fun h =>
        hs ((add_right_comm t P.x 1).trans (by rw [h, add_add_cancel]))
      simp [h1, hs]
  · intro r _ hr
    rw [toMatrix_apply]
    split_ifs with h
    · exact absurd (by rw [h]; exact (add_add_cancel r P.x).symm) hr
    · rw [zero_mul]
  · simp
  · intro r _ hr
    rw [hxyN_apply]
    split_ifs with h
    · exact absurd h.symm hr
    · rw [mul_zero, zero_mul]
  · simp

end CheckSteane
