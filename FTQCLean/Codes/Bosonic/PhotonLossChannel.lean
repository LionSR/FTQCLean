/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.Fock

/-!
# The Kraus operators of photon loss

A resonator that loses photons at the rate `κ` for the time `t` has the Kraus operators
`E_ℓ = √((1 - q)^ℓ / ℓ!) q^(n̂/2) a^ℓ` with `q = exp (-κ t)` (arXiv:1602.00008v3, eq. (15)). We
prove that they are complete (Appendix D, eq. (D7)). Photon loss does not leave the truncated Fock
space, so completeness holds there exactly.

The derivation of the operators from the Lindblad equation (13) is not treated.

## Main statements

* `Fock.sum_lossKraus`: `∑ ℓ, E_ℓ† E_ℓ = 1`.
* `Fock.lossKraus_eq`: the second form of `E_ℓ` in (15), with `a^ℓ` on the left.
-/

open Matrix

namespace Fock

/-- The evolution without a jump, `q^(n̂/2)`; for `q = exp (-κ t)` it is `exp (-κ t n̂/2)`. -/
noncomputable def noJump (D : ℕ) (q : ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  diagonal fun m => ((Real.sqrt q ^ (m : ℕ) : ℝ) : ℂ)

/-- For `q = exp (-x)` the evolution without a jump is `exp (-x n̂/2)`. -/
theorem noJump_exp (D : ℕ) (x : ℝ) :
    noJump D (Real.exp (-x)) = diagonal fun m : Fin D => ((Real.exp (-x * m / 2) : ℝ) : ℂ) := by
  rw [noJump]
  congr 1
  funext m
  rw [← Real.exp_half, ← Real.exp_natCast_mul]
  congr 2
  ring

/-- The Kraus operator of the loss of `ℓ` photons, `√((1-q)^ℓ/ℓ!) q^(n̂/2) a^ℓ`
(arXiv:1602.00008v3, eq. (15)). -/
noncomputable def lossKraus (D : ℕ) (q : ℝ) (ℓ : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  ((Real.sqrt ((1 - q) ^ ℓ / ℓ.factorial) : ℝ) : ℂ) • (noJump D q * annihilation D ^ ℓ)

/-- `a^ℓ q^(n̂/2) = q^(ℓ/2) q^(n̂/2) a^ℓ` (arXiv:1602.00008v3, eq. (D4)). -/
theorem annihilation_pow_mul_noJump (D : ℕ) (q : ℝ) (ℓ : ℕ) :
    annihilation D ^ ℓ * noJump D q =
      ((Real.sqrt q ^ ℓ : ℝ) : ℂ) • (noJump D q * annihilation D ^ ℓ) := by
  ext m n
  rw [annihilation_pow, Matrix.smul_apply, noJump, mul_diagonal, diagonal_mul, lossOp]
  split_ifs with h
  · rw [← h, pow_add]
    push_cast
    rw [smul_eq_mul]
    ring
  · simp

/-- The second form of the Kraus operators (arXiv:1602.00008v3, eq. (15)): for `0 < q`, with the
factor `q^(-ℓ/2) = exp (ℓ κ t/2)`. -/
theorem lossKraus_eq (D : ℕ) {q : ℝ} (hq : 0 < q) (ℓ : ℕ) :
    lossKraus D q ℓ = ((Real.sqrt ((1 - q) ^ ℓ / ℓ.factorial) * (Real.sqrt q ^ ℓ)⁻¹ : ℝ) : ℂ) •
      (annihilation D ^ ℓ * noJump D q) := by
  have h : ((Real.sqrt q ^ ℓ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_ne_zero _ (Real.sqrt_ne_zero'.2 hq))
  rw [annihilation_pow_mul_noJump, smul_smul, lossKraus, Complex.ofReal_mul, Complex.ofReal_inv,
    mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- `E_ℓ† E_ℓ` is diagonal, with the probability `C(n, ℓ) (1-q)^ℓ q^(n-ℓ)` of losing `ℓ` of `n`
photons. -/
theorem conjTranspose_lossKraus_mul_self (D : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (ℓ : ℕ) :
    (lossKraus D q ℓ)ᴴ * lossKraus D q ℓ = diagonal fun n : Fin D =>
      (((1 - q) ^ ℓ * q ^ ((n : ℕ) - ℓ) * (n : ℕ).choose ℓ : ℝ) : ℂ) := by
  have he : ∀ m n : Fin D, lossKraus D q ℓ m n = if (m : ℕ) + ℓ = n then
      ((Real.sqrt ((1 - q) ^ ℓ / ℓ.factorial) * (Real.sqrt q ^ (m : ℕ) *
        Real.sqrt ((n : ℕ).descFactorial ℓ)) : ℝ) : ℂ) else 0 := by
    intro m n
    rw [lossKraus, Matrix.smul_apply, noJump, diagonal_mul, annihilation_pow, lossOp]
    split_ifs
    · push_cast; rfl
    · simp
  ext n n'
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [conjTranspose_apply, he]
  by_cases hn : n = n'
  · subst hn
    rw [ite_eq_left rfl]
    by_cases hℓ : ℓ ≤ (n : ℕ)
    · rw [Finset.sum_eq_single ⟨(n : ℕ) - ℓ, by omega⟩]
      · rw [ite_eq_left (by simp only; omega), Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul]
        congr 1
        have h1 : Real.sqrt ((1 - q) ^ ℓ / ℓ.factorial) * Real.sqrt ((1 - q) ^ ℓ / ℓ.factorial) =
            (1 - q) ^ ℓ / ℓ.factorial := Real.mul_self_sqrt (by
          have : 0 ≤ 1 - q := by linarith
          positivity)
        have h2 : Real.sqrt q ^ ((n : ℕ) - ℓ) * Real.sqrt q ^ ((n : ℕ) - ℓ) =
            q ^ ((n : ℕ) - ℓ) := by rw [← mul_pow, Real.mul_self_sqrt hq]
        have h3 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) ((n : ℕ).descFactorial ℓ))
        have h4 : (((n : ℕ).descFactorial ℓ : ℕ) : ℝ) = ℓ.factorial * (n : ℕ).choose ℓ := by
          exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n ℓ
        have h5 : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ℓ.factorial_ne_zero
        calc _ = (Real.sqrt ((1 - q) ^ ℓ / ℓ.factorial) *
                Real.sqrt ((1 - q) ^ ℓ / ℓ.factorial)) *
              (Real.sqrt q ^ ((n : ℕ) - ℓ) * Real.sqrt q ^ ((n : ℕ) - ℓ)) *
              (Real.sqrt ((n : ℕ).descFactorial ℓ) * Real.sqrt ((n : ℕ).descFactorial ℓ)) := by
              ring
          _ = _ := by rw [h1, h2, h3, h4]; field_simp
      · intro m _ hm
        rw [ite_eq_right fun h => hm (Fin.ext (by simp only; omega)), mul_zero]
      · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, Complex.ofReal_zero]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [ite_eq_right (by omega), mul_zero]
  · rw [ite_eq_right hn]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases h : (m : ℕ) + ℓ = n
    · rw [ite_eq_right (show ¬ (m : ℕ) + ℓ = n' from fun h' => hn (Fin.ext (h.symm.trans h'))),
        mul_zero]
    · rw [ite_eq_right h, star_zero, zero_mul]

/-- **Completeness of the Kraus operators of photon loss** (arXiv:1602.00008v3, eq. (D7)): at most
`D - 1` photons are lost. -/
theorem sum_lossKraus (D : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ ℓ ∈ Finset.range D, (lossKraus D q ℓ)ᴴ * lossKraus D q ℓ = 1 := by
  simp only [conjTranspose_lossKraus_mul_self D hq hq1]
  ext n n'
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [diagonal_apply]
  split_ifs with h
  · have h2 : ∑ ℓ ∈ Finset.range D,
        ((1 - q) ^ ℓ * q ^ ((n : ℕ) - ℓ) * (n : ℕ).choose ℓ : ℝ) = 1 := by
      have h1 := add_pow (1 - q) q (n : ℕ)
      rw [sub_add_cancel, one_pow] at h1
      refine Eq.trans (Eq.symm ?_) h1.symm
      refine Finset.sum_subset (Finset.range_subset_range.2 n.isLt) fun ℓ _ hℓ => ?_
      rw [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hℓ; omega), Nat.cast_zero,
        mul_zero]
    exact (Complex.ofReal_sum _ _).symm.trans ((congrArg _ h2).trans Complex.ofReal_one)
  · simp

end Fock
