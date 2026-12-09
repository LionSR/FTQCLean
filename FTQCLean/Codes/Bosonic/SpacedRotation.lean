/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.SpacedFock

/-!
# Rotation symmetry of spaced Fock-state codes

The phase-space rotation `R(θ) = e^{iθ n̂}` acts on a spaced code (`Fock.SpacedCode q D S`,
codeword `i` supported on photon numbers `p (S + 1)` with `p ≡ i (mod q)`) as follows:

* `R(2π/(S+1))` fixes every codeword: it is a stabilizer of the code, the generalized photon
  number parity (`Fock.SpacedCode.rotOp_mulVec_word_spacing`);
* `R(2π/(q(S+1)))` multiplies codeword `i` by `ω^i`, `ω = e^{2πi/q}`: it is the logical clock
  operator `Z` (`Fock.SpacedCode.rotOp_mulVec_word_logical`);
* after the loss of `ℓ` photons the stabilizer takes the value `e^{-2πiℓ/(S+1)}`
  (`Fock.SpacedCode.rotOp_mulVec_lossOp_word`), so measuring it reveals `ℓ mod (S + 1)`: the
  syndrome of the losses `ℓ ≤ S` corrected by `Fock.SpacedCode.corrects_loss_iff`.

This is the rotation symmetry of the binomial codes (arXiv:1602.00008v2, §II), which
Grimsmo–Combes–Baragiola take as the defining property of rotation-symmetric bosonic codes
(arXiv:1901.08071, version unverified); the statements below are the library's.

## Main definitions

* `Fock.rotOp D θ`: the rotation `e^{iθ n̂}` on the truncated Fock space.
-/

open Finset Matrix

namespace Fock

/-- The phase-space rotation `e^{iθ n̂}`, diagonal in the Fock basis. -/
noncomputable def rotOp (D : ℕ) (θ : ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.diagonal fun m => Complex.exp ((θ : ℂ) * ((m : ℕ) : ℂ) * Complex.I)

theorem rotOp_add (D : ℕ) (θ θ' : ℝ) : rotOp D (θ + θ') = rotOp D θ * rotOp D θ' := by
  rw [rotOp, rotOp, rotOp, Matrix.diagonal_mul_diagonal]
  congr 1
  funext m
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem rotOp_zero (D : ℕ) : rotOp D 0 = 1 := by
  simp [rotOp, Matrix.diagonal_one]

/-- A vector on whose support every phase `e^{iθm}` equals `c` is an eigenvector of `R(θ)` with
eigenvalue `c`. -/
theorem rotOp_mulVec_of_phase (D : ℕ) (θ : ℝ) (v : Fin D → ℂ) (c : ℂ)
    (h : ∀ m : Fin D, v m ≠ 0 → Complex.exp ((θ : ℂ) * ((m : ℕ) : ℂ) * Complex.I) = c) :
    rotOp D θ *ᵥ v = c • v := by
  funext m
  rw [rotOp, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hm : v m = 0
  · rw [hm, mul_zero, mul_zero]
  · rw [h m hm]

/-- `e^{i (2π/n) (n p + r)} = e^{2πi r/n}`. -/
theorem exp_two_pi_div_mul (n p r : ℕ) (hn : n ≠ 0) :
    Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * ((n * p + r : ℕ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * (r : ℂ) * Complex.I) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have : ((2 * Real.pi / n : ℝ) : ℂ) * ((n * p + r : ℕ) : ℂ) * Complex.I =
      (p : ℂ) * (2 * Real.pi * Complex.I) + ((2 * Real.pi / n : ℝ) : ℂ) * (r : ℂ) * Complex.I := by
    push_cast
    field_simp
  rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

namespace SpacedCode

variable {q D S : ℕ} (C : SpacedCode q D S)

/-- **The rotation by `2π/(S+1)` is a stabilizer**: it fixes every codeword. -/
theorem rotOp_mulVec_word_spacing (i : Fin q) :
    rotOp D (2 * Real.pi / (S + 1 : ℕ)) *ᵥ C.word i = C.word i := by
  conv_rhs => rw [← one_smul ℂ (C.word i)]
  refine rotOp_mulVec_of_phase _ _ _ _ fun m hm => ?_
  obtain ⟨p, hp⟩ := (C.supp i m hm).1
  rw [hp, ← add_zero ((S + 1) * p), exp_two_pi_div_mul _ _ _ (Nat.succ_ne_zero S)]
  simp

/-- **The rotation by `2π/(q(S+1))` is the logical clock operator**: it multiplies codeword `i`
by `e^{2πi i/q}`. -/
theorem rotOp_mulVec_word_logical (i : Fin q) :
    rotOp D (2 * Real.pi / (q * (S + 1) : ℕ)) *ᵥ C.word i =
      Complex.exp (((2 * Real.pi / q : ℝ) : ℂ) * ((i : ℕ) : ℂ) * Complex.I) • C.word i := by
  refine rotOp_mulVec_of_phase _ _ _ _ fun m hm => ?_
  have hq : q ≠ 0 := by rintro rfl; exact i.elim0
  obtain ⟨hdvd, hmod⟩ := C.supp i m hm
  obtain ⟨p, hp⟩ := hdvd
  have hpS : (m : ℕ) / (S + 1) = p := by rw [hp]; exact Nat.mul_div_cancel_left p S.succ_pos
  rw [hpS] at hmod
  have hm' : (m : ℕ) = q * (S + 1) * (p / q) + (S + 1) * (i : ℕ) := by
    rw [hp, ← hmod, mul_comm q (S + 1), mul_assoc, ← mul_add, Nat.div_add_mod]
  rw [hm', exp_two_pi_div_mul _ _ _ (Nat.mul_ne_zero hq (Nat.succ_ne_zero S))]
  congr 1
  have hS : ((S : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero S
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  push_cast
  field_simp

/-- **Losses shift the stabilizer eigenvalue**: after the loss of `ℓ` photons the rotation by
`2π/(S+1)` takes the value `e^{-2πiℓ/(S+1)}`, which determines `ℓ mod (S + 1)`. -/
theorem rotOp_mulVec_lossOp_word (ℓ : ℕ) (i : Fin q) :
    rotOp D (2 * Real.pi / (S + 1 : ℕ)) *ᵥ (lossOp D ℓ *ᵥ C.word i) =
      Complex.exp (-(((2 * Real.pi / (S + 1 : ℕ) : ℝ) : ℂ) * (ℓ : ℂ) * Complex.I)) •
        (lossOp D ℓ *ᵥ C.word i) := by
  refine rotOp_mulVec_of_phase _ _ _ _ fun m hm => ?_
  rw [C.word_eq i, lossOp_mulVec_apply D ℓ (C.ext i) (fun n hn => C.ext_eq_zero_of_le i hn)]
    at hm
  have hne : C.ext i ((m : ℕ) + ℓ) ≠ 0 := right_ne_zero_of_mul hm
  obtain ⟨p, hp⟩ := (C.ext_supp hne).1
  have h := exp_two_pi_div_mul (S + 1) p 0 (Nat.succ_ne_zero S)
  rw [add_zero, ← hp, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero] at h
  calc _ = Complex.exp (((2 * Real.pi / (S + 1 : ℕ) : ℝ) : ℂ) * (((m : ℕ) + ℓ : ℕ) : ℂ) *
        Complex.I) * Complex.exp (-(((2 * Real.pi / (S + 1 : ℕ) : ℝ) : ℂ) * (ℓ : ℂ) *
          Complex.I)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
    _ = _ := by rw [h, one_mul]

end SpacedCode

end Fock
