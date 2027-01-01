/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Twirling.KBodyPhases
import FTQCLean.FT.Hamiltonian.Twirling.PairTwirl

/-!
# `k`-body phases between random bit flips are a Pauli channel

* `twirl_kUnitary`: **the evolution `U = exp (-i ∑_T J_T Z_T)` between a uniformly random string of
  bit flips and the same string is the Pauli channel with the `Z` errors `E` of the probability
  `errorProbK J E`.** This generalizes `PairPhases.twirl_pairUnitary` from pairs to terms on any
  sets of qubits, with the same proof.
* `exp_kHamiltonian`: `kUnitary J` is the evolution with `∑_T J_T Z_T` for the time `1`.
* `sum_errorProbK`: the probabilities have the sum `1`.
-/

open Finset Matrix LocalDecoder PairPhases
open scoped BigOperators

namespace KBodyPhases

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The evolution `exp (-i ∑_T J_T Z_T)`. -/
noncomputable def kUnitary (J : Finset ι → ℝ) : Matrix (ι → F2) (ι → F2) ℂ :=
  diagonal fun z => Complex.exp (-(Complex.I * energyK J z))

theorem sum_errorProbK (J : Finset ι → ℝ) : ∑ E, errorProbK J E = 1 := by
  unfold errorProbK
  rw [sum_norm_sq_expect]
  have h1 : ∀ z : ι → F2, ‖Complex.exp (-(Complex.I * energyK J z))‖ ^ 2 = 1 := fun z => by
    rw [show -(Complex.I * (energyK J z : ℂ)) = ((-energyK J z : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_pow]
  simp only [h1, Fintype.expect_const]

/-- **`k`-body phases between random bit flips are a Pauli channel.** -/
theorem twirl_kUnitary (J : Finset ι → ℝ) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    (Fintype.card (ι → F2) : ℂ)⁻¹ • ∑ η : ι → F2,
      (Pauli.toMatrix (flips η) * kUnitary J * Pauli.toMatrix (flips η)) * ρ *
        (Pauli.toMatrix (flips η) * kUnitary J * Pauli.toMatrix (flips η))ᴴ =
      ∑ E, (errorProbK J E : ℂ) • (Pauli.toMatrix (phaseErrors E) * ρ *
        (Pauli.toMatrix (phaseErrors E))ᴴ) := by
  set f : (ι → F2) → ℂ := fun z => Complex.exp (-(Complex.I * energyK J z)) with hf
  have h1 : ∀ (E : Finset ι) (z : ι → F2), 𝔼 η, f (z + η) * (ch E η : ℂ) =
      (ch E z : ℂ) * 𝔼 y, f y * (ch E y : ℂ) := fun E z => by
    rw [mul_expect]
    refine Fintype.expect_equiv (Equiv.addLeft z) _ _ fun η => ?_
    have h2 : (ch E z : ℂ) * ch E z = 1 := by
      have : ch E z * ch E z = 1 := by
        simp only [ch, ← prod_mul_distrib, F2.sign_mul_self, prod_const_one]
      exact_mod_cast this
    simp only [Equiv.coe_addLeft, ch_add]
    push_cast
    linear_combination (-(f (z + η) * (ch E η : ℂ))) * h2
  ext z z'
  simp only [flips_conj, kUnitary, toMatrix_phaseErrors, diagonal_conjTranspose,
    Matrix.smul_apply, Matrix.sum_apply, mul_diagonal, diagonal_mul, smul_eq_mul, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal]
  have h3 := sum_expect_mul_star (fun η => f (z + η)) fun η => f (z' + η)
  simp only [h1, star_mul', Complex.star_def, Complex.conj_ofReal] at h3
  rw [Fintype.expect_eq_sum_div_card] at h3
  calc _ = ((∑ η, f (z + η) * (starRingEnd ℂ) (f (z' + η))) / Fintype.card (ι → F2)) *
        ρ z z' := by
        rw [div_eq_inv_mul, mul_assoc, sum_mul]
        congr 1
        exact sum_congr rfl fun η _ => by ring
    _ = _ := by
        rw [← h3, sum_mul]
        refine sum_congr rfl fun E _ => ?_
        have h4 : (errorProbK J E : ℂ) = (𝔼 y, f y * (ch E y : ℂ)) *
            (starRingEnd ℂ) (𝔼 y, f y * (ch E y : ℂ)) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
        rw [h4]; ring

/-- **The Hamiltonian** `∑_T J_T Z_T`. -/
noncomputable def kHamiltonian (J : Finset ι → ℝ) : Matrix (ι → F2) (ι → F2) ℂ :=
  ∑ T, (J T : ℂ) • Pauli.toMatrix (phaseErrors T)

/-- `kUnitary J` is the evolution with `kHamiltonian J` for the time `1`. -/
theorem exp_kHamiltonian (J : Finset ι → ℝ) :
    NormedSpace.exp ((-Complex.I) • kHamiltonian J) = kUnitary J := by
  have h1 : (-Complex.I) • kHamiltonian J =
      diagonal fun z => -(Complex.I * (energyK J z : ℂ)) := by
    ext t s
    simp only [kHamiltonian, toMatrix_phaseErrors, Matrix.smul_apply, Matrix.sum_apply,
      diagonal_apply, smul_eq_mul, energyK]
    by_cases h : t = s
    · subst h
      simp only [ite_true]
      push_cast
      rw [show ∀ w : ℂ, -(Complex.I * w) = -Complex.I * w from fun w => by ring, mul_sum]
    · simp [h]
  rw [h1, Matrix.exp_diagonal, kUnitary]
  congr 1
  funext z
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

end KBodyPhases
