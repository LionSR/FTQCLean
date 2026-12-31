/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.HierarchyLevels
import FTQCLean.FT.PairPhases
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Pair phases between random bit flips are a Pauli channel

* `twirl_pairUnitary`: **the evolution `U = exp (-i ∑ J (a, b) Z_a Z_b)` between a uniformly random
  string of bit flips and the same string is the Pauli channel with the `Z` errors `E` of the
  probability `errorProb J E`.** This is the usual Pauli twirl, for this evolution.
* `sum_errorProb`: the probabilities have the sum `1`.
-/

open Finset Matrix LocalDecoder
open scoped BigOperators

namespace PairPhases

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The evolution `exp (-i ∑ J (a, b) Z_a Z_b)`. -/
noncomputable def pairUnitary (J : ι × ι → ℝ) : Matrix (ι → F2) (ι → F2) ℂ :=
  diagonal fun z => Complex.exp (-(Complex.I * energy J z))

/-- The string of bit flips `X^η`. -/
def flips (η : ι → F2) : Pauli ι := ⟨η, 0, 0⟩

/-- The `Z` errors on the set `E`. -/
def phaseErrors (E : Finset ι) : Pauli ι := ⟨0, chi E, 0⟩

theorem sum_errorProb (J : ι × ι → ℝ) : ∑ E, errorProb J E = 1 := by
  unfold errorProb
  rw [sum_norm_sq_expect]
  have h1 : ∀ z : ι → F2, ‖Complex.exp (-(Complex.I * energy J z))‖ ^ 2 = 1 := fun z => by
    rw [show -(Complex.I * (energy J z : ℂ)) = ((-energy J z : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_pow]
  simp only [h1, Fintype.expect_const]

theorem errorProb_nonneg (J : ι × ι → ℝ) (E : Finset ι) : 0 ≤ errorProb J E := sq_nonneg _

theorem flips_conj (η : ι → F2) (g : (ι → F2) → ℂ) :
    Pauli.toMatrix (flips η) * diagonal g * Pauli.toMatrix (flips η) =
      diagonal fun z => g (z + η) := by
  have h1 : flips η * flips η = 1 := by
    refine GenPauli.ext (funext fun a => F2.add_self _) (funext fun a => F2.add_self _) ?_
    simp [flips]
  rw [Clifford.toMatrix_mul_diagonal, mul_assoc, ← map_mul, h1, map_one, mul_one]
  rfl

theorem toMatrix_phaseErrors (E : Finset ι) :
    Pauli.toMatrix (phaseErrors E) = diagonal fun z => (ch E z : ℂ) := by
  have h1 : ∀ x : F2, ((-1 : ℂ) ^ x.val) = (F2.sign ℝ x : ℂ) := by
    intro x
    fin_cases x
    · change ((-1 : ℂ) ^ 0) = ((if (0 : F2) = 0 then 1 else -1 : ℝ) : ℂ)
      rw [ite_eq_left rfl]; norm_num
    · change ((-1 : ℂ) ^ 1) = ((if (1 : F2) = 0 then 1 else -1 : ℝ) : ℂ)
      rw [ite_eq_right (by decide)]; norm_num
  have h2 : ∀ z : ι → F2, F2.sign ℝ (∑ a ∈ E, z a) = ch E z := fun z => by
    unfold ch
    induction E using Finset.induction_on with
    | empty => simp [F2.sign_eq_ite]
    | insert a E ha ih => rw [sum_insert ha, prod_insert ha, F2.sign_add, ih]
  ext t s
  rw [Pauli.toMatrix_apply, diagonal_apply]
  have h3 : (phaseErrors E).z ⬝ᵥ s = ∑ a ∈ E, s a := by
    simp [phaseErrors, dotProduct, chi, sum_ite_mem]
  rw [h3, h1, h2]
  by_cases h : t = s
  · subst h; simp [phaseErrors]
  · simp [phaseErrors, h]

omit [Fintype ι] [DecidableEq ι] in
theorem ch_add (E : Finset ι) (z η : ι → F2) : ch E (z + η) = ch E z * ch E η := by
  simp only [ch, Pi.add_apply, F2.sign_add, prod_mul_distrib]

/-- **Pair phases between random bit flips are a Pauli channel.** -/
theorem twirl_pairUnitary (J : ι × ι → ℝ) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    (Fintype.card (ι → F2) : ℂ)⁻¹ • ∑ η : ι → F2,
      (Pauli.toMatrix (flips η) * pairUnitary J * Pauli.toMatrix (flips η)) * ρ *
        (Pauli.toMatrix (flips η) * pairUnitary J * Pauli.toMatrix (flips η))ᴴ =
      ∑ E, (errorProb J E : ℂ) • (Pauli.toMatrix (phaseErrors E) * ρ *
        (Pauli.toMatrix (phaseErrors E))ᴴ) := by
  set f : (ι → F2) → ℂ := fun z => Complex.exp (-(Complex.I * energy J z)) with hf
  -- the Fourier coefficients of a translate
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
  simp only [flips_conj, pairUnitary, toMatrix_phaseErrors, diagonal_conjTranspose,
    Matrix.smul_apply, Matrix.sum_apply, mul_diagonal, diagonal_mul, smul_eq_mul, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal]
  have h3 := sum_expect_mul_star (fun η => f (z + η)) fun η => f (z' + η)
  simp only [h1, star_mul', Complex.star_def, Complex.conj_ofReal] at h3
  rw [Fintype.expect_eq_sum_div_card] at h3
  calc _ = ((∑ η, f (z + η) * (starRingEnd ℂ) (f (z' + η))) / Fintype.card (ι → F2)) * ρ z z' := by
        rw [div_eq_inv_mul, mul_assoc, sum_mul]
        congr 1
        exact sum_congr rfl fun η _ => by ring
    _ = _ := by
        rw [← h3, sum_mul]
        refine sum_congr rfl fun E _ => ?_
        have h4 : (errorProb J E : ℂ) = (𝔼 y, f y * (ch E y : ℂ)) *
            (starRingEnd ℂ) (𝔼 y, f y * (ch E y : ℂ)) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
        rw [h4]; ring

/-- **The Hamiltonian** `∑ J (a, b) Z_a Z_b`, over all ordered pairs of different qubits. -/
noncomputable def pairHamiltonian (J : ι × ι → ℝ) : Matrix (ι → F2) (ι → F2) ℂ :=
  ∑ p with p.1 ≠ p.2, (J p : ℂ) •
    (Pauli.toMatrix (phaseErrors {p.1}) * Pauli.toMatrix (phaseErrors {p.2}))

/-- `pairUnitary J` is the evolution with `pairHamiltonian J` for the time `1`. -/
theorem exp_pairHamiltonian (J : ι × ι → ℝ) :
    NormedSpace.exp ((-Complex.I) • pairHamiltonian J) = pairUnitary J := by
  have h1 : (-Complex.I) • pairHamiltonian J =
      diagonal fun z => -(Complex.I * (energy J z : ℂ)) := by
    ext t s
    simp only [pairHamiltonian, toMatrix_phaseErrors, diagonal_mul_diagonal, Matrix.smul_apply,
      Matrix.sum_apply, diagonal_apply, smul_eq_mul, energy]
    by_cases h : t = s
    · subst h
      simp [ch]
    · simp [h]
  rw [h1, Matrix.exp_diagonal, pairUnitary]
  congr 1
  funext z
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

end PairPhases
