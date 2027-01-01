/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Preparation.ThermalSyndromes
import FTQCLean.Stabilizer.Hilbert.AncillaMeasurement

/-!
# Weighted check Hamiltonians

The Hamiltonian pays `J j` on the negative eigenspace of check `G j`.
The matrix exponential is the product weight on joint syndromes. No
independence or positivity of the couplings is needed for this identity.
-/

open Matrix Finset
open scoped Matrix.Norms.Operator

namespace Pauli

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : κ → Pauli ι}

/-- The sum of penalties for violated checks, with `measProj (G j) 1 = (I − G j)/2`. -/
noncomputable def checkHamiltonian (G : κ → Pauli ι) (J : κ → ℝ) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  ∑ j, (J j : ℂ) • measProj (G j) 1

theorem checkHamiltonian_eq (hH : ∀ i, (G i).IsHermitian) (hc : ∀ i j, Commute (G i) (G j))
    (J : κ → ℝ) :
    checkHamiltonian G J = syndromeObservable G fun y => ↑(∑ j, if y j = 0 then 0 else J j) := by
  apply ext_syndromeSpace hH hc
  intro y v hv
  rw [checkHamiltonian, sum_mulVec, syndromeObservable_mulVec hH _ hv, Complex.ofReal_sum,
    Finset.sum_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mulVec, AncillaMeas.measProj_mulVec_of_mem_syndromeSpace hv j 1]
  rcases F2.eq_zero_or_eq_one (y j) with h | h <;> simp [h]

/-- The Gibbs operator of the check Hamiltonian, before trace normalization. -/
theorem exp_checkHamiltonian (hH : ∀ i, (G i).IsHermitian) (hc : ∀ i j, Commute (G i) (G j))
    (J : κ → ℝ) (β : ℝ) :
    NormedSpace.exp (((-β : ℝ) : ℂ) • checkHamiltonian G J) =
      checkBoltzmann G (fun j => Real.exp (-β * J j)) := by
  have hr := syndromeResolution hH hc
  rw [checkHamiltonian_eq hH hc, checkBoltzmann, syndromeObservable, syndromeObservable,
    ← hr.hom_apply, ← hr.hom_apply, ← map_smul, hr.exp_hom]
  congr 1
  funext y
  rw [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Finset.mul_sum,
    Real.exp_sum, F2.Boltzmann.weight]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  split <;> simp

end Pauli
