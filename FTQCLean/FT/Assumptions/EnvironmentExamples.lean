/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Permutation
import QICLean.Algebra.PartialTrace

/-!
# Three examples of an environment

* An environment with memory produces noise that is not a composition of quantum channels of the
  system: the state of the system is lost to the environment in the first step and returned in
  the second.
* A strong interaction with a rare state of the environment is weak noise: the system suffers an
  arbitrary unitary error with the probability of the rare state, whatever the strength of the
  interaction.
* The interaction of a qubit with a harmonic oscillator through the position operator `a + a†` is
  unbounded, and it does not vanish on the vacuum of the oscillator.

## Main definitions

* `EnvironmentExamples.exchangeStep`: a system and an environment of the same dimension exchange
  their states.
* `EnvironmentExamples.controlledError V`: the error `V` occurs if the environment is in the state
  `1`.
* `EnvironmentExamples.position`: the operator `a + a†` on finite superpositions of the number
  states of an oscillator.

## Main statements

* `EnvironmentExamples.exchange_once`, `EnvironmentExamples.exchange_twice`,
  `EnvironmentExamples.not_exists_exchange_eq_comp`: non-Markovian noise is not a composition of
  maps of the system.
* `EnvironmentExamples.partialTraceRight_controlledError`: a rare state of the environment.
* `EnvironmentExamples.sqNorm_position_single`, `EnvironmentExamples.position_unbounded`,
  `EnvironmentExamples.sqNorm_position_vacuum`: the oscillator.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 1.4, p. 24; Section 15.8.5, pp. 318-319.
-/

open Matrix
open scoped Kronecker

namespace EnvironmentExamples

/-! ### An environment with memory -/

section Memory

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One time step in which the system and the environment exchange their states. -/
def exchangeStep (M : Matrix (n × n) (n × n) ℂ) : Matrix (n × n) (n × n) ℂ :=
  M.submatrix Prod.swap Prod.swap

omit [Fintype n] [DecidableEq n] in
theorem exchangeStep_kronecker (ρ σ : Matrix n n ℂ) : exchangeStep (ρ ⊗ₖ σ) = σ ⊗ₖ ρ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [exchangeStep, mul_comm]

/-- The exchange is the conjugation with a permutation matrix, a unitary evolution of the system
and the environment. -/
theorem exchangeStep_eq_conj (M : Matrix (n × n) (n × n) ℂ) :
    exchangeStep M = Equiv.Perm.permMatrix ℂ (Equiv.prodComm n n) * M *
      (Equiv.Perm.permMatrix ℂ (Equiv.prodComm n n))ᴴ := by
  rw [Matrix.conjTranspose_permMatrix, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

omit [DecidableEq n] in
/-- After one step the state of the system is that of the environment: the state `ρ` is lost. -/
theorem exchange_once (ρ σ : Matrix n n ℂ) (hρ : ρ.trace = 1) :
    partialTraceRight (exchangeStep (ρ ⊗ₖ σ)) = σ := by
  rw [exchangeStep_kronecker]
  ext i j
  rw [partialTraceRight_apply]
  simp only [kroneckerMap_apply]
  rw [← Finset.mul_sum]
  change σ i j * ρ.trace = σ i j
  rw [hρ, mul_one]

omit [DecidableEq n] in
/-- After two steps the system is again in its initial state. -/
theorem exchange_twice (ρ σ : Matrix n n ℂ) (hσ : σ.trace = 1) :
    partialTraceRight (exchangeStep (exchangeStep (ρ ⊗ₖ σ))) = ρ := by
  rw [exchangeStep_kronecker]
  exact exchange_once σ ρ hσ

omit [DecidableEq n] in
open scoped ComplexOrder in
/-- **Noise with memory is not described by quantum channels of the system** (Gottesman,
Section 1.4, p. 24): for a system of dimension at least two, there is no map `Λ` of the system
alone, let alone a quantum channel, that takes the state after the first step to the state after
the second step for every initial state of the system. -/
theorem not_exists_exchange_eq_comp [Nontrivial n] {σ : Matrix n n ℂ} (hσ : σ.trace = 1) :
    ¬ ∃ Λ : Matrix n n ℂ → Matrix n n ℂ, ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 →
      Λ (partialTraceRight (exchangeStep (ρ ⊗ₖ σ))) =
        partialTraceRight (exchangeStep (exchangeStep (ρ ⊗ₖ σ))) := by
  classical
  rintro ⟨Λ, h⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne n
  have key : ∀ c : n, Λ σ = Matrix.single c c 1 := by
    intro c
    have hp : (Matrix.single c c (1 : ℂ)).PosSemidef := by
      have h1 := posSemidef_vecMulVec_self_star (Pi.single c (1 : ℂ) : n → ℂ)
      have h2 : vecMulVec (Pi.single c (1 : ℂ) : n → ℂ) (star (Pi.single c 1)) =
          Matrix.single c c 1 := by
        rw [Pi.star_single, star_one, ← single_eq_single_vecMulVec_single]
      rwa [h2] at h1
    have ht : (Matrix.single c c (1 : ℂ)).trace = 1 := by simp
    have h3 := h _ hp ht
    rwa [exchange_once _ _ ht, exchange_twice _ _ hσ] at h3
  have h1 := congrFun (congrFun ((key a).symm.trans (key b)) a) a
  rw [single_apply_same, single_apply_of_ne _ _ _ _ _ (fun h ↦ hab h.1.symm)] at h1
  exact one_ne_zero h1

end Memory

/-! ### A strong interaction with a rare state -/

section RareState

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The evolution in which the system suffers `V` if the environment is in the state `1`, and
nothing if it is in the state `0`. -/
def controlledError (V : Matrix n n ℂ) : Matrix (n × Fin 2) (n × Fin 2) ℂ :=
  1 ⊗ₖ Matrix.single 0 0 1 + V ⊗ₖ Matrix.single 1 1 1

/-- **A strong interaction with a rare state of the environment is weak noise** (Gottesman,
Section 15.8.5, p. 318): if the environment is in the harmful state with probability `δ`, the
error `V`, which may affect every qubit of the computer, occurs with probability `δ`. The
strength of the interaction, which determines `V`, does not matter. For the consequence that
such noise on all qubits is not adversarial stochastic noise with a small rate, see
`AdversarialExamples.exists_card_not_isLocalStochastic_globalError`. -/
theorem partialTraceRight_controlledError (V ρ : Matrix n n ℂ) (δ : ℂ) :
    partialTraceRight (controlledError V * (ρ ⊗ₖ diagonal ![1 - δ, δ]) *
      (controlledError V)ᴴ) = (1 - δ) • ρ + δ • (V * ρ * Vᴴ) := by
  have hd : (diagonal ![1 - δ, δ] : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 - δ) • Matrix.single 0 0 1 + δ • Matrix.single 1 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h01 : ∀ i j : Fin 2, i ≠ j →
      (Matrix.single i i 1 : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single j j 1 = 0 := fun i j h ↦
    single_mul_single_of_ne _ _ _ _ h _
  have h1 : controlledError V * (ρ ⊗ₖ diagonal ![1 - δ, δ]) * (controlledError V)ᴴ =
      ρ ⊗ₖ ((1 - δ) • Matrix.single 0 0 1) + (V * ρ * Vᴴ) ⊗ₖ (δ • Matrix.single 1 1 1) := by
    rw [controlledError, hd, conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker,
      conjTranspose_one, conjTranspose_single, conjTranspose_single, star_one]
    simp only [Matrix.add_mul, Matrix.mul_add, kronecker_add, ← mul_kronecker_mul,
      Matrix.mul_smul, Matrix.smul_mul, single_mul_single_same, h01 0 1 zero_ne_one,
      h01 1 0 one_ne_zero, smul_zero, kronecker_zero, add_zero, zero_add,
      mul_one, Matrix.one_mul]
  rw [h1]
  ext i j
  simp [partialTraceRight_apply, mul_comm]

end RareState

/-! ### An oscillator -/

section Oscillator

/-- The position operator `a + a†` of a harmonic oscillator on the finite superpositions of number
states: `|k⟩` is mapped to `√k |k - 1⟩ + √(k + 1) |k + 1⟩`. In the spin-boson model a qubit is
coupled to it by `Z ⊗ (a + a†)`; since `Z` is unitary, the interaction has the norm of
`a + a†`. -/
noncomputable def position : (ℕ →₀ ℂ) →ₗ[ℂ] ℕ →₀ ℂ :=
  Finsupp.linearCombination ℂ fun k ↦
    Finsupp.single (k - 1) ((√k : ℝ) : ℂ) + Finsupp.single (k + 1) ((√(k + 1) : ℝ) : ℂ)

/-- The square of the norm of a finite superposition of number states. -/
noncomputable def sqNorm (f : ℕ →₀ ℂ) : ℝ := ∑ k ∈ f.support, ‖f k‖ ^ 2

theorem sqNorm_eq_sum {f : ℕ →₀ ℂ} {s : Finset ℕ} (h : f.support ⊆ s) :
    sqNorm f = ∑ k ∈ s, ‖f k‖ ^ 2 :=
  Finset.sum_subset h fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.1 hk]; simp

theorem sqNorm_single (k : ℕ) (c : ℂ) : sqNorm (Finsupp.single k c) = ‖c‖ ^ 2 := by
  rw [sqNorm_eq_sum Finsupp.support_single_subset, Finset.sum_singleton,
    Finsupp.single_eq_same]

/-- The image of the number state `|k⟩` has the square norm `2 k + 1`. -/
theorem sqNorm_position_single (k : ℕ) :
    sqNorm (position (Finsupp.single k 1)) = 2 * k + 1 := by
  have h1 : position (Finsupp.single k 1) =
      Finsupp.single (k - 1) ((√k : ℝ) : ℂ) + Finsupp.single (k + 1) ((√(k + 1) : ℝ) : ℂ) := by
    rw [position, Finsupp.linearCombination_single, one_smul]
  have hne : k - 1 ≠ k + 1 := by omega
  rw [h1, sqNorm_eq_sum (s := {k - 1, k + 1}) (Finsupp.support_add.trans
    (Finset.union_subset (Finsupp.support_single_subset.trans (by simp))
      (Finsupp.support_single_subset.trans (by simp)))), Finset.sum_pair hne]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
    Finsupp.single_eq_of_ne hne.symm, add_zero, zero_add, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  rw [Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt (by positivity)]
  ring

/-- **The interaction with an oscillator is unbounded** (Gottesman, Section 15.8.5, p. 319). -/
theorem position_unbounded (C : ℝ) :
    ∃ f : ℕ →₀ ℂ, sqNorm f = 1 ∧ C ^ 2 < sqNorm (position f) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (C ^ 2)
  refine ⟨Finsupp.single k 1, ?_, ?_⟩
  · rw [sqNorm_single, norm_one, one_pow]
  · rw [sqNorm_position_single]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith

/-- **The vacuum of an oscillator still interacts with the qubit** (Gottesman, Section 15.8.5,
p. 319): the position operator maps the vacuum to a state of norm one, not to zero. -/
theorem sqNorm_position_vacuum : sqNorm (position (Finsupp.single 0 1)) = 1 := by
  rw [sqNorm_position_single]
  norm_num

end Oscillator

end EnvironmentExamples
