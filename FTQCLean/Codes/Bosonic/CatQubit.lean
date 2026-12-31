/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.FT.Assumptions.NoiseModels
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# A bias-preserving CNOT gate with a cat qubit

On qubits every continuous implementation of the CNOT gate turns some phase error during the gate
into an error that is not a phase error (`BiasedNoise.exists_not_isDiag_midGateError_cnot`). This
file proves that the obstruction disappears when the target qubit is encoded in the
infinite-dimensional state space of a bosonic mode.

A state of the mode is the sequence of its amplitudes on the Fock basis. The qubit is spanned by the
coherent states `|α⟩` and `|-α⟩`, the computational basis states `|0⟩` and `|1⟩` (a cat qubit). The
gate is a rotation of the mode by the angle `π`, controlled by the control qubit: the evolution for
unit time under the Hamiltonian `-π |1⟩⟨1| ⊗ N` with `N` the number operator. At the end of the
rotation the target has gone from `|±α⟩` to `|∓α⟩` through the states `|±e^{iπt} α⟩` outside the
code.

The dominant error of the mode is photon loss. Its Kraus operators are products of powers of the
annihilation operator `a` and of `r^N`, the damping of the amplitude without a jump. Coherent states
are eigenvectors of `a`, so a loss at any time only multiplies the basis states by scalars.

## Main definitions

* `CatQubit.coherent α`: the coherent state `|α⟩`; `CatQubit.lower`: the operator `a`.
* `CatQubit.encode α`: the encoding of the target qubit in the span of `|α⟩` and `|-α⟩`.
* `CatQubit.gate t`: the evolution for time `t`.
* `CatQubit.Step`: a step of a noisy implementation: evolution for a time, loss of a photon,
  damping, or a phase error of the control qubit.

## Main statements

* `CatQubit.gate_one_encode`: the evolution for unit time is the CNOT gate on the encoded qubits.
* `CatQubit.exists_isDiag_run_encode`: **the implementation preserves the bias**. For any sequence
  of steps of total evolution time `1`, with any losses, damping and phase errors of the control
  before, during and after the gate, the result is the CNOT gate followed by a diagonal operator,
  that is by a phase error. The diagonal operator does not depend on the encoded state. The code
  after the gate has the damped amplitude.
* `CatQubit.gate_loss_gate_encode`: the phase error of one loss at time `t`.
* `CatQubit.hasSum_star_coherent_mul`: `⟨α|β⟩ = e^{-|α|²/2 - |β|²/2 + ᾱβ}`; so `|α⟩` and `|-α⟩` are
  independent for `α ≠ 0` and have overlap `e^{-2|α|²}`.
* `CatQubit.hasSum_star_catKet_mul`, `CatQubit.tendsto_catMix`: an orthonormal basis of the code
  that the gate exchanges in the same way, and that approaches `|±α⟩` for large `|α|`.

## Scope

A diagonal operator is a phase error in the basis `|α⟩`, `|-α⟩`, which is orthogonal only up to
`e^{-2|α|²}`; in the orthonormal basis `catKet` the errors are phase errors up to the change of
basis `catMix`, which tends to `1`. The control qubit is any qubit on which only phase errors act.
The stabilization that restores the amplitude after damping is not modelled.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.1. The scheme is that of S. Puri et al., *Bias-preserving gates with stabilized cat
qubits*, Science Advances 6, eaay5901 (2020).
-/

open Matrix

namespace CatQubit

/-! ### Coherent states -/

/-- The coherent state `|α⟩`, with amplitude `e^{-|α|²/2} αⁿ / √(n!)` on `|n⟩`. -/
noncomputable def coherent (α : ℂ) : ℕ → ℂ := fun n =>
  (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (α ^ n / (Real.sqrt n.factorial : ℂ))

/-- The annihilation operator, `(a ψ)(n) = √(n + 1) ψ(n + 1)`. -/
noncomputable def lower : (ℕ → ℂ) →ₗ[ℂ] ℕ → ℂ where
  toFun ψ n := (Real.sqrt (n + 1 : ℕ) : ℂ) * ψ (n + 1)
  map_add' ψ φ := by funext n; simp [mul_add]
  map_smul' c ψ := by funext n; simp [mul_left_comm]

theorem lower_apply (ψ : ℕ → ℂ) (n : ℕ) :
    lower ψ n = (Real.sqrt (n + 1 : ℕ) : ℂ) * ψ (n + 1) := rfl

/-- Coherent states are eigenvectors of the annihilation operator. -/
theorem lower_coherent (α : ℂ) : lower (coherent α) = α • coherent α := by
  funext n
  have h1 : (Real.sqrt (n + 1 : ℕ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero (by positivity)]
    positivity
  have h2 : (Real.sqrt n.factorial : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero (by positivity)]
    positivity
  rw [lower_apply, Pi.smul_apply, smul_eq_mul, coherent, coherent, Nat.factorial_succ, Nat.cast_mul,
    Real.sqrt_mul (by positivity), Complex.ofReal_mul, pow_succ' α n]
  field_simp

/-- The inner product of two coherent states, `⟨α|β⟩ = e^{-|α|²/2 - |β|²/2 + ᾱβ}`. -/
theorem hasSum_star_coherent_mul (α β : ℂ) :
    HasSum (fun n => star (coherent α n) * coherent β n)
      (Complex.exp (-(‖α‖ ^ 2 / 2) - ‖β‖ ^ 2 / 2 + star α * β)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (star α * β)).mul_left
    ((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖β‖ ^ 2 / 2)) : ℂ))
  rw [← Complex.exp_eq_exp_ℂ] at h
  convert h using 1
  · funext n
    have h2 : (Real.sqrt n.factorial : ℂ) * (Real.sqrt n.factorial : ℂ) = n.factorial := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
    have h3 : ∀ r : ℝ, star (r : ℂ) = r := Complex.conj_ofReal
    rw [coherent, coherent, star_mul', star_div₀, star_pow, h3, h3, mul_mul_mul_comm,
      div_mul_div_comm, h2, mul_pow]
  · rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- Coherent states are normalized. -/
theorem hasSum_star_coherent_mul_self (α : ℂ) :
    HasSum (fun n => star (coherent α n) * coherent α n) 1 := by
  have h := hasSum_star_coherent_mul α α
  have h1 : star α * α = (‖α‖ : ℂ) ^ 2 := Complex.conj_mul' α
  rwa [h1, show -((‖α‖ : ℂ) ^ 2 / 2) - (‖α‖ : ℂ) ^ 2 / 2 + (‖α‖ : ℂ) ^ 2 = 0 by ring,
    Complex.exp_zero] at h

/-- The overlap of the two basis states is `e^{-2|α|²}`. -/
theorem hasSum_star_coherent_mul_neg (α : ℂ) :
    HasSum (fun n => star (coherent α n) * coherent (-α) n) (Real.exp (-(2 * ‖α‖ ^ 2)) : ℂ) := by
  have h := hasSum_star_coherent_mul α (-α)
  have h1 : star α * -α = -(‖α‖ : ℂ) ^ 2 := by rw [mul_neg]; exact congrArg _ (Complex.conj_mul' α)
  rw [h1, norm_neg] at h
  convert h using 1
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- For `α ≠ 0` the coherent states `|α⟩` and `|-α⟩` are linearly independent, so the code is two
dimensional. -/
theorem linearIndependent_coherent {α : ℂ} (hα : α ≠ 0) :
    LinearIndependent ℂ ![coherent α, coherent (-α)] := by
  have he : (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact (Real.exp_pos _).ne'
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coherent, norm_neg, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, div_one,
    mul_one, Pi.zero_apply] at h0 h1
  have h2 : s + t = 0 := by
    rw [← add_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_right he
  have h3 : s - t = 0 := by
    have h4 : (s - t) * ((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * α) = 0 := by
      rw [← h1]; ring
    exact (mul_eq_zero.1 h4).resolve_right (mul_ne_zero he hα)
  constructor
  · linear_combination (h2 + h3) / 2
  · linear_combination (h2 - h3) / 2

/-! ### The gate -/

/-- The phase `e^{iπ t x}` that the rotation gives to the amplitude of the target when the control
is `x`. -/
noncomputable def rot (t : ℝ) (x : ZMod 2) : ℂ :=
  Complex.exp (Complex.I * (Real.pi * t * x.val : ℝ))

theorem norm_rot (t : ℝ) (x : ZMod 2) : ‖rot t x‖ = 1 := by
  rw [rot, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem rot_zero (x : ZMod 2) : rot 0 x = 1 := by simp [rot]

theorem rot_add (s t : ℝ) (x : ZMod 2) : rot (s + t) x = rot s x * rot t x := by
  rw [rot, rot, rot, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_sgn (y : ZMod 2) : ‖F2.sign ℂ y‖ = 1 := by simp [F2.sign]

theorem rot_one_mul_sgn (x y : ZMod 2) : rot 1 x * F2.sign ℂ y = F2.sign ℂ (y + x) := by
  have h : rot 1 x = F2.sign ℂ x := by
    rcases F2.eq_zero_or_eq_one x with rfl | rfl
    · simp [rot, F2.sign]
    · rw [rot, F2.sign, show (1 : ZMod 2).val = 1 from rfl, Nat.cast_one, mul_one, mul_one,
        mul_comm,
        Complex.exp_pi_mul_I, pow_one]
  rw [h]
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    simp [F2.sign, show (1 : ZMod 2).val = 1 from rfl, show (1 : ZMod 2) + 1 = 0 from rfl]

/-- The evolution for time `t` under the Hamiltonian `-π |1⟩⟨1| ⊗ N`, on states of the control qubit
and the mode: `|x⟩|n⟩ ↦ e^{iπ t x n} |x⟩|n⟩`. -/
noncomputable def gate (t : ℝ) (Ψ : ZMod 2 × ℕ → ℂ) : ZMod 2 × ℕ → ℂ :=
  fun p => rot t p.1 ^ p.2 * Ψ p

theorem gate_zero (Ψ : ZMod 2 × ℕ → ℂ) : gate 0 Ψ = Ψ := by
  funext p
  rw [gate, rot_zero, one_pow, one_mul]

theorem gate_gate (s t : ℝ) (Ψ : ZMod 2 × ℕ → ℂ) : gate s (gate t Ψ) = gate (s + t) Ψ := by
  funext p
  rw [gate, gate, gate, rot_add, mul_pow, mul_assoc]

/-- The evolution preserves the absolute value of every amplitude, so it is unitary. -/
theorem norm_gate_apply (t : ℝ) (Ψ : ZMod 2 × ℕ → ℂ) (p : ZMod 2 × ℕ) : ‖gate t Ψ p‖ = ‖Ψ p‖ := by
  rw [gate, norm_mul, norm_pow, norm_rot, one_pow, one_mul]

/-- The amplitudes evolve continuously. -/
theorem continuous_gate_apply (Ψ : ZMod 2 × ℕ → ℂ) (p : ZMod 2 × ℕ) :
    Continuous fun t => gate t Ψ p := by
  unfold gate rot
  fun_prop

/-- The state of the control qubit and the mode at time `t` of the rotation, for the amplitude `β`:
the target state `|y⟩` is the coherent state `|e^{iπ t x} (-1)^y β⟩` when the control is `x`. -/
noncomputable def encodeAt (t : ℝ) (β : ℂ) (ψ : ZMod 2 × ZMod 2 → ℂ) : ZMod 2 × ℕ → ℂ :=
  fun p => ∑ y, ψ (p.1, y) * coherent (rot t p.1 * F2.sign ℂ y * β) p.2

/-- **The encoding**: the control qubit is not encoded, the target state `|y⟩` is the coherent state
`|(-1)^y α⟩`. -/
noncomputable def encode (α : ℂ) (ψ : ZMod 2 × ZMod 2 → ℂ) : ZMod 2 × ℕ → ℂ :=
  fun p => ∑ y, ψ (p.1, y) * coherent (F2.sign ℂ y * α) p.2

theorem encodeAt_zero (α : ℂ) (ψ : ZMod 2 × ZMod 2 → ℂ) : encodeAt 0 α ψ = encode α ψ := by
  funext p
  simp only [encodeAt, encode, rot_zero, one_mul]

theorem cnot_mulVec_apply (ψ : ZMod 2 × ZMod 2 → ℂ) (q : ZMod 2 × ZMod 2) :
    (BiasedNoise.cnot *ᵥ ψ) q = ψ (BiasedNoise.cnotPerm q) := by
  simp [BiasedNoise.cnot, mulVec, dotProduct]

/-- After unit time the state is the encoded image of the CNOT gate. -/
theorem encodeAt_one (α : ℂ) (ψ : ZMod 2 × ZMod 2 → ℂ) :
    encodeAt 1 α ψ = encode α (BiasedNoise.cnot *ᵥ ψ) := by
  funext ⟨x, n⟩
  simp only [encodeAt, encode, cnot_mulVec_apply, rot_one_mul_sgn, BiasedNoise.cnotPerm]
  refine Fintype.sum_equiv (Equiv.addRight x) _ _ fun y => ?_
  simp only [Equiv.coe_addRight]
  rw [add_assoc, F2.add_self, add_zero]

/-- A rotation of the mode maps a coherent state to a coherent state. -/
theorem rot_pow_mul_coherent (t : ℝ) (x : ZMod 2) (β : ℂ) (n : ℕ) :
    rot t x ^ n * coherent β n = coherent (rot t x * β) n := by
  rw [coherent, coherent, norm_mul, norm_rot, one_mul, mul_pow]
  ring

theorem gate_encodeAt (s t : ℝ) (β : ℂ) (ψ : ZMod 2 × ZMod 2 → ℂ) :
    gate s (encodeAt t β ψ) = encodeAt (t + s) β ψ := by
  funext p
  rw [gate, encodeAt, encodeAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_left_comm, rot_pow_mul_coherent, add_comm t s, rot_add, mul_assoc, mul_assoc, mul_assoc]

/-- **The gate.** The evolution for unit time is the CNOT gate on the encoded qubits. -/
theorem gate_one_encode (α : ℂ) (ψ : ZMod 2 × ZMod 2 → ℂ) :
    gate 1 (encode α ψ) = encode α (BiasedNoise.cnot *ᵥ ψ) := by
  rw [← encodeAt_zero, gate_encodeAt, zero_add, encodeAt_one]

/-! ### Errors -/

/-- Loss of a photon of the target mode: the annihilation operator on the mode. -/
noncomputable def loss (Ψ : ZMod 2 × ℕ → ℂ) : ZMod 2 × ℕ → ℂ :=
  fun p => lower (fun n => Ψ (p.1, n)) p.2

/-- Damping of the target mode without a loss: the operator `r^N`. -/
def damp (r : ℝ) (Ψ : ZMod 2 × ℕ → ℂ) : ZMod 2 × ℕ → ℂ := fun p => (r : ℂ) ^ p.2 * Ψ p

/-- A diagonal operator on the control qubit. -/
def controlPhase (d : ZMod 2 → ℂ) (Ψ : ZMod 2 × ℕ → ℂ) : ZMod 2 × ℕ → ℂ := fun p => d p.1 * Ψ p

theorem loss_encodeAt (t : ℝ) (β : ℂ) (ψ : ZMod 2 × ZMod 2 → ℂ) :
    loss (encodeAt t β ψ) = encodeAt t β fun q => rot t q.1 * F2.sign ℂ q.2 * β * ψ q := by
  funext ⟨x, n⟩
  have h : (fun n => encodeAt t β ψ (x, n)) =
      ∑ y, ψ (x, y) • coherent (rot t x * F2.sign ℂ y * β) := by
    funext n
    simp only [encodeAt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [loss, h, map_sum, Finset.sum_apply, encodeAt]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, lower_coherent, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Damping maps a coherent state to a multiple of a coherent state of smaller amplitude. -/
theorem pow_mul_coherent (r : ℝ) (β : ℂ) (n : ℕ) :
    (r : ℂ) ^ n * coherent β n =
      (Real.exp (-((1 - r ^ 2) * ‖β‖ ^ 2 / 2)) : ℂ) * coherent (r * β) n := by
  have h : Real.exp (-(‖β‖ ^ 2 / 2)) =
      Real.exp (-((1 - r ^ 2) * ‖β‖ ^ 2 / 2)) * Real.exp (-(‖(r : ℂ) * β‖ ^ 2 / 2)) := by
    rw [← Real.exp_add, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  rw [coherent, coherent, h, mul_pow, Complex.ofReal_mul]
  ring

theorem damp_encodeAt (r t : ℝ) (β : ℂ) (ψ : ZMod 2 × ZMod 2 → ℂ) :
    damp r (encodeAt t β ψ) = encodeAt t (r * β) fun q =>
      (Real.exp (-((1 - r ^ 2) * ‖β‖ ^ 2 / 2)) : ℂ) * ψ q := by
  funext p
  rw [damp, encodeAt, encodeAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_left_comm, pow_mul_coherent, norm_mul, norm_mul, norm_rot, norm_sgn, one_mul, one_mul,
    mul_left_comm (r : ℂ)]
  ring

theorem controlPhase_encodeAt (d : ZMod 2 → ℂ) (t : ℝ) (β : ℂ) (ψ : ZMod 2 × ZMod 2 → ℂ) :
    controlPhase d (encodeAt t β ψ) = encodeAt t β fun q => d q.1 * ψ q := by
  funext p
  rw [controlPhase, encodeAt, encodeAt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm

/-- **One loss during the gate.** If a photon is lost at time `t`, the result is the CNOT gate
followed by the phase error `α (-1)^{x + y} e^{iπ t x}` on the basis states `|x⟩|y⟩`. For `t = 0`
and `t = 1` this is `α (Z ⊗ Z)` and `α (I ⊗ Z)`. -/
theorem gate_loss_gate_encode (α : ℂ) (t : ℝ) (ψ : ZMod 2 × ZMod 2 → ℂ) :
    gate (1 - t) (loss (gate t (encode α ψ))) =
      encode α (diagonal (fun q => α * F2.sign ℂ (q.1 + q.2) * rot t q.1) *ᵥ
        (BiasedNoise.cnot *ᵥ ψ)) := by
  rw [← encodeAt_zero, gate_encodeAt, loss_encodeAt, gate_encodeAt, zero_add, add_sub_cancel,
    encodeAt_one]
  congr 1
  funext ⟨x, y⟩
  simp only [mulVec_diagonal, cnot_mulVec_apply, BiasedNoise.cnotPerm]
  rw [add_comm x y]
  ring

/-- A step of a noisy implementation of the gate. -/
inductive Step
  /-- Evolution for a time `s`. -/
  | evolve (s : ℝ)
  /-- Loss of a photon of the target mode. -/
  | loss
  /-- Damping of the target mode by the factor `r`. -/
  | damp (r : ℝ)
  /-- A diagonal operator on the control qubit. -/
  | phase (d : ZMod 2 → ℂ)

/-- The operator of a step. -/
noncomputable def Step.act : Step → (ZMod 2 × ℕ → ℂ) → ZMod 2 × ℕ → ℂ
  | .evolve s => gate s
  | .loss => CatQubit.loss
  | .damp r => CatQubit.damp r
  | .phase d => controlPhase d

/-- The evolution time of a step. -/
def Step.time : Step → ℝ
  | .evolve s => s
  | _ => 0

/-- The factor by which a step reduces the amplitude of the code. -/
def Step.factor : Step → ℝ
  | .damp r => r
  | _ => 1

/-- The operator of a sequence of steps, the first step of the list first. -/
noncomputable def run (l : List Step) (Ψ : ZMod 2 × ℕ → ℂ) : ZMod 2 × ℕ → ℂ :=
  l.foldl (fun Φ s => s.act Φ) Ψ

/-- Every sequence of steps multiplies the basis states by scalars that do not depend on the
state. -/
theorem exists_run_encodeAt (l : List Step) (t : ℝ) (β : ℂ) :
    ∃ D : ZMod 2 × ZMod 2 → ℂ, ∀ ψ, run l (encodeAt t β ψ) =
      encodeAt (t + (l.map Step.time).sum) ((l.map Step.factor).prod * β) fun q => D q * ψ q := by
  induction l generalizing t β with
  | nil => exact ⟨1, fun ψ => by simp [run]⟩
  | cons s l ih =>
    obtain ⟨D₁, hD₁⟩ : ∃ D₁ : ZMod 2 × ZMod 2 → ℂ, ∀ ψ, s.act (encodeAt t β ψ) =
        encodeAt (t + s.time) (s.factor * β) fun q => D₁ q * ψ q := by
      cases s with
      | evolve s => exact ⟨1, fun ψ => by simp [Step.act, Step.time, Step.factor, gate_encodeAt]⟩
      | loss => exact ⟨_, fun ψ => by
          simpa [Step.act, Step.time, Step.factor] using loss_encodeAt t β ψ⟩
      | damp r => exact ⟨_, fun ψ => by
          simpa [Step.act, Step.time, Step.factor] using damp_encodeAt r t β ψ⟩
      | phase d => exact ⟨fun q => d q.1, fun ψ => by
          simpa [Step.act, Step.time, Step.factor] using controlPhase_encodeAt d t β ψ⟩
    obtain ⟨D₂, hD₂⟩ := ih (t + s.time) (s.factor * β)
    refine ⟨fun q => D₂ q * D₁ q, fun ψ => ?_⟩
    have h : run (s :: l) (encodeAt t β ψ) = run l (s.act (encodeAt t β ψ)) := rfl
    rw [h, hD₁, hD₂, List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, add_assoc]
    push_cast
    simp only [mul_assoc, mul_left_comm]

/-- **The CNOT gate on a cat qubit preserves the bias.** Let `l` be any sequence of steps with total
evolution time `1`: the rotation, interrupted at any times, before, during and after the gate, by
losses of photons, damping of the mode and phase errors of the control qubit. The result on the
encoded qubits is the CNOT gate followed by a diagonal operator `E`, a phase error, in the code
whose amplitude is reduced by the damping. The operator `E` does not depend on the encoded state. -/
theorem exists_isDiag_run_encode (l : List Step) (hl : (l.map Step.time).sum = 1) (α : ℂ) :
    ∃ E : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ, E.IsDiag ∧ ∀ ψ,
      run l (encode α ψ) =
        encode ((l.map Step.factor).prod * α) (E *ᵥ (BiasedNoise.cnot *ᵥ ψ)) := by
  obtain ⟨D, hD⟩ := exists_run_encodeAt l 0 α
  refine ⟨diagonal fun q => D (BiasedNoise.cnotPerm q), isDiag_diagonal _, fun ψ => ?_⟩
  rw [← encodeAt_zero, hD, hl, zero_add, encodeAt_one]
  congr 1
  funext q
  rw [mulVec_diagonal, cnot_mulVec_apply, cnot_mulVec_apply]

/-! ### An orthonormal basis of the code -/

/-- The change of basis from the coherent states with overlap `s` to an orthonormal basis. -/
noncomputable def catMix (s : ℝ) : Matrix (ZMod 2) (ZMod 2) ℝ :=
  of fun y z => ((Real.sqrt (1 + s))⁻¹ + (if y = z then 1 else -1) * (Real.sqrt (1 - s))⁻¹) / 2

/-- The orthonormal basis states of the cat qubit. -/
noncomputable def catKet (α : ℂ) (y : ZMod 2) : ℕ → ℂ :=
  fun n => ∑ z, (catMix (Real.exp (-(2 * ‖α‖ ^ 2))) y z : ℂ) * coherent (F2.sign ℂ z * α) n

/-- **The basis `catKet` is orthonormal.** -/
theorem hasSum_star_catKet_mul {α : ℂ} (hα : α ≠ 0) (y y' : ZMod 2) :
    HasSum (fun n => star (catKet α y n) * catKet α y' n) (if y = y' then 1 else 0) := by
  set s := Real.exp (-(2 * ‖α‖ ^ 2)) with hs
  have hs1 : s < 1 := by
    rw [hs, Real.exp_lt_one_iff]
    have : 0 < ‖α‖ := norm_pos_iff.2 hα
    nlinarith [sq_pos_of_pos this]
  have hs0 : 0 < s := Real.exp_pos _
  have hov : ∀ z z' : ZMod 2, HasSum
      (fun n => star (coherent (F2.sign ℂ z * α) n) * coherent (F2.sign ℂ z' * α) n)
      ((if z = z' then 1 else s : ℝ) : ℂ) := by
    intro z z'
    have h1 : F2.sign ℂ (0 : ZMod 2) * α = α := by simp [F2.sign]
    have h2 : F2.sign ℂ (1 : ZMod 2) * α = -α := by simp [F2.sign,
      show (1 : ZMod 2).val = 1 from rfl]
    rcases F2.eq_zero_or_eq_one z with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one z' with rfl | rfl
    · simpa using hasSum_star_coherent_mul_self (F2.sign ℂ (0 : ZMod 2) * α)
    · rw [h1, h2, ite_eq_right (by decide)]
      exact hasSum_star_coherent_mul_neg α
    · rw [h1, h2, ite_eq_right (by decide)]
      simpa [hs] using hasSum_star_coherent_mul_neg (-α)
    · simpa using hasSum_star_coherent_mul_self (F2.sign ℂ (1 : ZMod 2) * α)
  have key : HasSum (fun n => star (catKet α y n) * catKet α y' n)
      (∑ z, ∑ z', (catMix s y z : ℂ) * (catMix s y' z' : ℂ) *
        ((if z = z' then 1 else s : ℝ) : ℂ)) := by
    refine (hasSum_sum fun z _ => hasSum_sum fun z' _ =>
      (hov z z').mul_left ((catMix s y z : ℂ) * (catMix s y' z' : ℂ))).congr_fun fun n => ?_
    rw [catKet, catKet, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
    rw [star_mul', show star ((catMix s y z : ℝ) : ℂ) = catMix s y z from Complex.conj_ofReal _]
    ring
  convert key using 1
  have ha : (Real.sqrt (1 + s))⁻¹ * (Real.sqrt (1 + s))⁻¹ * (1 + s) = 1 := by
    have h := Real.mul_self_sqrt (show 0 ≤ 1 + s by linarith)
    have h0 : Real.sqrt (1 + s) ≠ 0 := by rw [Real.sqrt_ne_zero (by linarith)]; linarith
    nth_rewrite 3 [← h]
    field_simp
  have hb : (Real.sqrt (1 - s))⁻¹ * (Real.sqrt (1 - s))⁻¹ * (1 - s) = 1 := by
    have h := Real.mul_self_sqrt (show 0 ≤ 1 - s by linarith)
    have h0 : Real.sqrt (1 - s) ≠ 0 := by rw [Real.sqrt_ne_zero (by linarith)]; linarith
    nth_rewrite 3 [← h]
    field_simp
  have hreal : ∑ z, ∑ z', catMix s y z * catMix s y' z' * (if z = z' then 1 else s : ℝ) =
      if y = y' then 1 else 0 := by
    set a := (Real.sqrt (1 + s))⁻¹
    set b := (Real.sqrt (1 - s))⁻¹
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    simp only [huniv, Finset.sum_pair h01, catMix, of_apply]
    rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one y' with rfl | rfl <;>
      simp only [h01, h01.symm, ite_true, ite_false]
    · linear_combination (ha + hb) / 2
    · linear_combination (ha - hb) / 2
    · linear_combination (ha - hb) / 2
    · linear_combination (ha + hb) / 2
  rw [show (if y = y' then 1 else 0 : ℂ) = ((if y = y' then 1 else 0 : ℝ) : ℂ) by
    split_ifs <;> simp, ← hreal]
  push_cast
  rfl

/-- The change of basis commutes with the exchange of the two basis states, so the evolution for
unit time is the CNOT gate also in the basis `catKet`. -/
theorem catMix_add_one (s : ℝ) (y z : ZMod 2) : catMix s (y + 1) (z + 1) = catMix s y z := by
  simp only [catMix, of_apply, add_left_inj]

/-- For large amplitudes the orthonormal basis approaches the coherent states: the change of basis
tends to the identity. -/
theorem tendsto_catMix :
    Filter.Tendsto (fun r : ℝ => catMix (Real.exp (-(2 * r ^ 2)))) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun r : ℝ => Real.exp (-(2 * r ^ 2))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop two_pos)
  have h2 : ContinuousAt catMix 0 := by
    refine continuousAt_pi.2 fun y => continuousAt_pi.2 fun z => ?_
    have h3 : ContinuousAt (fun s : ℝ => (Real.sqrt (1 + s))⁻¹) 0 :=
      ContinuousAt.inv₀ (by fun_prop) (by simp)
    have h4 : ContinuousAt (fun s : ℝ => (Real.sqrt (1 - s))⁻¹) 0 :=
      ContinuousAt.inv₀ (by fun_prop) (by simp)
    exact (h3.add (h4.const_mul _)).div_const 2
  have h0 : catMix 0 = 1 := by
    ext y z
    rw [catMix, of_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [← h0]
  exact h2.tendsto.comp h1

end CatQubit
