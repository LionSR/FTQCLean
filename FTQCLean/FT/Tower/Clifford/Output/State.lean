/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Clifford.PhaseThreshold

/-!
# The output state of a Clifford circuit with Pauli faults

The theorems of `FTQCLean.FT.Tower.Clifford.PhaseThreshold` concern the distribution of the
measurement records. An ancilla factory delivers a quantum state, so here the qubits after the
circuit are tested as well: `STower.Circuit.outVal C F w r` is `⟨0…0| K† w K |0…0⟩` summed over the
branches `K` with the record `r`, for a Pauli operator `w` with a phase. For all `w` these numbers
are the Pauli expectations of the unnormalized state after the circuit on the record `r`, so they
determine that state. The Heisenberg calculus of `FTQCLean.FT.Tower.Clifford.PhaseCircuit` starts
from any final operator, so no new calculus is needed.

## Main statements

* `STower.Circuit.fourier_outVal`: the Fourier transform of `outVal` in the record is the vacuum
  expectation of the Heisenberg evolution of `w`.
* `STower.Circuit.outVal_shift` (**the frame lemma for the output**): with Pauli faults `F`, the
  state on the record `r` is the ideal state on the record `r + C.frec F`, with the Pauli error
  `C.endFrame F`. This error depends on the faults only, not on the outcomes.
* `STower.sum_chiR_outVal_sft` (**the ideal output of `FT(C)`**): without faults, a Pauli operator
  on the output blocks of `FT(C)` that lifts `w₀` has the values of `w₀` on the output of `C`, on
  the decoded records.

## Restrictions

Pauli faults fixed in advance, and the Clifford circuits of `STower.Circuit`. The error of the
output after a decoding circuit is not treated here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 2.3, 3.1, 6.1 and 14.2; D. Gottesman, *Fault-Tolerant Quantum Computation
with Constant Overhead*, `arXiv:1310.2984v3`, Section 5 (the use: ancilla factories).
-/

open Finset Matrix

namespace STower

open CSSTower HTower

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- **The output of the circuit on the record `r`**, tested by the Pauli operator `w`: the sum of
`⟨0…0| K_mᴴ w K_m |0…0⟩` over the branches `m` with the record `r`. For all `w` these numbers are
the expectations of the Pauli operators in the unnormalized state of all qubits after the circuit
on the record `r`, so they determine it. -/
noncomputable def outVal (F : C.L → Fault) (w : PV C.Q) (r : C.L → Bool) : ℂ :=
  ∑ m, if C.qrecord F m = r then ((C.krausOf F m)ᴴ * pmat4 w * C.krausOf F m) 0 0 else 0

/-- **The output in the Heisenberg picture**: the Fourier transform of `outVal` in the record is the
vacuum expectation of the Heisenberg evolution of `w`. -/
theorem fourier_outVal (F : C.L → Fault) (w : PV C.Q) (a : C.L → Bool) :
    ∑ r, (chiR a r : ℂ) * C.outVal F w r =
      pmatO (sback C.basis C.had C.ph C.dg a F C.prog (some w)) 0 0 := by
  have h := heis_progS C.basis C.had C.ph C.dg a F C.prog C.nodup (some w)
  rw [C.toCircuit.length_prog] at h
  have h' := smul_right_injective _ (pow_ne_zero (Fintype.card C.L) (two_ne_zero : (2 : ℂ) ≠ 0)) h
  beta_reduce at h'
  rw [← h', Matrix.sum_apply]
  simp only [outVal, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_eq_single (C.qrecord F m)]
  · rw [ite_eq_left rfl, Matrix.smul_apply, smul_eq_mul]
    rfl
  · intro r _ hr
    rw [ite_eq_right (Ne.symm hr), mul_zero]
  · simp

/-- Complex functions of the records with the same Fourier transform are equal. -/
theorem _root_.STower.eq_of_sum_chiR_eq {L : Type} [Fintype L] [DecidableEq L]
    {μ ν : (L → Bool) → ℂ}
    (h : ∀ a, ∑ r, (chiR a r : ℂ) * μ r = ∑ r, (chiR a r : ℂ) * ν r) : μ = ν := by
  have hre : ∀ (μ : (L → Bool) → ℂ) a, (∑ r, (chiR a r : ℂ) * μ r).re =
      fhat (fun r => (μ r).re) a := fun μ a => by
    simp [fhat, Complex.re_sum, mul_comm]
  have him : ∀ (μ : (L → Bool) → ℂ) a, (∑ r, (chiR a r : ℂ) * μ r).im =
      fhat (fun r => (μ r).im) a := fun μ a => by
    simp [fhat, Complex.im_sum, mul_comm]
  have h1 := eq_of_fhat_eq fun a => (hre μ a).symm.trans ((congrArg _ (h a)).trans (hre ν a))
  have h2 := eq_of_fhat_eq fun a => (him μ a).symm.trans ((congrArg _ (h a)).trans (him ν a))
  exact funext fun r => Complex.ext (congrFun h1 r) (congrFun h2 r)

/-- **The final Pauli frame** of the faults `F`: the `X` and the `Z` part of the Pauli error that
the faults leave on the qubits after the circuit. -/
def endFrame (F : C.L → Fault) : (C.Q → Bool) × (C.Q → Bool) :=
  ((frun C.basis C.had C.ph F C.prog 0).1.v, (frun C.basis C.had C.ph F C.prog 0).2.v)

/-- The sign with which a Pauli error commutes with a Pauli operator. -/
def errSign {Q : Type} [Fintype Q] (e : (Q → Bool) × (Q → Bool)) (w : PV Q) : Bool :=
  e.1 ⬝ᵥ w.2.2 + e.2 ⬝ᵥ w.2.1

/-- **The frame lemma for the output**: with the Pauli faults `F`, the output on the record `r` is
the ideal output on the record `r + C.frec F` with the Pauli error `C.endFrame F`. -/
theorem outVal_shift (F : C.L → Fault) (w : PV C.Q) :
    C.outVal F w = fun r => F2.sign ℂ (F2.ofBool (errSign (C.endFrame F) w)) * C.outVal 0 w (r +
      C.frec F) := by
  refine eq_of_sum_chiR_eq fun a => ?_
  rw [C.fourier_outVal, sback_frame _ _ _ _ _ _ _ C.nodup, pmatO_addPh, phaseChar_sgn4, bf_add,
    F2.sign_add, Matrix.smul_apply, smul_eq_mul, ← C.fourier_outVal 0 w a, mul_sum]
  refine (Fintype.sum_equiv (Equiv.addRight (C.frec F)) _ _ fun r => ?_).symm
  have h2 : (chiR a (C.frec F) : ℂ) * chiR a (C.frec F) = 1 := by
    exact_mod_cast chiR_mul_self a (C.frec F)
  simp only [Equiv.coe_addRight, chiR_add, Complex.ofReal_mul, ← chiR_eq_sg]
  change (chiR a r : ℂ) * (F2.sign ℂ (F2.ofBool (errSign (C.endFrame F) w)) * C.outVal 0 w (r +
    C.frec F)) =
    (chiR a (C.frec F) : ℂ) * F2.sign ℂ (F2.ofBool (errSign (C.endFrame F) w)) *
      (chiR a r * chiR a (C.frec F) * C.outVal 0 w (r + C.frec F))
  linear_combination (-((chiR a r : ℂ) * F2.sign ℂ (F2.ofBool (errSign (C.endFrame F) w)) *
    C.outVal 0 w (r + C.frec F))) * h2

end Circuit

/-- **The ideal output of `FT(C)`**: if the operator `x₀` on the output of `FT(C)` lifts the
operator `w₀` on the output of `C`, and both vanish on the qubits on which no location of `C` acts,
then the values of `x₀` on the records of `FT(C)` have, at every admissible character `c`, the
Fourier transform of the values of `w₀` at the decoded character `aOf c`. -/
theorem sum_chiR_outVal_sft {Out : Type} (C : Circuit Out) (hC : PrepFirstS ∅ C.prog)
    (c : (sft C).L → Bool) (hc : Adm C.prog c) {w₀ : PV C.Q} {x₀ : PV (sft C).Q}
    (h₀ : Lift4 (P := C.prog) w₀ x₀)
    (hz : ∀ q, (∀ y ∈ C.prog, q ∉ y.2.supp) → (w₀.2.1 q = false ∧ w₀.2.2 q = false) ∧
      pU x₀ (Sum.inl q) = 0 ∧ pV x₀ (Sum.inl q) = 0) :
    ∑ r, (chiR c r : ℂ) * (sft C).outVal 0 x₀ r =
      ∑ r, (chiR (aOf C.prog c) r : ℂ) * C.outVal 0 w₀ r := by
  rw [(sft C).fourier_outVal, C.fourier_outVal]
  exact sback_sft C hC c hc h₀ hz

end STower
