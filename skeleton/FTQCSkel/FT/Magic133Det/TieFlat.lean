/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Ancilla.StateStabilizer

/-!
# Product bases in which a stabilizer state has amplitudes of constant modulus (skeleton)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §13.3 (Lemma 13.5 for a code
without transversal Clifford gates) and §6.1 (stabilizer states). In the teleported measurement
of a logical Clifford involution, the ancilla pair that is not teleported through is read out
qubit by qubit. For the readout to carry no information on the cat value, the two possible
states of that pair must give every record with amplitudes of the same modulus. This file proves
that one-qubit gates achieve this: after Hadamard gates on a suitable set of qubits a stabilizer
state has no stabilizer element made of `Z` factors only, and then all its amplitudes in the
standard basis have the same modulus.

Unit `g13.tt_flat`.
-/

open Finset Matrix

namespace Magic133Det

open PauliFrame PauliFrame.Ancilla

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
/-- **A set of qubits for the Hadamard gates.** For an isotropic space `T` of Pauli classes there
is a set `H` of qubits such that no nonzero element of `T` has only `X` factors on `H` and only
`Z` factors off `H`. -/
theorem exists_hadamardSet {T : Submodule F2 (Symp Q F2)} (hT : T ≤ Symp.dual T) :
    ∃ H : Finset Q, ∀ v ∈ T, (∀ q ∈ H, Symp.z v q = 0) → (∀ q ∉ H, Symp.x v q = 0) → v = 0 := by
  classical
  let p : Finset Q → Prop := fun P => ∀ v ∈ T, (∀ q ∈ P, Symp.x v q = 0) → Symp.x v = 0
  obtain ⟨P, hP, hmin⟩ := Finset.exists_min_image (univ.filter p) Finset.card
    ⟨univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun v _ h => funext fun q => h q (mem_univ q)⟩⟩
  have hPp : p P := (Finset.mem_filter.1 hP).2
  refine ⟨Pᶜ, fun v hv hz hx => ?_⟩
  have hx' : Symp.x v = 0 := hPp v hv fun q hq => hx q (by simpa using hq)
  refine Symp.ext_xz (by rw [hx', map_zero]) (funext fun q₀ => ?_)
  rw [map_zero, Pi.zero_apply]
  by_cases hq₀ : q₀ ∈ P
  swap
  · exact hz q₀ (by simpa using hq₀)
  have hnot : ¬ p (P.erase q₀) := fun h =>
    absurd (hmin _ (Finset.mem_filter.2 ⟨mem_univ _, h⟩)) (not_le.2 (card_erase_lt_of_mem hq₀))
  simp only [p, not_forall] at hnot
  obtain ⟨w, hw, hw0, hwne⟩ := hnot
  have hwq : ∀ q ∈ P, q ≠ q₀ → Symp.x w q = 0 := fun q hq hne => hw0 q (mem_erase.2 ⟨hne, hq⟩)
  have hwq₀ : Symp.x w q₀ = 1 := by
    by_contra h
    exact hwne (hPp w hw fun q hq => if hne : q = q₀ then
      hne ▸ (F2.eq_zero_or_eq_one _).resolve_right h else hwq q hq hne)
  have hform : Symp.form w v = 0 := hT hv w hw
  rw [Symp.form_apply, hx', dotProduct_zero, zero_sub, neg_eq_zero, dotProduct,
    Finset.sum_eq_single q₀, hwq₀, one_mul] at hform
  · exact hform
  · intro q _ hne
    by_cases hq : q ∈ P
    · rw [hwq q hq hne, zero_mul]
    · rw [hz q (by simpa using hq), mul_zero]
  · exact fun h => absurd (mem_univ q₀) h

-- SKEL unit=g13.tt_flat size=M route=expectations of Z-type Paulis outside the stabilizer vanish
/-- **A stabilizer state without stabilizer elements of `Z` type has amplitudes of constant
modulus** in the standard basis. -/
theorem norm_apply_eq_of_forall_x_eq_zero {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0)
    (hT : IsStateHat (stateStab ζ).hat)
    (hZ : ∀ v ∈ (stateStab ζ).hat, Symp.x v = 0 → v = 0) (b b' : Q → F2) :
    ‖ζ b‖ = ‖ζ b'‖ := by
  sorry

-- SKEL unit=g13.tt_flat size=L route=Hadamard gates on the set of exists_hadamardSet
/-- **Every stabilizer state has amplitudes of constant modulus after one-qubit gates**: for a
nonzero state whose stabilizer space is its own dual there are one-qubit unitaries `W q` such
that all the amplitudes of `(⨂ W) ζ` in the standard basis have the same modulus. -/
theorem exists_flatBasis {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0) (hT : IsStateHat (stateStab ζ).hat) :
    ∃ W : Q → Matrix F2 F2 ℂ, (∀ q, W q ∈ Matrix.unitaryGroup F2 ℂ) ∧
      ∀ b b' : Q → F2, ‖(Matrix.piKron W *ᵥ ζ) b‖ = ‖(Matrix.piKron W *ᵥ ζ) b'‖ := by
  sorry

-- SKEL unit=g13.tt_flat size=M route=exists_flatBasis twice; equal norms give equal moduli
/-- **A common readout for two stabilizer states of the same norm**: there are one-qubit
unitaries `W₀ q`, `W₁ q` and phases `θ b` such that every amplitude of `(⨂ W₁) ζ₁` is the phase
`θ b` times the amplitude of `(⨂ W₀) ζ₀`. -/
theorem exists_readoutBasis {ζ₀ ζ₁ : (Q → F2) → ℂ} (hζ₀ : ζ₀ ≠ 0) (hζ₁ : ζ₁ ≠ 0)
    (hT₀ : IsStateHat (stateStab ζ₀).hat) (hT₁ : IsStateHat (stateStab ζ₁).hat)
    (hnorm : ∑ b, ‖ζ₀ b‖ ^ 2 = ∑ b, ‖ζ₁ b‖ ^ 2) :
    ∃ (W₀ W₁ : Q → Matrix F2 F2 ℂ) (θ : (Q → F2) → ℂ),
      (∀ q, W₀ q ∈ Matrix.unitaryGroup F2 ℂ) ∧ (∀ q, W₁ q ∈ Matrix.unitaryGroup F2 ℂ) ∧
      (∀ b, ‖θ b‖ = 1) ∧
      ∀ b, (Matrix.piKron W₁ *ᵥ ζ₁) b = θ b * (Matrix.piKron W₀ *ᵥ ζ₀) b := by
  sorry

end Magic133Det
