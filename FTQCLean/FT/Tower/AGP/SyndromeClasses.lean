/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Syndrome classes do not add in quadrature as operators (AGP, eq. (80))

Aliferis, Gottesman and Preskill, arXiv:quant-ph/0504218, §11.6, propose to improve the threshold
for local (coherent) noise as follows. Fault paths of an exRec with different error syndromes
"cannot interfere", because the syndrome is recorded on orthogonal measurement outcomes. So if the
bad paths split into `N` such classes of at most `M` terms of norm `e η²`, then
`‖B⁽¹⁾‖² ≤ N (M e η²)²` (eq. (80)), and `η₀⁻¹ = e M √N` (eq. (81)).

The recursion of their §11.3 needs this as an **operator** bound, for an arbitrary input of the
exRec. This file shows that the operator form fails, already for one syndrome bit.

## The example

- Three qubits `d₁ d₂ r`: two data qubits and a fresh record cell `r`.
- The syndrome `Z₁ Z₂` is written into `r` by `CNOT(d₁ → r) CNOT(d₂ → r)` (`ext`).
- Two Pauli faults before the extraction:
  - `X₁ X₂` commutes with `Z₁ Z₂`: syndrome class `0`;
  - `X₂` anticommutes with it: syndrome class `1`.
- With strength `η`, the fault-path operators are `Y₀ = η · ext ∘ X₁X₂` and `Y₁ = η · ext ∘ X₂`.

## Main results

* `AGP80.norm_Y₀`, `AGP80.norm_Y₁`: `‖Y₀‖ = ‖Y₁‖ = η`.
* `AGP80.eq80_operator_form_fails`: `‖Y₀ + Y₁‖ = ‖Y₀‖ + ‖Y₁‖ = 2 η`, so the quadrature bound
  `‖Y₀ + Y₁‖² ≤ ‖Y₀‖² + ‖Y₁‖²` of eq. (80) is false for `η > 0`.
  - The input `|++⟩|0⟩` is a superposition of both syndromes.
  - On it both faults act as the identity, so the two classes write the same records on different
    branches and add coherently.
* `AGP80.inner_Y_eq_zero_of_definite`, `AGP80.norm_add_sq_of_definite` (**what does hold**): on
  inputs of definite syndrome with a fresh record cell, the two classes write different records,
  their outputs are orthogonal, and the norms add in quadrature.

So eq. (80) holds for inputs of definite syndrome. It does not hold as the operator bound that the
level recursion needs. See `docs/paper-gaps/agp05_syndrome_classes.tex`.
-/

open scoped ComplexConjugate

namespace AGP80

/-- Basis states of `d₁ d₂ r`. -/
abbrev Bits := Bool × Bool × Bool

/-- The state space `ℂ^{2 ⊗ 3}`. -/
abbrev Q := EuclideanSpace ℂ Bits

/-- An involution of the basis gives a permutation of basis states. -/
def invol (f : Bits → Bits) (hf : ∀ i, f (f i) = i) : Bits ≃ Bits :=
  ⟨f, f, hf, hf⟩

/-- The syndrome extraction `CNOT(d₁ → r) CNOT(d₂ → r)`: `r ↦ r ⊕ d₁ ⊕ d₂`. -/
def ext : Bits ≃ Bits :=
  invol (fun i => (i.1, i.2.1, xor i.2.2 (xor i.1 i.2.1))) (by
    rintro ⟨a, b, r⟩; cases a <;> cases b <;> cases r <;> rfl)

/-- The Pauli fault `X₂`. -/
def x₂ : Bits ≃ Bits :=
  invol (fun i => (i.1, !i.2.1, i.2.2)) (by rintro ⟨a, b, r⟩; cases a <;> cases b <;> rfl)

/-- The Pauli fault `X₁ X₂`. -/
def x₁₂ : Bits ≃ Bits :=
  invol (fun i => (!i.1, !i.2.1, i.2.2)) (by rintro ⟨a, b, r⟩; cases a <;> cases b <;> rfl)

/-- The permutation operator of a basis permutation. -/
noncomputable def perm (e : Bits ≃ Bits) : Q →L[ℂ] Q :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearIsometry.toContinuousLinearMap

theorem perm_apply (e : Bits ≃ Bits) (v : Q) (i : Bits) : perm e v i = v (e.symm i) := by
  simp [perm, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

theorem norm_perm (e : Bits ≃ Bits) : ‖perm e‖ = 1 :=
  LinearIsometry.norm_toContinuousLinearMap _

theorem norm_perm_apply (e : Bits ≃ Bits) (v : Q) : ‖perm e v‖ = ‖v‖ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).norm_map v

/-- The fault path of class `0`: `η · ext ∘ X₁X₂`. -/
noncomputable def Y₀ (η : ℝ) : Q →L[ℂ] Q := (η : ℂ) • perm (x₁₂.trans ext)

/-- The fault path of class `1`: `η · ext ∘ X₂`. -/
noncomputable def Y₁ (η : ℝ) : Q →L[ℂ] Q := (η : ℂ) • perm (x₂.trans ext)

theorem norm_Y₀ {η : ℝ} (hη : 0 ≤ η) : ‖Y₀ η‖ = η := by
  rw [Y₀, norm_smul, norm_perm, mul_one, Complex.norm_real, Real.norm_of_nonneg hη]

theorem norm_Y₁ {η : ℝ} (hη : 0 ≤ η) : ‖Y₁ η‖ = η := by
  rw [Y₁, norm_smul, norm_perm, mul_one, Complex.norm_real, Real.norm_of_nonneg hη]

/-- The input `|++⟩|0⟩` (unnormalized): both syndromes, fresh record cell. -/
noncomputable def plus : Q := WithLp.toLp 2 (fun i : Bits => if i.2.2 = false then 1 else 0)

theorem Y₀_plus (η : ℝ) : Y₀ η plus = (η : ℂ) • perm ext plus := by
  ext ⟨a, b, r⟩
  simp only [Y₀, smul_apply, PiLp.smul_apply, perm_apply, plus]
  cases a <;> cases b <;> cases r <;> rfl

theorem Y₁_plus (η : ℝ) : Y₁ η plus = (η : ℂ) • perm ext plus := by
  ext ⟨a, b, r⟩
  simp only [Y₁, smul_apply, PiLp.smul_apply, perm_apply, plus]
  cases a <;> cases b <;> cases r <;> rfl

theorem plus_ne_zero : plus ≠ 0 := by
  intro h
  have := congrArg (fun v : Q => v (false, false, false)) h
  simp [plus] at this

/-- **The operator form of AGP eq. (80) fails.**

The fault paths `Y₀` (syndrome class `0`) and `Y₁` (syndrome class `1`) of strength `η > 0` add
coherently: `‖Y₀ + Y₁‖ = ‖Y₀‖ + ‖Y₁‖ = 2 η`. So the quadrature bound
`‖Y₀ + Y₁‖² ≤ ‖Y₀‖² + ‖Y₁‖²`, eq. (80) with `N = 2`, `M = 1`, is false.

The witness input `|++⟩|0⟩` has no definite syndrome. For inputs of definite syndrome the bound
holds (`norm_add_sq_of_definite`). -/
theorem eq80_operator_form_fails {η : ℝ} (hη : 0 < η) :
    ‖Y₀ η + Y₁ η‖ = ‖Y₀ η‖ + ‖Y₁ η‖ ∧ ‖Y₀ η + Y₁ η‖ = 2 * η ∧
      ¬ ‖Y₀ η + Y₁ η‖ ^ 2 ≤ ‖Y₀ η‖ ^ 2 + ‖Y₁ η‖ ^ 2 := by
  have h2 : ‖Y₀ η + Y₁ η‖ = 2 * η := by
    apply le_antisymm
    · calc ‖Y₀ η + Y₁ η‖ ≤ ‖Y₀ η‖ + ‖Y₁ η‖ := norm_add_le _ _
        _ = 2 * η := by rw [norm_Y₀ hη.le, norm_Y₁ hη.le]; ring
    · have hx : 0 < ‖plus‖ := norm_pos_iff.2 plus_ne_zero
      have happ : ‖(Y₀ η + Y₁ η) plus‖ = 2 * η * ‖plus‖ := by
        rw [add_apply, Y₀_plus, Y₁_plus, ← two_smul ℂ, smul_smul, norm_smul,
          norm_perm_apply]
        rw [show ‖(2 : ℂ) * (η : ℂ)‖ = 2 * η by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]; norm_num]
      have := (Y₀ η + Y₁ η).le_opNorm plus
      rw [happ] at this
      exact le_of_mul_le_mul_right this hx
  refine ⟨by rw [h2, norm_Y₀ hη.le, norm_Y₁ hη.le]; ring, h2, ?_⟩
  rw [h2, norm_Y₀ hη.le, norm_Y₁ hη.le]
  nlinarith

/-- An input of **definite syndrome** `σ` with a fresh record cell: it is supported on the basis
states with `d₁ ⊕ d₂ = σ` and `r = 0`. -/
def Definite (σ : Bool) (x : Q) : Prop :=
  ∀ i : Bits, x i ≠ 0 → i.2.2 = false ∧ xor i.1 i.2.1 = σ

/-- **The classes are orthogonal on inputs of definite syndrome**: class `0` writes the record
`σ`, class `1` writes `σ ⊕ 1`. -/
theorem inner_Y_eq_zero_of_definite {σ : Bool} {x : Q} (hx : Definite σ x) (η : ℝ) :
    inner ℂ (Y₀ η x) (Y₁ η x) = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨a, b, r⟩ := i
  simp only [Y₀, Y₁, smul_apply, PiLp.smul_apply, perm_apply, Equiv.symm_trans_apply]
  by_cases h0 : x (x₁₂.symm (ext.symm (a, b, r))) = 0
  · simp [h0]
  by_cases h1 : x (x₂.symm (ext.symm (a, b, r))) = 0
  · simp [h1]
  exfalso
  have k0 := hx _ h0
  have k1 := hx _ h1
  simp only [ext, x₁₂, x₂, invol, Equiv.coe_fn_symm_mk] at k0 k1
  cases a <;> cases b <;> cases r <;> cases σ <;> simp_all

/-- **Eq. (80) for inputs of definite syndrome**: the two classes add in quadrature. -/
theorem norm_add_sq_of_definite {σ : Bool} {x : Q} (hx : Definite σ x) (η : ℝ) :
    ‖(Y₀ η + Y₁ η) x‖ ^ 2 = ‖Y₀ η x‖ ^ 2 + ‖Y₁ η x‖ ^ 2 := by
  rw [add_apply, sq, sq, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (inner_Y_eq_zero_of_definite hx η)]

end AGP80
