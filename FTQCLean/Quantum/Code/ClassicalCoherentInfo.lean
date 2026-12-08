/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.CoherentInfo
import QICLean.Entropy.Conditional.ConditionalEntropy

/-!
# The coherent information of a classical state is never positive

Gottesman (Section 9.3, after Definition 9.6) observes that the coherent information is minus
a conditional entropy, `I_c(ρ_{RQ}) = -S(R|Q)`, and that "the coherent information can never be
positive for a classical system": classically a conditional entropy is never negative.

This file proves the statement for every separable state
`ρ_{RQ} = ∑_j p_j σ_j ⊗ τ_j`, which contains all the classical states: by the concavity of the
conditional entropy (QICLean's mixture interval, a consequence of strong subadditivity),
`S(R|Q)_ρ ≥ ∑_j p_j S(R|Q)_{σ_j ⊗ τ_j} = ∑_j p_j S(σ_j) ≥ 0`. The classical case proper (a state
diagonal in a product basis, that is a probability distribution on `R × Q`) is the special case
`σ_j`, `τ_j` pure basis states.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 9.3, the remark on `I_c(ρ_{RQ}) = -S(R|Q)` after Definition 9.6.

## Main statements

* `coherentInfo_eq_neg_conditionalEntropy`: `I_c(ρ_{RQ}) = -S(R|Q)_ρ`.
* `coherentInfo_kronecker`: `I_c(σ ⊗ τ) = -S(σ)` for states `σ`, `τ`.
* `coherentInfo_separable_nonpos`: `I_c(ρ) ≤ 0` for every separable state.
* `coherentInfo_diagonal_nonpos`: `I_c(ρ) ≤ 0` for every classical state, diagonal in a product
  basis.
-/

open Matrix
open scoped Kronecker ComplexOrder

variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q]

/-- **The coherent information is minus the conditional entropy** (Gottesman, Section 9.3):
`I_c(ρ_{RQ}) = -S(R|Q)_ρ`. -/
theorem coherentInfo_eq_neg_conditionalEntropy {ρ : Matrix (R × Q) (R × Q) ℂ}
    (hρ : ρ.IsHermitian) : coherentInfo ρ = -Entropy.conditionalEntropy ρ hρ := by
  rw [coherentInfo, Entropy.conditionalEntropy, stateEntropy_eq hρ,
    stateEntropy_eq (partialTraceLeft_isHermitian hρ)]
  ring

/-- The conditional entropy of a product state is the entropy of the first factor:
`S(R|Q)_{σ ⊗ τ} = S(σ)`. -/
theorem conditionalEntropy_kronecker {σ : Matrix R R ℂ} {τ : Matrix Q Q ℂ} (hσ : σ.PosSemidef)
    (hτ : τ.PosSemidef) (hσ1 : σ.trace = 1) (hτ1 : τ.trace = 1) :
    Entropy.conditionalEntropy (σ ⊗ₖ τ) (hσ.kronecker hτ).isHermitian =
      vonNeumannEntropy σ hσ.isHermitian := by
  have hL : partialTraceLeft (σ ⊗ₖ τ) = τ := by
    rw [partialTraceLeft_kronecker, hσ1, one_smul]
  rw [Entropy.conditionalEntropy, vonNeumannEntropy_kronecker hσ hτ hσ1 hτ1,
    vonNeumannEntropy_congr hL _ hτ.isHermitian]
  ring

/-- The coherent information of a product state is `-S(σ) ≤ 0`: `Q` holds no information about
`R`. -/
theorem coherentInfo_kronecker {σ : Matrix R R ℂ} {τ : Matrix Q Q ℂ} (hσ : σ.PosSemidef)
    (hτ : τ.PosSemidef) (hσ1 : σ.trace = 1) (hτ1 : τ.trace = 1) :
    coherentInfo (σ ⊗ₖ τ) = -stateEntropy σ := by
  rw [coherentInfo_eq_neg_conditionalEntropy (hσ.kronecker hτ).isHermitian,
    conditionalEntropy_kronecker hσ hτ hσ1 hτ1, stateEntropy_eq hσ.isHermitian]

/-- **Separable states have nonpositive coherent information** (Gottesman, Section 9.3: "the
coherent information can never be positive for a classical system"). For a mixture
`ρ = ∑_j p_j σ_j ⊗ τ_j` of product states, `I_c(ρ) ≤ 0`. -/
theorem coherentInfo_separable_nonpos {ι : Type} [Fintype ι] (p : ι → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hp1 : ∑ j, p j = 1) (σ : ι → Matrix R R ℂ) (τ : ι → Matrix Q Q ℂ)
    (hσ : ∀ j, (σ j).PosSemidef) (hτ : ∀ j, (τ j).PosSemidef) (hσ1 : ∀ j, (σ j).trace = 1)
    (hτ1 : ∀ j, (τ j).trace = 1) :
    coherentInfo (∑ j, p j • (σ j ⊗ₖ τ j)) ≤ 0 := by
  have hρ : ∀ j, (σ j ⊗ₖ τ j).PosSemidef := fun j => (hσ j).kronecker (hτ j)
  have hρ1 : ∀ j, (σ j ⊗ₖ τ j).trace = 1 := fun j => by
    rw [trace_kronecker, hσ1, hτ1, one_mul]
  have h := (Entropy.conditionalEntropy_mixture_mem_Icc p hp hp1 _ hρ hρ1).1
  have hsum : 0 ≤ ∑ j, p j * Entropy.conditionalEntropy (σ j ⊗ₖ τ j) (hρ j).isHermitian := by
    refine Finset.sum_nonneg fun j _ => mul_nonneg (hp j) ?_
    rw [conditionalEntropy_kronecker (hσ j) (hτ j) (hσ1 j) (hτ1 j)]
    exact vonNeumannEntropy_nonneg_of_posSemidef_trace_one (hσ j) (hσ1 j)
  rw [coherentInfo_eq_neg_conditionalEntropy
    (posSemidef_sum _ fun j _ => (hρ j).smul (hp j)).isHermitian]
  linarith

/-- The pure basis state `|a⟩⟨a|`. -/
private noncomputable def basisState {A : Type} [DecidableEq A] (a : A) : Matrix A A ℂ :=
  diagonal fun b => if b = a then 1 else 0

private theorem posSemidef_basisState {A : Type} [DecidableEq A] (a : A) :
    (basisState a).PosSemidef := by
  unfold basisState
  exact posSemidef_diagonal_iff.2 fun b => by split_ifs <;> simp

private theorem trace_basisState {A : Type} [Fintype A] [DecidableEq A] (a : A) :
    (basisState a).trace = 1 := by
  simp [basisState, trace_diagonal]

/-- **Classical states have nonpositive coherent information** (Gottesman, Section 9.3). A state
diagonal in the product basis, `ρ = ∑_{r,q} P(r, q) |r q⟩⟨r q|` for a probability distribution
`P` on `R × Q`, has `I_c(ρ) ≤ 0`: its coherent information is minus the classical conditional
entropy `H(R|Q)`. -/
theorem coherentInfo_diagonal_nonpos (P : R × Q → ℝ) (hP : ∀ x, 0 ≤ P x)
    (hP1 : ∑ x, P x = 1) : coherentInfo (diagonal fun x => (P x : ℂ)) ≤ 0 := by
  have hdiag : (diagonal fun x => (P x : ℂ)) =
      ∑ x : R × Q, P x • (basisState x.1 ⊗ₖ basisState x.2) := by
    simp only [basisState, diagonal_kronecker_diagonal]
    ext y z
    rw [Matrix.sum_apply, diagonal_apply]
    simp only [Matrix.smul_apply, diagonal_apply]
    split_ifs with hyz
    · subst hyz
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hx
        have : ¬(y.1 = x.1 ∧ y.2 = x.2) := fun h => hx (Prod.ext h.1 h.2).symm
        by_cases h1 : y.1 = x.1 <;> by_cases h2 : y.2 = x.2 <;> simp_all
      · simp
    · simp
  rw [hdiag]
  exact coherentInfo_separable_nonpos P hP hP1 (fun x => basisState x.1)
    (fun x => basisState x.2) (fun x => posSemidef_basisState _)
    (fun x => posSemidef_basisState _) (fun x => trace_basisState _) (fun x => trace_basisState _)
