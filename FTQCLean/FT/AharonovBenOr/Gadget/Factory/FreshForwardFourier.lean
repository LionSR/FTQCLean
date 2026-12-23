/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.FreshFourierFault

/-! # Joint phase headroom for an active forward-factor replacement -/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryFreshFourierFault

open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations
open FactoryTerminalWeylBudget (terminalMatrix terminalMatrix_span terminalAction wordAction_pauli)

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Dit" => ZMod p

/-- After the dit half has removed shifts, an input may still carry an
older phase profile `z`. If every phase from the forward replacement
fits the same distance budget, the fresh phase half leaves a coherent
sum of shifts on just the faulty site. The fixed raw result determines
the scalar coefficients, not the logical state or reference. -/
theorem forwardResidual_recovered (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (r z : W) (i : I) (L : Matrix W W ℂ)
    (hL : L ∈ ManyBody.supportedOperators (fun _ : I => Dit) {i})
    (hbudget : ∀ s : Dit, 2 * hammingNorm (Pi.single i s + z) ≤ d) :
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    ∃ γ : Dit × Dit × Dit → ℂ, ∀ ψ : R × Dit → ℂ,
      let enc := polynomialJointKet α h₀ d ψ
      idealPhaseBranch c D r (wordAction L (dataWeyl 0 z enc)) =
        ∑ t : Dit × Dit × Dit, γ t • dataWeyl (Pi.single i t.1) 0 enc := by
  intro D c
  obtain ⟨β, hβ⟩ := terminalMatrix_span i L hL
  let f (s : Dit) := weightedFourierPhaseShift p c (Pi.single i s + z)
  let weight (t : Dit × Dit × Dit) : ℂ :=
    QuditPauli.phaseChar p t.2.2 *
      (QuditPauli.phaseChar p (forwardPhase c (Pi.single i t.1) ⬝ᵥ f t.2.1) *
        syndromeTarget D.toAddSubgroup (r - f t.2.1))
  refine ⟨fun t => β t * weight t, fun ψ => ?_⟩
  let enc := polynomialJointKet α h₀ d ψ
  have hD : ∀ y, wordAction (weightedFourierCircuit p c).op enc y ≠ 0 →
      y.2 ∈ D := by
    simpa only [enc, c, D, show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α ha h₀ (d := d) (by omega) ψ
  change idealPhaseBranch c D r (terminalAction (dataWeyl 0 z enc) L) = _
  rw [hβ, map_sum, map_sum]
  simp only [map_smul]
  have he (t : Dit × Dit × Dit) :
      idealPhaseBranch c D r (terminalAction (dataWeyl 0 z enc)
        (terminalMatrix i t.1 t.2.1 t.2.2)) =
      weight t • dataWeyl (Pi.single i t.1) 0 enc := by
    let a : W := Pi.single i t.1
    let b : W := Pi.single i t.2.1
    let phase : W := b + z
    have hs : 2 * hammingNorm phase ≤ d := hbudget t.2.1
    have hdist : ((2 * hammingNorm phase + 1 : ℕ) : ℕ∞) ≤
        ClassicalCode.minDist (D : Set W) :=
      CompiledRecoveryAttachment.radius_le_minDist p α ha (k := 2 * d + 1)
        (q := hammingNorm phase) (by omega) (by omega)
    change idealPhaseBranch c D r
      (wordAction (terminalMatrix i t.1 t.2.1 t.2.2) (dataWeyl 0 z enc)) = _
    rw [terminalMatrix, wordAction_pauli]
    change idealPhaseBranch c D r
      (QuditPauli.phaseChar p t.2.2 • dataWeyl a b (dataWeyl 0 z enc)) = _
    rw [dataWeyl_phase_dataWeyl, map_smul,
      idealPhaseBranch_dataWeyl c D r a phase enc hD hdist, smul_smul]
  simp only [he, smul_smul]
  rfl

/-- The actual active forward replacement obeys the preceding one-site
residual bound when the incoming phase and new site fit the radius. -/
theorem forwardReplacement_recovered (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (r z : W) (i : I) (F : Matrix Dit Dit ℂ)
    (hbudget : ∀ s : Dit, 2 * hammingNorm (Pi.single i s + z) ≤ d) :
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    ∃ γ : Dit × Dit × Dit → ℂ, ∀ ψ : R × Dit → ℂ,
      let enc := polynomialJointKet α h₀ d ψ
      forwardReplacementPhaseBranch c D r i F (dataWeyl 0 z enc) =
        ∑ t : Dit × Dit × Dit, γ t • dataWeyl (Pi.single i t.1) 0 enc := by
  intro D c
  let L : Matrix W W ℂ := ManyBody.placeAt (X := fun _ : I => Dit) i
    ((FourierDirection.forward.factor (c i))ᴴ * F)
  have hL : L ∈ ManyBody.supportedOperators (fun _ : I => Dit) {i} :=
    ManyBody.placeAt_mem_supportedOperators (X := fun _ : I => Dit) i _
  obtain ⟨γ, hγ⟩ := forwardResidual_recovered (R := R) α ha h₀ hm r z i L hL hbudget
  refine ⟨γ, fun ψ => ?_⟩
  exact (forwardReplacementPhaseBranch_eq c D r i F
    (dataWeyl 0 z (polynomialJointKet α h₀ d ψ))).trans (hγ ψ)

end FTQCLean.AharonovBenOr.FactoryFreshFourierFault
