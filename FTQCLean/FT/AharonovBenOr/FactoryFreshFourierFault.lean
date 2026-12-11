/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactoryTerminalPhysicalWait

/-!
# An active inverse-Fourier replacement in the fresh recovery

A replacement is on one physical data coordinate, not on one stored
record. The post-layer equivalent acts on each already separated
syndrome branch. It can take that branch outside the code image, so
the bare label adjoint is not a trace-preserving continuation here.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryFreshFourierFault

open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations RecoveryLaneFault
open FactoryTerminalPhysicalWait
open FactoryTerminalWeylBudget (bankKet terminalMatrix terminalMatrix_span terminalAction
  wordAction_pauli polynomial_radii referenceAction)
open FactoryInitialization FactoryTargetPair FactorySingleTargetBudget
open CompiledRecoveryAttachment (dataWeyl_zero)

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Dit" => ZMod p
local notation "Env" => OtherPorts I p
local notation "Out" => JointExtractionFault.Output I p

/-- The Kraus operator replacing the active weighted inverse-Fourier
factor is followed, in the post-layer representation only, by the
adjoint of the ideal inverse factor. -/
noncomputable def inverseResidual (c : Ditˣ) (F : Matrix Dit Dit ℂ) :
    Matrix Dit Dit ℂ :=
  F * (FourierDirection.inverse.factor c)ᴴ


/-- Replacing the ideal active factor by a local gate followed by an
operator `B` produces exactly the post-layer operator `B`. -/
theorem inverseResidual_comp_ideal (c : Ditˣ) (B : Matrix Dit Dit ℂ) :
    inverseResidual c (B * FourierDirection.inverse.factor c) = B := by
  let U := FourierDirection.inverse.factor c
  have h : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp
    (FourierDirection.factor_unitary .inverse c)
  change B * U * Uᴴ = B
  rw [Matrix.mul_assoc, h, Matrix.mul_one]

/-- Passing to the post-layer representation retains the very same
Kraus index type, without adding one alternative for each column. -/
noncomputable abbrev inverseResidualFamily (c : Ditˣ) (N : KrausFamily Dit Dit) :
    KrausFamily Dit Dit :=
  ⟨N.Index, fun n => inverseResidual c (N.op n)⟩

/-- A complete local replacement family remains complete in the
post-layer representation. The ideal adjoint does not change the
number or the correlation of the given alternatives. -/
theorem inverseResidualFamily_isTP (c : Ditˣ) {N : KrausFamily Dit Dit}
    (hN : N.IsTP) : (inverseResidualFamily c N).IsTP := by
  let U := FourierDirection.inverse.factor c
  have hu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp
    (FourierDirection.factor_unitary .inverse c)
  rw [KrausFamily.isTP_iff_effect_eq_one] at hN ⊢
  change (∑ e : N.Index, (N.op e * Uᴴ)ᴴ * (N.op e * Uᴴ)) = 1
  calc
    _ = U * N.effect * Uᴴ := by
      simp only [KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := by rw [hN, Matrix.mul_one, hu]

/-- On the compiled output layout the post-layer factor is placed on
the actual data port, with every other port and the reference untouched. -/
theorem inverseReplacement_outputAction (c : I → Ditˣ) (i : I)
    (F : Matrix Dit Dit ℂ) (v : R × Out → ℂ) :
    onData (fourierReplacement .inverse c i F) v =
      outputAction (ManyBody.placeAt (dataAddress (p := p) i) (inverseResidual (c i) F))
        (onData (weightedFourierCircuit p c).adjoint.op v) := by
  rw [fourierReplacement_post, fourierLayer_inverse, onData_mul, onData_placeAt]
  rfl


/-- Selecting the true raw syndrome before or after this active gate
does not change that gate's residual or identify distinct outcomes. -/
theorem inverseReplacement_selectRaw (c : I → Ditˣ) (i : I)
    (F : Matrix Dit Dit ℂ) (raw : Raw I p) (v : R × Out → ℂ) :
    selectRaw raw (onData (fourierReplacement .inverse c i F) v) =
      outputAction (ManyBody.placeAt (dataAddress (p := p) i) (inverseResidual (c i) F))
        (onData (weightedFourierCircuit p c).adjoint.op (selectRaw raw v)) := by
  rw [selectRaw_onData, inverseReplacement_outputAction]

/-- Only the inverse Fourier layer contains a replacement. The
first Fourier layer, syndrome extraction and its feedback are ideal. -/
noncomputable def inverseReplacementPhaseBranch (c : I → Ditˣ)
    (D : LinearCode Dit I) (r : W) (i : I) (F : Matrix Dit Dit ℂ)
    (v : R × W → ℂ) : R × W → ℂ :=
  wordAction (fourierReplacement .inverse c i F)
    (idealDitBranch D r (wordAction (weightedFourierCircuit p c).op v))

/-- This identity holds on arbitrary branch inputs, including zero
amplitudes and coherent references. It never uses a code-space promise. -/
theorem inverseReplacementPhaseBranch_eq (c : I → Ditˣ)
    (D : LinearCode Dit I) (r : W) (i : I) (F : Matrix Dit Dit ℂ)
    (v : R × W → ℂ) :
    inverseReplacementPhaseBranch c D r i F v =
      wordAction (ManyBody.placeAt i (inverseResidual (c i) F))
        (idealPhaseBranch c D r v) := by
  rw [inverseReplacementPhaseBranch, fourierReplacement_post, fourierLayer_inverse,
    wordAction_mul]
  rfl

/-- Replace a gate in the inverse layer of the fresh ideal correction
used at the native endpoint, after the physical wait at `l`. Both old
banks and both fresh syndrome words remain fixed. -/
noncomputable def inverseReplacementRecovery (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (rX rZ : W) (u : Env × Env) (l i : I)
    (M F : Matrix Dit Dit ℂ) (v : (R × Env) × Out → ℂ) : R × W → ℂ :=
  inverseReplacementPhaseBranch (polynomialFourierWeights p α ha h₀)
    (reedSolomon α (2 * d + 1)) rZ i F
    (idealDitBranch (reedSolomon α (d + 1)) rX
      (bankKet (outputAction (ManyBody.placeAt (dataAddress (p := p) l) M) v) u))

/-- Locality holds after selecting all four actual retained banks.
No projection back to code space or new averaging is performed. -/
theorem inverseReplacementRecovery_eq (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (rX rZ : W) (u : Env × Env) (l i : I)
    (M F : Matrix Dit Dit ℂ) (v : (R × Env) × Out → ℂ) :
    inverseReplacementRecovery α ha h₀ d rX rZ u l i M F v =
      wordAction (ManyBody.placeAt i
        (inverseResidual (polynomialFourierWeights p α ha h₀ i) F))
        (addressedDataRecovery α ha h₀ d rX rZ u l M v) :=
  inverseReplacementPhaseBranch_eq _ _ _ _ _ _

section Polynomial


/-- Replace only the named active forward factor of the phase half.
The native ideal inverse layer and the fixed raw-word feedback are kept. -/
noncomputable def forwardReplacementPhaseBranch (c : I → Ditˣ)
    (D : LinearCode Dit I) (r : W) (i : I) (F : Matrix Dit Dit ℂ)
    (v : R × W → ℂ) : R × W → ℂ :=
  wordAction (weightedFourierCircuit p c).adjoint.op
    (idealDitBranch D r (wordAction (fourierReplacement .forward c i F) v))

/-- The fault is before the ideal forward layer in this representation.
Using the inverse-gate formula at this boundary would reverse the order. -/
theorem forwardReplacementPhaseBranch_eq (c : I → Ditˣ) (D : LinearCode Dit I)
    (r : W) (i : I) (F : Matrix Dit Dit ℂ) (v : R × W → ℂ) :
    forwardReplacementPhaseBranch c D r i F v =
      idealPhaseBranch c D r (wordAction
        (ManyBody.placeAt i ((FourierDirection.forward.factor (c i))ᴴ * F)) v) := by
  rw [forwardReplacementPhaseBranch, fourierReplacement_pre, fourierLayer_forward,
    wordAction_mul]
  rfl

/-- Two phase insertions at the *same* site still fit a one-phase
radius; distinct sites consume a joint budget of up to two phases. -/
theorem forward_phaseBudget {d : ℕ} (hd : 2 ≤ d) (i l : I) (z : Dit)
    (h : i = l ∨ 4 ≤ d) (s : Dit) :
    2 * hammingNorm (Pi.single i s + Pi.single l z : W) ≤ d := by
  rcases h with rfl | h
  · have hh : (Pi.single i s + Pi.single i z : W) = Pi.single i (s + z) :=
      (Pi.single_add (f := fun _ : I => Dit) i s z).symm
    rw [hh]
    have hz := FactoryTerminalWeylBudget.phaseLabel_weight i (s + z)
    omega
  · have hz := FactoryTerminalWeylBudget.ditLabel_weight l i s z
    change hammingNorm (Pi.single i s + Pi.single l z : W) ≤ 2 at hz
    omega

/-- Every single-site Weyl is removed by a *separate* clean correction
pair. Its scalar preserves the phase and the two new raw coefficients. -/
theorem oneSiteWeyl_recovered (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (rX rZ : W) (i : I) (a z h : Dit) (ψ : R × Dit → ℂ) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    let enc := polynomialJointKet α h₀ d ψ
    let q : W := Pi.single i z
    idealPhaseBranch c D rZ (idealDitBranch C rX (wordAction (terminalMatrix i a z h) enc)) =
      (QuditPauli.phaseChar p h * syndromeTarget C.toAddSubgroup (rX - Pi.single i a) *
        syndromeTarget D.toAddSubgroup (rZ - weightedFourierPhaseShift p c q)) • enc := by
  intro C D c enc q
  have hC : ∀ y, enc y ≠ 0 → y.2 ∈ C := polynomialJointKet_support α h₀ d ψ
  have hD : ∀ y, wordAction (weightedFourierCircuit p c).op enc y ≠ 0 →
      y.2 ∈ D := by
    simpa only [enc, c, D, show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α ha h₀ (d := d) (by omega) ψ
  obtain ⟨he, hz⟩ := polynomial_radii α ha hm hd i i a 0 z
  rw [show FactoryTerminalWeylBudget.ditLabel i i a 0 = (Pi.single i a : W) by
    simp [FactoryTerminalWeylBudget.ditLabel]] at he
  rw [terminalMatrix, wordAction_pauli]
  change idealPhaseBranch c D rZ
    (idealDitBranch C rX (QuditPauli.phaseChar p h • dataWeyl (Pi.single i a) q enc)) = _
  rw [map_smul, map_smul, idealDitBranch_dataWeyl C rX _ q _ hC he, map_smul,
    idealPhaseBranch_dataWeyl c D rZ 0 q _ hD hz, dataWeyl_zero]
  have hzero : forwardPhase c (0 : W) = 0 := by
    funext j
    simp [forwardPhase]
  simp only [hzero, zero_dotProduct, AddChar.map_zero_eq_one, one_mul, smul_smul, mul_assoc]

/-- A coherent one-site residual is corrected without choosing a
different scalar for each logical state. The logical input may be
entangled with the reference throughout both recovery pairs. -/
theorem oneSiteResidual_recovered (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (rX rZ : W) (i : I) (M : Matrix W W ℂ)
    (hM : M ∈ ManyBody.supportedOperators (fun _ : I => Dit) {i}) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    ∃ γ : ℂ, ∀ ψ : R × Dit → ℂ,
      idealPhaseBranch c D rZ (idealDitBranch C rX
        (wordAction M (polynomialJointKet α h₀ d ψ))) =
      γ • polynomialJointKet α h₀ d ψ := by
  intro C D c
  obtain ⟨β, hβ⟩ := terminalMatrix_span i M hM
  let w (t : Dit × Dit × Dit) : ℂ :=
    QuditPauli.phaseChar p t.2.2 * syndromeTarget C.toAddSubgroup (rX - Pi.single i t.1) *
      syndromeTarget D.toAddSubgroup (rZ - weightedFourierPhaseShift p c (Pi.single i t.2.1))
  refine ⟨∑ t, β t * w t, fun ψ => ?_⟩
  let enc := polynomialJointKet α h₀ d ψ
  change idealPhaseBranch c D rZ (idealDitBranch C rX (terminalAction enc M)) = _
  rw [hβ, map_sum, map_sum, map_sum]
  simp only [map_smul]
  have h (t : Dit × Dit × Dit) :
      idealPhaseBranch c D rZ (idealDitBranch C rX
        (terminalAction enc (terminalMatrix i t.1 t.2.1 t.2.2))) = w t • enc :=
    oneSiteWeyl_recovered α ha h₀ hm hd rX rZ i t.1 t.2.1 t.2.2 ψ
  simp only [h, smul_smul, Finset.sum_smul]
  rfl

variable [Fintype R] [DecidableEq R]

/-- For the actual native prefix and physical wait, replacing one
active inverse-Fourier gate in the freshly appended pair leaves exactly
one addressed residual after the previously certified encoded branch.
The same reference matrix works for every replacement at this site. -/
theorem native_inverseReplacement_residual (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k l i : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ rX rZ : W) (u : Env × Env) (M : Matrix Dit Dit ℂ) :
    ∃ A : Matrix R R ℂ, ∀ (F : Matrix Dit Dit ℂ) (ψ : R × Dit → ℂ),
      inverseReplacementRecovery α ha h₀ d rX rZ u l i M F
        (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
          j k hjk bX bZ ψ (i₁, i₂)) =
      wordAction (ManyBody.placeAt i
        (inverseResidual (polynomialFourierWeights p α ha h₀ i) F))
        (polynomialJointKet α h₀ d (referenceAction A ψ)) := by
  let L : Matrix W W ℂ := ManyBody.placeAt (X := fun _ : I => Dit) l M
  have hL : L ∈ ManyBody.supportedOperators (fun _ : I => Dit) {l} :=
    ManyBody.placeAt_mem_supportedOperators (X := fun _ : I => Dit) l M
  obtain ⟨A, hA⟩ := FactoryTerminalWeylBudget.native_terminal_referenceOnly
    (R := R) sX sZ α ha h₀ hm hd e₁ e₂ l₁ l₂ K j k l hjk i₁ i₂ bX bZ rX rZ u L hL
  refine ⟨A, fun F ψ => ?_⟩
  rw [inverseReplacementRecovery_eq, addressedDataRecovery_eq]
  exact congrArg (wordAction (ManyBody.placeAt i
    (inverseResidual (polynomialFourierWeights p α ha h₀ i) F))) (hA ψ)

/-- A second clean correction pair can remove the one-site residual of
the replaced active inverse factor. All six existing readout components
are fixed; this theorem does not decode the faulty branch with a bare
label adjoint or claim that the second pair is itself fault tolerant. -/
theorem native_inverseReplacement_recovered (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k l i : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ rX rZ rX' rZ' : W) (u : Env × Env) (M F : Matrix Dit Dit ℂ) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    ∃ A : Matrix R R ℂ, ∃ γ : ℂ, ∀ ψ : R × Dit → ℂ,
      idealPhaseBranch c D rZ' (idealDitBranch C rX'
        (inverseReplacementRecovery α ha h₀ d rX rZ u l i M F
          (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
            j k hjk bX bZ ψ (i₁, i₂)))) =
      γ • polynomialJointKet α h₀ d (referenceAction A ψ) := by
  intro C D c
  obtain ⟨A, hA⟩ := native_inverseReplacement_residual sX sZ α ha h₀ hm hd
    e₁ e₂ l₁ l₂ K j k l i hjk i₁ i₂ bX bZ rX rZ u M
  let L : Matrix W W ℂ := ManyBody.placeAt (X := fun _ : I => Dit) i (inverseResidual (c i) F)
  have hL : L ∈ ManyBody.supportedOperators (fun _ : I => Dit) {i} :=
    ManyBody.placeAt_mem_supportedOperators (X := fun _ : I => Dit) i _
  obtain ⟨γ, hγ⟩ := oneSiteResidual_recovered (R := R) α ha h₀ hm hd rX' rZ' i L hL
  refine ⟨A, γ, fun ψ => ?_⟩
  rw [hA F ψ]
  exact hγ (referenceAction A ψ)


end Polynomial

end FTQCLean.AharonovBenOr.FactoryFreshFourierFault
