/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.TerminalFaults

/-!
# Replaced gates in the syndrome extraction

One arbitrary replacement of a SUM gate in the dit extraction or in the phase extraction after the
factory.
-/

open Matrix Finset
open scoped Matrix

/-!
## An active SUM replacement after a native polynomial recovery prefix

The second circuit has a replaced repeated-extraction SUM in the dit
half, a clean compiled phase half, and one additional ideal dit
syndrome. The proof retains both new raw banks and all old coherent
amplitudes. The final ideal dit syndrome is essential to this contract.
-/

namespace FTQCLean.AharonovBenOr.FactoryActiveExtraction

open JointExtractionFault JointPhaseExtractionFault
open RecoveryLaneFault RecoveryFaultLocations RecoveryFaultSets CompiledRecoveryAttachment
open FactorySingleTargetBudget FactoryTerminalWeylBudget FactoryInitialization FactoryTargetPair
open QuantumCircuit FTQCLean.ReversibleArithmetic AddressedFaultSupport FeedbackGate

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "Dit" => ZMod p
local notation "Wire" => RepeatedExtraction.Site I I
local notation "Banks" => Env × Env
local notation "Physical" => (R × Env) × Out
local notation "Joint" => R × W → ℂ

noncomputable local instance activeCodeFintype (C : LinearCode Dit I) : Fintype C :=
  Fintype.ofFinite C

/-- The gate at the named cut is replaced, not followed by a
hypothetical new fault location. -/
noncomputable def replacedDitRun (s : Schedule I) (C : LinearCode Dit I) (q : ℕ) (b : W)
    (f : Cut I) (F : Matrix (Input I p) (Input I p) ℂ) :
    Joint →ₗ[ℂ] (R × Out → ℂ) :=
  runHalfInput C b
    (eval (RepeatedExtraction.addressedExtraction f.post) * F *
      eval (RepeatedExtraction.addressedExtraction f.pre))
    (eval (tailGates C q s.order))

/-- Express replacement at the original gate as the existing fault-map
expansion on a shifted supported input, without changing its cut. -/
theorem replacedDitRun_shift (s : Schedule I) (C : LinearCode Dit I) (q : ℕ)
    (b e : W) (f : Cut I) (F : Matrix (Input I p) (Input I p) ℂ)
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C) :
    let g := addressed (RepeatedExtraction.extractionGate (p := p) (f.report, f.wire))
    replacedDitRun s C q b f F (dataWeyl e 0 v) =
      faultMap C q s.order e b f (fun y => v (y.1, y.2.val)) (F * g.opᴴ) := by
  intro g
  unfold replacedDitRun
  rw [runHalfInput_weyl C e 0 b _ _ v hv]
  simp only [dataWeyl_zero]
  have hr := afterFault_of_replacement f F
  change afterFault f (F * g.opᴴ) =
    eval (RepeatedExtraction.addressedExtraction f.post) * F *
      eval (RepeatedExtraction.addressedExtraction f.pre) at hr
  rw [← hr]
  rfl

/-- The full set of later records is retained as physical indices;
extracting their fixed ket slice is linear. -/
noncomputable def bankSlice (u : Banks) : (Physical → ℂ) →ₗ[ℂ] Joint where
  toFun w := bankKet w u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The compiled phase half followed by selecting its two report banks.
No additional syndrome has been applied to the data. -/
noncomputable def phaseBank (sZ : Schedule I) (D : LinearCode Dit I)
    (qZ : ℕ) (c : I → Ditˣ) (bZ : W) (u : Banks) :
    (R × Out → ℂ) →ₗ[ℂ] Joint :=
  (bankSlice u).comp ((phaseRun p sZ D qZ c bZ).comp keepEarlierPorts)

section Native

variable [Fintype R] [DecidableEq R]

end Native

end FTQCLean.AharonovBenOr.FactoryActiveExtraction

/-!
## An addressed extraction replacement inside the compiled phase half

The first supplied half is clean. In the rotated middle half, the actual
SUM is replaced on its original two ports. Inverse Fourier leaves a local
mixed Weyl residual. A last ideal pair, not a bare label adjoint, removes it.
-/

namespace FTQCLean.AharonovBenOr.FactoryActivePhaseExtraction

open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault RecoveryFaultLocations
open RecoveryFaultSets CompiledRecoveryAttachment FactoryActiveExtraction
open FactorySingleTargetBudget FactoryTerminalWeylBudget FactoryInitialization FactoryTargetPair
open QuantumCircuit FTQCLean.ReversibleArithmetic AddressedFaultSupport FeedbackGate

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "Dit" => ZMod p
local notation "Wire" => RepeatedExtraction.Site I I
local notation "Banks" => Env × Env
local notation "Physical" => (R × Env) × Out
local notation "Joint" => R × W → ℂ

noncomputable local instance phaseCodeFintype (C : LinearCode Dit I) : Fintype C :=
  Fintype.ofFinite C

/-- Apply the inverse rotation on the actual data ports, slice both
compiled banks, and apply the final ideal pair at fixed new syndromes. -/
noncomputable def finishRotated (C D : LinearCode Dit I) (c : I → Ditˣ)
    (u : Banks) (rawX rawZ : W) : (Physical → ℂ) →ₗ[ℂ] Joint :=
  (idealPhaseBranch c D rawZ).comp ((idealDitBranch C rawX).comp
    ((bankSlice u).comp (onData (weightedFourierCircuit p c).adjoint.op)))

/-- The fault is in the rotated extraction circuit, after a real
compiled dit half and before the inverse rotation. -/
noncomputable def phaseReplacementRound (sX sZ : Schedule I) (C D : LinearCode Dit I)
    (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ : W)
    (f : Cut I) (F : Matrix (Input I p) (Input I p) ℂ)
    (u : Banks) (rawX rawZ : W) : Joint →ₗ[ℂ] Joint :=
  (finishRotated C D c u rawX rawZ).comp
    ((replacedDitRun sZ D qZ bZ f F).comp
      ((wordAction (weightedFourierCircuit p c).op).comp
        (keepEarlierPorts.comp (ditRun p sX C qX bX))))

/-- Both slices preserve their scalar amplitudes and the arbitrary
earlier reference, including its non-diagonal components. -/
theorem bankSlice_spectators (v : Joint) (η θ : Env → ℂ) (u : Banks) :
    bankSlice u (dataSpectator (attachEarlier v η) θ) = (η u.1 * θ u.2) • v := by
  funext ⟨r, x⟩
  have hx : readData (outputSplit.symm (x, u.2)) = x :=
    congrArg Prod.fst (outputSplit.apply_symm_apply (x, u.2))
  change (v (r, readData (outputSplit.symm (x, u.2))) * η u.1) *
      θ (outputSplit (outputSplit.symm (x, u.2))).2 = (η u.1 * θ u.2) * v (r, x)
  rw [hx, Equiv.apply_symm_apply]
  ring

/-- Undoing the weighted rotation mixes the two Weyl coordinates
but does not mix their location with any other hardware site. -/
noncomputable def rotatedShift (c : I → Ditˣ) (i : I) (z : Dit) : W :=
  Pi.single i (z / (c i : Dit))

noncomputable def rotatedPhase (c : I → Ditˣ) (i : I) (a : Dit) : W :=
  Pi.single i (-(c i : Dit) * a)

/-- Exact polynomial endpoint coefficient for one rotated Weyl term.
It includes the inverse-rotation commutation phase and both old-bank
amplitudes, not a probability averaged over either bank. -/
noncomputable def phaseFinishWeight (C D : LinearCode Dit I) (c : I → Ditˣ)
    (u : Banks) (rawX rawZ : W) (i : I) (a z : Dit) (η θ : Env → ℂ) : ℂ :=
  QuditPauli.phaseChar p (-(Pi.single i z ⬝ᵥ (Pi.single i a : W))) * (η u.1 * θ u.2) *
    syndromeTarget C.toAddSubgroup (rawX - rotatedShift c i z) *
    syndromeTarget D.toAddSubgroup (rawZ - weightedFourierPhaseShift p c (rotatedPhase c i a))

set_option maxHeartbeats 650000 in
-- Explicitly normalizing both product layouts and branch scalar forms costs elaboration steps.
/-- Inverse Fourier, the actual two bank slices and the ideal final
pair turn a rotated one-site Weyl term into an input-independent scalar. -/
theorem finishRotated_spectatorWeyl (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (u : Banks) (rawX rawZ : W) (i : I) (a z : Dit)
    (η θ : Env → ℂ) (ψ : R × Dit → ℂ) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    let enc := polynomialJointKet α h₀ d ψ
    finishRotated C D c u rawX rawZ
      (dataSpectator (dataWeyl (Pi.single i a) (Pi.single i z)
        (wordAction (weightedFourierCircuit p c).op (attachEarlier enc η))) θ) =
      phaseFinishWeight C D c u rawX rawZ i a z η θ • enc := by
  intro C D c enc
  let V := weightedFourierCircuit p c
  let x := rotatedShift c i z
  let t := rotatedPhase c i a
  change idealPhaseBranch c D rawZ (idealDitBranch C rawX
    (bankSlice u (onData V.adjoint.op (dataSpectator
      (dataWeyl (Pi.single i a) (Pi.single i z) (wordAction V.op (attachEarlier enc η))) θ)))) = _
  rw [onData_dataSpectator, inverseFourier_dataWeyl, wordFourier_cancel, inverseShift_single,
    inversePhase_single]
  have hattach : dataWeyl x t (attachEarlier enc η) = attachEarlier (dataWeyl x t enc) η := by
    funext y
    simp only [dataWeyl, attachEarlier, mul_assoc]
  change idealPhaseBranch c D rawZ (idealDitBranch C rawX
    (bankSlice u (dataSpectator (QuditPauli.phaseChar p
      (-(Pi.single i z ⬝ᵥ (Pi.single i a : W))) • dataWeyl x t (attachEarlier enc η)) θ))) = _
  have hs (γ : ℂ) (w : (R × Env) × W → ℂ) :
      dataSpectator (γ • w) θ = γ • dataSpectator w θ := by
    funext y
    simp only [dataSpectator, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hattach, hs]
  simp only [map_smul, bankSlice_spectators]
  have hC : ∀ y, enc y ≠ 0 → y.2 ∈ C := polynomialJointKet_support α h₀ d ψ
  have hD : ∀ y, wordAction V.op enc y ≠ 0 → y.2 ∈ D := by
    simpa only [V, enc, c, D, show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α ha h₀ (d := d) (by omega) ψ
  obtain ⟨hx, ht⟩ := polynomial_radii α ha hm hd i i
    (z / (c i : Dit)) 0 (-(c i : Dit) * a)
  have hx' : ((2 * hammingNorm x + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W) := by
    simpa only [ditLabel, add_zero, Pi.single_zero, x, rotatedShift] using hx
  rw [idealDitBranch_dataWeyl C rawX x t enc hC hx']
  simp only [map_smul, idealPhaseBranch_dataWeyl c D rawZ 0 t enc hD ht, dataWeyl_zero]
  have hzero : forwardPhase c (0 : W) = 0 := by
    funext j
    simp [forwardPhase]
  simp only [phaseFinishWeight, hzero, zero_dotProduct, AddChar.map_zero_eq_one, one_mul,
    smul_smul, mul_assoc, x, t]

/-- For each contribution of the physical replacement, the old dit
bank and the newly reported rotated bank both enter its amplitude. -/
noncomputable def replacementWeight (C D : LinearCode Dit I) (qX qZ : ℕ)
    (c : I → Ditˣ) (bX bZ : W) (f : Cut I) (u : Banks) (rawX rawZ e : W)
    (P : QuditPauli p Wire) (t : I → D) : ℂ :=
  let a := P.x (none, f.wire)
  let b := P.x (some f.report, f.wire)
  let tag := observedReports f a b 0 t
  phaseFinishWeight C D c u rawX rawZ f.wire (dataResidue f a b) (P.z (none, f.wire))
    (idealSpectator C qX e bX) (intactSpectator D qZ bZ tag)

set_option maxHeartbeats 850000 in
-- Finite Weyl labels coexist with native copy-word and spectator index families.
/-- A clean compiled dit half removes the incoming dit shift before
the active fault's rotated syndromes are formed. The coefficient is
chosen uniformly in the logical/reference ket. -/
theorem phaseReplacement_uniform (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (bX bZ : W) (u : Banks) (rawX rawZ : W)
    (f : Cut I) (hf : f.visits = sZ.visits)
    (F : Matrix (Input I p) (Input I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Wire => Dit) f.ports) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    ∃ B : W → ℂ, ∀ e : W, hammingNorm e ≤ d → ∀ ψ : R × Dit → ℂ,
      let enc := polynomialJointKet α h₀ d ψ
      phaseReplacementRound sX sZ C D d (d / 2) c bX bZ f F u rawX rawZ
        (dataWeyl e 0 enc) = B e • enc := by
  intro C D c
  classical
  let g := addressed (RepeatedExtraction.extractionGate (p := p) (f.report, f.wire))
  have hg : g.op ∈ ManyBody.supportedOperators (fun _ : Wire => Dit) f.ports := g.supported
  obtain ⟨β, hβ⟩ := portWeyl_expansion f (F * g.opᴴ) (mul_mem hF (star_mem hg))
  let P (x : PortLabel f p) : QuditPauli p Wire := GenPauli.ofSymp x.val
  let a (x : PortLabel f p) (t : I → D) := targetAmplitude D * environmentPhase f (P x) 0 t
  let b (e : W) (x : PortLabel f p) (t : I → D) :=
    replacementWeight C D d (d / 2) c bX bZ f u rawX rawZ e (P x) t
  refine ⟨fun e => ∑ x : PortLabel f p, β x * ∑ t : I → D, a x t * b e x t, ?_⟩
  intro e he ψ enc
  let η := idealSpectator C d e bX
  let w := wordAction (weightedFourierCircuit p c).op (attachEarlier enc η)
  let ψZ : (R × Env) × D → ℂ := fun y => w (y.1, y.2.val)
  let L := finishRotated (R := R) C D c u rawX rawZ
  have hc : ∀ y, enc y ≠ 0 → y.2 ∈ C := polynomialJointKet_support α h₀ d ψ
  have hD : ∀ y, wordAction (weightedFourierCircuit p c).op enc y ≠ 0 →
      y.2 ∈ D := by
    simpa only [enc, c, D, show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α ha h₀ (d := d) (by omega) ψ
  have hw : ∀ y, w y ≠ 0 → y.2 ∈ D :=
    attachEarlier_rotated_support p D c enc η hD
  have hcd : ((2 * d + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W) :=
    radius_le_minDist p α ha (k := d + 1) (q := d) (by omega) (by omega)
  change L (replacedDitRun sZ D (d / 2) bZ f F
    (wordAction (weightedFourierCircuit p c).op
      (keepEarlierPorts (ditRun p sX C d bX (dataWeyl e 0 enc))))) = _
  rw [ditRun_weyl p sX C d e 0 bX he hcd enc hc,
    keepEarlierPorts_dataWeyl, dataWeyl_zero]
  change L (replacedDitRun sZ D (d / 2) bZ f F w) = _
  have hwR : replacedDitRun sZ D (d / 2) bZ f F w =
      faultMap D (d / 2) sZ.order 0 bZ f ψZ (F * g.opᴴ) := by
    simpa only [dataWeyl_zero] using replacedDitRun_shift sZ D (d / 2) bZ 0 f F w hw
  rw [hwR, hβ, map_sum, map_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro x _
  have hx : (P x).support ⊆ f.ports := by
    simpa [P, GenPauli.support_def] using x.property
  have hn : f.visits.Nodup := hf ▸ sZ.visits_nodup
  have hall (j : I × I) : j ∈ f.visits := hf ▸ sZ.all_visits j
  have hzero : hammingNorm (0 : W) = 0 := by
    simp [hammingNorm_eq_support_card, wordSupport]
  have hrad : hammingNorm (0 : W) + 1 ≤ d / 2 := by rw [hzero]; omega
  have hs : L (faultMap D (d / 2) sZ.order 0 bZ f ψZ (QuditPauli.toMatrix (P x))) =
      (∑ t : I → D, a x t * b e x t) • enc := by
    rw [weyl_recovered f (P x) hx hn hall α ha (k := 2 * d + 1) (q := d / 2)
      (by omega) (by omega) (by omega) 0 bZ hrad sZ.order sZ.order_nodup sZ.all_lanes ψZ,
      map_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro t _
    let aX := (P x).x (none, f.wire)
    let bX' := (P x).x (some f.report, f.wire)
    let tag := observedReports f aX bX' 0 t
    let xD := dataResidue f aX bX'
    let zD := (P x).z (none, f.wire)
    let z := rawContribution D (d / 2) bZ f.wire ψZ tag xD zD
    have hz : L z = b e x t • enc := by
      change L (rawContribution D (d / 2) bZ f.wire ψZ tag xD zD) = _
      rw [rawContribution_atRaw, show extendCode D ψZ = w from extendCode_restrict D w hw,
        atRaw_dataSpectator]
      exact finishRotated_spectatorWeyl α ha h₀ hm hd u rawX rawZ f.wire xD zD
        η (intactSpectator D (d / 2) bZ tag) ψ
    change L (a x t • z) = (a x t * b e x t) • enc
    rw [map_smul, hz, smul_smul]
  have hport : portWeyl f x = QuditPauli.toMatrix (P x) := rfl
  rw [map_smul, map_smul, hport, hs, smul_smul]

section Native

variable [Fintype R] [DecidableEq R]

set_option maxHeartbeats 850000 in
-- The direct branch is evaluated at four retained physical banks and two more readouts.
/-- A marked native source followed by an active SUM in the actual
compiled phase half admits a fixed reference operator at every fine
record. The appended ideal pair is necessary to remove both residuals. -/
theorem native_phaseReplacement_referenceOnly (sX sZ tX tZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ aX aZ : W) (u v : Banks) (rawX rawZ : W)
    (f : Cut I) (hf : f.visits = tZ.visits)
    (F : Matrix (Input I p) (Input I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Wire => Dit) f.ports) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    ∃ A : Matrix R R ℂ, ∀ ψ : R × Dit → ℂ,
      phaseReplacementRound tX tZ C D d (d / 2) c aX aZ f F v rawX rawZ
        (bankKet (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
          j k hjk bX bZ ψ (i₁, i₂)) u) =
      polynomialJointKet α h₀ d (referenceAction A ψ) := by
  intro C D c
  let L := phaseReplacementRound (R := R) tX tZ C D d (d / 2) c aX aZ f F v rawX rawZ
  obtain ⟨B, hB⟩ := phaseReplacement_uniform (R := R) tX tZ α ha h₀ hm hd aX aZ v
    rawX rawZ f hf F hF
  obtain ⟨T, hT⟩ := one_native_polynomial_uniform (R := R) sX sZ α ha h₀ hm hd e₁ e₂ l₁ l₂
    K j k hjk i₁ i₂ bX bZ
  let Small := {U : QuditPauli p I // GenPauli.weight U ≤ 1}
  let e (U : Small) : W := Pi.single j (-(U.val.x j))
  let a (U : Small) := bankAmplitude C D d (d / 2) c bX bZ j k U u * B (e U)
  refine ⟨(fun r s => ∑ U : Small, a U * T s r U), fun ψ => ?_⟩
  let Ψ (U : Small) : R × Dit → ℂ := fun y => ∑ r : R, T r y.1 U * ψ (r, y.2)
  change L (bankKet (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
    j k hjk bX bZ ψ (i₁, i₂)) u) = _
  rw [show polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K j k hjk bX bZ ψ (i₁, i₂) =
      nativeExpansion C D d (d / 2) c bX bZ j k T (polynomialJointKet α h₀ d ψ) from hT ψ,
    nativeExpansion, bankKet_sum, map_sum]
  have hU (U : Small) :
      L (bankKet (nativeTerm C D d (d / 2) c bX bZ j k T (polynomialJointKet α h₀ d ψ) U) u) =
        a U • polynomialJointKet α h₀ d (Ψ U) := by
    rw [bankKet_nativeTerm, transfer_polynomial, map_smul]
    have he : hammingNorm (e U) ≤ d := (phaseLabel_weight j (-(U.val.x j))).trans (by omega)
    rw [show L (dataWeyl (e U) 0 (polynomialJointKet α h₀ d (Ψ U))) =
      B (e U) • polynomialJointKet α h₀ d (Ψ U) from hB (e U) he (Ψ U), smul_smul]
  simp only [hU, polynomialJointKet_weightedSum]
  congr 1
  funext y
  simp only [Ψ, referenceAction, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

open FactoryTerminalPhysicalWait

/-- Fixed physical choices before, at, and after the active SUM. The
decoder is applied only at the end of the final ideal correction pair. -/
noncomputable def decodedPhaseSUM (sX sZ tX tZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ aX aZ : W) (u v : Banks) (rawX rawZ : W)
    (f : Cut I) (M : Matrix (Input I p) (Input I p) ℂ)
    (ψ : R × Dit → ℂ) : R × Dit → ℂ :=
  let C := reedSolomon α (d + 1)
  let D := reedSolomon α (2 * d + 1)
  let c := polynomialFourierWeights p α ha h₀
  decodeOnData α h₀ d (phaseReplacementRound tX tZ C D d (d / 2) c aX aZ f M v rawX rawZ
    (bankKet (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
      j k hjk bX bZ ψ (i₁, i₂)) u))

/-- The selected decoded column has identity logical action on the
entire joint space, not just on a prepared zero label. -/
theorem decodedPhaseSUM_referenceOnly (sX sZ tX tZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ aX aZ : W) (u v : Banks) (rawX rawZ : W)
    (f : Cut I) (hf : f.visits = tZ.visits)
    (M : Matrix (Input I p) (Input I p) ℂ)
    (hM : M ∈ ManyBody.supportedOperators (fun _ : Wire => Dit) f.ports) :
    ∃ A : Matrix R R ℂ, ∀ ψ : R × Dit → ℂ,
      decodedPhaseSUM sX sZ tX tZ α ha h₀ e₁ e₂ l₁ l₂ K j k hjk i₁ i₂
        bX bZ aX aZ u v rawX rawZ f M ψ = referenceTensor A *ᵥ ψ := by
  obtain ⟨A, hA⟩ := native_phaseReplacement_referenceOnly (R := R) sX sZ tX tZ α ha h₀ hm hd
    e₁ e₂ l₁ l₂ K j k hjk i₁ i₂ bX bZ aX aZ u v rawX rawZ f hf M hM
  refine ⟨A, fun ψ => ?_⟩
  dsimp only [decodedPhaseSUM]
  rw [hA ψ, referenceTensor_mulVec]
  funext ⟨r, l⟩
  exact congrFun (decodeLabel_polynomialJointKet α ha h₀ (by omega)
    (referenceAction A ψ) r) l

end Native

end FTQCLean.AharonovBenOr.FactoryActivePhaseExtraction
