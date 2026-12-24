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

/-- After the extraction replacement there is an actual clean compiled
phase half. The final extra ideal dit syndrome acts on the data slice
without modifying either preceding physical bank. -/
noncomputable def finishActive (sZ : Schedule I) (C D : LinearCode Dit I)
    (qZ : ℕ) (c : I → Ditˣ) (bZ : W) (u : Banks) (raw : W) :
    (R × Out → ℂ) →ₗ[ℂ] Joint :=
  (idealDitBranch C raw).comp
    (phaseBank sZ D qZ c bZ u)

theorem bankKet_both (v : Joint) (η : Banks → ℂ) (u : Banks) :
    bankKet (bothSpectators v η) u = η u • v := by
  funext ⟨r, x⟩
  have hx : readData (outputSplit.symm (x, u.2)) = x :=
    congrArg Prod.fst (outputSplit.apply_symm_apply (x, u.2))
  change v (r, readData (outputSplit.symm (x, u.2))) *
      η (u.1, (outputSplit (outputSplit.symm (x, u.2))).2) = η u * v (r, x)
  rw [hx, Equiv.apply_symm_apply, mul_comm]

set_option maxHeartbeats 850000 in
-- Nested record and physical port indices require more elaboration steps.
/-- At every retained bank, the compiled phase half leaves exactly the
original dit shift and the calculated scalar. -/
theorem phaseBank_rawContribution (sZ : Schedule I) (C D : LinearCode Dit I)
    (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ : W) (f : Cut I) (u : Banks)
    (tag : Raw I p) (a z : Dit)
    (hqZ : 1 ≤ qZ)
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    let x := Pi.single f.wire a
    let t := Pi.single f.wire z
    let g := weightedFourierPhaseShift p c t
    phaseBank sZ D qZ c bZ u
      (rawContribution C qX bX f.wire (fun y => v (y.1, y.2.val)) tag a z) =
      (QuditPauli.phaseChar p (forwardPhase c x ⬝ᵥ g) *
        (intactSpectator C qX bX tag u.1 * idealSpectator D qZ g bZ u.2)) •
        dataWeyl x 0 v := by
  intro x t g
  let η := intactSpectator C qX bX tag
  rw [rawContribution_atRaw, extendCode_restrict C v hv, atRaw_dataSpectator]
  change bankKet (phaseRun p sZ D qZ c bZ
    (keepEarlierPorts (dataSpectator (dataWeyl x t v) η))) u = _
  rw [keepEarlierPorts_dataWeyl, phaseRun_weyl p sZ D qZ c x t bZ
    ((phaseLabel_weight f.wire z).trans hqZ) hZ _
      (attachEarlier_rotated_support p D c v η hvF)]
  have he : dataWeyl x 0 (attachEarlier v η) = attachEarlier (dataWeyl x 0 v) η := by
    funext y
    simp only [dataWeyl, attachEarlier, mul_assoc]
  rw [he]
  change (bankSlice u) (QuditPauli.phaseChar p (forwardPhase c x ⬝ᵥ g) •
      dataSpectator (attachEarlier (dataWeyl x 0 v) η) (idealSpectator D qZ g bZ)) = _
  rw [bothSpectators_product, map_smul]
  have hslice (w : Physical → ℂ) : bankSlice u w = bankKet w u := rfl
  rw [hslice, bankKet_both]
  simp only [smul_smul, η]

set_option maxHeartbeats 850000 in
-- Nested record and physical port indices require more elaboration steps.
/-- At every actual supplied-target bank and final ideal syndrome,
one data-lane Weyl term becomes a scalar times the same joint ket. -/
theorem finishActive_rawContribution (sZ : Schedule I) (C D : LinearCode Dit I)
    (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ : W) (f : Cut I) (u : Banks)
    (tag : Raw I p) (raw : W) (a z : Dit)
    (hqZ : 1 ≤ qZ)
    (hX : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    let x := Pi.single f.wire a
    let t := Pi.single f.wire z
    let g := weightedFourierPhaseShift p c t
    finishActive sZ C D qZ c bZ u raw
      (rawContribution C qX bX f.wire (fun y => v (y.1, y.2.val)) tag a z) =
      (QuditPauli.phaseChar p (forwardPhase c x ⬝ᵥ g) *
        (intactSpectator C qX bX tag u.1 * idealSpectator D qZ g bZ u.2) *
        syndromeTarget C.toAddSubgroup (raw - x)) • v := by
  intro x t g
  have hnorm := phaseLabel_weight f.wire a
  have hdist : ((2 * hammingNorm x + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (C : Set W) := by
    have hsmall : 2 * hammingNorm x + 1 ≤ 3 := by
      dsimp [x]
      omega
    exact (show ((2 * hammingNorm x + 1 : ℕ) : ℕ∞) ≤ (3 : ℕ∞) by
      exact_mod_cast hsmall).trans hX
  change idealDitBranch C raw (phaseBank sZ D qZ c bZ u
    (rawContribution C qX bX f.wire (fun y => v (y.1, y.2.val)) tag a z)) = _
  rw [phaseBank_rawContribution sZ C D qX qZ c bX bZ f u tag a z hqZ hZ v hv hvF,
    map_smul, idealDitBranch_dataWeyl C raw x 0 v hv hdist, dataWeyl_zero]
  simp only [smul_smul, mul_assoc]
  rfl

/-- The state-independent coefficient of a retained bank and final
ideal syndrome for one local Weyl term at the active SUM. -/
noncomputable def finishCoefficient (C D : LinearCode Dit I) (qX qZ : ℕ)
    (c : I → Ditˣ) (bX bZ : W) (f : Cut I) (u : Banks) (raw : W)
    (e : W) (P : QuditPauli p Wire) (t : I → C) : ℂ :=
  let a := P.x (none, f.wire)
  let b := P.x (some f.report, f.wire)
  let x := Pi.single f.wire (dataResidue f a b)
  let z := Pi.single f.wire (P.z (none, f.wire))
  let g := weightedFourierPhaseShift p c z
  let tag := observedReports f a b e t
  QuditPauli.phaseChar p (forwardPhase c x ⬝ᵥ g) *
    (intactSpectator C qX bX tag u.1 * idealSpectator D qZ g bZ u.2) *
    syndromeTarget C.toAddSubgroup (raw - x)

set_option maxHeartbeats 850000 in
-- The finite Weyl expansion uses nested code and record index types.
/-- Lift conditional correctness of a linear tail from each individual
raw Weyl contribution to an arbitrary supported replacement at the SUM. -/
theorem replacedDit_tail_uniform (sX : Schedule I) (α : W) (ha : Function.Injective α)
    {k qX : ℕ} (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I)
    (hqX : 2 * qX ≤ Fintype.card I - k)
    (bX : W) (f : Cut I) (hf : f.visits = sX.visits)
    (F : Matrix (Input I p) (Input I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Wire => Dit) f.ports)
    (Good : Joint → Prop) (L : (R × Out → ℂ) →ₗ[ℂ] Joint)
    (ρ₀ : Raw I p → Dit → Dit → ℂ)
    (hL : ∀ (v : Joint), (∀ y, v y ≠ 0 → y.2 ∈ reedSolomon α k) → Good v →
      ∀ tag a z, L (rawContribution (reedSolomon α k) qX bX f.wire
        (fun y => v (y.1, y.2.val)) tag a z) = ρ₀ tag a z • v) :
    ∃ B : W → ℂ, ∀ e : W, hammingNorm e + 1 ≤ qX →
      ∀ v : Joint, (∀ y, v y ≠ 0 → y.2 ∈ reedSolomon α k) →
        Good v → L
          (replacedDitRun sX (reedSolomon α k) qX bX f F (dataWeyl e 0 v)) = B e • v := by
  classical
  let C := reedSolomon α k
  let g := addressed (RepeatedExtraction.extractionGate (p := p) (f.report, f.wire))
  have hg : g.op ∈ ManyBody.supportedOperators (fun _ : Wire => Dit) f.ports :=
    g.supported
  obtain ⟨coeff, hcoeff⟩ := portWeyl_expansion f (F * g.opᴴ) (mul_mem hF (star_mem hg))
  let P (x : PortLabel f p) : QuditPauli p Wire := GenPauli.ofSymp x.val
  let factor (e : W) (U : QuditPauli p Wire) (t : I → C) : ℂ :=
    let a := U.x (none, f.wire)
    let b := U.x (some f.report, f.wire)
    ρ₀ (observedReports f a b e t) (dataResidue f a b) (U.z (none, f.wire))
  refine ⟨fun e => ∑ x : PortLabel f p, coeff x *
    ∑ t : I → C, (targetAmplitude C * environmentPhase f (P x) e t) *
      factor e (P x) t, ?_⟩
  intro e he v hv hvF
  let ψ : R × C → ℂ := fun y => v (y.1, y.2.val)
  rw [replacedDitRun_shift sX C qX bX e f F v hv]
  change L (faultMap C qX sX.order e bX f ψ (F * g.opᴴ)) = _
  rw [hcoeff, map_sum, map_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro x _
  have hx : (P x).support ⊆ f.ports := by
    simpa [P, GenPauli.support_def] using x.property
  have hn : f.visits.Nodup := hf ▸ sX.visits_nodup
  have hall (j : I × I) : j ∈ f.visits := hf ▸ sX.all_visits j
  let μ (t : I → C) := targetAmplitude C * environmentPhase f (P x) e t
  let ρ (t : I → C) := factor e (P x) t
  have hs : L (faultMap C qX sX.order e bX f ψ (QuditPauli.toMatrix (P x))) =
      (∑ t : I → C, μ t * ρ t) • v := by
    rw [weyl_recovered f (P x) hx hn hall α ha hk hkm hqX e bX he sX.order
      sX.order_nodup sX.all_lanes ψ, map_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro t _
    let a := (P x).x (none, f.wire)
    let b := (P x).x (some f.report, f.wire)
    let tag := observedReports f a b e t
    let xD := dataResidue f a b
    let zD := (P x).z (none, f.wire)
    let w := rawContribution C qX bX f.wire ψ tag xD zD
    have hr : L w = ρ t • v :=
      hL v hv hvF tag xD zD
    change L (μ t • w) = (μ t * ρ t) • v
    rw [map_smul, hr, smul_smul]
  have hport : portWeyl f x = QuditPauli.toMatrix (P x) := rfl
  rw [map_smul, map_smul, hport, hs, smul_smul]

set_option maxHeartbeats 850000 in
-- The finite Weyl expansion uses nested code and record index types.
/-- A fixed active SUM replacement after a correctable incoming dit
translation. The scalar is chosen before the input and includes
interference between all terms with the same fine bank outcomes. -/
theorem replacedDit_finish_uniform (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    {k qX qZ : ℕ} (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I)
    (hqX : 2 * qX ≤ Fintype.card I - k) (hqZ : 1 ≤ qZ)
    (D : LinearCode Dit I) (c : I → Ditˣ)
    (hX : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α k : Set W))
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (bX bZ : W) (f : Cut I) (hf : f.visits = sX.visits)
    (F : Matrix (Input I p) (Input I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Wire => Dit) f.ports)
    (u : Banks) (raw : W) :
    ∃ B : W → ℂ, ∀ e : W, hammingNorm e + 1 ≤ qX →
      ∀ v : Joint, (∀ y, v y ≠ 0 → y.2 ∈ reedSolomon α k) →
        (∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) →
        finishActive sZ (reedSolomon α k) D qZ c bZ u raw
          (replacedDitRun sX (reedSolomon α k) qX bX f F (dataWeyl e 0 v)) = B e • v := by
  let C := reedSolomon α k
  let L := finishActive (R := R) sZ C D qZ c bZ u raw
  let ρ (tag : Raw I p) (a z : Dit) : ℂ :=
    let x := Pi.single f.wire a
    let g := weightedFourierPhaseShift p c (Pi.single f.wire z)
    QuditPauli.phaseChar p (forwardPhase c x ⬝ᵥ g) *
      (intactSpectator C qX bX tag u.1 * idealSpectator D qZ g bZ u.2) *
      syndromeTarget C.toAddSubgroup (raw - x)
  exact replacedDit_tail_uniform sX α ha hk hkm hqX bX f hf F hF
    (fun v => ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D)
    L ρ (fun v hv hvF tag a z =>
      finishActive_rawContribution sZ C D qX qZ c bX bZ f u tag raw a z hqZ hX hZ v hv hvF)

section Native

variable [Fintype R] [DecidableEq R]

set_option maxHeartbeats 850000 in
-- The two source Kraus indices and four physical banks elaborate together.
/-- Compose any input-uniform correction tail with the native marked
source. The combined scalar on each retained source term becomes one
reference matrix, independent of the encoded logical input. -/
theorem native_replacedDit_tail_referenceOnly (sX sZ tX : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ aX : W) (u : Banks)
    (f : Cut I) (F : Matrix (Input I p) (Input I p) ℂ)
    (tail : (R × Out → ℂ) →ₗ[ℂ] Joint)
    (B : W → ℂ)
    (hB : ∀ e : W, hammingNorm e + 1 ≤ d →
      ∀ v : Joint, (∀ y, v y ≠ 0 → y.2 ∈ reedSolomon α (d + 1)) →
        (∀ y, wordAction (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op v y
          ≠ 0 → y.2 ∈ reedSolomon α (2 * d + 1)) →
        tail (replacedDitRun tX (reedSolomon α (d + 1)) d aX f F (dataWeyl e 0 v)) =
          B e • v) :
    let C := reedSolomon α (d + 1)
    ∃ A : Matrix R R ℂ, ∀ ψ : R × Dit → ℂ,
      tail
        (replacedDitRun tX C d aX f F
          (bankKet (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
            j k hjk bX bZ ψ (i₁, i₂)) u)) =
      polynomialJointKet α h₀ d (referenceAction A ψ) := by
  intro C
  let D := reedSolomon α (2 * d + 1)
  let c := polynomialFourierWeights p α ha h₀
  let L := tail.comp (replacedDitRun tX C d aX f F)
  obtain ⟨T, hT⟩ := one_native_polynomial_uniform (R := R) sX sZ α ha h₀ hm hd
    e₁ e₂ l₁ l₂ K j k hjk i₁ i₂ bX bZ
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
    have he : hammingNorm (e U) + 1 ≤ d := by
      have hh := phaseLabel_weight j (-(U.val.x j))
      dsimp [e]
      omega
    have hrot := polynomial_rotated_support α ha h₀ (d := d) (by omega) (Ψ U)
    have hrot' (y : R × W) : wordAction (weightedFourierCircuit p c).op
        (polynomialJointKet α h₀ d (Ψ U)) y ≠ 0 → y.2 ∈ D := by
      simpa only [c, D, show Fintype.card I - d = 2 * d + 1 by omega] using hrot y
    rw [show L (dataWeyl (e U) 0 (polynomialJointKet α h₀ d (Ψ U))) =
      B (e U) • polynomialJointKet α h₀ d (Ψ U) from
      hB (e U) he _ (polynomialJointKet_support α h₀ d (Ψ U)) hrot',
      smul_smul]
  simp only [hU, polynomialJointKet_weightedSum]
  congr 1
  funext y
  simp only [Ψ, referenceAction, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

set_option maxHeartbeats 850000 in
-- The two source Kraus indices and four physical banks elaborate together.
/-- At the scheduled active extraction SUM, a native marked-source
disturbance and the extraction replacement can coexist. Each selected
fine outcome acts through one fixed reference matrix. The two
post-replacement halves are a clean physical phase circuit and an
ideal extra dit syndrome; without the latter the theorem is false. -/
theorem native_replacedDit_referenceOnly (sX sZ tX tZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ aX aZ : W) (u v : Banks) (raw : W)
    (f : Cut I) (hf : f.visits = tX.visits)
    (F : Matrix (Input I p) (Input I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Wire => Dit) f.ports) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    ∃ A : Matrix R R ℂ, ∀ ψ : R × Dit → ℂ,
      finishActive tZ C D (d / 2) c aZ v raw
        (replacedDitRun tX C d aX f F
          (bankKet (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
            j k hjk bX bZ ψ (i₁, i₂)) u)) =
      polynomialJointKet α h₀ d (referenceAction A ψ) := by
  intro C D c
  have hc : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W) :=
    radius_le_minDist p α ha (k := d + 1) (q := 1) (by omega) (by omega)
  have hD : ((2 * (d / 2) + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W) :=
    radius_le_minDist p α ha (k := 2 * d + 1) (q := d / 2) (by omega) (by omega)
  obtain ⟨B, hB⟩ := replacedDit_finish_uniform (R := R) tX tZ α ha (k := d + 1)
    (qX := d) (qZ := d / 2) (by omega) (by omega) (by omega) (by omega) D c hc hD
    aX aZ f hf F hF v raw
  exact native_replacedDit_tail_referenceOnly sX sZ tX α ha h₀ hm hd
    e₁ e₂ l₁ l₂ K j k hjk i₁ i₂ bX bZ aX u f F
    (finishActive tZ C D (d / 2) c aZ v raw) B hB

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

/-- Any finite grouping of the listed physical outcomes gives a
reference instrument acting on every logical matrix block. This does
not assert that the chosen fine index set enumerates a complete channel. -/
theorem decodedPhaseSUM_reportedReference {E G : Type} [Fintype E] [DecidableEq G]
    (sX sZ tX tZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k : I) (hjk : j ≠ k)
    (i₁ : E → (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : E → (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ aX aZ : W) (u v : E → Banks) (rawX rawZ : E → W)
    (f : Cut I) (hf : f.visits = tZ.visits)
    (M : E → Matrix (Input I p) (Input I p) ℂ)
    (hM : ∀ i, M i ∈ ManyBody.supportedOperators (fun _ : Wire => Dit) f.ports)
    (report : E → G) :
    let B := fun i : E => decodedPhaseSUM (R := R) sX sZ tX tZ α ha h₀ e₁ e₂ l₁ l₂ K j k hjk
      (i₁ i) (i₂ i) bX bZ aX aZ (u i) (v i) (rawX i) (rawZ i) f (M i)
    ∃ A : E → Matrix R R ℂ, ∀ g : G,
      reportedColumns B report g = reportedReference A report g := by
  intro B
  have hh (i : E) : ∃ A : Matrix R R ℂ, ∀ ψ, B i ψ = referenceTensor A *ᵥ ψ :=
    decodedPhaseSUM_referenceOnly sX sZ tX tZ α ha h₀ hm hd e₁ e₂ l₁ l₂ K j k hjk
      (i₁ i) (i₂ i) bX bZ aX aZ (u i) (v i) (rawX i) (rawZ i) f hf (M i) (hM i)
  choose A hA using hh
  exact ⟨A, fun g => reportedColumns_eq_reference B A hA report g⟩

end Native

end FTQCLean.AharonovBenOr.FactoryActivePhaseExtraction
