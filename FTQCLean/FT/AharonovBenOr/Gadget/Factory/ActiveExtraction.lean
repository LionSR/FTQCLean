/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.TerminalWeylBudget
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CompiledRecoveryFault

/-!
# An active SUM replacement after a native polynomial recovery prefix

The second circuit has a replaced repeated-extraction SUM in the dit
half, a clean compiled phase half, and one additional ideal dit
syndrome. The proof retains both new raw banks and all old coherent
amplitudes. The final ideal dit syndrome is essential to this contract.
-/

open Matrix Finset
open scoped Matrix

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
