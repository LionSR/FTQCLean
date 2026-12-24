/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.DitTail

/-!
# One fault budget through the final corrections

Correction of incoming Weyl errors and of one replaced SUM gate with a single count of the faults.
-/

open Matrix Finset

/-!
## One occurrence across a replaced SUM and the appended dit circuit

Both mutually exclusive cases evaluate the same scheduled prefix,
phase half, and appended history. One allocated occurrence cannot be
spent on the earlier SUM and again on the appended circuit.
-/

namespace FTQCLean.AharonovBenOr.FactoryChargedDitTail

open JointExtractionFault JointPhaseExtractionFault
open RecoveryLaneFault RecoveryFaultSets RecoveryFaultLocations RecoveryResourceBoundary
open CompiledRecoveryAttachment FactoryActiveExtraction FactoryCompiledDitTail
open FactoryNoisyCompiledDitTail AddressedFaultSupport QuantumCircuit
open RepeatedExtraction (addressedExtraction)
open FTQCLean.ReversibleArithmetic

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "Dit" => ZMod p
local notation "W" => Word I p
local notation "Out" => Output I p
local notation "Env" => OtherPorts I p
local notation "Banks" => Env × Env
local notation "Joint" => R × W → ℂ

/-- This choice records an actual earlier cut rather than a number of
disturbed data sites. Every marked replacement costs one even if its
matrix happens to agree with the ideal SUM. -/
inductive EarlierDitBranch (sX : Schedule I) (p : ℕ) [Fact p.Prime] where
  | clean
  | replaced (f : Cut I) (hs : f.visits = sX.visits)
      (F : Matrix (Input I p) (Input I p) ℂ)
      (hF : F ∈ ManyBody.supportedOperators
        (fun _ : RepeatedExtraction.Site I I => ZMod p) f.ports)

def EarlierDitBranch.charge {sX : Schedule I} : EarlierDitBranch sX p → ℕ
  | .clean => 0
  | .replaced _ _ _ _ => 1

/-- The selected prefix uses the named scheduled circuit in the clean
case and replaces precisely the named two-port SUM in the other case. -/
noncomputable def EarlierDitBranch.run {sX : Schedule I} (E : EarlierDitBranch sX p)
    (C : LinearCode Dit I) (qX : ℕ) (bX : W) : Joint →ₗ[ℂ] (R × Out → ℂ) :=
  match E with
  | .clean => ditRun p sX C qX bX
  | .replaced f _ F _ => replacedDitRun sX C qX bX f F

/-- A zero charge reinstates the same compiled half, on any input.
This equality is at the physical output, not just after a code decoder. -/
theorem historyDit_eq_ditRun_of_charge_zero {s : Schedule I} {C : LinearCode Dit I}
    {q : ℕ} {waits : List (PrivateReports.Site I p)}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits) (b : W)
    (h : appendCharge H T = 0) :
    (historyDit (R := R) H T b) = ditRun p s C q b := by
  obtain ⟨hH, hT⟩ := appendCharge_zero_evaluations H T h
  apply LinearMap.ext
  intro v
  change runHalfInput C b (evalHistory H.steps) (evalHistory T.steps) v = _
  rw [hH, hT]
  calc
    _ = loadedHalf s C q b 1 1 (uniformBank C) v := by rw [loadedHalf_uniform, mul_one, mul_one]
    _ = _ := loadedHalf_clean s C q b v

/-- Select both preceding banks and the complete final bank from the
actual chosen history. The slice is unnormalized and no label adjoint is applied. -/
noncomputable def chargedBranch {sX s : Schedule I} {C : LinearCode Dit I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)}
    (E : EarlierDitBranch sX p) (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (sZ : Schedule I) (D : LinearCode Dit I) (qX qZ : ℕ)
    (c : I → Ditˣ) (bX bZ b : W) (u : Banks) (w : Env) : Joint →ₗ[ℂ] Joint :=
  (ditBank w).comp ((historyDit H T b).comp
    ((phaseBank sZ D qZ c bZ u).comp (E.run C qX bX)))

theorem chargedBranch_replaced_eq {sX s : Schedule I} {C : LinearCode Dit I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)} (H : ExtractionHistory s p)
    (T : TailHistory C q s.order waits) (sZ : Schedule I) (D : LinearCode Dit I)
    (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ b : W) (u : Banks) (w : Env)
    (f : Cut I) (hs : f.visits = sX.visits) (F : Matrix (Input I p) (Input I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : RepeatedExtraction.Site I I => Dit) f.ports)
    (h : appendCharge H T = 0) (v : Joint) :
    chargedBranch (.replaced f hs F hF) H T sZ D qX qZ c bX bZ b u w v =
      finishCompiled sZ s C D qZ q c bZ b u w (replacedDitRun sX C qX bX f F v) := by
  unfold chargedBranch
  rw [historyDit_eq_ditRun_of_charge_zero H T b h]
  rfl

omit [DecidableEq I] in
/-- The identity on data belongs to the sector with no outgoing bad lanes. -/
theorem mem_dataSector_empty (v : Joint) : v ∈ dataSector ∅ v := by
  have h0 : wordSupport (0 : W) ⊆ ∅ := by simp [wordSupport]
  simpa only [dataWeyl_zero] using dataWeyl_mem_dataSector ∅ v 0 0 h0 h0

/-- The good branch's support label is fixed by the marked locations,
independently of the quantum input and of how it is decomposed. -/
def chargedLanes {sX s : Schedule I} {C : LinearCode Dit I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)}
    (E : EarlierDitBranch sX p) (H : ExtractionHistory s p) (T : TailHistory C q s.order waits) :
    Finset I :=
  match E with
  | .clean => H.coordinates ∪ T.coordinates
  | .replaced _ _ _ _ => ∅

theorem chargedLanes_card {sX s : Schedule I} {C : LinearCode Dit I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)}
    (E : EarlierDitBranch sX p) (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (h : E.charge + appendCharge H T ≤ 1) : (chargedLanes E H T).card ≤ 1 := by
  cases E with
  | clean =>
    exact (card_union_coordinates_le_appendCharge H T).trans (by
      simpa [EarlierDitBranch.charge] using h)
  | replaced f hs F hF => simp [chargedLanes]

/-- A single total occurrence either leaves a located sector in the
appended circuit or gives a scalar times the original ket when the
earlier SUM is repaired by the clean appended circuit. The independent
incoming dit shift uses the earlier radius before either case reaches the
appended circuit. Incoming phase errors are outside this statement. -/
theorem chargedBranch_shift_mem_dataSector {sX s : Schedule I} {qX qZ q k : ℕ}
    {waits : List (PrivateReports.Site I p)} (α : W) (ha : Function.Injective α)
    (E : EarlierDitBranch sX p) (H : ExtractionHistory s p)
    (T : TailHistory (reedSolomon α k) q s.order waits)
    (sZ : Schedule I) (D : LinearCode Dit I) (c : I → Ditˣ)
    (bX bZ b e : W) (u : Banks) (w : Env)
    (hbudget : E.charge + appendCharge H T ≤ 1)
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I)
    (he : hammingNorm e + 1 ≤ qX) (hmargin : 2 * qX ≤ Fintype.card I - k)
    (hqZ : 1 ≤ qZ) (hq : 1 ≤ q)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α k : Set W))
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ reedSolomon α k)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    chargedBranch E H T sZ D qX qZ c bX bZ b u w (dataWeyl e 0 v) ∈
      dataSector (chargedLanes E H T) v := by
  cases E with
  | clean =>
    have htail : appendCharge H T ≤ 1 := by simpa [EarlierDitBranch.charge] using hbudget
    let C := reedSolomon α k
    change ditBank w (historyDit H T b (cleanPrefixBank sX sZ C D qX qZ c bX bZ u
      (dataWeyl e 0 v))) ∈ dataSector _ v
    rw [cleanPrefixBank_shift_eq sX sZ C D qX qZ c bX bZ e u
      (by omega) (radius_le_minDist p α ha hk (by omega)) hD v hv hvF, map_smul, map_smul]
    exact (dataSector _ v).smul_mem _ (ditBank_mem_dataSector _ v w _
      (historyDit_mem_weylSetSpan H T b
        ((extraction_card_le_appendCharge H T).trans (htail.trans hq)) hC v hv))
  | replaced f hs F hF =>
    have ht : appendCharge H T = 0 := by
      change 1 + appendCharge H T ≤ 1 at hbudget
      omega
    obtain ⟨β, hβ⟩ := replacedDit_compiled_uniform sX sZ s α ha hk hkm hmargin hqZ hq D c
      hC hD bX bZ b f hs F hF u w
    have hbranch := hβ e he v hv hvF
    change _ ∈ dataSector ∅ v
    rw [chargedBranch_replaced_eq H T sZ D qX qZ c bX bZ b u w f hs F hF ht (dataWeyl e 0 v),
      hbranch]
    exact (dataSector ∅ v).smul_mem _ (mem_dataSector_empty v)

theorem chargedBranch_mem_dataSector {sX s : Schedule I} {qX qZ q k : ℕ}
    {waits : List (PrivateReports.Site I p)} (α : W) (ha : Function.Injective α)
    (E : EarlierDitBranch sX p) (H : ExtractionHistory s p)
    (T : TailHistory (reedSolomon α k) q s.order waits)
    (sZ : Schedule I) (D : LinearCode Dit I) (c : I → Ditˣ)
    (bX bZ b : W) (u : Banks) (w : Env)
    (hbudget : E.charge + appendCharge H T ≤ 1)
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I)
    (hqX : 1 ≤ qX) (hmargin : 2 * qX ≤ Fintype.card I - k) (hqZ : 1 ≤ qZ) (hq : 1 ≤ q)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α k : Set W))
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ reedSolomon α k)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    ∃ B : Finset I, B.card ≤ 1 ∧
      chargedBranch E H T sZ D qX qZ c bX bZ b u w v ∈ dataSector B v := by
  refine ⟨chargedLanes E H T, chargedLanes_card E H T hbudget, ?_⟩
  simpa only [dataWeyl_zero] using
    chargedBranch_shift_mem_dataSector α ha E H T sZ D c bX bZ b 0 u w hbudget
      hk hkm (by simpa using hqX) hmargin hqZ hq hC hD v hv hvF

/-- An incoming coherent superposition of allowed dit shifts, all of
the same reference-and-data ket. This keeps the earlier margin explicit. -/
noncomputable def incomingDitSector (qX : ℕ) (v : Joint) : Submodule ℂ Joint :=
  Submodule.span ℂ {w | ∃ e : W, hammingNorm e + 1 ≤ qX ∧ w = dataWeyl e 0 v}

/-- Interference among allowable incoming shifts does not weaken the
physical outgoing bound. The common output sector is fixed before
taking the linear combination, not chosen separately per input term. -/
theorem chargedBranch_incomingDitSector_le {sX s : Schedule I} {qX qZ q k : ℕ}
    {waits : List (PrivateReports.Site I p)} (α : W) (ha : Function.Injective α)
    (E : EarlierDitBranch sX p) (H : ExtractionHistory s p)
    (T : TailHistory (reedSolomon α k) q s.order waits)
    (sZ : Schedule I) (D : LinearCode Dit I) (c : I → Ditˣ)
    (bX bZ b : W) (u : Banks) (w : Env)
    (hbudget : E.charge + appendCharge H T ≤ 1)
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I)
    (hmargin : 2 * qX ≤ Fintype.card I - k) (hqZ : 1 ≤ qZ) (hq : 1 ≤ q)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α k : Set W))
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ reedSolomon α k)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    incomingDitSector qX v ≤ (dataSector (chargedLanes E H T) v).comap
      (chargedBranch E H T sZ D qX qZ c bX bZ b u w) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨e, he, rfl⟩
  exact chargedBranch_shift_mem_dataSector α ha E H T sZ D c bX bZ b e u w hbudget
    hk hkm he hmargin hqZ hq hC hD v hv hvF

/-- For the published length and Fourier weights the two support
hypotheses and the distance margins are discharged from the polynomial
encoding. The final dit half only needs radius one. -/
theorem polynomialChargedTail_incomingDitSector_le {sX s : Schedule I} {d : ℕ}
    {waits : List (PrivateReports.Site I p)} (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (E : EarlierDitBranch sX p) (H : ExtractionHistory s p)
    (T : TailHistory (reedSolomon α (d + 1)) 1 s.order waits)
    (sZ : Schedule I) (bX bZ b : W) (u : Banks) (w : Env)
    (hbudget : E.charge + appendCharge H T ≤ 1) (ψ : R × Dit → ℂ) :
    let v := polynomialJointKet α h₀ d ψ
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    incomingDitSector d v ≤ (dataSector (chargedLanes E H T) v).comap
      (chargedBranch E H T sZ D d (d / 2) c bX bZ b u w) := by
  intro v D c
  have hC : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (d + 1) : Set W) :=
    radius_le_minDist p α ha (k := d + 1) (q := 1) (by omega) (by omega)
  have hD : ((2 * (d / 2) + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W) :=
    radius_le_minDist p α ha (k := 2 * d + 1) (q := d / 2) (by omega) (by omega)
  have hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D := by
    simpa only [v, c, D, show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α ha h₀ (d := d) (by omega) ψ
  exact chargedBranch_incomingDitSector_le α ha E H T sZ D c bX bZ b u w hbudget
    (by omega) (by omega) (by omega) (by omega) (by decide)
    hC hD v (polynomialJointKet_support α h₀ d ψ) hF

end FTQCLean.AharonovBenOr.FactoryChargedDitTail

/-!
## Shared occurrence correction for coherent incoming Weyl errors

The same actual clean/faulty histories used for dit shifts can also
correct an incoming phase word. The phase margin counts the union of
its support with the wire of an earlier active SUM replacement. No
phase margin is charged for a later fault in the appended dit circuit.
-/

section

open scoped Matrix

namespace FTQCLean.AharonovBenOr.FactoryChargedWeylTail

open JointExtractionFault JointPhaseExtractionFault
open FactoryTerminalWeylBudget (bankKet)
open RecoveryLaneFault RecoveryFaultSets RecoveryFaultLocations RecoveryResourceBoundary
open CompiledRecoveryAttachment FactoryActiveExtraction FactoryCompiledDitTail
open FactoryNoisyCompiledDitTail FactoryChargedDitTail AddressedFaultSupport QuantumCircuit
open FTQCLean.ReversibleArithmetic

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "Dit" => ZMod p
local notation "W" => Word I p
local notation "Wire" => RepeatedExtraction.Site I I
local notation "Out" => Output I p
local notation "Env" => OtherPorts I p
local notation "Banks" => Env × Env
local notation "Joint" => R × W → ℂ
local notation "phaseMap" => fun z => wordAction (R := R) (syndromePhaseError p z)

theorem phaseMap_cancel (z : W) (v : Joint) : phaseMap (-z) (phaseMap z v) = v := by
  rw [phase_dataWeyl, phase_dataWeyl, dataWeyl_phase_dataWeyl, neg_add_cancel, dataWeyl_zero]

theorem phaseMap_support (C : LinearCode Dit I) (z : W) (v : Joint)
    (hv : ∀ y, v y ≠ 0 → y.2 ∈ C) : ∀ y, phaseMap z v y ≠ 0 → y.2 ∈ C := by
  intro y hy
  apply hv y
  intro h0
  exact hy (by simp [phase_dataWeyl, dataWeyl, h0])

/-- Lift an exact linear tail on the phase-twisted inputs. The temporary
output phase makes the input and output kets identical in the existing
raw Weyl expansion. It is then canceled algebraically; it is not an
extra operation in the actual circuit. -/
theorem replacedDit_tail_phase_uniform (sX : Schedule I) (α : W) (ha : Function.Injective α)
    {k qX : ℕ} (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I)
    (hqX : 2 * qX ≤ Fintype.card I - k) (bX z : W)
    (f : Cut I) (hf : f.visits = sX.visits) (F : Matrix (Input I p) (Input I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Wire => Dit) f.ports)
    (Good : Joint → Prop) (L : (R × Out → ℂ) →ₗ[ℂ] Joint) (ρ : Raw I p → Dit → Dit → ℂ)
    (hL : ∀ v : Joint, (∀ y, v y ≠ 0 → y.2 ∈ reedSolomon α k) → Good v →
      ∀ tag a t, L (rawContribution (reedSolomon α k) qX bX f.wire
        (fun y => phaseMap z v (y.1, y.2.val)) tag a t) = ρ tag a t • v) :
    ∃ B : W → ℂ, ∀ e : W, hammingNorm e + 1 ≤ qX →
      ∀ v : Joint, (∀ y, v y ≠ 0 → y.2 ∈ reedSolomon α k) → Good v →
        L (replacedDitRun sX (reedSolomon α k) qX bX f F (dataWeyl e z v)) = B e • v := by
  let Good' (w : Joint) := ∃ v : Joint, w = phaseMap z v ∧
    (∀ y, v y ≠ 0 → y.2 ∈ reedSolomon α k) ∧ Good v
  obtain ⟨B, hB⟩ := replacedDit_tail_uniform sX α ha hk hkm hqX bX f hf F hF
    Good' ((phaseMap z).comp L) ρ (by
      intro w _ hw tag a t
      obtain ⟨v, rfl, hv, hgood⟩ := hw
      simp only [LinearMap.comp_apply, hL v hv hgood tag a t, map_smul])
  refine ⟨B, ?_⟩
  intro e he v hv hgood
  have hw := hB e he (phaseMap z v) (phaseMap_support (reedSolomon α k) z v hv)
    ⟨v, rfl, hv, hgood⟩
  have heq : dataWeyl e 0 (phaseMap z v) = dataWeyl e z v := by
    rw [phase_dataWeyl, dataWeyl_phase_dataWeyl, zero_add]
  rw [heq] at hw
  have h := congrArg (phaseMap (-z)) hw
  simpa only [LinearMap.comp_apply, map_smul, phaseMap_cancel] using h

/-- Slice a physical phase-half response after all previous bank
ports have been retained in its reference. -/
theorem phaseBank_dataSpectator (sZ : Schedule I) (D : LinearCode Dit I) (qZ : ℕ)
    (c : I → Ditˣ) (bZ x z : W) (u : Banks) (v : Joint) (η : Env → ℂ)
    (hz : hammingNorm z ≤ qZ)
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    let g := weightedFourierPhaseShift p c z
    phaseBank sZ D qZ c bZ u (dataSpectator (dataWeyl x z v) η) =
      (QuditPauli.phaseChar p (forwardPhase c x ⬝ᵥ g) *
        (η u.1 * idealSpectator D qZ g bZ u.2)) • dataWeyl x 0 v := by
  intro g
  change bankKet (phaseRun p sZ D qZ c bZ
    (keepEarlierPorts (dataSpectator (dataWeyl x z v) η))) u = _
  rw [keepEarlierPorts_dataWeyl, phaseRun_weyl p sZ D qZ c x z bZ hz hD _
    (attachEarlier_rotated_support p D c v η hvF)]
  have he : dataWeyl x 0 (attachEarlier v η) = attachEarlier (dataWeyl x 0 v) η := by
    funext y
    simp only [dataWeyl, attachEarlier, mul_assoc]
  rw [he]
  change (bankSlice u) (QuditPauli.phaseChar p (forwardPhase c x ⬝ᵥ g) •
    dataSpectator (attachEarlier (dataWeyl x 0 v) η) (idealSpectator D qZ g bZ)) = _
  rw [bothSpectators_product, map_smul]
  have hslice (w : (R × Env) × Out → ℂ) : bankSlice u w = bankKet w u := rfl
  rw [hslice, bankKet_both, smul_smul]

theorem cleanPrefixBank_weyl_eq (sX sZ : Schedule I) (C D : LinearCode Dit I)
    (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ e z : W) (u : Banks)
    (he : hammingNorm e ≤ qX) (hz : hammingNorm z ≤ qZ)
    (hC : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    cleanPrefixBank sX sZ C D qX qZ c bX bZ u (dataWeyl e z v) =
      (idealSpectator C qX e bX u.1 *
        idealSpectator D qZ (weightedFourierPhaseShift p c z) bZ u.2) • v := by
  change phaseBank sZ D qZ c bZ u (ditRun p sX C qX bX (dataWeyl e z v)) = _
  rw [ditRun_weyl p sX C qX e z bX he hC v hv,
    phaseBank_dataSpectator sZ D qZ c bZ 0 z u v _ hz hD hvF, dataWeyl_zero]
  have h0 : forwardPhase c (0 : W) = 0 := by
    funext i
    simp [forwardPhase]
  simp only [h0, zero_dotProduct, AddChar.map_zero_eq_one, one_mul]

theorem wordSupport_single_subset (i : I) (t : Dit) : wordSupport (Pi.single i t) ⊆ {i} := by
  intro j hj
  by_contra hn
  have hji : j ≠ i := fun h => hn (by simp [h])
  exact (mem_wordSupport _ _).mp hj (by rw [Pi.single_eq_of_ne hji])

theorem weight_add_single_le (i : I) (t : Dit) (z : W) :
    hammingNorm (Pi.single i t + z) ≤ phaseBudget {i} z :=
  hammingNorm_add_le_phaseBudget {i} z _ (wordSupport_single_subset i t)

theorem phaseBudget_empty (z : W) : phaseBudget ∅ z = hammingNorm z := by
  simp [phaseBudget, hammingNorm_eq_support_card]

/-- The fault-support radius belongs to the actual earlier SUM, or is
empty when the charged occurrence can only be in the appended dit tail. -/
def earlierPhaseLanes {sX : Schedule I} : EarlierDitBranch sX p → Finset I
  | .clean => ∅
  | .replaced f _ _ _ => {f.wire}

theorem earlierPhaseLanes_card {sX : Schedule I} (E : EarlierDitBranch sX p) :
    (earlierPhaseLanes E).card = E.charge := by
  cases E <;> simp [earlierPhaseLanes, EarlierDitBranch.charge]

theorem earlierPhaseBudget_le {sX : Schedule I} (E : EarlierDitBranch sX p) (z : W) :
    phaseBudget (earlierPhaseLanes E) z ≤ hammingNorm z + E.charge := by
  simpa only [earlierPhaseLanes_card] using phaseBudget_le_sum (earlierPhaseLanes E) z

set_option maxHeartbeats 850000 in
-- Physical raw terms combine the code-word restriction with two bank projections.
/-- Evaluate one raw Weyl term on a phase-twisted input without changing
the actual supplied targets or deleting any bank. -/
theorem finishCompiled_rawContribution_phase (sZ s : Schedule I) (C D : LinearCode Dit I)
    (qX qZ q : ℕ) (c : I → Ditˣ) (bX bZ b z : W) (f : Cut I)
    (u : Banks) (w : Env) (tag : Raw I p) (a t : Dit)
    (hz : phaseBudget {f.wire} z ≤ qZ) (hq : 1 ≤ q)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    let x := Pi.single f.wire a
    let g := weightedFourierPhaseShift p c (Pi.single f.wire t + z)
    finishCompiled sZ s C D qZ q c bZ b u w
      (rawContribution C qX bX f.wire (fun y => phaseMap z v (y.1, y.2.val)) tag a t) =
      (QuditPauli.phaseChar p (forwardPhase c x ⬝ᵥ g) *
        (intactSpectator C qX bX tag u.1 * idealSpectator D qZ g bZ u.2) *
        idealSpectator C q x b w) • v := by
  intro x g
  let η := intactSpectator C qX bX tag
  let t₀ : W := Pi.single f.wire t
  let v' : Joint := phaseMap z v
  let ψ : R × C → ℂ := fun y => v' (y.1, y.2.val)
  have hext : extendCode C ψ = v' := extendCode_restrict C v' (phaseMap_support C z v hv)
  have hphase : dataWeyl x t₀ v' = dataWeyl x (t₀ + z) v :=
    (congrArg (dataWeyl x t₀) (phase_dataWeyl z v)).trans (dataWeyl_phase_dataWeyl x t₀ z v)
  have harg : dataWeyl x t₀ (extendCode C ψ) = dataWeyl x (t₀ + z) v :=
    (congrArg (dataWeyl x t₀) hext).trans hphase
  let L := compiledDitBranch (R := R) s C q b w
  let P := phaseBank (R := R) sZ D qZ c bZ u
  let μ : ℂ := QuditPauli.phaseChar p (forwardPhase c x ⬝ᵥ g) *
    (η u.1 * idealSpectator D qZ g bZ u.2)
  change L (P (rawContribution C qX bX f.wire ψ tag a t)) =
    (μ * idealSpectator C q x b w) • v
  calc
    _ = L (P (atRaw C qX bX tag (dataWeyl x t₀ (extendCode C ψ)))) :=
      congrArg (fun y => L (P y)) (rawContribution_atRaw C qX bX f.wire ψ tag a t)
    _ = L (P (atRaw C qX bX tag (dataWeyl x (t₀ + z) v))) :=
      congrArg (fun y => L (P (atRaw C qX bX tag y))) harg
    _ = L (P (dataSpectator (dataWeyl x (t₀ + z) v) η)) :=
      congrArg (fun y => L (P y)) (atRaw_dataSpectator C qX bX tag _)
    _ = L (μ • dataWeyl x 0 v) :=
      congrArg (fun y => L y) (phaseBank_dataSpectator sZ D qZ c bZ x (t₀ + z) u v η
        ((weight_add_single_le f.wire t z).trans hz) hD hvF)
    _ = μ • (idealSpectator C q x b w • v) := by
      exact (map_smul L μ _).trans (congrArg (μ • ·)
        (compiledDitBranch_shift s C q x b w
          ((FactoryTerminalWeylBudget.phaseLabel_weight f.wire a).trans hq) hC v hv))
    _ = _ := smul_smul _ _ _

set_option maxHeartbeats 850000 in
-- Coherent extraction uses nested code and record index types.
/-- Conditional on the actual three banks, the early replaced SUM
followed by clean phase and dit halves has a coefficient chosen before
the input ket. The phase radius counts the actual marked data wire. -/
theorem replacedDit_compiled_weyl_uniform (sX sZ s : Schedule I) (α : W)
    (ha : Function.Injective α) {k qX qZ q : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I) (hqX : 2 * qX ≤ Fintype.card I - k)
    (hq : 1 ≤ q) (D : LinearCode Dit I) (c : I → Ditˣ)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α k : Set W))
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (bX bZ b z : W) (f : Cut I) (hf : f.visits = sX.visits)
    (F : Matrix (Input I p) (Input I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Wire => Dit) f.ports)
    (hz : phaseBudget {f.wire} z ≤ qZ) (u : Banks) (w : Env) :
    ∃ B : W → ℂ, ∀ e : W, hammingNorm e + 1 ≤ qX →
      ∀ v : Joint, (∀ y, v y ≠ 0 → y.2 ∈ reedSolomon α k) →
        (∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) →
        finishCompiled sZ s (reedSolomon α k) D qZ q c bZ b u w
          (replacedDitRun sX (reedSolomon α k) qX bX f F (dataWeyl e z v)) = B e • v := by
  let C := reedSolomon α k
  let ρ (tag : Raw I p) (a t : Dit) : ℂ :=
    let x : W := Pi.single f.wire a
    let g := weightedFourierPhaseShift p c (Pi.single f.wire t + z)
    QuditPauli.phaseChar p (forwardPhase c x ⬝ᵥ g) *
      (intactSpectator C qX bX tag u.1 * idealSpectator D qZ g bZ u.2) *
      idealSpectator C q x b w
  refine replacedDit_tail_phase_uniform sX α ha hk hkm hqX bX z f hf F hF
    (fun v => ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D)
    (finishCompiled sZ s C D qZ q c bZ b u w) ρ ?_
  intro v hv hvF tag a t
  exact finishCompiled_rawContribution_phase sZ s C D qX qZ q c bX bZ b z f u w
    tag a t hz hq hC hD v hv hvF

set_option maxHeartbeats 850000 in
-- The same physical evaluation is specialized at two charge cases.
/-- A phase margin confined to the marked earlier lane suffices for
correctness of the charged branch on an incoming Weyl generator.
The outgoing lane set remains fixed for the full input space. -/
theorem chargedBranch_weyl_mem_dataSector {sX s : Schedule I} {qX qZ q k : ℕ}
    {waits : List (PrivateReports.Site I p)} (α : W) (ha : Function.Injective α)
    (E : EarlierDitBranch sX p) (H : ExtractionHistory s p)
    (T : TailHistory (reedSolomon α k) q s.order waits)
    (sZ : Schedule I) (D : LinearCode Dit I) (c : I → Ditˣ)
    (bX bZ b e z : W) (u : Banks) (w : Env)
    (hbudget : E.charge + appendCharge H T ≤ 1) (hk : 1 ≤ k)
    (hkm : k ≤ Fintype.card I) (he : hammingNorm e + E.charge ≤ qX)
    (hmargin : 2 * qX ≤ Fintype.card I - k)
    (hz : phaseBudget (earlierPhaseLanes E) z ≤ qZ) (hq : 1 ≤ q)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α k : Set W))
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ reedSolomon α k)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    chargedBranch E H T sZ D qX qZ c bX bZ b u w (dataWeyl e z v) ∈
      dataSector (chargedLanes E H T) v := by
  cases E with
  | clean =>
    have htail : appendCharge H T ≤ 1 := by simpa [EarlierDitBranch.charge] using hbudget
    have hz' : hammingNorm z ≤ qZ := by simpa [earlierPhaseLanes, phaseBudget_empty] using hz
    have he' : hammingNorm e ≤ qX := by simpa [EarlierDitBranch.charge] using he
    let C := reedSolomon α k
    change ditBank w (historyDit H T b (cleanPrefixBank sX sZ C D qX qZ c bX bZ u
      (dataWeyl e z v))) ∈ dataSector _ v
    rw [cleanPrefixBank_weyl_eq sX sZ C D qX qZ c bX bZ e z u he' hz'
      (radius_le_minDist p α ha hk (by omega)) hD v hv hvF, map_smul, map_smul]
    exact (dataSector _ v).smul_mem _ (ditBank_mem_dataSector _ v w _
      (historyDit_mem_weylSetSpan H T b
        ((extraction_card_le_appendCharge H T).trans (htail.trans hq)) hC v hv))
  | replaced f hs F hF =>
    have ht : appendCharge H T = 0 := by
      change 1 + appendCharge H T ≤ 1 at hbudget
      omega
    obtain ⟨B, hB⟩ := replacedDit_compiled_weyl_uniform sX sZ s α ha hk hkm hmargin hq D c
      hC hD bX bZ b z f hs F hF hz u w
    change _ ∈ dataSector ∅ v
    rw [chargedBranch_replaced_eq H T sZ D qX qZ c bX bZ b u w f hs F hF ht (dataWeyl e z v),
      hB e he v hv hvF]
    exact (dataSector ∅ v).smul_mem _ (mem_dataSector_empty v)

/-- All coherent combinations of incoming Weyl generators meeting both
radius constraints for the same actual earlier history. -/
noncomputable def incomingWeylSector (qX qZ charge : ℕ) (D : Finset I) (v : Joint) :
    Submodule ℂ Joint :=
  Submodule.span ℂ {w | ∃ e z : W, hammingNorm e + charge ≤ qX ∧
    phaseBudget D z ≤ qZ ∧ w = dataWeyl e z v}

theorem chargedBranch_incomingWeylSector_le {sX s : Schedule I} {qX qZ q k : ℕ}
    {waits : List (PrivateReports.Site I p)} (α : W) (ha : Function.Injective α)
    (E : EarlierDitBranch sX p) (H : ExtractionHistory s p)
    (T : TailHistory (reedSolomon α k) q s.order waits)
    (sZ : Schedule I) (D : LinearCode Dit I) (c : I → Ditˣ)
    (bX bZ b : W) (u : Banks) (w : Env)
    (hbudget : E.charge + appendCharge H T ≤ 1) (hk : 1 ≤ k)
    (hkm : k ≤ Fintype.card I) (hmargin : 2 * qX ≤ Fintype.card I - k) (hq : 1 ≤ q)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α k : Set W))
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ reedSolomon α k)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    incomingWeylSector qX qZ E.charge (earlierPhaseLanes E) v ≤
      (dataSector (chargedLanes E H T) v).comap (chargedBranch E H T sZ D qX qZ c bX bZ b u w) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨e, z, he, hz, rfl⟩
  exact chargedBranch_weyl_mem_dataSector α ha E H T sZ D c bX bZ b e z u w hbudget
    hk hkm he hmargin hz hq hC hD v hv hvF

/-- All distances and code support hypotheses are discharged for the
published length, polynomial code and complementary Fourier weights. -/
theorem polynomialChargedTail_incomingWeylSector_le {sX s : Schedule I} {d : ℕ}
    {waits : List (PrivateReports.Site I p)} (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (E : EarlierDitBranch sX p) (H : ExtractionHistory s p)
    (T : TailHistory (reedSolomon α (d + 1)) 1 s.order waits)
    (sZ : Schedule I) (bX bZ b : W) (u : Banks) (w : Env)
    (hbudget : E.charge + appendCharge H T ≤ 1) (ψ : R × Dit → ℂ) :
    let v := polynomialJointKet α h₀ d ψ
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    incomingWeylSector d (d / 2) E.charge (earlierPhaseLanes E) v ≤
      (dataSector (chargedLanes E H T) v).comap
        (chargedBranch E H T sZ D d (d / 2) c bX bZ b u w) := by
  intro v D c
  have hC : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (d + 1) : Set W) :=
    radius_le_minDist p α ha (k := d + 1) (q := 1) (by omega) (by omega)
  have hD : ((2 * (d / 2) + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W) :=
    radius_le_minDist p α ha (k := 2 * d + 1) (q := d / 2) (by omega) (by omega)
  have hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D := by
    simpa only [v, c, D, show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α ha h₀ (d := d) (by omega) ψ
  exact chargedBranch_incomingWeylSector_le α ha E H T sZ D c bX bZ b u w hbudget
    (by omega) (by omega) (by omega) (by decide)
    hC hD v (polynomialJointKet_support α h₀ d ψ) hF

end FTQCLean.AharonovBenOr.FactoryChargedWeylTail

end
