/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.DitOccurrenceBudget
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.NoisyCompiledDitTail

/-!
# One occurrence across a replaced SUM and the appended dit circuit

Both mutually exclusive cases evaluate the same scheduled prefix,
phase half, and appended history. One allocated occurrence cannot be
spent on the earlier SUM and again on the appended circuit.
-/

open Matrix Finset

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
