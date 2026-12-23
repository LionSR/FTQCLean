/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.FourierFault

/-!
# One addressed replacement in polynomial CSS recovery

The fault tags keep the actual extraction, report, exchange, Fourier
and final-wait locations. Supplied targets and reserve are not
locations in this interface.
-/

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryFaultLocations

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Record" => JointExtractionFault.Raw I p

/-- Exact chronology used by both supplied-resource recovery halves. -/
structure Schedule (I : Type) where
  visits : List (I × I)
  visits_nodup : visits.Nodup
  all_visits : ∀ v, v ∈ visits
  order : List I
  order_nodup : order.Nodup
  all_lanes : ∀ i, i ∈ order

/-- One replacement in the repeated-extraction half, before or after
the actual compiler input boundary. Each replacement uses its
own declared physical ports. -/
inductive HalfFault (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) where
  | extraction (f : Cut I) (h : f.visits = s.visits)
      (F : Matrix (Input I p) (Input I p) ℂ)
      (hF : F ∈ ManyBody.supportedOperators (fun _ : RepeatedExtraction.Site I I => ZMod p) f.ports)
  | tail (loc : TailLocation C q s.order) (F : Matrix (Output I p) (Output I p) ℂ)
      (hF : F ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
        loc.gate.ports)

/-- An extraction fault can change one report coordinate. Tail faults
occur after the ideal extraction and use the ordinary incoming radius. -/
def HalfFault.headroom {s : Schedule I} {C : LinearCode (ZMod p) I} {q : ℕ} :
    HalfFault s C q → ℕ
  | .extraction .. => 1
  | .tail .. => 0

noncomputable def HalfFault.run {R : Type} {s : Schedule I} {C : LinearCode (ZMod p) I} {q : ℕ}
    (f : HalfFault s C q) (e b : W) (ψ : R × C → ℂ) : R × Output I p → ℂ :=
  match f with
  | .extraction cut _ F _ =>
    let g := FeedbackGate.addressed (RepeatedExtraction.extractionGate
      (p := p) (cut.report, cut.wire))
    faultMap C q s.order e b cut ψ (F * g.opᴴ)
  | .tail loc F _ => runTail C s.visits e b ψ (loc.replace F)

theorem HalfFault.recovered {R : Type} (s : Schedule I) (α : W) (hα : Function.Injective α)
    {k q : ℕ} (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I) (hq : 2 * q ≤ Fintype.card I - k)
    (f : HalfFault s (reedSolomon α k) q) (e b : W) (he : hammingNorm e + f.headroom ≤ q)
    (ψ : R × reedSolomon α k → ℂ) :
    ∃ i : I, ∀ raw : Record,
      selectRaw raw (f.run e b ψ) ∈ laneWeylSpan i (extendCode (reedSolomon α k) ψ) := by
  cases f with
  | extraction cut hcut F hF =>
    have h : hammingNorm e + 1 ≤ q := he
    have hn : cut.visits.Nodup := hcut ▸ s.visits_nodup
    have hall (v : I × I) : v ∈ cut.visits := hcut ▸ s.all_visits v
    refine ⟨cut.wire, fun raw => ?_⟩
    have hw := replacement_raw_recovered cut F hF hn hall α hα hk hkm hq e b h
      s.order s.order_nodup s.all_lanes ψ raw
    apply recordedDataSpan_le_laneWeylSpan (reedSolomon α k) q b raw
    have hspan : (Set.range fun az : ZMod p × ZMod p =>
        rawContribution (reedSolomon α k) q b cut.wire ψ raw az.1 az.2) ⊆
        recordedDataSpan (reedSolomon α k) q b raw cut.wire (extendCode (reedSolomon α k) ψ) := by
      rintro _ ⟨⟨a, z⟩, rfl⟩
      change rawContribution (reedSolomon α k) q b cut.wire ψ raw a z ∈ _
      rw [rawContribution_atRaw]
      exact Submodule.subset_span ⟨(a, z), rfl⟩
    exact (Submodule.span_le.mpr hspan) hw
  | tail loc F hF =>
    have h : hammingNorm e ≤ q := by simpa only [HalfFault.headroom, add_zero] using he
    exact tail_replacement_recovered _ q s.visits s.visits_nodup s.all_visits
      s.order s.order_nodup s.all_lanes e b h
      (reedSolomon_correctable_radius α hα hk hkm (by omega)) ψ loc F hF

/-- One phase-half fault at either onsite layer or one location of the
addressed middle circuit. -/
inductive PhaseFault (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) where
  | middle (f : HalfFault s C q)
  | fourier (d : FourierDirection) (i : I) (F : Matrix (ZMod p) (ZMod p) ℂ)
  | finalWait (site : PrivateReports.Site I p) (F : Matrix (Output I p) (Output I p) ℂ)
      (hF : F ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
        (waitGate site).ports)

/-- Forward Fourier and extraction may add one incoming dit in the
rotated basis. The terminal portion and inverse Fourier layer use the
ordinary phase radius. -/
def PhaseFault.headroom {s : Schedule I} {C : LinearCode (ZMod p) I} {q : ℕ} :
    PhaseFault s C q → ℕ
  | .middle f => f.headroom
  | .fourier .forward _ _ => 1
  | .fourier .inverse _ _ | .finalWait .. => 0

noncomputable def PhaseFault.run {R : Type} {s : Schedule I} {C : LinearCode (ZMod p) I} {q : ℕ}
    (f : PhaseFault s C q) (c : I → (ZMod p)ˣ) (z b : W) (ψ : R × W → ℂ) :
    R × Output I p → ℂ :=
  let ψ' : R × C → ℂ := fun y => wordAction (weightedFourierCircuit p c).op ψ (y.1, y.2.val)
  let e := weightedFourierPhaseShift p c z
  match f with
  | .middle m => onData (weightedFourierCircuit p c).adjoint.op (m.run e b ψ')
  | .fourier .forward i F => onData (weightedFourierCircuit p c).adjoint.op
      (runInput C q s.visits s.order b (wordAction (fourierReplacement .forward c i F)
        (dataWeyl 0 z ψ)))
  | .fourier .inverse i F => onData (fourierReplacement .inverse c i F)
      (runTail C s.visits e b ψ' (eval (tailGates C q s.order)))
  | .finalWait _ F _ => outputAction F (onData (weightedFourierCircuit p c).adjoint.op
      (runTail C s.visits e b ψ' (eval (tailGates C q s.order))))

/-- Exactly one addressed phase-half replacement, at its required
input headroom, leaves every actual raw branch in a one-site span. -/
theorem PhaseFault.recovered {R : Type} (s : Schedule I) (α : W) (hα : Function.Injective α)
    {k q : ℕ} (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I) (hq : 2 * q ≤ Fintype.card I - k)
    (f : PhaseFault s (reedSolomon α k) q) (c : I → (ZMod p)ˣ) (z b : W)
    (hz : hammingNorm z + f.headroom ≤ q)
    (ψ : R × W → ℂ) (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 →
      y.2 ∈ reedSolomon α k) :
    ∃ i : I, ∀ raw : Record, selectRaw raw (f.run c z b ψ) ∈ laneWeylSpan i ψ := by
  let C := reedSolomon α k
  let ψ' : R × C → ℂ := fun y => wordAction (weightedFourierCircuit p c).op ψ (y.1, y.2.val)
  have hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W) := by
    have hh : ((2 * q + 1 : ℕ) : ℕ∞) + (k : ℕ∞) ≤ Fintype.card I + 1 := by
      exact_mod_cast (show 2 * q + 1 + k ≤ Fintype.card I + 1 by omega)
    exact (ENat.add_le_add_iff_right (by simp : (k : ℕ∞) ≠ ⊤)).mp
      ((minDist_reedSolomon hα hk hkm) ▸ hh)
  cases f with
  | middle m =>
    have he : hammingNorm (weightedFourierPhaseShift p c z) + m.headroom ≤ q := by
      rwa [hammingNorm_weightedFourierPhaseShift]
    obtain ⟨i, hi⟩ := m.recovered s α hα hk hkm hq _ b he ψ'
    refine ⟨i, fun raw => ?_⟩
    change selectRaw raw (onData (weightedFourierCircuit p c).adjoint.op
      (m.run (weightedFourierPhaseShift p c z) b ψ')) ∈ _
    rw [selectRaw_onData]
    apply inverseFourier_laneWeylSpan
    have h := hi raw
    have hExt : extendCode (reedSolomon α k) ψ' =
        wordAction (weightedFourierCircuit p c).op ψ :=
      extendCode_restrict (reedSolomon α k) _ hψ
    rwa [hExt] at h
  | fourier d i F =>
    refine ⟨i, fun raw => ?_⟩
    cases d with
    | forward =>
      exact forward_fourier_replacement_recovered C q s.visits s.visits_nodup s.all_visits
        s.order s.order_nodup s.all_lanes c z b hz hd ψ hψ i F raw
    | inverse =>
      have hw : hammingNorm z ≤ q := by simpa only [headroom, add_zero] using hz
      have hnat : 2 * hammingNorm z + 1 ≤ 2 * q + 1 := by omega
      have hcast : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ((2 * q + 1 : ℕ) : ℕ∞) := by
        exact_mod_cast hnat
      exact inverse_fourier_replacement_recovered C q s.visits s.visits_nodup s.all_visits
        s.order s.order_nodup s.all_lanes c z b hw (hcast.trans hd) ψ hψ i F raw
  | finalWait site F hF =>
    let e := weightedFourierPhaseShift p c z
    have he : hammingNorm e ≤ q := by
      simpa only [e, hammingNorm_weightedFourierPhaseShift, headroom, add_zero] using hz
    have hn : 2 * hammingNorm e + 1 ≤ 2 * q + 1 := by omega
    have hcast : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ((2 * q + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast hn
    refine ⟨site.1, fun raw => ?_⟩
    apply selectRaw_laneWeylSpan
    change outputAction F (onData (weightedFourierCircuit p c).adjoint.op
      (runTail C s.visits e b ψ' (eval (tailGates C q s.order)))) ∈ laneWeylSpan site.1 ψ
    rw [runTail_ideal C q s.visits s.visits_nodup s.all_visits s.order s.order_nodup
      s.all_lanes e b he (hcast.trans hd) ψ',
      show extendCode C ψ' = _ from extendCode_restrict C _ hψ,
      onData_dataSpectator, wordFourier_cancel]
    apply outputAction_mem_laneWeylSpan
    exact ManyBody.supportedOperators_mono
      (Finset.singleton_subset_iff.mpr ((PrivateReports.mem_laneSites site.1 site).mpr rfl)) hF

/-- A stitched ideal dit half followed by the classified noisy phase
half. The first raw coefficient remains in the supplied branch ket. -/
theorem PhaseFault.afterIdealDit {R : Type} (s : Schedule I) (α : W) (hα : Function.Injective α)
    {k q : ℕ} (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I) (hq : 2 * q ≤ Fintype.card I - k)
    (f : PhaseFault s (reedSolomon α k) q) (c : I → (ZMod p)ˣ)
    (B : LinearCode (ZMod p) I) (e z b rawX : W)
    (he : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hz : hammingNorm z + f.headroom ≤ q)
    (ψ : R × W → ℂ) (hB : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ reedSolomon α k) :
    let ψX := syndromeTarget B.toAddSubgroup (rawX - e) • ψ
    idealDitBranch B rawX (dataWeyl e z ψ) = dataWeyl 0 z ψX ∧
      ∃ i : I, ∀ raw : Record, selectRaw raw (f.run c z b ψX) ∈ laneWeylSpan i ψX := by
  intro ψX
  constructor
  · rw [idealDitBranch_dataWeyl B rawX e z ψ hB he, ← phase_dataWeyl, ← phase_dataWeyl, map_smul]
  · apply f.recovered s α hα hk hkm hq c z b hz ψX
    intro y hy
    apply hψ y
    intro h
    apply hy
    change wordAction (weightedFourierCircuit p c).op
      (syndromeTarget B.toAddSubgroup (rawX - e) • ψ) y = 0
    rw [map_smul, Pi.smul_apply, h, smul_zero]

/-- Apply the next fixed ideal branch to the data tensor factor. The
earlier raw, reserve and workspace registers stay physically resident. -/
def liftDataBranch {R : Type} (L : (R × W → ℂ) →ₗ[ℂ] (R × W → ℂ)) :
    (R × Output I p → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) where
  toFun ψ y := L (fun x => ψ (x.1, outputSplit.symm (x.2, (outputSplit y.2).2)))
    (y.1, readData y.2)
  map_add' ψ φ := by
    funext ⟨r, y⟩
    exact congrFun (map_add L _ _) (r, readData y)
  map_smul' a ψ := by
    funext ⟨r, y⟩
    exact congrFun (map_smul L a _) (r, readData y)

theorem liftDataBranch_dataSpectator {R : Type} (L : (R × W → ℂ) →ₗ[ℂ] (R × W → ℂ))
    (ψ : R × W → ℂ) (η : OtherPorts I p → ℂ) :
    liftDataBranch L (dataSpectator ψ η) = dataSpectator (L ψ) η := by
  funext ⟨r, y⟩
  let v := (outputSplit y).2
  have h (x : R × W) : dataSpectator ψ η (x.1, outputSplit.symm (x.2, v)) =
      (η v • ψ) x := by
    have hsplit := outputSplit.apply_symm_apply (x.2, v)
    change ψ (x.1, (outputSplit (outputSplit.symm (x.2, v))).1) *
      η (outputSplit (outputSplit.symm (x.2, v))).2 = _
    rw [hsplit]
    exact mul_comm _ _
  change L (fun x => dataSpectator ψ η (x.1, outputSplit.symm (x.2, v))) (r, readData y) =
    L ψ (r, readData y) * η v
  simp_rw [h]
  change L (η v • ψ) (r, readData y) = _
  rw [map_smul]
  exact mul_comm _ _

/-- The ideal phase half removes the potentially added phase at the
faulty coordinate while retaining all earlier spectator amplitudes. -/
theorem idealPhase_laneWeylSpan {R : Type} (c : I → (ZMod p)ˣ)
    (C : LinearCode (ZMod p) I) (q : ℕ) (z raw : W) (i : I) (ψ : R × W → ℂ)
    (hz : hammingNorm z + 1 ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (w : R × Output I p → ℂ) (hw : w ∈ laneWeylSpan i (dataWeyl 0 z ψ)) :
    liftDataBranch (idealPhaseBranch c C raw) w ∈ laneWeylSpan i ψ := by
  change w ∈ (laneWeylSpan i ψ).comap (liftDataBranch (idealPhaseBranch c C raw))
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨⟨⟨a, t⟩, η⟩, rfl⟩
  have h := (hammingNorm_add_single_le z i t).trans hz
  have hnat : 2 * hammingNorm (Pi.single i t + z) + 1 ≤ 2 * q + 1 := by omega
  have hcast : ((2 * hammingNorm (Pi.single i t + z) + 1 : ℕ) : ℕ∞) ≤
      ((2 * q + 1 : ℕ) : ℕ∞) := by exact_mod_cast hnat
  change liftDataBranch (idealPhaseBranch c C raw) (dataSpectator
    (dataWeyl (Pi.single i a) (Pi.single i t) (dataWeyl 0 z ψ)) η) ∈ laneWeylSpan i ψ
  rw [liftDataBranch_dataSpectator, dataWeyl_phase_dataWeyl,
    idealPhaseBranch_dataWeyl c C raw _ _ ψ hψ (hcast.trans hd)]
  have hzero : (0 : W) = Pi.single i 0 := (Pi.single_zero i).symm
  rw [hzero]
  have hscale (k : ℂ) (v : R × W → ℂ) : dataSpectator (k • v) η =
      k • dataSpectator v η := by
    funext y
    simp only [dataSpectator, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hscale]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨((a, 0), η), rfl⟩)

/-- Classified noisy dit half followed by an ideal phase half, for
every pair of actual raw records. The extraction headroom depends on
the dit location. The next half allows one extra phase coordinate. -/
theorem HalfFault.beforeIdealPhase {R : Type} (s : Schedule I) (α : W) (hα : Function.Injective α)
    {k q : ℕ} (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I) (hq : 2 * q ≤ Fintype.card I - k)
    (f : HalfFault s (reedSolomon α k) q) (c : I → (ZMod p)ˣ) (C : LinearCode (ZMod p) I)
    (qZ : ℕ) (e z b : W) (he : hammingNorm e + f.headroom ≤ q) (hz : hammingNorm z + 1 ≤ qZ)
    (hd : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ reedSolomon α k)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C) :
    let ψ' : R × reedSolomon α k → ℂ := fun y => dataWeyl 0 z ψ (y.1, y.2.val)
    ∃ i : I, ∀ raw : Record, ∀ rawZ : W,
      liftDataBranch (idealPhaseBranch c C rawZ) (selectRaw raw (f.run e b ψ')) ∈
        laneWeylSpan i ψ := by
  intro ψ'
  have hψz : ∀ y, dataWeyl 0 z ψ y ≠ 0 → y.2 ∈ reedSolomon α k := by
    rintro ⟨r, x⟩ hx
    apply hψ (r, x)
    intro h
    apply hx
    simp [dataWeyl, h]
  obtain ⟨i, hi⟩ := f.recovered s α hα hk hkm hq e b he ψ'
  refine ⟨i, fun raw rawZ => idealPhase_laneWeylSpan c C qZ z rawZ i ψ hz hd hF _ ?_⟩
  simpa only [show extendCode (reedSolomon α k) ψ' = _ from
    extendCode_restrict _ _ hψz] using hi raw

end FTQCLean.AharonovBenOr.RecoveryFaultLocations
