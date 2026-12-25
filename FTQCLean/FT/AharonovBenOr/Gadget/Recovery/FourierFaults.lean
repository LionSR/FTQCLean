/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.FaultLocations

/-!
# Faults in the weighted Fourier pair

Locations of the weighted Fourier pair, and one replacement at a given address of the recovery.
-/

open Matrix QuantumCircuit

/-!
## Location semantics for the weighted Fourier pair

A location replaces one onsite factor in the evaluated native layer.
The forward and inverse replacements both have exact pre- and
post-layer one-site forms. A faulty inverse layer acts on the
factored ideal output of the compiled complementary half.
-/

namespace FTQCLean.AharonovBenOr.RecoveryFaultLocations

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Record" => JointExtractionFault.Raw I p

/-- Coordinates of the two weighted Fourier layers. Both directions use
exactly one weighted Fourier matrix per data site. -/
inductive FourierDirection
  | forward
  | inverse
  deriving DecidableEq

noncomputable def FourierDirection.factor (d : FourierDirection) (c : (ZMod p)ˣ) :
    Matrix (ZMod p) (ZMod p) ℂ :=
  match d with
  | .forward => weightedFourier p c
  | .inverse => (weightedFourier p c)ᴴ

theorem FourierDirection.factor_unitary (d : FourierDirection) (c : (ZMod p)ˣ) :
    d.factor c ∈ Matrix.unitaryGroup (ZMod p) ℂ := by
  cases d with
  | forward => exact weightedFourier_unitary p c
  | inverse =>
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change ((weightedFourier p c)ᴴ)ᴴ * (weightedFourier p c)ᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (weightedFourier_unitary p c)

noncomputable def fourierLayer (d : FourierDirection) (c : I → (ZMod p)ˣ) : Matrix W W ℂ :=
  Matrix.piKronecker (fun j => d.factor (c j))

theorem fourierLayer_forward (c : I → (ZMod p)ˣ) :
    fourierLayer .forward c = (weightedFourierCircuit p c).op := by
  rw [weightedFourierCircuit, UnitaryCircuit.op_onsite]
  rfl

theorem fourierLayer_inverse (c : I → (ZMod p)ˣ) :
    fourierLayer .inverse c = (weightedFourierCircuit p c).adjoint.op := by
  rw [UnitaryCircuit.op_adjoint, ← fourierLayer_forward]
  exact (conjTranspose_piKronecker (fun j => weightedFourier p (c j))).symm

/-- A replacement of the single native gate at `i` in one of the two
layers. `F` can be any one-dit matrix, such as an individual Kraus term. -/
noncomputable def fourierReplacement (d : FourierDirection) (c : I → (ZMod p)ˣ)
    (i : I) (F : Matrix (ZMod p) (ZMod p) ℂ) : Matrix W W ℂ :=
  Matrix.piKronecker (Function.update (fun j => d.factor (c j)) i F)

theorem fourierReplacement_post (d : FourierDirection) (c : I → (ZMod p)ˣ)
    (i : I) (F : Matrix (ZMod p) (ZMod p) ℂ) :
    fourierReplacement d c i F =
      ManyBody.placeAt i (F * (d.factor (c i))ᴴ) * fourierLayer d c := by
  rw [fourierReplacement, fourierLayer, ManyBody.placeAt_eq_piKronecker, piKronecker_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self, mul_assoc]
    have hu : (d.factor (c i))ᴴ * d.factor (c i) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (d.factor_unitary (c i))
    rw [hu, mul_one]
  · simp only [Function.update_of_ne h, one_mul]

theorem fourierReplacement_pre (d : FourierDirection) (c : I → (ZMod p)ˣ)
    (i : I) (F : Matrix (ZMod p) (ZMod p) ℂ) :
    fourierReplacement d c i F =
      fourierLayer d c * ManyBody.placeAt i ((d.factor (c i))ᴴ * F) := by
  rw [fourierReplacement, fourierLayer, ManyBody.placeAt_eq_piKronecker, piKronecker_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self, ← mul_assoc]
    have hu : d.factor (c i) * (d.factor (c i))ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (d.factor_unitary (c i))
    rw [hu, one_mul]
  · simp only [Function.update_of_ne h, mul_one]

/-- Data matrix multiplication also composes on the actual output layout. -/
theorem onData_mul {R : Type} (A B : Matrix W W ℂ) (ψ : R × Output I p → ℂ) :
    onData (A * B) ψ = onData A (onData B ψ) := by
  funext ⟨r, y⟩
  have hd (x : W) : readData (setData y x) = x := by
    funext j
    simp [readData, setData]
  have hs (x v : W) : setData (setData y x) v = setData y v := by
    funext ⟨j, s⟩
    by_cases h : s = .inr 0 <;> simp [setData, h]
  change ((A * B).mulVec (fun x => ψ (r, setData y x))) (readData y) =
    A.mulVec (fun x => B.mulVec (fun v => ψ (r, setData (setData y x) v))
      (readData (setData y x))) (readData y)
  simp only [hd, hs, Matrix.mulVec_mulVec]

/-- A data-local matrix is placed at the same named physical site
in the output bank. -/
theorem onData_placeAt {R : Type} (i : I) (A : Matrix (ZMod p) (ZMod p) ℂ)
    (ψ : R × Output I p → ℂ) :
    onData (ManyBody.placeAt i A) ψ =
      outputAction (ManyBody.placeAt (i, .inr 0) A) ψ := by
  funext ⟨r, y⟩
  change (ManyBody.placeAt i A).mulVec (fun x => ψ (r, setData y x)) (readData y) =
    (ManyBody.placeAt (i, .inr 0) A).mulVec (fun x => ψ (r, x)) y
  rw [ManyBody.placeAt_mulVec_apply, ManyBody.placeAt_mulVec_apply]
  apply Finset.sum_congr rfl
  intro b _
  have he : setData y (Function.update (readData y) i b) = Function.update y (i, .inr 0) b := by
    funext ⟨j, s⟩
    by_cases hs : s = .inr 0
    · subst s
      by_cases hj : j = i
      · subst j
        simp [setData]
      · simp [setData, readData, hj]
    · have hne : (j, s) ≠ (i, .inr 0) := fun h => hs (congrArg Prod.snd h)
      simp [setData, hs, hne]
  rw [he]
  rfl

/-- A single replacement in the inverse Fourier layer after ideal
repeated extraction and terminal use needs only the ordinary phase
radius. The raw branch keeps its exact, unnormalized coefficients. -/
theorem inverse_fourier_replacement_recovered {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (hn : visits.Nodup) (hall : ∀ v, v ∈ visits)
    (order : List I) (ho : order.Nodup) (hoa : ∀ i, i ∈ order)
    (c : I → (ZMod p)ˣ) (z b : W) (hz : hammingNorm z ≤ q)
    (hd : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (i : I) (F : Matrix (ZMod p) (ZMod p) ℂ) (raw : Record) :
    let ψ' : R × C → ℂ := fun y => wordAction (weightedFourierCircuit p c).op ψ (y.1, y.2.val)
    selectRaw raw (onData (fourierReplacement .inverse c i F)
      (runTail C visits (weightedFourierPhaseShift p c z) b ψ' (eval (tailGates C q order)))) ∈
      laneWeylSpan i ψ := by
  intro ψ'
  apply selectRaw_laneWeylSpan
  have he : hammingNorm (weightedFourierPhaseShift p c z) ≤ q := by
    simpa only [hammingNorm_weightedFourierPhaseShift] using hz
  have hde : ((2 * hammingNorm (weightedFourierPhaseShift p c z) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (C : Set W) := by
    simpa only [hammingNorm_weightedFourierPhaseShift] using hd
  rw [fourierReplacement_post, fourierLayer_inverse, onData_mul, onData_placeAt,
    runTail_ideal C q visits hn hall order ho hoa _ b he hde ψ',
    show extendCode C ψ' = _ from extendCode_restrict C _ hψ, onData_dataSpectator,
    wordFourier_cancel]
  apply outputAction_mem_laneWeylSpan
  apply ManyBody.supportedOperators_mono _ (ManyBody.placeAt_mem_supportedOperators _ _)
  exact Finset.singleton_subset_iff.mpr ((PrivateReports.mem_laneSites i _).mpr rfl)

private theorem wordAction_pauli {R : Type} (P : QuditPauli p I) (ψ : R × W → ℂ) :
    wordAction (QuditPauli.toMatrix P) ψ =
      QuditPauli.phaseChar p P.phase • dataWeyl P.x P.z ψ := by
  funext ⟨r, y⟩
  change (QuditPauli.toMatrix P).mulVec (fun x => ψ (r, x)) y = _
  rw [pauli_mulVec]
  simp only [dataWeyl, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem wordPauli_single {i : I} (P : QuditPauli p I) (h : P.support ⊆ {i}) :
    P.x = Pi.single i (P.x i) ∧ P.z = Pi.single i (P.z i) := by
  have hz (j : I) (hj : j ≠ i) : P.x j = 0 ∧ P.z j = 0 := by
    have hp : j ∉ P.support := fun hj' => hj (Finset.mem_singleton.mp (h hj'))
    simpa only [GenPauli.mem_support, not_or, not_not] using hp
  constructor
  · funext j
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, (hz j hj).1]
  · funext j
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, (hz j hj).2]

private theorem forward_ideal_weyl {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (hn : visits.Nodup) (hall : ∀ v, v ∈ visits)
    (order : List I) (ho : order.Nodup) (hoa : ∀ i, i ∈ order)
    (c : I → (ZMod p)ˣ) (a z b : W) (ψ : R × W → ℂ)
    (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (hz : hammingNorm z ≤ q)
    (hd : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W)) :
    let e := weightedFourierPhaseShift p c z
    onData (weightedFourierCircuit p c).adjoint.op
      (runInput C q visits order b (wordAction (weightedFourierCircuit p c).op
        (dataWeyl a z ψ))) =
      QuditPauli.phaseChar p (forwardPhase c a ⬝ᵥ e) •
        dataSpectator (dataWeyl a 0 ψ) (idealSpectator C q e b) := by
  intro e
  have he : hammingNorm e ≤ q := by simpa only [e, hammingNorm_weightedFourierPhaseShift] using hz
  have hdist : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W) := by
    simpa only [e, hammingNorm_weightedFourierPhaseShift] using hd
  have hforward := forwardFourier_dataWeyl c a z ψ
  dsimp only at hforward
  rw [hforward]
  simp only [map_smul]
  have hrec := runInput_dataWeyl C q visits hn hall order ho hoa e (forwardPhase c a) b he hdist
    (wordAction (weightedFourierCircuit p c).op ψ) hψ
  rw [hrec, onData_dataSpectator, inverseFourier_dataWeyl, wordFourier_cancel]
  have hshift : inverseShift c (forwardPhase c a) = a := by
    funext j
    change (c j : ZMod p) * a j / (c j : ZMod p) = a j
    field_simp [(c j).ne_zero]
  have hphase : inversePhase c (0 : W) = 0 := funext fun j => mul_zero _
  rw [hshift, hphase]
  simp only [dotProduct_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]
  rfl

/-- A forward Fourier replacement can introduce one extra phase before
the layer. After the ideal repeated correction, the residual is confined
to the faulty coordinate. The extra unit of phase weight is charged to
that Fourier location. -/
theorem forward_fourier_replacement_recovered {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (hn : visits.Nodup) (hall : ∀ v, v ∈ visits)
    (order : List I) (ho : order.Nodup) (hoa : ∀ i, i ∈ order)
    (c : I → (ZMod p)ˣ) (z b : W) (hz : hammingNorm z + 1 ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (i : I) (F : Matrix (ZMod p) (ZMod p) ℂ) (raw : Record) :
    selectRaw raw (onData (weightedFourierCircuit p c).adjoint.op
      (runInput C q visits order b (wordAction (fourierReplacement .forward c i F)
        (dataWeyl 0 z ψ)))) ∈ laneWeylSpan i ψ := by
  classical
  apply selectRaw_laneWeylSpan
  rw [fourierReplacement_pre, fourierLayer_forward, wordAction_mul]
  let A := ManyBody.placeAt (X := fun _ : I => ZMod p) i
    ((FourierDirection.forward.factor (c i))ᴴ * F)
  let V := wordAction (R := R) (weightedFourierCircuit p c).op
  let T := (onData (weightedFourierCircuit p c).adjoint.op).comp
    ((runInput C q visits order b).comp V)
  let L : Matrix W W ℂ →ₗ[ℂ] (R × Output I p → ℂ) :=
    { toFun := fun M => T (wordAction M (dataWeyl 0 z ψ))
      map_add' := by
        intro M N
        rw [show wordAction (M + N) (dataWeyl 0 z ψ) =
            wordAction M (dataWeyl 0 z ψ) + wordAction N (dataWeyl 0 z ψ) by
          funext ⟨r, x⟩
          exact congrFun (Matrix.add_mulVec _ _ _) x, map_add]
      map_smul' := by
        intro a M
        rw [show wordAction (a • M) (dataWeyl 0 z ψ) = a • wordAction M (dataWeyl 0 z ψ) by
          funext ⟨r, x⟩
          exact congrFun (Matrix.smul_mulVec _ _ _) x, map_smul]
        rfl }
  have hspan := GenPauli.span_toMatrix_support_subset (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p) ({i} : Finset I)
  have hA : A ∈ Submodule.span ℂ ((fun P : QuditPauli p I => QuditPauli.toMatrix P) ''
      {P | P.support ⊆ {i}}) := by
    rw [hspan]
    exact ManyBody.placeAt_mem_supportedOperators _ _
  change A ∈ (laneWeylSpan i ψ).comap L
  refine (Submodule.span_le.mpr ?_) hA
  rintro _ ⟨P, hP, rfl⟩
  let a := P.x i
  let s := P.z i
  have ha : P.x = Pi.single i a := (wordPauli_single P hP).1
  have hs : P.z = Pi.single i s := (wordPauli_single P hP).2
  let z' := Pi.single i s + z
  have hw : hammingNorm z' ≤ q := (hammingNorm_add_single_le z i s).trans hz
  have hw' : 2 * hammingNorm z' + 1 ≤ 2 * q + 1 := by omega
  have hcast : ((2 * hammingNorm z' + 1 : ℕ) : ℕ∞) ≤ ((2 * q + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast hw'
  have hev : wordAction (QuditPauli.toMatrix P) (dataWeyl 0 z ψ) =
      QuditPauli.phaseChar p P.phase • dataWeyl (Pi.single i a) (Pi.single i s + z) ψ := by
    rw [wordAction_pauli, dataWeyl_phase_dataWeyl]
    rw [ha, hs]
  change T (wordAction (QuditPauli.toMatrix P) (dataWeyl 0 z ψ)) ∈ laneWeylSpan i ψ
  rw [hev, map_smul]
  apply Submodule.smul_mem
  have hterm :
      T (dataWeyl (Pi.single i a) z' ψ) =
        QuditPauli.phaseChar p (forwardPhase c (Pi.single i a) ⬝ᵥ
          weightedFourierPhaseShift p c z') •
        dataSpectator (dataWeyl (Pi.single i a) 0 ψ)
          (idealSpectator C q (weightedFourierPhaseShift p c z') b) :=
    forward_ideal_weyl C q visits hn hall order ho hoa c (Pi.single i a) z' b ψ hψ hw
      (hcast.trans hd)
  rw [hterm]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨((a, 0), idealSpectator C q (weightedFourierPhaseShift p c z') b), ?_⟩
  change dataSpectator (dataWeyl (Pi.single i a) (Pi.single i 0) ψ) _ = _
  rw [Pi.single_zero]

end FTQCLean.AharonovBenOr.RecoveryFaultLocations

/-!
## One addressed replacement in polynomial CSS recovery

The fault tags keep the actual extraction, report, exchange, Fourier
and final-wait locations. Supplied targets and reserve are not
locations in this interface.
-/

section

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

end
