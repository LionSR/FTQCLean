/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryCoherentMarkedTarget

/-!
# Exact correction of simultaneous Weyl disturbances on supplied target copies

Each actual report retains its own added dit word. The data phase
sees only the sum of the kicked phases; different copy labels are
not distinguished by a subsequent phase-code report. All statements
are equalities of amplitudes before or at the specified raw outcomes.
-/

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryMultiTargetWeyl

open AddressedFaultSupport FeedbackGate
open JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultSets RecoveryLaneFault RecoveryResourceBoundary
open RecoveryFaultLocations (Schedule idealSpectator tailGates)
open RepeatedExtraction (addressedExtraction extractionSchedule wordBasis)
open RecoveryCoherentMarkedTarget CompiledRecoveryAttachment

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Raw" => JointExtractionFault.Raw I p
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "P" => QuditPauli p (RepeatedExtraction.Site I I)
local notation "Env" => OtherPorts I p
local notation "Banks" => Env × Env
local notation "SOut" => (R × Env) × Out

noncomputable local instance multiCodeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

/-- A simultaneous Weyl on the supplied targets only. The reports
are still distinct tensor factors, addressed by their copy labels. -/
def inputPauli (a t : Raw) : P where
  x := wordBasis.symm (0, a)
  z := wordBasis.symm (0, t)
  phase := 0

/-- Shift retained in each report, with its phase and the opposite
sum of all report phases on the shared data block. -/
def outputPauli (a t : Raw) : P where
  x := wordBasis.symm (0, a)
  z := wordBasis.symm (-(∑ j, t j), t)
  phase := 0

/-- The phase passed to the second (Fourier-basis) half. -/
def phaseKick (t : Raw) : W := -(∑ j, t j)

/-- Copy k alone provides the correction subtracted at coordinate k. -/
def diagonalResidue (a : Raw) : W := fun k => -a k k

omit [DecidableEq I] in
/-- Pairing after separating the data and all the report wires. -/
theorem dot_words (z x : In) :
    z ⬝ᵥ x = dataWord z ⬝ᵥ dataWord x + ∑ j, reportWord z j ⬝ᵥ reportWord x j := by
  classical
  simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_option, dataWord, reportWord]

omit [Fintype I] in
private theorem schedule_add_bank (s : Schedule I) (a : Raw) (x : In) :
    schedulePerm (extractionSchedule s.visits) (x + (inputPauli a 0).x) =
      schedulePerm (extractionSchedule s.visits) x + (inputPauli a 0).x := by
  let θ := (inputPauli a 0).x
  change schedulePerm (extractionSchedule s.visits) (x + θ) =
    schedulePerm (extractionSchedule s.visits) x + θ
  funext ⟨tag, k⟩
  cases tag with
  | none => simp only [Pi.add_apply, RepeatedExtraction.extraction_data]
  | some j =>
    have hzero : θ (none, k) = 0 := rfl
    simp only [Pi.add_apply, RepeatedExtraction.extraction_raw, hzero, add_zero]
    abel

omit [DecidableEq I] in
theorem reportShift (a t : Raw) (j : I) : reportWord (outputPauli a t).x j = a j := rfl

omit [DecidableEq I] in
theorem reportPhase (a t : Raw) (j : I) : reportWord (outputPauli a t).z j = t j := rfl

omit [DecidableEq I] in
theorem dataPhase (a t : Raw) : dataWord (outputPauli a t).z = phaseKick t := rfl

omit [DecidableEq I] in
theorem residue_eq (a t : Raw) : columnResidue (outputPauli a t) = diagonalResidue a := by
  funext i
  change 0 - a i i = _
  exact zero_sub _

omit [DecidableEq I] in
theorem raw_eq {C : LinearCode (ZMod p) I} (a t : Raw) (e : W) (w : I → C) :
    columnRaw (outputPauli a t) e w = fun j => (w j).val + e + a j := rfl

omit [DecidableEq I] in
private theorem split_phase_sum (t u : Raw) (x : W) :
    phaseKick t ⬝ᵥ x + (∑ j, t j ⬝ᵥ (u j + x)) =
      ∑ j, t j ⬝ᵥ u j := by
  unfold phaseKick
  rw [neg_dotProduct, sum_dotProduct]
  simp_rw [dotProduct_add]
  rw [Finset.sum_add_distrib]
  abel

private theorem transport_phase (s : Schedule I) (a t : Raw) (x : In) :
    (outputPauli a t).z ⬝ᵥ schedulePerm (extractionSchedule s.visits) x =
      (inputPauli a t).z ⬝ᵥ x := by
  let y := schedulePerm (extractionSchedule s.visits) x
  have h := RepeatedExtraction.extraction_complete s.visits s.visits_nodup s.all_visits x
  have hd : dataWord y = dataWord x := congrArg Prod.fst h
  have hr (j : I) : reportWord y j = reportWord x j + dataWord x :=
    congrFun (congrArg Prod.snd h) j
  change (outputPauli a t).z ⬝ᵥ y = _
  rw [dot_words, dot_words, dataPhase, hd]
  simp_rw [reportPhase, hr]
  change phaseKick t ⬝ᵥ dataWord x + (∑ j, t j ⬝ᵥ (reportWord x j + dataWord x)) =
    (0 : W) ⬝ᵥ dataWord x + ∑ j, t j ⬝ᵥ reportWord x j
  rw [zero_dotProduct, zero_add, split_phase_sum]

/-- The simultaneous target action commutes through the actual SUM
network with the exact summed phase kick. No report is measured. -/
theorem commute_bank (s : Schedule I) (a t : Raw) :
    eval (addressedExtraction s.visits) * QuditPauli.toMatrix (inputPauli a t) =
      QuditPauli.toMatrix (outputPauli a t) * eval (addressedExtraction s.visits) := by
  classical
  ext y x
  rw [addressedExtraction, eval_addressed]
  let f : Equiv.Perm In := schedulePerm (extractionSchedule s.visits)
  change (Qudit.permMatrix f * QuditPauli.toMatrix (inputPauli a t) : Matrix In In ℂ) y x =
    (QuditPauli.toMatrix (outputPauli a t) * Qudit.permMatrix f : Matrix In In ℂ) y x
  rw [Qudit.permMatrix_mul_apply, Qudit.mul_permMatrix_apply, QuditPauli.toMatrix_apply,
    QuditPauli.toMatrix_apply]
  have hp : (outputPauli a t).z ⬝ᵥ f x = (inputPauli a t).z ⬝ᵥ x :=
    transport_phase s a t x
  have hs : f (x + (inputPauli a t).x) = f x + (outputPauli a t).x :=
    schedule_add_bank s a x
  rw [hp, show (inputPauli a t).phase = (outputPauli a t).phase from rfl]
  have hiff : f.symm y = x + (inputPauli a t).x ↔ y = f x + (outputPauli a t).x := by
    rw [f.symm_apply_eq, hs]
  exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)

/-- Build the supplied target ket explicitly in the bank basis.
The shift changes the argument; its Weyl phase is evaluated on the
unshifted argument of every target. -/
noncomputable def shiftedBank (C : LinearCode (ZMod p) I) (a t : Raw) (u : Raw) : ℂ :=
  QuditPauli.phaseChar p (∑ j, t j ⬝ᵥ (u j - a j)) * uniformBank C (u - a)

theorem bank_load (C : LinearCode (ZMod p) I) (a t : Raw) (v : R × W → ℂ) (r : R) :
    (fun x : In => loadTargets v (shiftedBank C a t) (r, x)) =
      QuditPauli.toMatrix (inputPauli a t) *ᵥ
        (fun x : In => loadTargets v (uniformBank C) (r, x)) := by
  funext x
  rw [pauli_mulVec, dot_words]
  have hd : (wordBasis (x - (inputPauli a t).x)).1 = (wordBasis x).1 := by
    funext k
    change x (none, k) - 0 = x (none, k)
    exact sub_zero _
  have hr : (wordBasis (x - (inputPauli a t).x)).2 = (wordBasis x).2 - a := rfl
  have hb (j : I) : reportWord (x - (inputPauli a t).x) j =
      (wordBasis x).2 j - a j := rfl
  have hz : dataWord (inputPauli a t).z = 0 := rfl
  have ht (j : I) : reportWord (inputPauli a t).z j = t j := rfl
  rw [show (inputPauli a t).phase = 0 from rfl, AddChar.map_zero_eq_one, hz, zero_dotProduct,
    zero_add, one_mul]
  simp only [loadTargets, shiftedBank, hd, hr, ht, hb]
  exact mul_left_comm _ _ _

omit [DecidableEq I] in
/-- The recentering move does not introduce an extra phase depending
on the incoming dit frame. Only the corresponding clean tuple is
paired with the report phase labels. -/
theorem spectator_phase {C : LinearCode (ZMod p) I} (a t : Raw) (e : W) (w : I → C) :
    columnSpectatorPhase (outputPauli a t) e w =
      QuditPauli.phaseChar p (∑ j, t j ⬝ᵥ (w j).val) := by
  unfold columnSpectatorPhase
  rw [dot_words, dataPhase]
  simp only [reportPhase]
  change QuditPauli.phaseChar p 0 * QuditPauli.phaseChar p
    (phaseKick t ⬝ᵥ e + (∑ j, t j ⬝ᵥ ((w j).val + e))) = _
  rw [split_phase_sum, AddChar.map_zero_eq_one, one_mul]

/-- Run the physical dit half on the shifted bank. Each report's
own combined word must lie within its correction radius. Different
reports may have completely different supports. -/
theorem first_expansion (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b e z : W) (a t : Raw) (hr : ∀ j, hammingNorm (a j + e) ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C) :
    loadedHalf s C q b 1 1 (shiftedBank C a t) (dataWeyl e z v) =
      ∑ w : I → C, (targetAmplitude C *
        QuditPauli.phaseChar p (∑ j, t j ⬝ᵥ (w j).val)) •
          atRaw C q b (fun j => (w j).val + e + a j)
            (dataWeyl (diagonalResidue a) (phaseKick t) (dataWeyl 0 z v)) := by
  classical
  rw [loadedHalf_move_target s C q b (QuditPauli.toMatrix (inputPauli a t)) 1
    (uniformBank C) (shiftedBank C a t) _ (bank_load C a t _), loadedHalf_uniform, mul_one,
    commute_bank, runHalfInput_weyl C e z b _ _ v hv]
  rw [runHalf_extractionWeyl_of_reportBudget C q s (outputPauli a t) e b
    (fun j => hr j) hd]
  simp_rw [spectator_phase, raw_eq, residue_eq, dataPhase]
  apply congrArg (fun h : R × W → ℂ =>
    ∑ w : I → C, (targetAmplitude C *
      QuditPauli.phaseChar p (∑ j, t j ⬝ᵥ (w j).val)) •
        atRaw C q b (fun j => (w j).val + e + a j)
          (dataWeyl (diagonalResidue a) (phaseKick t) h))
  apply extendCode_restrict
  rintro ⟨r, x⟩ hn
  apply hv (r, x)
  intro hz
  exact hn (by simp [dataWeyl, hz])

/-- The full first bank, with reserve and circuit workspace kept.
This is a sum of complex amplitudes, not a distribution. -/
noncomputable def outputBank (C : LinearCode (ZMod p) I) (q : ℕ) (b e : W)
    (a t : Raw) (u : Env) : ℂ :=
  ∑ w : I → C, (targetAmplitude C * QuditPauli.phaseChar p (∑ j, t j ⬝ᵥ (w j).val)) *
    intactSpectator C q b (fun j => (w j).val + e + a j) u

theorem first_factored (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b e z : W) (a t : Raw) (hr : ∀ j, hammingNorm (a j + e) ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C) :
    loadedHalf s C q b 1 1 (shiftedBank C a t) (dataWeyl e z v) =
      dataSpectator (dataWeyl (diagonalResidue a) (phaseKick t) (dataWeyl 0 z v))
        (outputBank C q b e a t) := by
  classical
  rw [first_expansion s C q b e z a t hr hd v hv]
  simp_rw [atRaw_dataSpectator]
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dataSpectator, outputBank,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

private noncomputable def firstBankMap (s : Schedule I) (C : LinearCode (ZMod p) I)
    (q : ℕ) (b : W) (v : R × W → ℂ) :
    (Raw → ℂ) →ₗ[ℂ] (R × Out → ℂ) where
  toFun := fun β => loadedHalf s C q b 1 1 β v
  map_add' u w := by
    funext ⟨r, y⟩
    let A : Matrix Out In ℂ :=
      ((eval (tailGates C q s.order) * (1 : Matrix Out Out ℂ)).submatrix
        id (attachTail b)) * (eval (addressedExtraction s.visits) * (1 : Matrix In In ℂ))
    change (A *ᵥ (fun x => loadTargets v (u + w) (r, x))) y =
      (A *ᵥ (fun x => loadTargets v u (r, x))) y +
      (A *ᵥ (fun x => loadTargets v w (r, x))) y
    have h : (fun x => loadTargets v (u + w) (r, x)) =
        (fun x : In => loadTargets v u (r, x)) +
          (fun x : In => loadTargets v w (r, x)) := by
      funext x
      exact mul_add _ _ _
    rw [h, Matrix.mulVec_add]
    rfl
  map_smul' k u := by
    funext ⟨r, y⟩
    let A : Matrix Out In ℂ :=
      ((eval (tailGates C q s.order) * (1 : Matrix Out Out ℂ)).submatrix
        id (attachTail b)) * (eval (addressedExtraction s.visits) * (1 : Matrix In In ℂ))
    change (A *ᵥ (fun x => loadTargets v (k • u) (r, x))) y =
      k * (A *ᵥ (fun x => loadTargets v u (r, x))) y
    have h : (fun x => loadTargets v (k • u) (r, x)) =
        k • (fun x : In => loadTargets v u (r, x)) := by
      funext x
      exact mul_left_comm _ _ _
    rw [h, Matrix.mulVec_smul]
    rfl

/-- The composed two rounds are a linear map of the *supplied* bank
ket and not of a classical distribution on bank Weyl labels. -/
noncomputable def runBank (sX sZ : Schedule I) (C₁ C₂ : LinearCode (ZMod p) I)
    (qX qZ : ℕ) (c : I → (ZMod p)ˣ) (bX bZ : W) (v : R × W → ℂ) :
    (Raw → ℂ) →ₗ[ℂ] (SOut → ℂ) :=
  (finish p sZ C₂ qZ c bZ).comp (firstBankMap sX C₁ qX bX v)

/-- Exact two-round Weyl generator. It retains the two coherent bank
amplitudes and every joint data-reference coordinate. -/
theorem twoHalves_exact (sX sZ : Schedule I) (C₁ C₂ : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (c : I → (ZMod p)ˣ) (bX bZ e z : W) (a t : Raw)
    (hr : ∀ j, hammingNorm (a j + e) ≤ qX) (hz : hammingNorm (phaseKick t + z) ≤ qZ)
    (hdX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set W))
    (hdZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C₁)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C₂) :
    let f := weightedFourierPhaseShift p c (phaseKick t + z)
    runBank sX sZ C₁ C₂ qX qZ c bX bZ (dataWeyl e z v) (shiftedBank C₁ a t) =
      QuditPauli.phaseChar p (forwardPhase c (diagonalResidue a) ⬝ᵥ f) •
        bothSpectators (dataWeyl (diagonalResidue a) 0 v)
          (fun u => outputBank C₁ qX bX e a t u.1 * idealSpectator C₂ qZ f bZ u.2) := by
  intro f
  change finish p sZ C₂ qZ c bZ
    (loadedHalf sX C₁ qX bX 1 1 (shiftedBank C₁ a t) (dataWeyl e z v)) = _
  rw [first_factored sX C₁ qX bX e z a t hr hdX v hv]
  exact finish_generator p sZ C₂ qZ c (diagonalResidue a) (phaseKick t) z bZ hz hdZ v _ hF

open FactoryCompiledRecovery (dataSlice)
open FactoryCompiledInstrument (bankReport selectBoth_dataSlice)

/-- Read only the raw report part of an earlier bank configuration,
with no dependence on a data coordinate. -/
def bankRaw (u : Env) : Raw :=
  PrivateReports.readRaw (outputSplit.symm (0, u))

private theorem bankRaw_reported (C : LinearCode (ZMod p) I) (q : ℕ) (b : W) (raw : Raw) :
    bankRaw (outputSplit (PrivateReports.reported C q ((0, b), raw))).2 = raw := by
  change PrivateReports.readRaw
    (outputSplit.symm (0, (outputSplit (PrivateReports.reported C q ((0, b), raw))).2)) = raw
  have h : (0, (outputSplit (PrivateReports.reported C q ((0, b), raw))).2) =
      outputSplit (PrivateReports.reported C q ((0, b), raw)) := rfl
  rw [h, Equiv.symm_apply_apply]
  funext j i
  rfl

/-- Each recentered tuple gives its single exact coefficient at the
corresponding physical bank state. No other tuple shares that state. -/
theorem outputBank_atTuple (C : LinearCode (ZMod p) I) (q : ℕ) (b e : W)
    (a t : Raw) (w : I → C) :
    let raw : Raw := fun j => (w j).val + e + a j
    outputBank C q b e a t (outputSplit (PrivateReports.reported C q ((0, b), raw))).2 =
      targetAmplitude C * QuditPauli.phaseChar p (∑ j, t j ⬝ᵥ (w j).val) := by
  classical
  intro raw
  unfold outputBank
  rw [Finset.sum_eq_single w]
  · have he : raw = fun j => (w j).val + e + a j := rfl
    simp only [he, intactSpectator, ite_true, mul_one]
  · intro u _ hu
    let raw' : Raw := fun j => (u j).val + e + a j
    have hne : (outputSplit (PrivateReports.reported C q ((0, b), raw))).2 ≠
        (outputSplit (PrivateReports.reported C q ((0, b), raw'))).2 := by
      intro h
      have hr := congrArg (bankRaw (p := p)) h
      rw [bankRaw_reported, bankRaw_reported] at hr
      apply hu
      funext j
      apply Subtype.ext
      have hj := congrFun hr j
      change (w j).val + e + a j = (u j).val + e + a j at hj
      exact (add_right_cancel (add_right_cancel hj)).symm
    simp only [show (fun j => (u j).val + e + a j) = raw' from rfl, intactSpectator,
      ite_eq_right hne, mul_zero]
  · simp

theorem outputBank_clean (C : LinearCode (ZMod p) I) (q : ℕ) (b e : W) :
    outputBank C q b e 0 0 = idealSpectator C q e b := by
  funext u
  simp only [outputBank, idealSpectator, Pi.zero_apply, zero_dotProduct, Finset.sum_const_zero,
    AddChar.map_zero_eq_one, add_zero, mul_one]

private theorem cleanBank_atZero (C : LinearCode (ZMod p) I) (q : ℕ) (b : W) :
    outputBank C q b 0 0 0 (outputSplit (PrivateReports.reported C q ((0, b), 0))).2 =
      targetAmplitude C := by
  have h := outputBank_atTuple C q b 0 0 0 (0 : I → C)
  have hraw : (fun j : I => ((0 : I → C) j).val + (0 : W) + (0 : Raw) j) = (0 : Raw) := by
    funext j
    simp
  dsimp only at h
  rw [hraw] at h
  simpa only [Pi.zero_apply, zero_dotProduct, Finset.sum_const_zero, AddChar.map_zero_eq_one,
    mul_one] using h

/-- At nonzero output, each individual record is in its translated
code coset, even if the copy errors do not share a small support. -/
theorem outputBank_coset (C : LinearCode (ZMod p) I) (q : ℕ) (b e : W)
    (a t : Raw) (u : Env) (h : outputBank C q b e a t u ≠ 0) (j : I) :
    bankRaw u j - e - a j ∈ C := by
  classical
  by_contra hn
  apply h
  unfold outputBank
  apply Finset.sum_eq_zero
  intro w _
  let raw : Raw := fun k => (w k).val + e + a k
  have hu : u ≠ (outputSplit (PrivateReports.reported C q ((0, b), raw))).2 := by
    intro he
    apply hn
    rw [he, bankRaw_reported]
    change (w j).val + e + a j - e - a j ∈ C
    convert (w j).property using 1
    abel
  simp only [show (fun k : I => (w k).val + e + a k) = raw from rfl,
    intactSpectator, ite_eq_right hu, mul_zero]

/-- The output of a fixed shift profile has an exact phase relative
to the zero-phase bank, determined by the *recentered* raw words.
This compares amplitudes at the same full bank configuration. -/
theorem outputBank_phase (C : LinearCode (ZMod p) I) (q : ℕ) (b e : W)
    (a t : Raw) (u : Env) :
    outputBank C q b e a t u =
      QuditPauli.phaseChar p (∑ j, t j ⬝ᵥ (bankRaw u j - e - a j)) *
        outputBank C q b e a 0 u := by
  classical
  unfold outputBank
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  let raw : Raw := fun j => (w j).val + e + a j
  change (targetAmplitude C * QuditPauli.phaseChar p (∑ j, t j ⬝ᵥ (w j).val)) *
    intactSpectator C q b raw u =
      QuditPauli.phaseChar p (∑ j, t j ⬝ᵥ (bankRaw u j - e - a j)) *
        ((targetAmplitude C * QuditPauli.phaseChar p (∑ j, (0 : Raw) j ⬝ᵥ (w j).val)) *
          intactSpectator C q b raw u)
  by_cases h : u = (outputSplit (PrivateReports.reported C q ((0, b), raw))).2
  · have hr : bankRaw u = raw := by rw [h, bankRaw_reported]
    have hword (j : I) : bankRaw u j - e - a j = (w j).val := by
      rw [hr]
      change (w j).val + e + a j - e - a j = _
      abel
    simp only [hword, Pi.zero_apply, zero_dotProduct, Finset.sum_const_zero,
      AddChar.map_zero_eq_one, mul_one]
    ring
  · simp only [intactSpectator, ite_eq_right h, mul_zero]

/-- Both physical readouts retain their correct shifted cosets,
with the later one controlled by the total phase, not a copy label. -/
theorem selected_cosets (sX sZ : Schedule I) (C₁ C₂ : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (c : I → (ZMod p)ˣ) (bX bZ e z : W) (a t : Raw)
    (hr : ∀ j, hammingNorm (a j + e) ≤ qX) (hz : hammingNorm (phaseKick t + z) ≤ qZ)
    (hdX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set W))
    (hdZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C₁)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C₂)
    (rawX rawZ : Raw) (r : R) (u : Banks) (x : W)
    (hn : dataSlice p (selectBoth p rawX rawZ
      (runBank sX sZ C₁ C₂ qX qZ c bX bZ (dataWeyl e z v) (shiftedBank C₁ a t))) r u x ≠ 0)
    (j : I) :
    rawX j - e - a j ∈ C₁ ∧
      rawZ j - weightedFourierPhaseShift p c (phaseKick t + z) ∈ C₂ := by
  change dataSlice p (selectBoth p rawX rawZ (finish p sZ C₂ qZ c bZ
    (loadedHalf sX C₁ qX bX 1 1 (shiftedBank C₁ a t) (dataWeyl e z v)))) r u x ≠ 0 at hn
  rw [first_factored sX C₁ qX bX e z a t hr hdX v hv] at hn
  refine ⟨?_, finish_generator_phaseCoset p sZ C₂ qZ c _ _ z bZ hz hdZ
    v _ hF rawX rawZ r u x hn j⟩
  let w : SOut → ℂ := finish p sZ C₂ qZ c bZ (dataSpectator
    (dataWeyl (diagonalResidue a) (phaseKick t) (dataWeyl 0 z v))
    (outputBank C₁ qX bX e a t))
  have hm := selectBoth_dataSlice p w r u (rawX, rawZ) x
  have htag : bankReport p u = (rawX, rawZ) := by
    by_contra hb
    exact hn (hm.trans (ite_eq_right hb))
  have hk : outputBank C₁ qX bX e a t u.1 ≠ 0 := by
    intro hzero
    apply hn
    refine hm.trans ((ite_eq_left htag).trans ?_)
    dsimp only [w]
    rw [finish_generator p sZ C₂ qZ c _ _ z bZ hz hdZ v _ hF]
    simp only [dataSlice, Pi.smul_apply, smul_eq_mul, bothSpectators,
      Equiv.apply_symm_apply, hzero, zero_mul, mul_zero]
  have h := outputBank_coset C₁ qX bX e a t u.1 hk j
  rw [show bankRaw u.1 = rawX from congrArg Prod.fst htag] at h
  exact h

omit [DecidableEq I] in
theorem phaseKick_zero : phaseKick (0 : Raw) = 0 := by
  simp [phaseKick]

/-- A zero total phase kick can still be stored coherently in the
first bank. At a fixed raw pair it acts by the exact scalar below.
In particular phase profiles with the same selected scalar cannot
in general be turned into disjoint classical fault labels. -/
theorem select_zeroKick (sX sZ : Schedule I) (C₁ C₂ : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (c : I → (ZMod p)ˣ) (bX bZ e z : W) (a t : Raw)
    (hr : ∀ j, hammingNorm (a j + e) ≤ qX) (hz : hammingNorm z ≤ qZ)
    (hzero : phaseKick t = 0)
    (hdX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set W))
    (hdZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C₁)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C₂)
    (rawX rawZ : Raw) :
    let k := QuditPauli.phaseChar p (∑ j, t j ⬝ᵥ (rawX j - e - a j))
    let L := selectBoth (R := R) p rawX rawZ
    let A := runBank sX sZ C₁ C₂ qX qZ c bX bZ (dataWeyl e z v)
    L (A (shiftedBank C₁ a t)) = k • L (A (shiftedBank C₁ a 0)) := by
  classical
  intro k L A
  let f := weightedFourierPhaseShift p c z
  let φ := QuditPauli.phaseChar p (forwardPhase c (diagonalResidue a) ⬝ᵥ f)
  let ψ := dataWeyl (diagonalResidue a) 0 v
  let w (t' : Raw) : SOut → ℂ := φ • bothSpectators ψ
    (fun u => outputBank C₁ qX bX e a t' u.1 * idealSpectator C₂ qZ f bZ u.2)
  have h (t' : Raw) (hp : phaseKick t' = 0) : A (shiftedBank C₁ a t') = w t' := by
    have hz' : hammingNorm (phaseKick t' + z) ≤ qZ := by rw [hp, zero_add]; exact hz
    have hh := twoHalves_exact sX sZ C₁ C₂ qX qZ c bX bZ e z a t' hr hz' hdX hdZ v hv hF
    dsimp only at hh
    rw [hp, zero_add] at hh
    exact hh
  rw [h t hzero, h 0 phaseKick_zero]
  funext ⟨⟨r, uX⟩, y⟩
  let x := (outputSplit y).1
  let u := (uX, (outputSplit y).2)
  have hy : outputSplit.symm (x, u.2) = y := outputSplit.symm_apply_apply y
  change L (w t) ((r, u.1), y) = k * L (w 0) ((r, u.1), y)
  rw [← hy]
  change dataSlice p (L (w t)) r u x = k * dataSlice p (L (w 0)) r u x
  dsimp only [L]
  rw [selectBoth_dataSlice p (w t) r u (rawX, rawZ) x,
    selectBoth_dataSlice p (w 0) r u (rawX, rawZ) x]
  by_cases htag : bankReport p u = (rawX, rawZ)
  · have hr' : bankRaw u.1 = rawX := congrArg Prod.fst htag
    simp only [htag, ite_true, dataSlice, w, Pi.smul_apply, smul_eq_mul, bothSpectators,
      Equiv.apply_symm_apply]
    rw [outputBank_phase, hr']
    dsimp only [k]
    ring
  · simp only [ite_eq_right htag, mul_zero]

/-- The selected image of an arbitrary coherent sum of the clean
phase bank and a zero-kick phase bank. When the recorded character
is one the amplitudes add, even if the two supplied kets were
orthogonal. This equation makes no assumption about their norm. -/
theorem selected_coherent_pair (sX sZ : Schedule I) (C₁ C₂ : LinearCode (ZMod p) I)
    (qX qZ : ℕ) (c : I → (ZMod p)ˣ) (bX bZ e z : W) (a t : Raw)
    (hr : ∀ j, hammingNorm (a j + e) ≤ qX) (hz : hammingNorm z ≤ qZ)
    (hzero : phaseKick t = 0)
    (hdX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set W))
    (hdZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C₁)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C₂)
    (rawX rawZ : Raw) (k l : ℂ) :
    let χ := QuditPauli.phaseChar p (∑ j, t j ⬝ᵥ (rawX j - e - a j))
    let L := selectBoth (R := R) p rawX rawZ
    let A := runBank sX sZ C₁ C₂ qX qZ c bX bZ (dataWeyl e z v)
    L (A (k • shiftedBank C₁ a t + l • shiftedBank C₁ a 0)) =
      (k * χ + l) • L (A (shiftedBank C₁ a 0)) := by
  intro χ L A
  rw [map_add, map_add]
  simp only [map_smul]
  have h := select_zeroKick sX sZ C₁ C₂ qX qZ c bX bZ e z a t hr hz hzero hdX hdZ
    v hv hF rawX rawZ
  change L (A (shiftedBank C₁ a t)) = χ • L (A (shiftedBank C₁ a 0)) at h
  rw [h, smul_smul, add_smul]

/-- A phase disturbance on two copies with opposite words. -/
def oppositePhase (j k : I) (t : W) : Raw := Pi.single j t + Pi.single k (-t)

theorem oppositePhase_zeroKick (j k : I) (t : W) : phaseKick (oppositePhase j k t) = 0 := by
  classical
  simp [phaseKick, oppositePhase, Finset.sum_add_distrib, Finset.sum_pi_single']

omit [Fintype I] in
theorem oppositePhase_ne_zero {j k : I} (hjk : j ≠ k) {t : W} (ht : t ≠ 0) :
    oppositePhase j k t ≠ 0 := by
  intro h
  apply ht
  have hj := congrFun h j
  simpa only [oppositePhase, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk,
    Pi.zero_apply, add_zero] using hj

/-- Opposite phases on distinct copies are not distinguished by
the zero raw pair, even with the incoming real data and phase
frames fixed to the clean frame. The coefficient is the coherent
sum, with no assumption on the normalization of that sum. -/
theorem selected_oppositePhase (sX sZ : Schedule I) (C₁ C₂ : LinearCode (ZMod p) I)
    (qX qZ : ℕ) (c : I → (ZMod p)ˣ) (bX bZ : W) (j k : I) (t : W)
    (hdX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set W))
    (hdZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C₁)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C₂)
    (m n : ℂ) :
    let L := selectBoth (R := R) p 0 0
    let A := runBank sX sZ C₁ C₂ qX qZ c bX bZ v
    L (A (m • shiftedBank C₁ 0 (oppositePhase j k t) + n • shiftedBank C₁ 0 0)) =
      (m + n) • L (A (shiftedBank C₁ 0 0)) := by
  have h := selected_coherent_pair sX sZ C₁ C₂ qX qZ c bX bZ 0 0 0 (oppositePhase j k t)
    (fun _ => by simp) (by simp) (oppositePhase_zeroKick j k t) hdX hdZ v hv hF 0 0 m n
  simpa only [dataWeyl_zero, Pi.zero_apply, sub_zero, dotProduct_zero, Finset.sum_const_zero,
    AddChar.map_zero_eq_one, mul_one] using h

/-- The shared selected branch for zero input frames is physically
nonzero whenever the corresponding live ideal data amplitude is.
This is an actual bank/output coefficient, not just admissibility
of the chosen raw cosets. -/
theorem clean_zeroOutcome_entry (sX sZ : Schedule I) (C₁ C₂ : LinearCode (ZMod p) I)
    (qX qZ : ℕ) (c : I → (ZMod p)ˣ) (bX bZ : W)
    (hdX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set W))
    (hdZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C₁)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C₂)
    (r : R) (x : W) :
    let uX := (outputSplit (PrivateReports.reported C₁ qX ((0, bX), 0))).2
    let uZ := (outputSplit (PrivateReports.reported C₂ qZ ((0, bZ), 0))).2
    let f := runBank sX sZ C₁ C₂ qX qZ c bX bZ v (shiftedBank C₁ 0 0)
    dataSlice p (selectBoth p 0 0 f) r (uX, uZ) x =
      v (r, x) * (targetAmplitude C₁ * targetAmplitude C₂) := by
  intro uX uZ f
  have htag : bankReport p (uX, uZ) = (0, 0) :=
    Prod.ext (bankRaw_reported C₁ qX bX 0) (bankRaw_reported C₂ qZ bZ 0)
  rw [selectBoth_dataSlice p f r (uX, uZ) (0, 0) x, ite_eq_left htag]
  have h := twoHalves_exact sX sZ C₁ C₂ qX qZ c bX bZ 0 0 0 0
    (fun _ => by simp) (by rw [phaseKick_zero, zero_add]; simp) hdX hdZ v hv hF
  have hw : weightedFourierPhaseShift p c (0 : W) = 0 := by
    funext i
    simp [weightedFourierPhaseShift]
  have ha : diagonalResidue (0 : Raw) = 0 := by
    funext i
    simp [diagonalResidue]
  dsimp only at h
  simp only [dataWeyl_zero, phaseKick_zero, zero_add, hw, ha, dotProduct_zero,
    AddChar.map_zero_eq_one, one_smul] at h
  have hh : f = bothSpectators v (fun u =>
      outputBank C₁ qX bX 0 0 0 u.1 * idealSpectator C₂ qZ 0 bZ u.2) := h
  rw [hh]
  have hx : readData (outputSplit.symm (x, uZ)) = x :=
    congrArg Prod.fst (outputSplit.apply_symm_apply (x, uZ))
  simp only [dataSlice, bothSpectators, Equiv.apply_symm_apply, hx, ← outputBank_clean,
    show outputBank C₁ qX bX 0 0 0 uX = targetAmplitude C₁ from cleanBank_atZero C₁ qX bX,
    show outputBank C₂ qZ bZ 0 0 0 uZ = targetAmplitude C₂ from cleanBank_atZero C₂ qZ bZ]

omit [DecidableEq I] in
private theorem targetAmplitude_ne_zero (C : LinearCode (ZMod p) I) :
    targetAmplitude C ≠ 0 := by
  have hc : 0 < Nat.card C.toAddSubgroup := Nat.card_pos
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hc))))

theorem clean_zeroOutcome_nonzero (sX sZ : Schedule I) (C₁ C₂ : LinearCode (ZMod p) I)
    (qX qZ : ℕ) (c : I → (ZMod p)ˣ) (bX bZ : W)
    (hdX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set W))
    (hdZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C₁)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C₂)
    (r : R) (x : W) (hx : v (r, x) ≠ 0) :
    selectBoth p 0 0 (runBank sX sZ C₁ C₂ qX qZ c bX bZ v (shiftedBank C₁ 0 0)) ≠ 0 := by
  intro hz
  have h := clean_zeroOutcome_entry sX sZ C₁ C₂ qX qZ c bX bZ hdX hdZ v hv hF r x
  dsimp only at h
  rw [hz] at h
  exact (mul_ne_zero hx (mul_ne_zero (targetAmplitude_ne_zero C₁)
    (targetAmplitude_ne_zero C₂))) h.symm

end FTQCLean.AharonovBenOr.RecoveryMultiTargetWeyl
