/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.PrivateLanes
import FTQCLean.FT.Location.FlaggedWaitDeviation
import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# Locations of a recovery and flagged waits

The physical locations after repeated extraction, and a signed bound for a wait at one address.
-/

/-!
## Physical recovery locations after repeated extraction

The exact compiled ideal half factors into the repaired data and a
joint spectator ket. Report-computation, conditional-exchange and
final-wait replacements therefore share one lane-supported argument.
-/

section

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryFaultLocations

open AddressedFaultSupport FeedbackGate RepeatedExtraction
open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Record" => JointExtractionFault.Raw I p

noncomputable local instance codeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

/-- Attach the supplied reserve and fresh compiler ports at the physical
basis reached by all ideal extraction SUMs. -/
def loaded (visits : List (I × I)) (b : W) (x : Input I p) : Output I p :=
  let y := schedulePerm (extractionSchedule visits) x
  PrivateReports.prepared ((fun i => y (none, i), b), fun j i => y (some j, i))

/-- The compiled half applied to supplied uniform copy targets. The
argument is the actual operator of the report and terminal schedule,
including any local replacement. -/
noncomputable def runTail {R : Type} (C : LinearCode (ZMod p) I)
    (visits : List (I × I)) (e b : W) (ψ : R × C → ℂ)
    (T : Matrix (Output I p) (Output I p) ℂ) : R × Output I p → ℂ :=
  fun y => ∑ c : C, ∑ t : I → C,
    T y.2 (loaded visits b (inputBasis e c t)) * (targetAmplitude C * ψ (y.1, c))

theorem runTail_mul {R : Type} (C : LinearCode (ZMod p) I)
    (visits : List (I × I)) (e b : W) (ψ : R × C → ℂ)
    (A T : Matrix (Output I p) (Output I p) ℂ) :
    runTail C visits e b ψ (A * T) = outputAction A (runTail C visits e b ψ T) := by
  classical
  funext ⟨r, y⟩
  change (∑ c : C, ∑ t : I → C,
      (A * T) y (loaded visits b (inputBasis e c t)) * (targetAmplitude C * ψ (r, c))) =
    ∑ x, A y x * ∑ c : C, ∑ t : I → C,
      T x (loaded visits b (inputBasis e c t)) * (targetAmplitude C * ψ (r, c))
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have hs (c : C) :
      (∑ t : I → C, ∑ x : Output I p,
        A y x * (T x (loaded visits b (inputBasis e c t)) * (targetAmplitude C * ψ (r, c)))) =
      ∑ x : Output I p, ∑ t : I → C,
        A y x * (T x (loaded visits b (inputBasis e c t)) * (targetAmplitude C * ψ (r, c))) :=
    Finset.sum_comm
  simp_rw [hs]
  exact Finset.sum_comm

/-- The chronological report compiler followed by actual terminal gates. -/
noncomputable def tailGates (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I) :
    List (Gate (fun _ : PrivateReports.Site I p => ZMod p)) :=
  (PrivateReports.reportAndUse C q order).map addressed

/-- The retained, coherent spectator ket from ideal repeated recovery. -/
noncomputable def idealSpectator (C : LinearCode (ZMod p) I) (q : ℕ) (e b : W) :
    OtherPorts I p → ℂ :=
  fun u => ∑ t : I → C, targetAmplitude C * intactSpectator C q b (fun j => (t j).val + e) u

private theorem ideal_basis (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (hn : visits.Nodup) (hall : ∀ v, v ∈ visits)
    (order : List I) (ho : order.Nodup) (hoa : ∀ i, i ∈ order) (e b : W)
    (he : hammingNorm e ≤ q)
    (hd : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (c : C) (t : I → C) :
    schedulePerm (PrivateReports.reportAndUse C q order)
      (loaded visits b (inputBasis e c (t - fun _ => c))) =
      PrivateReports.reported C q ((c.val, b), fun j => (t j).val + e) := by
  let v := schedulePerm (extractionSchedule visits) (inputBasis e c (t - fun _ => c))
  have hv := extraction_complete visits hn hall (inputBasis e c (t - fun _ => c))
  have hdata : (fun i => v (none, i)) = c.val + e := congrArg Prod.fst hv
  have hraw (j : I) : (fun i => v (some j, i)) = (t j).val + e := by
    have hj := congrFun (congrArg Prod.snd hv) j
    change (fun i => v (some j, i)) = ((t j).val - c.val) + (c.val + e) at hj
    rwa [show ((t j).val - c.val) + (c.val + e) = (t j).val + e by abel] at hj
  have hl (j : I) :
      correctionLeader C (fun i => v (some j, i)) = e := by
    rw [hraw]
    have hcos : (t j).val + e - e ∈ C := by
      rw [add_sub_cancel_right]
      exact (t j).property
    exact correctionLeader_eq_error C _ e hcos hd
  have hle (j : I) : hammingNorm (correctionLeader C (fun i => v (some j, i))) ≤ q := by
    rw [hl]
    exact he
  change terminal C q order b v = _
  rw [terminal_accept C q order ho hoa v b hle]
  congr 2
  · apply Prod.ext
    · funext i
      change v (none, i) - correctionLeader C (fun j => v (some i, j)) i = c.val i
      rw [hl, congrFun hdata i]
      exact add_sub_cancel_right (c.val i) (e i)
    · rfl
  · exact funext hraw

/-- At the ordinary dit radius, every ideal raw branch has the original
logical/reference ket and its exact uniform target coefficient. -/
theorem runTail_ideal {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (hn : visits.Nodup) (hall : ∀ v, v ∈ visits)
    (order : List I) (ho : order.Nodup) (hoa : ∀ i, i ∈ order) (e b : W)
    (he : hammingNorm e ≤ q)
    (hd : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) :
    runTail C visits e b ψ (eval (tailGates C q order)) =
      dataSpectator (extendCode C ψ) (idealSpectator C q e b) := by
  classical
  funext ⟨r, y⟩
  let U := eval (tailGates C q order)
  let k := targetAmplitude C
  change (∑ c : C, ∑ t : I → C,
      U y (loaded visits b (inputBasis e c t)) * (k * ψ (r, c))) = _
  have htranslate (c : C) :
      (∑ t : I → C, U y (loaded visits b (inputBasis e c t)) * (k * ψ (r, c))) =
      ∑ t : I → C, U y (loaded visits b (inputBasis e c (t - fun _ => c))) *
        (k * ψ (r, c)) := by
    let E := Equiv.addRight (-(fun _ : I => c))
    have h := Equiv.sum_comp E (fun t => U y (loaded visits b (inputBasis e c t)) * (k * ψ (r, c)))
    simpa only [show ∀ t : I → C, E t = t - (fun _ => c) from fun _ => (sub_eq_add_neg _ _).symm]
      using h.symm
  simp_rw [htranslate]
  rw [Finset.sum_comm]
  change _ = extendCode C ψ (r, readData y) *
    ∑ t : I → C, k * intactSpectator C q b (fun j => (t j).val + e) (outputSplit y).2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  let raw : Record := fun j => (t j).val + e
  have hm (c : C) :
      U y (loaded visits b (inputBasis e c (t - fun _ => c))) =
        if y = PrivateReports.reported C q ((c.val, b), raw) then 1 else 0 := by
    change eval ((PrivateReports.reportAndUse C q order).map addressed) _ _ = _
    rw [eval_addressed, Qudit.permMatrix_apply,
      ideal_basis C q visits hn hall order ho hoa e b he hd c t]
  simp_rw [hm]
  simp only [ite_mul, one_mul, zero_mul]
  let u := (outputSplit (PrivateReports.reported C q ((0, b), raw))).2
  let x := readData y
  have htag (c : C) :
      y = PrivateReports.reported C q ((c.val, b), raw) ↔
        (outputSplit y).2 = u ∧ c.val = x := by
    have henv : (outputSplit (PrivateReports.reported C q ((c.val, b), raw))).2 = u := by
      rw [← setData_reported C q c.val 0 b raw]
      funext s
      exact ite_eq_right s.property
    constructor
    · intro h
      exact ⟨(congrArg (fun w => (outputSplit w).2) h).trans henv, (congrArg readData h).symm⟩
    · rintro ⟨hu, hx⟩
      apply outputSplit.injective
      exact Prod.ext hx.symm (hu.trans henv.symm)
  change (∑ c : C, if y = PrivateReports.reported C q ((c.val, b), raw) then
    k * ψ (r, c) else 0) = extendCode C ψ (r, x) * (k * (if (outputSplit y).2 = u then 1 else 0))
  simp_rw [htag]
  by_cases hu : (outputSplit y).2 = u
  · rw [ite_eq_left hu, mul_one]
    simp only [hu, true_and]
    by_cases hx : x ∈ C
    · let c : C := ⟨x, hx⟩
      have hc (s : C) : s.val = x ↔ s = c :=
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      rw [extendCode, dite_eq_left hx]
      simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact mul_comm _ _
    · rw [extendCode, dite_eq_right hx, zero_mul]
      apply Finset.sum_eq_zero
      intro c _
      apply ite_eq_right
      intro h
      exact hx (h ▸ c.property)
  · rw [ite_eq_right hu, mul_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro c _
    exact ite_eq_right fun h => hu h.1

/-- An addressed idle retains its physical address even though its
evaluated ideal operator is identity. -/
def waitGate (s : PrivateReports.Site I p) : Gate (fun _ : PrivateReports.Site I p => ZMod p) where
  ports := {s}
  op := 1
  unitary := one_mem _
  supported := one_mem _

/-- Locations in the compiled tail and one explicitly scheduled final
wait. The split is a certified position of the actual gate list. -/
inductive TailLocation (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I) where
  | compiled (before after : List (Gate (fun _ : PrivateReports.Site I p => ZMod p)))
      (g : Gate (fun _ : PrivateReports.Site I p => ZMod p))
      (h : tailGates C q order = before ++ g :: after)
  | finalWait (s : PrivateReports.Site I p)

inductive TailStage
  | privateReport
  | terminal
  | wait
  deriving DecidableEq

/-- The two portions of the compiled list carry separate location tags.
The terminal part contains correction and the conditional exchange. -/
noncomputable def TailLocation.stage {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I} :
    TailLocation C q order → TailStage
  | .compiled before _ _ _ =>
    if before.length < (PrivateReports.reportSchedule C q order).length then
      .privateReport else .terminal
  | .finalWait _ => .wait

def TailLocation.gate {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I} :
    TailLocation C q order → Gate (fun _ : PrivateReports.Site I p => ZMod p)
  | .compiled _ _ g _ => g
  | .finalWait s => waitGate s

/-- Replace exactly the addressed location. The final wait is appended
to the actual compiled tail, with no change to its ideal evaluation. -/
noncomputable def TailLocation.replace {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}
    (loc : TailLocation C q order) (F : Matrix (Output I p) (Output I p) ℂ) :
    Matrix (Output I p) (Output I p) ℂ :=
  match loc with
  | .compiled before after _ _ => eval after * F * eval before
  | .finalWait _ => F * eval (tailGates C q order)

/-- Private report, terminal correction/exchange, and final waits all
give a disturbance supported on exactly one lane region. -/
theorem TailLocation.replace_factor {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}
    (loc : TailLocation C q order) (F : Matrix (Output I p) (Output I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
      loc.gate.ports) :
    ∃ i : I, ∃ E ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
      (PrivateReports.laneSites i), loc.replace F = E * eval (tailGates C q order) := by
  cases loc with
  | compiled before after g h =>
    obtain ⟨i, _, E, hE, he⟩ :=
      PrivateReports.reportAndUse_one_fault C q order before after g h F hF
    exact ⟨i, E, hE, he⟩
  | finalWait s =>
    have hs : (waitGate s).ports ⊆ PrivateReports.laneSites s.1 :=
      Finset.singleton_subset_iff.mpr ((PrivateReports.mem_laneSites s.1 s).mpr rfl)
    exact ⟨s.1, F, ManyBody.supportedOperators_mono hs hF, rfl⟩

/-- A compiled-tail or final-wait fault follows ideal extraction. Thus
the incoming dit word needs only the ordinary dit radius. The statement
conditions on the *actual* raw report, which can itself be changed. -/
theorem tail_replacement_recovered {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (hn : visits.Nodup) (hall : ∀ v, v ∈ visits)
    (order : List I) (ho : order.Nodup) (hoa : ∀ i, i ∈ order) (e b : W)
    (he : hammingNorm e ≤ q)
    (hd : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) (loc : TailLocation C q order) (F : Matrix (Output I p) (Output I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
      loc.gate.ports) :
    ∃ i : I, ∀ raw : Record,
      selectRaw raw (runTail C visits e b ψ (loc.replace F)) ∈ laneWeylSpan i (extendCode C ψ) := by
  obtain ⟨i, E, hE, heq⟩ := loc.replace_factor F hF
  refine ⟨i, fun raw => selectRaw_laneWeylSpan i _ raw _ ?_⟩
  rw [heq, runTail_mul, runTail_ideal C q visits hn hall order ho hoa e b he hd ψ]
  exact outputAction_mem_laneWeylSpan i E hE _ _

/-- The same lane classification on the complementary half after the
native inverse Fourier layer, with an arbitrary untouched reference. -/
theorem phase_tail_replacement_recovered {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (hn : visits.Nodup) (hall : ∀ v, v ∈ visits)
    (order : List I) (ho : order.Nodup) (hoa : ∀ i, i ∈ order)
    (c : I → (ZMod p)ˣ) (z b : W) (hz : hammingNorm z ≤ q)
    (hd : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (loc : TailLocation C q order) (F : Matrix (Output I p) (Output I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
      loc.gate.ports) :
    let ψ' : R × C → ℂ := fun y => wordAction (weightedFourierCircuit p c).op ψ (y.1, y.2.val)
    ∃ i : I, ∀ raw : Record, selectRaw raw (onData (weightedFourierCircuit p c).adjoint.op
      (runTail C visits (weightedFourierPhaseShift p c z) b ψ' (loc.replace F))) ∈
      laneWeylSpan i ψ := by
  intro ψ'
  have he : hammingNorm (weightedFourierPhaseShift p c z) ≤ q := by
    simpa only [hammingNorm_weightedFourierPhaseShift] using hz
  have hde : ((2 * hammingNorm (weightedFourierPhaseShift p c z) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (C : Set W) := by
    simpa only [hammingNorm_weightedFourierPhaseShift] using hd
  obtain ⟨i, hi⟩ :=
    tail_replacement_recovered C q visits hn hall order ho hoa _ b he hde ψ' loc F hF
  refine ⟨i, fun raw => ?_⟩
  rw [selectRaw_onData]
  apply inverseFourier_laneWeylSpan
  simpa only [show extendCode C ψ' = _ from extendCode_restrict C _ hψ] using hi raw

/-- Feed data amplitudes and supplied targets through complete extraction
and the specified physical tail operator. -/
noncomputable def runInputWithTail {R : Type} (C : LinearCode (ZMod p) I)
    (visits : List (I × I)) (b : W) (T : Matrix (Output I p) (Output I p) ℂ) :
    (R × W → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) where
  toFun ψ y := ∑ x : W, ∑ t : I → C,
    T y.2 (loaded visits b (wordBasis.symm (x, fun j => (t j).val))) *
      (targetAmplitude C * ψ (y.1, x))
  map_add' ψ φ := by
    funext ⟨r, y⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    funext ⟨r, y⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm _ c, ← Finset.mul_sum]

/-- The arbitrary-input version of ideal complete extraction and tail. -/
noncomputable def runInput {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (order : List I) (b : W) :
    (R × W → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) :=
  runInputWithTail C visits b (eval (tailGates C q order))

/-- Acting on the completed output is exactly left multiplication of
the chosen tail operator, with the live reference unaffected. -/
theorem runInputWithTail_mul {R : Type} (C : LinearCode (ZMod p) I)
    (visits : List (I × I)) (b : W) (ψ : R × W → ℂ)
    (A T : Matrix (Output I p) (Output I p) ℂ) :
    runInputWithTail C visits b (A * T) ψ =
      outputAction A (runInputWithTail C visits b T ψ) := by
  classical
  funext ⟨r, y⟩
  let load (x : W) (t : I → C) := loaded visits b (wordBasis.symm (x, fun j => (t j).val))
  let k (x : W) := targetAmplitude C * ψ (r, x)
  change (∑ x : W, ∑ t : I → C, (A * T) y (load x t) * k x) =
    ∑ v, A y v * ∑ x : W, ∑ t : I → C, T v (load x t) * k x
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have h (x : W) :
      (∑ t : I → C, ∑ v : Output I p, A y v * (T v (load x t) * k x)) =
      ∑ v : Output I p, ∑ t : I → C, A y v * (T v (load x t) * k x) := Finset.sum_comm
  simp_rw [h]
  exact Finset.sum_comm

/-- A supported input with a mixed Weyl is recovered at the dit radius
of the shift. Its phase word and the entire coherent spectator survive. -/
theorem runInput_dataWeyl {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (hn : visits.Nodup) (hall : ∀ v, v ∈ visits)
    (order : List I) (ho : order.Nodup) (hoa : ∀ i, i ∈ order)
    (e z b : W) (he : hammingNorm e ≤ q)
    (hd : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C) :
    runInput C q visits order b (dataWeyl e z ψ) =
      dataSpectator (dataWeyl 0 z ψ) (idealSpectator C q e b) := by
  classical
  let ψ' : R × C → ℂ := fun y => dataWeyl 0 z ψ (y.1, y.2.val)
  have hψz : ∀ y, dataWeyl 0 z ψ y ≠ 0 → y.2 ∈ C := by
    rintro ⟨r, x⟩ hx
    apply hψ (r, x)
    intro h
    apply hx
    simp [dataWeyl, h]
  suffices h : runInput C q visits order b (dataWeyl e z ψ) =
      runTail C visits e b ψ' (eval (tailGates C q order)) by
    rw [h, runTail_ideal C q visits hn hall order ho hoa e b he hd ψ',
      show extendCode C ψ' = dataWeyl 0 z ψ from extendCode_restrict C _ hψz]
  funext ⟨r, y⟩
  let U := eval (tailGates C q order)
  let kernel : W → ℂ := fun x => ∑ t : I → C,
    U y (loaded visits b (wordBasis.symm (x, fun j => (t j).val))) *
      (targetAmplitude C * dataWeyl e z ψ (r, x))
  change (∑ x, kernel x) = _
  rw [← Equiv.sum_comp (Equiv.addRight e) kernel]
  have htrans (x : W) : Equiv.addRight e x = x + e := rfl
  simp only [htrans]
  let S : Finset W := Finset.univ.filter (· ∈ C)
  have hS (x : W) : x ∈ S ↔ x ∈ C := by simp [S]
  rw [← Finset.sum_subset (show S ⊆ Finset.univ from Finset.subset_univ _)]
  · rw [Finset.sum_subtype S hS]
    apply Finset.sum_congr rfl
    intro x _
    simp only [kernel, ψ', inputBasis, dataWeyl, add_sub_cancel_right, sub_zero, U]
  · intro x _ hx
    have h : ψ (r, x) = 0 := by
      by_contra hne
      exact hx ((hS x).mpr (hψ (r, x) hne))
    simp only [kernel, dataWeyl, add_sub_cancel_right, h, mul_zero, Finset.sum_const_zero]

end FTQCLean.AharonovBenOr.RecoveryFaultLocations

end

/-!
## A signed noise bound at an addressed Aharonov--Ben-Or recovery wait

The local jump labels in this result describe one supplied physical wait
instrument. They need not be observable syndrome labels; if hidden, a
later coarsening is separate. This does not assign a noise model to other
gate locations or discharge the recursive good-path obligations.
-/

section

open Matrix Finset
open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.RecoveryFaultLocations

open FTQCLean.FlaggedWaitDeviation FTQCLean.KrausRecordTraceNorm

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

variable {R : Type} [Finite R] [DecidableEq R] {n u : ℕ}

local notation "Site" => PrivateReports.Site I p
local notation "Config" => (Site → ZMod p)

noncomputable local instance waitSpectatorDecidableEq (s : Site) :
    DecidableEq ({t : Site // t ≠ s} → ZMod p) :=
  Classical.decEq _

/-- The retained work register omits exactly the addressed waiting site. -/
def waitSplit (s : Site) : Config ≃ ({t : Site // t ≠ s} → ZMod p) × ZMod p where
  toFun x := (fun t => x t, x s)
  invFun x t := if h : t = s then x.2 else x.1 ⟨t, h⟩
  left_inv x := by
    funext t
    by_cases h : t = s
    · subst t
      simp
    · simp [h]
  right_inv x := by
    apply Prod.ext
    · funext t
      simp [t.property]
    · simp

/-- Finite coordinates with the original reference and all untouched
sites on the left, and only the waiting site on the right. -/
def waitCoordinates (s : Site) (d : Fin n ≃ ZMod p) (e : Fin u ≃ R × Config) :
    Fin u ≃ (R × ({t : Site // t ≠ s} → ZMod p)) × Fin n :=
  e.trans (((Equiv.prodCongr (Equiv.refl R) (waitSplit s)).trans
    (Equiv.prodAssoc R ({t : Site // t ≠ s} → ZMod p) (ZMod p)).symm).trans
      (Equiv.prodCongr (Equiv.refl _) d.symm))

/-- The gate placement acts at the actual site of the scheduled recovery
wait, not on a surrogate logical wire or an independently sampled record. -/
noncomputable def waitLocalOp (s : Site) (d : Fin n ≃ ZMod p) (e : Fin u ≃ R × Config)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin u) (Fin u) ℂ :=
  (((1 : Matrix R R ℂ) ⊗ₖ
    ManyBody.placeAt (X := fun _ : Site => ZMod p) s (A.submatrix d.symm d.symm)).submatrix e e)

omit [Finite R] in
/-- Entrywise agreement between native one-site placement and the
reference-factored operator used in the norm proof. -/
theorem waitLocalOp_eq_referenced (s : Site) (d : Fin n ≃ ZMod p)
    (e : Fin u ≃ R × Config) (A : Matrix (Fin n) (Fin n) ℂ) :
    waitLocalOp s d e A = referenced (waitCoordinates s d e) (waitCoordinates s d e) A := by
  ext i j
  rw [referenced_apply]
  change ((1 : Matrix R R ℂ) (e i).1 (e j).1) *
      ManyBody.placeAt (X := fun _ : Site => ZMod p) s (A.submatrix d.symm d.symm)
        (e i).2 (e j).2 =
    if ((waitCoordinates s d e i).1 = (waitCoordinates s d e j).1) then
      A (waitCoordinates s d e i).2 (waitCoordinates s d e j).2 else 0
  rw [ManyBody.placeAt_apply, Matrix.one_apply]
  let f (k : Fin u) (t : {t : Site // t ≠ s}) := (e k).2 t
  have h : f i = f j ↔ ∀ t, t ≠ s → (e i).2 t = (e j).2 t :=
    ⟨fun h t ht => congrFun h ⟨t, ht⟩, fun h => funext fun t => h t t.property⟩
  let z := A (d.symm ((e i).2 s)) (d.symm ((e j).2 s))
  change (if (e i).1 = (e j).1 then (1 : ℂ) else 0) *
      (if ∀ t, t ≠ s → (e i).2 t = (e j).2 t then z else 0) =
    if ((e i).1, f i) = ((e j).1, f j) then z else 0
  simp only [Prod.mk.injEq, h]
  by_cases hr : (e i).1 = (e j).1 <;> simp [hr]

omit [Finite R] in
/-- The ideal operator of this same occurrence is the identity when the
external reference and native address basis are kept. -/
theorem waitLocalOp_ideal (s : Site) (d : Fin n ≃ ZMod p) (e : Fin u ≃ R × Config) :
    waitLocalOp s d e 1 =
      ((1 : Matrix R R ℂ) ⊗ₖ ((waitGate s).op : Matrix Config Config ℂ)).submatrix e e := by
  rw [waitLocalOp_eq_referenced, referenced_one]
  change _ = ((1 : Matrix R R ℂ) ⊗ₖ (1 : Matrix Config Config ℂ)).submatrix e e
  rw [one_kronecker_one, submatrix_one_equiv]

variable {O : Type} [Fintype O]

/-- At the scheduled wait, evaluate the bounded jump model on the physical
dit before adjoining the spectator register and external reference. All
actual jump labels and the signed no-jump block contribute to the bound. -/
theorem addressed_wait_deviation_le (s : Site) (d : Fin n ≃ ZMod p)
    (e : Fin u ≃ R × Config) (L : O → Matrix (Fin n) (Fin n) ℂ)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hL : ∑ o, (L o)ᴴ * L o ≤ r • 1)
    (X : Matrix (Fin u) (Fin u) ℂ) (hX : X.IsHermitian) :
    traceNorm (X - waitLocalOp s d e (mainWait L) * X * (waitLocalOp s d e (mainWait L))ᴴ) +
      (∑ o, traceNorm (waitLocalOp s d e (L o) * X * (waitLocalOp s d e (L o))ᴴ)) ≤
      2 * r * traceNorm X := by
  simpa only [waitLocalOp_eq_referenced] using
    referenced_wait_hermitian_bound (waitCoordinates s d e) L hr₀ hr₁ hL X hX

/-- The actual superoperator at a single addressed wait minus the ideal
identity operation, with latent jump labels summed exactly once. -/
noncomputable def addressedWaitDifference (s : Site) (d : Fin n ≃ ZMod p)
    (e : Fin u ≃ R × Config) (L : O → Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin u) (Fin u) ℂ) : Matrix (Fin u) (Fin u) ℂ :=
  waitLocalOp s d e (mainWait L) * X * (waitLocalOp s d e (mainWait L))ᴴ +
    (∑ o, waitLocalOp s d e (L o) * X * (waitLocalOp s d e (L o))ᴴ) - X

/-- When the environment does not expose jump flags, summing them out
still gives a linear signed bound for the actual physical superoperator. -/
theorem addressed_wait_hidden_deviation_le (s : Site) (d : Fin n ≃ ZMod p)
    (e : Fin u ≃ R × Config) (L : O → Matrix (Fin n) (Fin n) ℂ)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hL : ∑ o, (L o)ᴴ * L o ≤ r • 1)
    (X : Matrix (Fin u) (Fin u) ℂ) (hX : X.IsHermitian) :
    traceNorm (addressedWaitDifference s d e L X) ≤ 2 * r * traceNorm X :=
  (forget_jump_norm_le _ X _).trans (addressed_wait_deviation_le s d e L hr₀ hr₁ hL X hX)

omit [Finite R] in
theorem addressedWaitDifference_isHermitian (s : Site) (d : Fin n ≃ ZMod p)
    (e : Fin u ≃ R × Config) (L : O → Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin u) (Fin u) ℂ) (hX : X.IsHermitian) :
    (addressedWaitDifference s d e L X).IsHermitian := by
  change (addressedWaitDifference s d e L X)ᴴ = _
  simp only [addressedWaitDifference, conjTranspose_sub, conjTranspose_add, conjTranspose_sum,
    conjTranspose_mul, conjTranspose_conjTranspose, hX.eq, Matrix.mul_assoc]

variable {H T : Type} [Fintype H] [Fintype T] {v w : ℕ}

/-- On one marked physical wait, compose the signed difference with the
actual complete prefix and history-selected complete continuation. Keep
both classical records after composition; no independence is used. -/
theorem addressed_wait_one_faultPath_le (s : Site) (d : Fin n ≃ ZMod p)
    (e : Fin u ≃ R × Config) (L : O → Matrix (Fin n) (Fin n) ℂ)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hL : ∑ o, (L o)ᴴ * L o ≤ r • 1)
    (P : H → Matrix (Fin u) (Fin v) ℂ) (hP : ∑ h, (P h)ᴴ * P h = 1)
    (Q : H → T → Matrix (Fin w) (Fin u) ℂ) (hQ : ∀ h, ∑ t, (Q h t)ᴴ * Q h t = 1)
    (X : Matrix (Fin v) (Fin v) ℂ) (hX : X.IsHermitian) :
    (∑ h, ∑ t, traceNorm (Q h t * addressedWaitDifference s d e L (P h * X * (P h)ᴴ) *
      (Q h t)ᴴ)) ≤ 2 * r * traceNorm X := by
  let Y (h : H) := P h * X * (P h)ᴴ
  have hY (h : H) : (Y h).IsHermitian := outcome_isHermitian P X hX h
  have hlocal (h : H) : (∑ t, traceNorm (Q h t * addressedWaitDifference s d e L (Y h) *
      (Q h t)ᴴ)) ≤ 2 * r * traceNorm (Y h) :=
    (sum_outcome_traceNorm_le (Q h) (hQ h) _
      (addressedWaitDifference_isHermitian s d e L (Y h) (hY h))).trans
      (addressed_wait_hidden_deviation_le s d e L hr₀ hr₁ hL (Y h) (hY h))
  calc
    _ ≤ ∑ h, 2 * r * traceNorm (Y h) := sum_le_sum fun h _ => hlocal h
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_outcome_traceNorm_le P hP X hX) (by positivity)

end FTQCLean.AharonovBenOr.RecoveryFaultLocations

end
