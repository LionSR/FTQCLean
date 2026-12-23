/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.FourierFaults
import FTQCLean.Circuit.AddressedIdle
import FTQCLean.Circuit.MatrixIsometry

/-!
# Fault sets in the tails of the recovery

Waits and arbitrary fault sets in the compiled tails, coherent Weyl spans on sets of coordinates,
and the worst case for the phase budget.
-/

/-!
## Coherent Weyl spans on sets of data coordinates

The coefficient of a Weyl may be an arbitrary joint spectator ket.
The span preserves all interference in every selected raw result.
-/

section

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p

/-- The nonzero physical coordinates of a word. -/
def wordSupport (x : W) : Finset I := Finset.univ.filter (x · ≠ 0)

omit [DecidableEq I] in
@[simp] theorem mem_wordSupport (x : W) (i : I) : i ∈ wordSupport x ↔ x i ≠ 0 := by
  simp [wordSupport]

omit [DecidableEq I] in
theorem hammingNorm_eq_support_card (x : W) : hammingNorm x = (wordSupport x).card := rfl

theorem wordSupport_add (x y : W) : wordSupport (x + y) ⊆ wordSupport x ∪ wordSupport y := by
  intro i hi
  by_contra hn
  have hx : x i = 0 := by
    by_contra h
    exact hn (Finset.mem_union_left _ ((mem_wordSupport _ _).mpr h))
  have hy : y i = 0 := by
    by_contra h
    exact hn (Finset.mem_union_right _ ((mem_wordSupport _ _).mpr h))
  exact ((mem_wordSupport _ _).mp hi) (by rw [Pi.add_apply, hx, hy, add_zero])

/-- Every port in any of the indicated coordinate lanes. -/
def laneRegion (D : Finset I) : Finset (PrivateReports.Site I p) :=
  Finset.univ.filter fun s => s.1 ∈ D

@[simp] theorem mem_laneRegion (D : Finset I) (s : PrivateReports.Site I p) :
    s ∈ laneRegion D ↔ s.1 ∈ D := by
  simp [laneRegion]

/-- The span of physical data Weyls supported on the indicated coordinate
set. Spectator amplitudes can be correlated across all the retained sites. -/
noncomputable def weylSetSpan {R : Type} (D : Finset I) (ψ : R × W → ℂ) :
    Submodule ℂ (R × Output I p → ℂ) :=
  Submodule.span ℂ {w | ∃ a z : W, wordSupport a ⊆ D ∧ wordSupport z ⊆ D ∧
    ∃ η : OtherPorts I p → ℂ, w = dataSpectator (dataWeyl a z ψ) η}

theorem dataSpectator_weyl_mem {R : Type} (D : Finset I)
    (ψ : R × W → ℂ) (a z : W) (ha : wordSupport a ⊆ D) (hz : wordSupport z ⊆ D)
    (η : OtherPorts I p → ℂ) :
    dataSpectator (dataWeyl a z ψ) η ∈ weylSetSpan D ψ :=
  Submodule.subset_span ⟨a, z, ha, hz, η, rfl⟩

theorem weylSetSpan_mono {R : Type} {D E : Finset I} (h : D ⊆ E) (ψ : R × W → ℂ) :
    weylSetSpan D ψ ≤ weylSetSpan E ψ := by
  refine Submodule.span_le.mpr ?_
  rintro w ⟨a, z, ha, hz, η, rfl⟩
  exact dataSpectator_weyl_mem E ψ a z (ha.trans h) (hz.trans h) η

omit [DecidableEq I] in
/-- Exact multiplication in the convention that each Weyl phases
before translating. Its commutation scalar is kept in the branch. -/
theorem dataWeyl_mul {R : Type} (a z b t : W) (ψ : R × W → ℂ) :
    dataWeyl a z (dataWeyl b t ψ) =
      QuditPauli.phaseChar p (z ⬝ᵥ b) • dataWeyl (a + b) (z + t) ψ := by
  funext ⟨r, y⟩
  have h : y - a - b = y - (a + b) := by abel
  have h' : y - a = y - (a + b) + b := by abel
  simp only [dataWeyl, Pi.smul_apply, smul_eq_mul, h, add_dotProduct, AddChar.map_add_eq_mul]
  conv_lhs => rw [h', dotProduct_add, AddChar.map_add_eq_mul]
  ring

/-- A scalar on the data ket multiplies the whole coherent amplitude. -/
theorem dataSpectator_smul {R : Type} (u : ℂ) (ψ : R × W → ℂ)
    (η : OtherPorts I p → ℂ) : dataSpectator (u • ψ) η = u • dataSpectator ψ η := by
  funext y
  simp only [dataSpectator, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem pauli_data_support (D : Finset I) (P : QuditPauli p (PrivateReports.Site I p))
    (hP : P.support ⊆ laneRegion D) :
    wordSupport (readData P.x) ⊆ D ∧ wordSupport (readData P.z) ⊆ D := by
  constructor <;> intro i hi <;> apply (mem_laneRegion (p := p) D (i, .inr 0)).mp <;> apply hP
  · have hx : readData P.x i ≠ 0 := (mem_wordSupport _ _).mp hi
    exact GenPauli.mem_support.mpr (Or.inl hx)
  · have hz : readData P.z i ≠ 0 := (mem_wordSupport _ _).mp hi
    exact GenPauli.mem_support.mpr (Or.inr hz)

/-- A joint operator supported on a set of lanes adds at most those data
coordinates to the existing Weyl span. There is no factorization
assumption on the lane operator or on the spectator ket. -/
theorem outputAction_union {R : Type} (D E : Finset I)
    (M : Matrix (Output I p) (Output I p) ℂ)
    (hM : M ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
      (laneRegion E))
    (ψ : R × W → ℂ) (w : R × Output I p → ℂ) (hw : w ∈ weylSetSpan D ψ) :
    outputAction M w ∈ weylSetSpan (D ∪ E) ψ := by
  classical
  change w ∈ (weylSetSpan (D ∪ E) ψ).comap (outputAction M)
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨a, z, ha, hz, η, rfl⟩
  let v := dataSpectator (dataWeyl a z ψ) η
  let L : Matrix (Output I p) (Output I p) ℂ →ₗ[ℂ] (R × Output I p → ℂ) :=
    { toFun := fun A => outputAction A v
      map_add' := by
        intro A B
        funext ⟨r, y⟩
        exact congrFun (Matrix.add_mulVec _ _ _) y
      map_smul' := by
        intro b A
        funext ⟨r, y⟩
        exact congrFun (Matrix.smul_mulVec _ _ _) y }
  have hspan := GenPauli.span_toMatrix_support_subset (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p) (laneRegion (p := p) E)
  have hm : M ∈ Submodule.span ℂ ((fun P : QuditPauli p (PrivateReports.Site I p) =>
      QuditPauli.toMatrix P) '' {P | P.support ⊆ laneRegion E}) := by
    rw [hspan]
    exact hM
  change M ∈ (weylSetSpan (D ∪ E) ψ).comap L
  refine (Submodule.span_le.mpr ?_) hm
  rintro _ ⟨P, hP, rfl⟩
  change outputAction (QuditPauli.toMatrix P) v ∈ weylSetSpan (D ∪ E) ψ
  obtain ⟨ζ, hv⟩ := outputPauli_dataSpectator P (dataWeyl a z ψ) η
  obtain ⟨hx, hy⟩ := pauli_data_support E P hP
  rw [hv, dataWeyl_mul, dataSpectator_smul]
  apply Submodule.smul_mem
  exact dataSpectator_weyl_mem (D ∪ E) ψ _ _
    ((wordSupport_add _ _).trans (Finset.union_subset
      (hx.trans Finset.subset_union_right) (ha.trans Finset.subset_union_left)))
    ((wordSupport_add _ _).trans (Finset.union_subset
      (hy.trans Finset.subset_union_right) (hz.trans Finset.subset_union_left))) ζ

theorem dataSpectator_mem_empty {R : Type} (ψ : R × W → ℂ) (η : OtherPorts I p → ℂ) :
    dataSpectator ψ η ∈ weylSetSpan ∅ ψ := by
  have h0 : wordSupport (0 : W) ⊆ ∅ := by simp [wordSupport]
  have h : dataWeyl 0 0 ψ = ψ := by
    funext ⟨r, x⟩
    simp only [dataWeyl, sub_zero, zero_dotProduct, AddChar.map_zero_eq_one, one_mul]
  simpa only [h] using dataSpectator_weyl_mem ∅ ψ 0 0 h0 h0 η

theorem selectRaw_weylSetSpan {R : Type} (D : Finset I) (ψ : R × W → ℂ)
    (raw : Raw I p) (w : R × Output I p → ℂ) (hw : w ∈ weylSetSpan D ψ) :
    selectRaw raw w ∈ weylSetSpan D ψ := by
  change w ∈ (weylSetSpan D ψ).comap (selectRaw raw)
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨a, z, ha, hz, η, rfl⟩
  obtain ⟨ζ, h⟩ := selectRaw_dataSpectator raw (dataWeyl a z ψ) η
  change selectRaw raw (dataSpectator (dataWeyl a z ψ) η) ∈ weylSetSpan D ψ
  rw [h]
  exact dataSpectator_weyl_mem D ψ a z ha hz ζ

omit [DecidableEq I] in
theorem wordSupport_inverseShift (c : I → (ZMod p)ˣ) (z : W) :
    wordSupport (inverseShift c z) = wordSupport z := by
  ext i
  simp [inverseShift, div_eq_zero_iff, (c i).ne_zero]

omit [DecidableEq I] in
theorem wordSupport_inversePhase (c : I → (ZMod p)ˣ) (a : W) :
    wordSupport (inversePhase c a) = wordSupport a := by
  ext i
  simp [inversePhase, mul_eq_zero, (c i).ne_zero]

/-- The inverse of the actual onsite Fourier layer preserves the
coordinate set of the error span and each generator's complex phase. -/
theorem inverseFourier_weylSetSpan {R : Type} (c : I → (ZMod p)ˣ) (D : Finset I)
    (ψ : R × W → ℂ) (w : R × Output I p → ℂ)
    (hw : w ∈ weylSetSpan D (wordAction (weightedFourierCircuit p c).op ψ)) :
    onData (weightedFourierCircuit p c).adjoint.op w ∈ weylSetSpan D ψ := by
  change w ∈ (weylSetSpan D ψ).comap (onData (weightedFourierCircuit p c).adjoint.op)
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨a, z, ha, hz, η, rfl⟩
  change onData (weightedFourierCircuit p c).adjoint.op
    (dataSpectator (dataWeyl a z (wordAction (weightedFourierCircuit p c).op ψ)) η) ∈
      weylSetSpan D ψ
  rw [onData_dataSpectator, inverseFourier_dataWeyl, wordFourier_cancel, dataSpectator_smul]
  exact Submodule.smul_mem _ _ (dataSpectator_weyl_mem D ψ _ _
    (by rwa [wordSupport_inverseShift]) (by rwa [wordSupport_inversePhase]) η)

end FTQCLean.AharonovBenOr.RecoveryFaultSets

end

section

open Matrix
open scoped Matrix

/-!
## An arbitrary fault set in the actual compiled recovery tail

The schedule includes the private report and conditional exchange
gates and an explicit list of final waits. The charged set is the image
of the original marked physical ports on data coordinates.
-/

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault
open RecoveryFaultLocations

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Ports" => PrivateReports.Site I p
local notation "TailGate" => Gate (fun _ : Ports => ZMod p)

/-- Physical tail gates followed by the explicitly scheduled waits. -/
noncomputable def tailWithWaits (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (waits : List Ports) : List TailGate :=
  tailGates C q order ++ waits.map waitGate

private theorem eval_waits (waits : List Ports) :
    eval (waits.map waitGate) = 1 := by
  induction waits with
  | nil => rfl
  | cons s rest ih => simp only [List.map_cons, eval, waitGate, Matrix.mul_one, ih]

theorem eval_tailWithWaits (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (waits : List Ports) :
    eval (tailWithWaits C q order waits) = eval (tailGates C q order) := by
  rw [tailWithWaits, eval_append, eval_waits, Matrix.one_mul]

/-- Each addressed gate of this concrete tail has all ports in one lane,
including conditional swaps and the added wait positions. -/
theorem tailWithWaits_ports (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (waits : List Ports) (g : TailGate)
    (hg : g ∈ tailWithWaits C q order waits) :
    ∃ i : I, g.ports ⊆ PrivateReports.laneSites i := by
  rcases List.mem_append.mp hg with h | h
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, _, hi⟩ := PrivateReports.reportAndUse_lane C q order hu
    exact ⟨i, hi⟩
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
    exact ⟨s.1, Finset.singleton_subset_iff.mpr
      ((PrivateReports.mem_laneSites s.1 s).mpr rfl)⟩

/-- A marked chronological replacement history of the real tail. -/
structure TailHistory (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (waits : List Ports) where
  steps : List (Step (fun _ : Ports => ZMod p))
  schedule_eq : steps.map Step.gate = tailWithWaits C q order waits

/-- Distinct coordinates of the marked locations. Several replacements
in the same lane contribute only one coordinate. -/
def TailHistory.coordinates {C : LinearCode (ZMod p) I} {q : ℕ}
    {order : List I} {waits : List Ports} (H : TailHistory C q order waits) : Finset I :=
  (faultPorts H.steps).image Prod.fst

theorem laneRegion_closed (D : Finset I) (g : TailGate)
    (h : ∃ i : I, g.ports ⊆ PrivateReports.laneSites i) :
    Disjoint (laneRegion D) g.ports ∨ g.ports ⊆ laneRegion D := by
  obtain ⟨i, hi⟩ := h
  by_cases hb : i ∈ D
  · right
    intro s hs
    have hsi := (PrivateReports.mem_laneSites i s).mp (hi hs)
    exact (mem_laneRegion D s).mpr (hsi.symm ▸ hb)
  · left
    exact Finset.disjoint_left.mpr fun s hs hg =>
      hb (((PrivateReports.mem_laneSites i s).mp (hi hg)) ▸ (mem_laneRegion D s).mp hs)

/-- Arbitrarily many marked replacements in the concrete compiled
tail are one joint factor confined to their original union of lanes. -/
theorem TailHistory.factor {C : LinearCode (ZMod p) I} {q : ℕ}
    {order : List I} {waits : List Ports} (H : TailHistory C q order waits) :
    ∃ E ∈ ManyBody.supportedOperators (fun _ : Ports => ZMod p) (laneRegion H.coordinates),
      evalHistory H.steps = E * eval (tailGates C q order) := by
  obtain ⟨E, hE, hEq⟩ := evalHistory_factor H.steps
  have hF : faultPorts H.steps ⊆ laneRegion H.coordinates := by
    intro s hs
    exact (mem_laneRegion _ _).mpr (Finset.mem_image_of_mem _ hs)
  have hclosed (g : TailGate) (hg : g ∈ H.steps.map Step.gate) :
      Disjoint (laneRegion H.coordinates) g.ports ∨ g.ports ⊆ laneRegion H.coordinates :=
    laneRegion_closed _ g (tailWithWaits_ports C q order waits g (H.schedule_eq ▸ hg))
  exact ⟨E, ManyBody.supportedOperators_mono (historyForward_subset_of_closed _ hF hclosed) hE,
    by rwa [H.schedule_eq, eval_tailWithWaits] at hEq⟩

/-- At the ordinary dit radius before the tail, simultaneous tail faults
give a Weyl span on the union of their data coordinates on every actual
raw branch. The ket remains unnormalized throughout. -/
theorem TailHistory.recovered {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports} (H : TailHistory C q s.order waits)
    (e b : W) (he : hammingNorm e ≤ q)
    (hd : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) (raw : Raw I p) :
    selectRaw raw (runTail C s.visits e b ψ (evalHistory H.steps)) ∈
      weylSetSpan H.coordinates (extendCode C ψ) := by
  obtain ⟨E, hE, hEq⟩ := H.factor
  apply selectRaw_weylSetSpan
  rw [hEq, runTail_mul, runTail_ideal C q s.visits s.visits_nodup s.all_visits s.order
    s.order_nodup s.all_lanes e b he hd ψ]
  have hw := outputAction_union ∅ H.coordinates E hE (extendCode C ψ) _
    (dataSpectator_mem_empty (extendCode C ψ) (idealSpectator C q e b))
  rwa [Finset.empty_union] at hw

end FTQCLean.AharonovBenOr.RecoveryFaultSets

/-!
## Internal physical waits in the private-report and terminal-use schedule

An idle is charged at the original tick, not at a relocated active gate.
The exact suffix conjugates a one-wire fault inside its original lane.
-/

namespace FTQCLean.AharonovBenOr.RecoveryInternalTailWait

open AddressedFaultSupport (Gate eval eval_append eval_unitary eval_conj_mem_forward
  forward_subset_of_closed)
open RecoveryFaultLocations RecoveryLaneFault JointExtractionFault JointPhaseExtractionFault
open QuantumCircuit
open FTQCLean.CircuitGram

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Out" => JointExtractionFault.Output I p
local notation "S" => PrivateReports.Site I p
local notation "X" => (fun _ : S => ZMod p)

/-- A named idle of the compiled fixed-live tail, including its original
hardware site and chronological active-gate occurrence. -/
noncomputable abbrev Slot (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I) :=
  AddressedIdle.Slot (Finset.univ : Finset S) id (tailGates C q order)

/-- Chronological gates strictly after the selected tick. -/
noncomputable def suffix {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}
    (j : Slot C q order) : List (Gate X) :=
  (tailGates C q order).drop (j.tick.val + 1)

/-- Output representative of the original physical wait. It retains
each environment index as a separate Kraus operator. -/
noncomputable def transported {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}
    (j : Slot C q order) (E : Matrix Out Out ℂ) : Matrix Out Out ℂ :=
  eval (suffix j) * E * (eval (suffix j))ᴴ

/-- All gates encountered in the suffix are either within the original
lane or disjoint from it, even when they act on the earlier raw bank. -/
theorem suffix_lane_closed {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}
    (j : Slot C q order) (g : Gate X) (hg : g ∈ suffix j) :
    Disjoint (PrivateReports.laneSites (p := p) j.wire.1) g.ports ∨
      g.ports ⊆ PrivateReports.laneSites j.wire.1 := by
  have hm : g ∈ tailGates C q order := List.mem_of_mem_drop hg
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
  obtain ⟨i, _, hi⟩ := PrivateReports.reportAndUse_lane C q order hu
  by_cases h : i = j.wire.1
  · exact Or.inr (h ▸ hi)
  · apply Or.inl
    apply Finset.disjoint_left.mpr
    intro w hw hwi
    exact h (((PrivateReports.mem_laneSites i w).mp (hi hwi)).symm.trans
      ((PrivateReports.mem_laneSites j.wire.1 w).mp hw))

/-- The fault never reaches another coordinate's lane; the bound is on
the actual original wire, not on a lane chosen after selecting a report. -/
theorem transported_supported {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}
    (j : Slot C q order) {E : Matrix Out Out ℂ}
    (hE : E ∈ ManyBody.supportedOperators X {j.wire}) :
    transported j E ∈ ManyBody.supportedOperators X (PrivateReports.laneSites j.wire.1) := by
  have hi : {j.wire} ⊆ PrivateReports.laneSites j.wire.1 :=
    Finset.singleton_subset_iff.mpr ((PrivateReports.mem_laneSites j.wire.1 j.wire).mpr rfl)
  exact ManyBody.supportedOperators_mono
    (forward_subset_of_closed (suffix j) hi (suffix_lane_closed j))
    (eval_conj_mem_forward (suffix j) hE)

/-- The original interleaved clock amplitude equals the unmodified
compiled tail followed by the transported Kraus column. -/
theorem run_eq_transport {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}
    (j : Slot C q order) (E : Matrix Out Out ℂ) :
    j.run E = transported j E * eval (tailGates C q order) := by
  let gs := tailGates C q order
  let before := gs.take (j.tick.val + 1)
  let after := suffix j
  have hsplit : before ++ after = gs := List.take_append_drop _ _
  have hu : (eval after)ᴴ * eval after = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (eval_unitary after)
  have he : j.run E = eval after * E * eval before := by
    simpa only [List.map_id, after, before, gs, suffix] using j.run_eq E
  rw [he]
  change eval after * E * eval before = transported j E * eval gs
  rw [← hsplit, eval_append]
  change eval after * E * eval before =
    eval after * E * (eval after)ᴴ * (eval after * eval before)
  symm
  calc
    _ = eval after * E * ((eval after)ᴴ * eval after) * eval before := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu, Matrix.mul_one]

/-- At fixed incoming error within the ordinary radius, every actual
raw branch has a one-site Weyl error on the original lane. The fault
may change the raw word, and no selected branch is normalized. -/
theorem recovered {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (s : Schedule I) (e b : W)
    (he : hammingNorm e ≤ q)
    (hd : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) (j : Slot C q s.order)
    (E : Matrix Out Out ℂ) (hE : E ∈ ManyBody.supportedOperators X {j.wire})
    (raw : Raw I p) :
    selectRaw raw (runTail C s.visits e b ψ (j.run E)) ∈
      laneWeylSpan j.wire.1 (extendCode C ψ) := by
  apply selectRaw_laneWeylSpan _ _ raw
  rw [run_eq_transport, runTail_mul, runTail_ideal C q s.visits s.visits_nodup s.all_visits
    s.order s.order_nodup s.all_lanes e b he hd ψ]
  exact outputAction_mem_laneWeylSpan j.wire.1 (transported j E) (transported_supported j hE) _ _

/-- The same original tick in the rotated middle stage has a
one-site residual after inverse Fourier, not a phase fault on every wire. -/
theorem phaseRecovered {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (s : Schedule I) (c : I → (ZMod p)ˣ) (z b : W)
    (hz : hammingNorm z ≤ q)
    (hd : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 →
      y.2 ∈ C)
    (j : Slot C q s.order)
    (E : Matrix Out Out ℂ) (hE : E ∈ ManyBody.supportedOperators X {j.wire})
    (raw : Raw I p) :
    let ψ' : R × C → ℂ := fun y => wordAction (weightedFourierCircuit p c).op ψ (y.1, y.2.val)
    selectRaw raw (onData (weightedFourierCircuit p c).adjoint.op
      (runTail C s.visits (weightedFourierPhaseShift p c z) b ψ' (j.run E))) ∈
      laneWeylSpan j.wire.1 ψ := by
  intro ψ'
  have he : hammingNorm (weightedFourierPhaseShift p c z) = hammingNorm z :=
    hammingNorm_weightedFourierPhaseShift c z
  have hd' : ((2 * hammingNorm (weightedFourierPhaseShift p c z) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (C : Set W) := by
    rwa [he]
  have h := recovered C q s (weightedFourierPhaseShift p c z) b
    (he.trans_le hz) hd' ψ' j E hE raw
  have hcode : extendCode C ψ' = wordAction (weightedFourierCircuit p c).op ψ :=
    extendCode_restrict C _ hψ
  rw [hcode] at h
  rw [selectRaw_onData]
  exact inverseFourier_laneWeylSpan c j.wire.1 ψ _ h

/-- Suffix transport is valid for a complete quantum channel, with
no splitting, merging, or classical relabeling of hidden Kraus indices. -/
noncomputable def transportedFamily {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}
    (j : Slot C q order) (K : KrausFamily Out Out) : KrausFamily Out Out :=
  ⟨K.Index, fun i => transported j (K.op i)⟩

/-- Unitary conjugation of the exact physical wait alternatives
preserves the trace-preservation equation, without changing their support
claim or asserting a selected raw branch is a channel. -/
theorem transportedFamily_isTP {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}
    (j : Slot C q order) (K : KrausFamily Out Out) (hK : K.IsTP) :
    (transportedFamily j K).IsTP := by
  let U := eval (suffix j)
  have hleft : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (eval_unitary (suffix j))
  have hright : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (eval_unitary (suffix j))
  rw [KrausFamily.isTP_iff_effect_eq_one]
  calc
    (transportedFamily j K).effect = U * K.effect * Uᴴ := by
      simp only [KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      change (U * K.op i * Uᴴ)ᴴ * (U * K.op i * Uᴴ) = U * ((K.op i)ᴴ * K.op i) * Uᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      calc
        _ = U * (K.op i)ᴴ * (Uᴴ * U) * K.op i * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hleft, Matrix.mul_one, Matrix.mul_assoc U]
    _ = _ := by rw [KrausFamily.isTP_iff_effect_eq_one.mp hK, Matrix.mul_one, hright]

/-- Feed the complete supplied-target circuit on arbitrary data
amplitudes, not only an individually chosen Pauli term on a code ket. -/
theorem runInput_eq {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    (s : Schedule I) (b : W) (j : Slot C q s.order)
    (E : Matrix Out Out ℂ) (ψ : R × W → ℂ) :
    runInputWithTail C s.visits b (j.run E) ψ =
      outputAction (transported j E) (runInput C q s.visits s.order b ψ) := by
  rw [run_eq_transport, runInputWithTail_mul]
  rfl

/-- A radius-correctable incoming dit shift is removed and the incoming
phase remains, even with an internal idle fault. The new residual is
localized relative to that phased state, not relative to the original
logical data with its incoming phase erased. -/
theorem mixedWeyl_recovered {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (s : Schedule I) (e z b : W)
    (he : hammingNorm e ≤ q)
    (hd : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C)
    (j : Slot C q s.order) (E : Matrix Out Out ℂ)
    (hE : E ∈ ManyBody.supportedOperators X {j.wire}) (raw : Raw I p) :
    selectRaw raw (runInputWithTail C s.visits b (j.run E) (dataWeyl e z ψ)) ∈
      laneWeylSpan j.wire.1 (dataWeyl 0 z ψ) := by
  apply selectRaw_laneWeylSpan _ _ raw
  rw [runInput_eq, runInput_dataWeyl C q s.visits s.visits_nodup s.all_visits
    s.order s.order_nodup s.all_lanes e z b he hd ψ hψ]
  exact outputAction_mem_laneWeylSpan j.wire.1 (transported j E) (transported_supported j hE) _ _

/-- Pair the genuinely internal noisy dit stage with a fixed fresh
ideal phase readout. One extra phase coordinate is reserved; the earlier
raw record and workspace remain in the output, not resampled. -/
theorem beforeIdealPhase {R : Type} (C D : LinearCode (ZMod p) I) (q qZ : ℕ)
    (s : Schedule I) (c : I → (ZMod p)ˣ) (e z b : W)
    (he : hammingNorm e ≤ q) (hz : hammingNorm z + 1 ≤ qZ)
    (heDist : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hzDist : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C)
    (hFourier : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ D)
    (j : Slot C q s.order) (E : Matrix Out Out ℂ)
    (hE : E ∈ ManyBody.supportedOperators X {j.wire}) (raw : Raw I p) (rawZ : W) :
    liftDataBranch (idealPhaseBranch c D rawZ)
      (selectRaw raw (runInputWithTail C s.visits b (j.run E) (dataWeyl e z ψ))) ∈
        laneWeylSpan j.wire.1 ψ :=
  idealPhase_laneWeylSpan c D qZ z rawZ j.wire.1 ψ hz hzDist hFourier _
    (mixedWeyl_recovered C q s e z b he heDist ψ hψ j E hE raw)

/-- Pair a fixed ideal dit readout with the physical internal wait of
the rotated middle stage. The first outcome's amplitude is retained;
the residual bound is for the actual second report and original lane. -/
theorem afterIdealDit {R : Type} (C D : LinearCode (ZMod p) I) (q : ℕ)
    (s : Schedule I) (c : I → (ZMod p)ˣ) (e z b rawX : W)
    (he : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hz : hammingNorm z ≤ q)
    (hzDist : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C)
    (hFourier : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ D)
    (j : Slot D q s.order) (E : Matrix Out Out ℂ)
    (hE : E ∈ ManyBody.supportedOperators X {j.wire}) (rawZ : Raw I p) :
    let ψX := syndromeTarget C.toAddSubgroup (rawX - e) • ψ
    let ψ' : R × D → ℂ := fun y => wordAction (weightedFourierCircuit p c).op ψX (y.1, y.2.val)
    idealDitBranch C rawX (dataWeyl e z ψ) = dataWeyl 0 z ψX ∧
      selectRaw rawZ (onData (weightedFourierCircuit p c).adjoint.op
        (runTail D s.visits (weightedFourierPhaseShift p c z) b ψ' (j.run E))) ∈
          laneWeylSpan j.wire.1 ψX := by
  intro ψX ψ'
  constructor
  · rw [idealDitBranch_dataWeyl C rawX e z ψ hψ he, ← phase_dataWeyl, ← phase_dataWeyl, map_smul]
  · apply phaseRecovered D q s c z b hz hzDist ψX _ j E hE rawZ
    intro y hy
    apply hFourier y
    intro h
    apply hy
    change wordAction (weightedFourierCircuit p c).op
      (syndromeTarget C.toAddSubgroup (rawX - e) • ψ) y = 0
    rw [map_smul, Pi.smul_apply, h, smul_zero]

end FTQCLean.AharonovBenOr.RecoveryInternalTailWait

end

section

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

/-!
## Exact worst-case phase headroom of a coordinate set

Incoming nonzero coordinates outside the fault set remain fixed.
Inside the fault set every coordinate can be populated by one supported
phase word, even if several actual locations touched the same lane.
-/

section

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p

/-- Number of coordinates a phase word can occupy after an arbitrary
additive disturbance confined to `D`. Overlap with the incoming word
is counted once. -/
def phaseBudget (D : Finset I) (z : W) : ℕ := (wordSupport z \ D).card + D.card

theorem phaseBudget_le_sum (D : Finset I) (z : W) :
    phaseBudget D z ≤ hammingNorm z + D.card := by
  unfold phaseBudget
  rw [hammingNorm_eq_support_card]
  exact Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _

private theorem support_union_outside_card (D : Finset I) (z : W) :
    (D ∪ (wordSupport z \ D)).card = phaseBudget D z := by
  have hd : Disjoint D (wordSupport z \ D) :=
    Finset.disjoint_left.mpr fun i hi hz => (Finset.mem_sdiff.mp hz).2 hi
  rw [Finset.card_union_of_disjoint hd, phaseBudget, Nat.add_comm]

/-- Incoming support and all charged coordinates form one distinct set. -/
theorem phaseBudget_eq_card_union (D : Finset I) (z : W) :
    phaseBudget D z = (wordSupport z ∪ D).card := by
  rw [← Finset.sdiff_union_self_eq_union, Finset.union_comm, support_union_outside_card]

/-- A previous disturbance consumes headroom together with the current
extraction. Their shared coordinates require only one unit of radius. -/
theorem phaseBudget_add_le_union (D E : Finset I) (z t : W) (ht : wordSupport t ⊆ D) :
    phaseBudget E (t + z) ≤ phaseBudget (D ∪ E) z := by
  simp only [phaseBudget_eq_card_union]
  apply Finset.card_le_card
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · rcases Finset.mem_union.mp (wordSupport_add t z hi) with hd | hz
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (ht hd))
    · exact Finset.mem_union_left _ hz
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ hi)

/-- The exact worst-case phase budget bounds every actual label in the
Weyl expansion of a whole fault history. -/
theorem hammingNorm_add_le_phaseBudget (D : Finset I) (z t : W)
    (ht : wordSupport t ⊆ D) :
    hammingNorm (t + z) ≤ phaseBudget D z := by
  rw [hammingNorm_eq_support_card, ← support_union_outside_card]
  apply Finset.card_le_card
  intro i hi
  by_cases h : i ∈ D
  · exact Finset.mem_union_left _ h
  · have ht' : t i = 0 := by
      by_contra hne
      exact h (ht ((mem_wordSupport _ _).mpr hne))
    have hz : i ∈ wordSupport z := (mem_wordSupport _ _).mpr (fun hz =>
      ((mem_wordSupport _ _).mp hi) (by rw [Pi.add_apply, ht', hz, add_zero]))
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)

/-- Every lane may attain its worst-case contribution: fill the final
phase with one on `D` and leave the incoming word unchanged outside.
This is tight over the supported labels, independent of a particular
history's coefficients. -/
theorem phaseBudget_attained (D : Finset I) (z : W) :
    ∃ t : W, wordSupport t ⊆ D ∧ hammingNorm (t + z) = phaseBudget D z := by
  let t : W := fun i => if i ∈ D then 1 - z i else 0
  refine ⟨t, ?_, ?_⟩
  · intro i hi
    by_contra hn
    exact ((mem_wordSupport _ _).mp hi) (ite_eq_right hn)
  · rw [hammingNorm_eq_support_card, ← support_union_outside_card]
    congr 1
    ext i
    by_cases hi : i ∈ D
    · simp [t, hi, sub_add_cancel]
    · simp [t, hi]

/-- Output with only shifts of the indicated data coordinates. This
stronger span distinguishes the effect of the ideal phase correction
from the incoming phase headroom it uses. -/
noncomputable def shiftSetSpan {R : Type} (D : Finset I) (ψ : R × W → ℂ) :
    Submodule ℂ (R × Output I p → ℂ) :=
  Submodule.span ℂ {w | ∃ a : W, wordSupport a ⊆ D ∧
    ∃ η : OtherPorts I p → ℂ, w = dataSpectator (dataWeyl a 0 ψ) η}

theorem shiftSetSpan_le_weylSetSpan {R : Type} (D : Finset I) (ψ : R × W → ℂ) :
    shiftSetSpan D ψ ≤ weylSetSpan D ψ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, ha, η, rfl⟩
  exact dataSpectator_weyl_mem D ψ a 0 ha (by simp [wordSupport]) η

/-- An ideal phase correction applied after a faulty dit stage removes
both the surviving input phase and all phase labels the fault set
could have contributed. It leaves only shifts on that set. -/
theorem idealPhase_weylSetSpan {R : Type} (c : I → (ZMod p)ˣ)
    (C : LinearCode (ZMod p) I) (q : ℕ) (z raw : W) (D : Finset I) (ψ : R × W → ℂ)
    (hz : phaseBudget D z ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (w : R × Output I p → ℂ) (hw : w ∈ weylSetSpan D (dataWeyl 0 z ψ)) :
    liftDataBranch (idealPhaseBranch c C raw) w ∈ shiftSetSpan D ψ := by
  change w ∈ (shiftSetSpan D ψ).comap (liftDataBranch (idealPhaseBranch c C raw))
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨a, t, ha, ht, η, rfl⟩
  have hh := (hammingNorm_add_le_phaseBudget D z t ht).trans hz
  have hn : 2 * hammingNorm (t + z) + 1 ≤ 2 * q + 1 := by omega
  have hcast : ((2 * hammingNorm (t + z) + 1 : ℕ) : ℕ∞) ≤ ((2 * q + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast hn
  change liftDataBranch (idealPhaseBranch c C raw)
    (dataSpectator (dataWeyl a t (dataWeyl 0 z ψ)) η) ∈ shiftSetSpan D ψ
  rw [liftDataBranch_dataSpectator, dataWeyl_phase_dataWeyl,
    idealPhaseBranch_dataWeyl c C raw a _ ψ hψ (hcast.trans hd), dataSpectator_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, η, rfl⟩)

/-- A concrete stitched recovery with simultaneous replacements in its
dit tail. The first extraction sees only the original dit word, while
the ideal phase half uses the exact worst-case phase budget. Both raw
results and the full earlier spectator ket remain coherent. -/
theorem TailHistory.beforeIdealPhase {R : Type} {B : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List (PrivateReports.Site I p)}
    (H : TailHistory B q s.order waits) (c : I → (ZMod p)ˣ)
    (C : LinearCode (ZMod p) I) (qZ : ℕ) (e z b : W) (he : hammingNorm e ≤ q)
    (hd : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hz : phaseBudget H.coordinates z ≤ qZ)
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (raw : Raw I p) (rawZ : W) :
    let ψ' : R × B → ℂ := fun y => dataWeyl 0 z ψ (y.1, y.2.val)
    liftDataBranch (idealPhaseBranch c C rawZ)
      (selectRaw raw (runTail B s.visits e b ψ' (evalHistory H.steps))) ∈
      shiftSetSpan H.coordinates ψ := by
  intro ψ'
  have hψz : ∀ y, dataWeyl 0 z ψ y ≠ 0 → y.2 ∈ B := by
    rintro ⟨r, x⟩ hx
    apply hψ (r, x)
    intro h
    apply hx
    simp [dataWeyl, h]
  have h := H.recovered e b he hd ψ' raw
  rw [show extendCode B ψ' = _ from extendCode_restrict B _ hψz] at h
  exact idealPhase_weylSetSpan c C qZ z rawZ H.coordinates ψ hz hD hF _ h

end

/-!
## Stitched recovery with both compiled tails faulty

Both extractions and Fourier layers are ideal. In each compiled tail,
arbitrary replacements are charged to the original addressed ports.
The first tail's disturbed phase enters the next extraction. The second
tail acts after that extraction and consumes only output support.
-/

section

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault
open RecoveryFaultLocations

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Env" => OtherPorts I p
local notation "Ports" => PrivateReports.Site I p

/-- The actual phase half with ideal weighted layers and extraction,
and all the marked replacements in the compiled tail. -/
noncomputable def TailHistory.phaseRun {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports} (H : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (b : W) :
    (R × W → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) :=
  (onData (weightedFourierCircuit p c).adjoint.op).comp
    ((runInputWithTail C s.visits b (evalHistory H.steps)).comp
      (wordAction (weightedFourierCircuit p c).op))

omit [DecidableEq I] in
theorem wordSupport_forwardPhase (c : I → (ZMod p)ˣ) (a : W) :
    wordSupport (forwardPhase c a) = wordSupport a := by
  ext i
  simp [forwardPhase, mul_eq_zero, (c i).ne_zero]

/-- One term of the first stage's span through the actual second
stage. Its incoming shift becomes a phase during rotated extraction;
only the total incoming phase word uses this stage's radius. The
second tail can add support without changing that earlier margin. -/
theorem TailHistory.phaseRun_weyl {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports} (H : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (b a z : W) (D : Finset I) (ha : wordSupport a ⊆ D)
    (hz : hammingNorm z ≤ q)
    (hd : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (raw : Raw I p) :
    selectRaw raw (H.phaseRun c b (dataWeyl a z ψ)) ∈
      weylSetSpan (D ∪ H.coordinates) ψ := by
  let e := weightedFourierPhaseShift p c z
  let t := forwardPhase c a
  let V := wordAction (R := R) (weightedFourierCircuit p c).op
  have he : hammingNorm e ≤ q := by simpa only [e, hammingNorm_weightedFourierPhaseShift] using hz
  have hdist : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W) := by
    simpa only [e, hammingNorm_weightedFourierPhaseShift] using hd
  obtain ⟨E, hE, hEq⟩ := H.factor
  apply selectRaw_weylSetSpan
  rw [TailHistory.phaseRun, LinearMap.comp_apply, LinearMap.comp_apply, hEq, runInputWithTail_mul]
  have hforward : V (dataWeyl a z ψ) = QuditPauli.phaseChar p (t ⬝ᵥ e) • dataWeyl e t (V ψ) :=
    forwardFourier_dataWeyl c a z ψ
  rw [hforward]
  simp only [map_smul]
  apply Submodule.smul_mem
  apply inverseFourier_weylSetSpan
  have hrec := runInput_dataWeyl C q s.visits s.visits_nodup s.all_visits
    s.order s.order_nodup s.all_lanes e t b he hdist (V ψ) hψ
  change outputAction E (runInput C q s.visits s.order b (dataWeyl e t (V ψ))) ∈
    weylSetSpan (D ∪ H.coordinates) (V ψ)
  rw [hrec]
  apply outputAction_union D H.coordinates E hE
  apply dataSpectator_weyl_mem
  · simp [wordSupport]
  · simpa only [t, wordSupport_forwardPhase] using ha

/-- Regroup the first output into its data word and its resident
spectator ports. The latter become part of the live reference for
the second half. -/
def keepEarlierPorts {R : Type} :
    (R × Output I p → ℂ) →ₗ[ℂ] ((R × Env) × W → ℂ) where
  toFun ψ y := ψ (y.1.1, outputSplit.symm (y.2, y.1.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- One earlier spectator component with the same data/reference ket. -/
def attachEarlier {R : Type} (ψ : R × W → ℂ) (η : Env → ℂ) : (R × Env) × W → ℂ :=
  fun y => ψ (y.1.1, y.2) * η y.1.2

theorem keepEarlierPorts_dataWeyl {R : Type} (a z : W)
    (ψ : R × W → ℂ) (η : Env → ℂ) :
    keepEarlierPorts (dataSpectator (dataWeyl a z ψ) η) =
      dataWeyl a z (attachEarlier ψ η) := by
  funext ⟨⟨r, u⟩, x⟩
  let y := outputSplit.symm (x, u)
  have hy := (outputSplit (I := I) (p := p)).apply_symm_apply (x, u)
  change dataWeyl a z ψ (r, (outputSplit y).1) * η (outputSplit y).2 = _
  rw [hy]
  simp only [dataWeyl, attachEarlier, mul_assoc]

private theorem attachEarlier_rotated_support {R : Type} (C : LinearCode (ZMod p) I)
    (c : I → (ZMod p)ˣ) (ψ : R × W → ℂ) (η : Env → ℂ)
    (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C) :
    ∀ y, wordAction (weightedFourierCircuit p c).op (attachEarlier ψ η) y ≠ 0 → y.2 ∈ C := by
  rintro ⟨⟨r, u⟩, x⟩ h
  apply hψ (r, x)
  let V := (weightedFourierCircuit p c).op
  change V.mulVec (fun y => ψ (r, y)) x ≠ 0
  change V.mulVec (fun y => ψ (r, y) * η u) x ≠ 0 at h
  intro h0
  apply h
  simp only [Matrix.mulVec, dotProduct] at h0 ⊢
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, h0, zero_mul]

/-- Later outputs retain both banks of spectator sites. Their joint
coefficient may depend on both configurations, with arbitrary complex
interference between Weyl generators. -/
def bothSpectators {R : Type} (ψ : R × W → ℂ) (η : Env × Env → ℂ) :
    (R × Env) × Output I p → ℂ :=
  fun y => ψ (y.1.1, readData y.2) * η (y.1.2, (outputSplit y.2).2)

noncomputable def stitchedWeylSpan {R : Type} (D : Finset I) (ψ : R × W → ℂ) :
    Submodule ℂ ((R × Env) × Output I p → ℂ) :=
  Submodule.span ℂ {w | ∃ a z : W, wordSupport a ⊆ D ∧ wordSupport z ⊆ D ∧
    ∃ η : Env × Env → ℂ, w = bothSpectators (dataWeyl a z ψ) η}

theorem stitchedWeylSpan_mono {R : Type} {D E : Finset I} (h : D ⊆ E) (ψ : R × W → ℂ) :
    stitchedWeylSpan D ψ ≤ stitchedWeylSpan E ψ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, z, ha, hz, η, rfl⟩
  exact Submodule.subset_span ⟨a, z, ha.trans h, hz.trans h, η, rfl⟩

/-- A coherent sum of histories with a common coordinate bound stays
in the same span, using their original complex coefficients. -/
theorem coherent_sum_stitched {R J : Type} (D : Finset I)
    (ψ : R × W → ℂ) (histories : Finset J) (sites : J → Finset I)
    (coeff : J → ℂ) (branches : J → (R × Env) × Output I p → ℂ)
    (hs : ∀ j ∈ histories, sites j ⊆ D)
    (hb : ∀ j ∈ histories, branches j ∈ stitchedWeylSpan (sites j) ψ) :
    (∑ j ∈ histories, coeff j • branches j) ∈ stitchedWeylSpan D ψ := by
  apply Submodule.sum_mem
  intro j hj
  exact Submodule.smul_mem _ _ (stitchedWeylSpan_mono (hs j hj) ψ (hb j hj))

private theorem attached_span_le_stitched {R : Type} (D : Finset I) (ψ : R × W → ℂ)
    (η : Env → ℂ) : weylSetSpan D (attachEarlier ψ η) ≤ stitchedWeylSpan D ψ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, z, ha, hz, ξ, rfl⟩
  apply Submodule.subset_span
  refine ⟨a, z, ha, hz, fun y => η y.1 * ξ y.2, ?_⟩
  funext ⟨⟨r, u⟩, y⟩
  simp only [bothSpectators, dataSpectator, dataWeyl, attachEarlier, mul_assoc]

/-- Lift a linear branch map that controls every incoming Weyl generator
to the entire preceding branch span. The old spectator ports stay live,
and their amplitudes multiply the new spectator amplitudes before the
linear extension. -/
theorem branch_after_weylSetSpan {R : Type} {C : LinearCode (ZMod p) I}
    (c : I → (ZMod p)ˣ) (z : W) (D E : Finset I) (ψ : R × W → ℂ)
    (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (L : (((R × Env) × W) → ℂ) →ₗ[ℂ] ((R × Env) × Output I p → ℂ))
    (hL : ∀ a t, wordSupport a ⊆ D → wordSupport t ⊆ D →
      ∀ v : (R × Env) × W → ℂ,
        (∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C) →
          L (dataWeyl a (t + z) v) ∈ weylSetSpan E v)
    (w : R × Output I p → ℂ) (hw : w ∈ weylSetSpan D (dataWeyl 0 z ψ)) :
    L (keepEarlierPorts w) ∈ stitchedWeylSpan E ψ := by
  change w ∈ (stitchedWeylSpan E ψ).comap (L.comp keepEarlierPorts)
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨a, t, ha, ht, η, rfl⟩
  change L (keepEarlierPorts (dataSpectator (dataWeyl a t (dataWeyl 0 z ψ)) η)) ∈
    stitchedWeylSpan E ψ
  rw [keepEarlierPorts_dataWeyl]
  have hp : attachEarlier (dataWeyl 0 z ψ) η = dataWeyl 0 z (attachEarlier ψ η) := by
    funext ⟨⟨r, u⟩, x⟩
    simp only [dataWeyl, attachEarlier, sub_zero, mul_assoc]
  rw [hp, dataWeyl_phase_dataWeyl]
  exact attached_span_le_stitched _ ψ η
    (hL a t ha ht _ (attachEarlier_rotated_support C c ψ η hψ))

/-- Apply the second faulty tail to a whole first-stage Weyl span,
preserving the earlier spectator as part of the reference. The
incoming phase margin charges the first fault set. The residual data
support charges the union of both fault sets. -/
theorem TailHistory.after_weylSetSpan {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports} (H : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (z b : W) (D : Finset I)
    (hz : phaseBudget D z ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (w : R × Output I p → ℂ) (hw : w ∈ weylSetSpan D (dataWeyl 0 z ψ))
    (raw : Raw I p) :
    selectRaw raw (H.phaseRun c b (keepEarlierPorts w)) ∈
      stitchedWeylSpan (D ∪ H.coordinates) ψ := by
  let L := (selectRaw (R := R × Env) raw).comp (H.phaseRun c b)
  apply branch_after_weylSetSpan c z D (D ∪ H.coordinates) ψ hψ L _ w hw
  intro a t ha ht v hv
  have h := (hammingNorm_add_le_phaseBudget D z t ht).trans hz
  have hn : 2 * hammingNorm (t + z) + 1 ≤ 2 * q + 1 := by omega
  have hcast : ((2 * hammingNorm (t + z) + 1 : ℕ) : ℕ∞) ≤ ((2 * q + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast hn
  exact H.phaseRun_weyl c b a (t + z) D ha h (hcast.trans hd) v hv raw

/-- Simultaneous arbitrary replacements in both actual compiled tails.
The first ordinary dit correction removes the incoming shift. The
second extraction uses the sharp supported-label phase budget of
the first history. Faults in its own later tail increase only the
union of output error coordinates. The statement holds on every pair
of actual raw outcomes, with both spectator banks and a live reference. -/
theorem stitched_tail_histories {R : Type}
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports}
    (HX : TailHistory B qX sX.order waitsX) (HZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ : W) (he : hammingNorm e ≤ qX)
    (hX : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hz : phaseBudget HX.coordinates z ≤ qZ)
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (rawX rawZ : Raw I p) :
    let ψ' : R × B → ℂ := fun y => dataWeyl 0 z ψ (y.1, y.2.val)
    let w := selectRaw rawX (runTail B sX.visits e bX ψ' (evalHistory HX.steps))
    selectRaw rawZ (HZ.phaseRun c bZ (keepEarlierPorts w)) ∈
      stitchedWeylSpan (HX.coordinates ∪ HZ.coordinates) ψ := by
  intro ψ' w
  apply HZ.after_weylSetSpan c z bZ HX.coordinates hz hZ ψ hF w _ rawZ
  have hψz : ∀ y, dataWeyl 0 z ψ y ≠ 0 → y.2 ∈ B := by
    rintro ⟨r, x⟩ hx
    apply hψ (r, x)
    intro h
    apply hx
    simp [dataWeyl, h]
  have h := HX.recovered e bX he hX ψ' rawX
  rwa [show extendCode B ψ' = _ from extendCode_restrict B _ hψz] at h

/-- At the published length, instantiate both actual noisy tails on
the polynomial logical/reference ket, with radii `d` and `d / 2`
and the published weighted Fourier layers. -/
theorem stitched_polynomial_tails {R : Type}
    (α : W) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    {sX sZ : Schedule I} {waitsX waitsZ : List Ports}
    (HX : TailHistory (reedSolomon α (d + 1)) d sX.order waitsX)
    (HZ : TailHistory (reedSolomon α (2 * d + 1)) (d / 2) sZ.order waitsZ)
    (e z bX bZ : W) (he : hammingNorm e ≤ d) (hz : phaseBudget HX.coordinates z ≤ d / 2)
    (ψ : R × ZMod p → ℂ) (rawX rawZ : Raw I p) :
    let c := polynomialFourierWeights p α hα hα₀
    let v := polynomialJointKet α hα₀ d ψ
    let ψ' : R × reedSolomon α (d + 1) → ℂ := fun y => dataWeyl 0 z v (y.1, y.2.val)
    let w := selectRaw rawX (runTail (reedSolomon α (d + 1)) sX.visits e bX ψ'
      (evalHistory HX.steps))
    selectRaw rawZ (HZ.phaseRun c bZ (keepEarlierPorts w)) ∈
      stitchedWeylSpan (HX.coordinates ∪ HZ.coordinates) v := by
  intro c v ψ' w
  have hX : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedSolomon α (d + 1) : Set W) :=
    reedSolomon_correctable_radius α hα (by omega) (by omega) (by omega)
  have hZ : ((2 * (d / 2) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set W) := by
    have hh := minDist_reedSolomon (k := 2 * d + 1) hα (by omega) (by omega)
    have hcast : ((2 * (d / 2) + 1 : ℕ) : ℕ∞) + ((2 * d + 1 : ℕ) : ℕ∞) ≤
        Fintype.card I + 1 := by
      exact_mod_cast (show 2 * (d / 2) + 1 + (2 * d + 1) ≤ Fintype.card I + 1 by omega)
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top (2 * d + 1))).mp (hh ▸ hcast)
  exact stitched_tail_histories HX HZ c e z bX bZ he hX hz hZ v
    (polynomialJointKet_support α hα₀ d ψ)
    (by simpa only [show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α hα hα₀ (d := d) (by omega) ψ)
    rawX rawZ

end

end FTQCLean.AharonovBenOr.RecoveryFaultSets

end
