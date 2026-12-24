/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PrivateReports
import FTQCLean.Stabilizer.Hilbert.PauliBridge

/-!
# Joint two-port faults in polynomial-code dit recovery

The linear fault at a copy SUM is expanded in the supported qudit
Pauli span. Each Weyl term carries its actual phase through extraction
and through the private report and terminal recovery circuits.
-/

open Matrix
open scoped Matrix

namespace FTQCLean.AharonovBenOr.JointExtractionFault

open FeedbackGate AddressedFaultSupport RepeatedExtraction

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

abbrev Input (I : Type) (p : ℕ) := RepeatedExtraction.Basis I I p
abbrev Output (I : Type) (p : ℕ) [Fintype I] [NeZero p] := PrivateReports.Basis I p
abbrev Word (I : Type) (p : ℕ) := I → ZMod p
abbrev Raw (I : Type) (p : ℕ) := I → Word I p

/-- A physical cut immediately after one copy SUM. -/
structure Cut (I : Type) where
  pre : List (I × I)
  report : I
  wire : I
  post : List (I × I)

def Cut.through (f : Cut I) : List (I × I) := f.pre ++ [(f.report, f.wire)]
def Cut.visits (f : Cut I) : List (I × I) := f.through ++ f.post

def Cut.ports (f : Cut I) : Finset (Site I I) :=
  {(none, f.wire), (some f.report, f.wire)}

private theorem gate_ports (f : Cut I) :
    (addressed (extractionGate (p := p) (f.report, f.wire))).ports = f.ports := rfl

/-- Ideal prefix through the gate, a post-gate disturbance, then the
remaining extraction gates. -/
def afterFault (f : Cut I) (A : Matrix (Input I p) (Input I p) ℂ) :
    Matrix (Input I p) (Input I p) ℂ :=
  eval (addressedExtraction f.post) * A * eval (addressedExtraction f.through)

private theorem pauli_off_ports (f : Cut I) (P : QuditPauli p (Site I I))
    (hP : P.support ⊆ f.ports) (s : Site I I) (hs : s ∉ f.ports) :
    P.x s = 0 ∧ P.z s = 0 := by
  have h : ¬ s ∈ P.support := fun hmem => hs (hP hmem)
  simpa only [GenPauli.mem_support, not_or, not_not] using h

private theorem pauli_x (f : Cut I) (P : QuditPauli p (Site I I))
    (hP : P.support ⊆ f.ports) :
    P.x = Pi.single (none, f.wire) (P.x (none, f.wire)) +
      Pi.single (some f.report, f.wire) (P.x (some f.report, f.wire)) := by
  funext s
  by_cases h₁ : s = (none, f.wire)
  · subst s
    simp
  · by_cases h₂ : s = (some f.report, f.wire)
    · subst s
      simp
    · have hx := (pauli_off_ports f P hP s (by simp [Cut.ports, h₁, h₂])).1
      simp [hx, h₁, h₂]

private theorem pauli_dot (f : Cut I) (P : QuditPauli p (Site I I))
    (hP : P.support ⊆ f.ports) (x : Input I p) :
    P.z ⬝ᵥ x = P.z (none, f.wire) * x (none, f.wire) +
      P.z (some f.report, f.wire) * x (some f.report, f.wire) := by
  classical
  have hz : P.z = Pi.single (none, f.wire) (P.z (none, f.wire)) +
      Pi.single (some f.report, f.wire) (P.z (some f.report, f.wire)) := by
    funext s
    by_cases h₁ : s = (none, f.wire)
    · subst s
      simp
    · by_cases h₂ : s = (some f.report, f.wire)
      · subst s
        simp
      · have hz := (pauli_off_ports f P hP s (by simp [Cut.ports, h₁, h₂])).2
        simp [hz, h₁, h₂]
  conv_lhs => rw [hz]
  rw [add_dotProduct, single_dotProduct, single_dotProduct]

/-- Basis action of extraction with the two port shifts inserted at the cut. -/
def shiftedExtraction (f : Cut I) (a b : ZMod p) (x : Input I p) : Input I p :=
  schedulePerm (shiftAtCut f.through f.post f.report f.wire a b) x

private theorem shift_prefix_apply (f : Cut I) (P : QuditPauli p (Site I I))
    (hP : P.support ⊆ f.ports) (x : Input I p) :
    shiftedExtraction f (P.x (none, f.wire)) (P.x (some f.report, f.wire)) x =
      schedulePerm (extractionSchedule f.post)
        (schedulePerm (extractionSchedule f.through) x + P.x) := by
  rw [shiftedExtraction, shiftAtCut, schedulePerm_append, schedulePerm_append]
  congr 1
  let v := schedulePerm (extractionSchedule f.through) x
  change schedulePerm _ v = v + P.x
  rw [pauli_x f P hP]
  funext s
  by_cases h₁ : s = (none, f.wire)
  · subst s
    simp [target, offset]
  · by_cases h₂ : s = (some f.report, f.wire)
    · subst s
      simp [target, offset]
    · simp [target, offset, h₁, h₂]

/-- The physical matrix entry of a supported Weyl term carries the
phase at the cut and the exact chronology-dependent shifted output. -/
theorem weyl_extraction_entry (f : Cut I) (P : QuditPauli p (Site I I))
    (hP : P.support ⊆ f.ports) (x y : Input I p) :
    afterFault f (QuditPauli.toMatrix P) y x =
      if y = shiftedExtraction f (P.x (none, f.wire)) (P.x (some f.report, f.wire)) x then
        QuditPauli.phaseChar p P.phase *
          QuditPauli.phaseChar p (P.z ⬝ᵥ schedulePerm (extractionSchedule f.through) x)
      else 0 := by
  rw [afterFault, addressedExtraction, addressedExtraction, eval_addressed, eval_addressed,
    Qudit.mul_permMatrix_apply, Qudit.permMatrix_mul_apply, QuditPauli.toMatrix_apply]
  simp only [(schedulePerm (extractionSchedule f.post)).symm_apply_eq, shift_prefix_apply f P hP x]


private def payload (v : Input I p) (reserve : Word I p) : PrivateReports.Payload I p :=
  ((fun i => v (none, i), reserve), fun j i => v (some j, i))

/-- Basis action of the compiled report and terminal circuits with a supplied reserve. -/
noncomputable def terminal (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    (reserve : Word I p) (v : Input I p) : Output I p :=
  schedulePerm (PrivateReports.reportAndUse C q order)
    (PrivateReports.prepared (payload v reserve))

/-- The full compiled terminal action when every private report accepts. -/
theorem terminal_accept (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    (ho : order.Nodup) (hoa : ∀ j, j ∈ order) (v : Input I p) (reserve : Word I p)
    (hr : ∀ j, hammingNorm (correctionLeader C (fun i => v (some j, i))) ≤ q) :
    terminal C q order reserve v =
      PrivateReports.reported C q
        ((fun j => v (none, j) - correctionLeader C (fun i => v (some j, i)) j, reserve),
          fun j i => v (some j, i)) := by
  classical
  let raw : Raw I p := fun j i => v (some j, i)
  let d : Word I p := fun j => v (none, j) - correctionLeader C (raw j) j
  let z := coordinateInputs C q v reserve
  let inStage := PrivateReports.reported C q (payload v reserve)
  let out := PrivateReports.reported C q ((d, reserve), raw)
  have hbranch := PrivateReports.reportAndUse_terminal C q order ho hoa v reserve
  funext s
  by_cases hs : ∃ t : CoordinateRecovery.Site I, PrivateReports.recoverySites t = s
  · obtain ⟨⟨j, t⟩, rfl⟩ := hs
    have ha : z (j, .reject) = 0 := by
      change (if q < hammingNorm (correctionLeader C (raw j)) then 1 else (0 : ZMod p)) = 0
      rw [ite_eq_right (not_lt_of_ge (hr j))]
    have ht := congrFun hbranch (j, t)
    change terminal C q order reserve v (PrivateReports.recoverySites (j, t)) =
      schedulePerm (CoordinateRecovery.recoverySchedule order) z (j, t) at ht
    rw [ht, CoordinateRecovery.recoverySchedule_apply order ho j (hoa j),
      CoordinateRecovery.laneSchedule_accept j z ha rfl]
    change _ = out (PrivateReports.recoverySites (j, t))
    cases t with
    | data =>
      rw [Function.update_self]
      change v (none, j) + -correctionLeader C (raw j) j = d j
      exact (sub_eq_add_neg _ _).symm
    | replacement | work => rw [Function.update_of_ne (by simp)]; rfl
    | correction =>
      rw [Function.update_of_ne (by simp)]
      have hv := congrFun (PrivateReports.reported_terminal C q v reserve) (j, .correction)
      exact hv.symm.trans rfl
    | reject =>
      rw [Function.update_of_ne (by simp)]
      have hv := congrFun (PrivateReports.reported_terminal C q v reserve) (j, .reject)
      exact hv.symm.trans rfl
  · have hpres : schedulePerm ((CoordinateRecovery.recoverySchedule order).map
        (fun g => g.embed PrivateReports.recoverySites)) inStage s = inStage s := by
      apply schedule_preserves_site
      intro g hg hm
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hg
      rw [embed_ports] at hm
      obtain ⟨t, _, ht⟩ := Finset.mem_map.mp hm
      exact hs ⟨t, ht⟩
    rw [terminal, PrivateReports.reportAndUse, schedulePerm_append,
      PrivateReports.reportSchedule_prepared C q order ho hoa]
    change _ = out s
    rw [hpres]
    obtain ⟨j, t⟩ := s
    cases t with
    | inl t => rfl
    | inr t =>
      by_cases ht : t = 0
      · subst t
        exact False.elim (hs ⟨(j, .data), rfl⟩)
      · change (if t = 0 then v (none, j) else if t = 1 then reserve j else 0) = _
        simp only [ite_eq_right ht]
        change _ = (if t = 0 then d j else if t = 1 then reserve j else 0)
        rw [ite_eq_right ht]


/-- An input basis component with an incoming dit error and supplied copy targets. -/
def inputBasis {C : LinearCode (ZMod p) I} (e : Word I p)
    (c : C) (t : I → C) : Input I p :=
  wordBasis.symm ((c : Word I p) + e, fun j => (t j : Word I p))

private def delta (f : Cut I) (a b : ZMod p) (j : I) : Word I p :=
  Pi.single f.wire (reportShift f.post f.report f.wire a b j)

/-- Raw reports after extraction, indexed after recentering the uniform targets. -/
def observedReports (f : Cut I) (a b : ZMod p) (e : Word I p)
    {C : LinearCode (ZMod p) I} (t : I → C) : Raw I p :=
  fun j => (t j : Word I p) + e + delta f a b j

/-- The remaining dit shift on the corrected data coordinate. -/
def dataResidue (f : Cut I) (a b : ZMod p) : ZMod p :=
  a - reportShift f.post f.report f.wire a b f.wire

/-- Ideal private recovery on the shifted basis component leaves just the data residue. -/
theorem recovered_basis (f : Cut I) (a b : ZMod p)
    (hn : f.visits.Nodup) (hall : ∀ v, v ∈ f.visits) (α : Word I p)
    (hα : Function.Injective α) {k q : ℕ} (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I)
    (hq : 2 * q ≤ Fintype.card I - k) (e reserve : Word I p) (he : hammingNorm e + 1 ≤ q)
    (order : List I) (ho : order.Nodup) (hoa : ∀ j, j ∈ order) (c : reedSolomon α k)
    (t : I → reedSolomon α k) :
    terminal (reedSolomon α k) q order reserve
      (shiftedExtraction f a b (inputBasis e c (t - fun _ => c))) =
      PrivateReports.reported (reedSolomon α k) q
        (((c : Word I p) + Pi.single f.wire (dataResidue f a b), reserve),
          observedReports f a b e t) := by
  let v := shiftedExtraction f a b (inputBasis e c (t - fun _ => c))
  have hD (j : I) :
      v (none, j) = c.val j + e j + (Pi.single f.wire a : Word I p) j := by
    exact shiftAtCut_data f.through f.post f.report f.wire a b _ j
  have hraw (j : I) : (fun i => v (some j, i)) = observedReports f a b e t j := by
    funext i
    rw [show v (some j, i) = _ from shiftAtCut_raw f.through f.post f.report f.wire a b
      hn hall (inputBasis e c (t - fun _ => c)) j i]
    change (t j).val i - c.val i + (c.val i + e i) + delta f a b j i =
      (t j).val i + e i + delta f a b j i
    ring
  have hreport (j : I) :
      correctionLeader (reedSolomon α k) (fun i => v (some j, i)) = e + delta f a b j ∧
      hammingNorm (correctionLeader (reedSolomon α k) (fun i => v (some j, i))) ≤ q := by
    have h := shiftAtCut_report_leader f.through f.post f.report f.wire a b hn hall α hα
      hk hkm hq c.val e (fun j => (t j - c : reedSolomon α k).val) c.property
      (fun j => (t j - c : reedSolomon α k).property) he j
    exact ⟨h.1, h.2.1⟩
  rw [show terminal (reedSolomon α k) q order reserve v = _ from
    terminal_accept _ _ _ ho hoa _ _ (fun j => (hreport j).2)]
  congr 2
  · refine Prod.ext ?_ ?_
    · funext j
      change v (none, j) - correctionLeader (reedSolomon α k) (fun i => v (some j, i)) j = _
      rw [hD, (hreport j).1]
      change c.val j + e j + (Pi.single f.wire a : Word I p) j -
        (e j + delta f a b j j) =
        c.val j + (Pi.single f.wire (dataResidue f a b) : Word I p) j
      by_cases hj : j = f.wire
      · subst j
        simp only [Pi.single_eq_same, delta, dataResidue]
        ring
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
        unfold delta
        rw [Pi.single_eq_of_ne hj]
        ring
    · rfl
  · exact funext hraw

/-- The Weyl phase carried by the recentered retained raw word and fixed incoming offset. -/
noncomputable def environmentPhase (f : Cut I) (P : QuditPauli p (Site I I))
    (e : Word I p) {C : LinearCode (ZMod p) I} (t : I → C) : ℂ :=
  QuditPauli.phaseChar p P.phase *
    QuditPauli.phaseChar p (P.z (none, f.wire) * e f.wire +
      P.z (some f.report, f.wire) * ((t f.report).val f.wire + e f.wire))

private noncomputable def dataPhase (f : Cut I) (P : QuditPauli p (Site I I))
    (c : Word I p) : ℂ := QuditPauli.phaseChar p (P.z (none, f.wire) * c f.wire)

private theorem phase_factor (f : Cut I) (P : QuditPauli p (Site I I))
    (hP : P.support ⊆ f.ports) (hn : f.visits.Nodup)
    (e : Word I p) {C : LinearCode (ZMod p) I} (c : C) (t : I → C) :
    QuditPauli.phaseChar p P.phase * QuditPauli.phaseChar p
      (P.z ⬝ᵥ schedulePerm (extractionSchedule f.through) (inputBasis e c (t - fun _ => c))) =
      environmentPhase f P e t * dataPhase f P c := by
  let x := inputBasis e c (t - fun _ => c)
  rw [pauli_dot f P hP, extraction_data, extraction_raw]
  have hone : f.through.count (f.report, f.wire) = 1 :=
    List.count_eq_one_of_mem (List.nodup_append.mp hn).1 (by simp [Cut.through])
  rw [hone, Nat.cast_one, one_mul]
  have hval : x (some f.report, f.wire) + x (none, f.wire) =
      (t f.report).val f.wire + e f.wire := by
    change (t f.report).val f.wire - c.val f.wire + (c.val f.wire + e f.wire) = _
    ring
  rw [show inputBasis e c (t - fun _ => c) (some f.report, f.wire) +
      inputBasis e c (t - fun _ => c) (none, f.wire) = _ from hval]
  unfold environmentPhase dataPhase
  conv_rhs => rw [mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  change P.z (none, f.wire) * (c.val f.wire + e f.wire) +
    P.z (some f.report, f.wire) * ((t f.report).val f.wire + e f.wire) =
    (P.z (none, f.wire) * e f.wire +
      P.z (some f.report, f.wire) * ((t f.report).val f.wire + e f.wire)) +
      P.z (none, f.wire) * c.val f.wire
  ring


/-- The report and terminal circuit with its fresh workspace and
resident reserve. Its columns are indexed by the extraction output,
so the physical raw words pass directly into the private decoders. -/
noncomputable def reportOperator (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    (reserve : Word I p) : Matrix (Output I p) (Input I p) ℂ :=
  (eval ((PrivateReports.reportAndUse C q order).map addressed)).submatrix id
    (fun v => PrivateReports.prepared (payload v reserve))

private theorem reportOperator_entry (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    (reserve : Word I p) (x : Output I p) (y : Input I p) :
    reportOperator C q order reserve x y = if x = terminal C q order reserve y then 1 else 0 := by
  rw [reportOperator, eval_addressed]
  rfl

private theorem composed_weyl_entry (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    (reserve : Word I p) (f : Cut I) (P : QuditPauli p (Site I I))
    (hP : P.support ⊆ f.ports) (x : Input I p) (y : Output I p) :
    (reportOperator C q order reserve * afterFault f (QuditPauli.toMatrix P)) y x =
      if y = terminal C q order reserve
          (shiftedExtraction f (P.x (none, f.wire)) (P.x (some f.report, f.wire)) x) then
        QuditPauli.phaseChar p P.phase *
          QuditPauli.phaseChar p (P.z ⬝ᵥ schedulePerm (extractionSchedule f.through) x)
      else 0 := by
  classical
  simp only [Matrix.mul_apply, weyl_extraction_entry f P hP, reportOperator_entry, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split <;> simp_all

noncomputable local instance codeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

/-- The amplitude of each basis word of the supplied uniform copy targets. -/
noncomputable def targetAmplitude (C : LinearCode (ZMod p) I) : ℂ :=
  syndromeAmplitude C.toAddSubgroup ^ Fintype.card I

/-- The compiled recovery on a supplied uniform copy-target ket. The
reference is live and untouched, and each extraction fault is kept as
one linear operator on amplitudes. The reserve is supplied in a fixed
basis word. -/
noncomputable def faultMap {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I)
    (e reserve : Word I p) (f : Cut I) (ψ : R × C → ℂ) :
    Matrix (Input I p) (Input I p) ℂ →ₗ[ℂ] (R × Output I p → ℂ) where
  toFun A z := ∑ c : C, ∑ t : I → C,
    (reportOperator C q order reserve * afterFault f A) z.2 (inputBasis e c t) *
      (targetAmplitude C * ψ (z.1, c))
  map_add' A B := by
    funext z
    simp only [afterFault, Matrix.mul_add, Matrix.add_apply, add_mul,
      Finset.sum_add_distrib, Pi.add_apply]
  map_smul' a A := by
    funext z
    simp only [afterFault, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc, RingHom.id_apply]

/-- A fixed report contribution with a single-site output Weyl on the
data. The joint input coefficient retains the same reference label.
The report flags and work sites are those of the actual compiled output. -/
noncomputable def rawContribution {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (reserve : Word I p) (i : I) (ψ : R × C → ℂ) (raw : Raw I p) (a z : ZMod p) :
    R × Output I p → ℂ :=
  fun y => ∑ c : C,
    if y.2 = PrivateReports.reported C q (((c.val + Pi.single i a), reserve), raw) then
      QuditPauli.phaseChar p (z * c.val i) * ψ (y.1, c)
    else 0

/-- The span of fixed raw branches, each with one-site data error.
Keeping these as joint amplitudes retains interference between
different local fault terms. -/
noncomputable def rawWeylSpan {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (reserve : Word I p) (i : I) (ψ : R × C → ℂ) :
    Submodule ℂ (R × Output I p → ℂ) :=
  Submodule.span ℂ (Set.range fun a : Raw I p × ZMod p × ZMod p =>
    rawContribution C q reserve i ψ a.1 a.2.1 a.2.2)

private def translateTargets {C : LinearCode (ZMod p) I} (c : C) : (I → C) ≃ (I → C) where
  toFun t := t - fun _ => c
  invFun t := t + fun _ => c
  left_inv t := sub_add_cancel t _
  right_inv t := add_sub_cancel_right t _

/-- The actual post-gate Weyl term, factored by retained report. Its
report-side phase is in the environment coefficient, while its
data-side phase is a single-site action on the input amplitude. -/
theorem weyl_recovered {R : Type} (f : Cut I) (P : QuditPauli p (Site I I))
    (hP : P.support ⊆ f.ports) (hn : f.visits.Nodup) (hall : ∀ v, v ∈ f.visits)
    (α : Word I p) (hα : Function.Injective α) {k q : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I) (hq : 2 * q ≤ Fintype.card I - k)
    (e reserve : Word I p) (he : hammingNorm e + 1 ≤ q)
    (order : List I) (ho : order.Nodup) (hoa : ∀ j, j ∈ order)
    (ψ : R × reedSolomon α k → ℂ) :
    let C := reedSolomon α k
    let a := P.x (none, f.wire)
    let b := P.x (some f.report, f.wire)
    faultMap C q order e reserve f ψ (QuditPauli.toMatrix P) =
      ∑ t : I → C, (targetAmplitude C * environmentPhase f P e t) •
        rawContribution C q reserve f.wire ψ (observedReports f a b e t)
          (dataResidue f a b) (P.z (none, f.wire)) := by
  classical
  let C := reedSolomon α k
  let a := P.x (none, f.wire)
  let b := P.x (some f.report, f.wire)
  funext y
  change (∑ c : C, ∑ t : I → C,
      (reportOperator C q order reserve * afterFault f (QuditPauli.toMatrix P))
        y.2 (inputBasis e c t) * (targetAmplitude C * ψ (y.1, c))) = _
  have ht : ∀ c : C, (∑ t : I → C,
      (reportOperator C q order reserve * afterFault f (QuditPauli.toMatrix P))
        y.2 (inputBasis e c t) * (targetAmplitude C * ψ (y.1, c))) =
      ∑ t : I → C, (reportOperator C q order reserve * afterFault f (QuditPauli.toMatrix P))
        y.2 (inputBasis e c (t - fun _ => c)) * (targetAmplitude C * ψ (y.1, c)) := by
    intro c
    exact ((translateTargets c).sum_comp (fun t =>
      (reportOperator C q order reserve * afterFault f (QuditPauli.toMatrix P))
        y.2 (inputBasis e c t) * (targetAmplitude C * ψ (y.1, c)))).symm
  simp_rw [ht]
  rw [Finset.sum_comm]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rawContribution, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro c _
  rw [composed_weyl_entry C q order reserve f P hP,
    recovered_basis f a b hn hall α hα hk hkm hq e reserve he order ho hoa c t,
    phase_factor f P hP hn e c t]
  split_ifs <;> simp only [dataPhase, C] <;> ring


/-- The finite supported Weyl span for this physical fault location. -/
theorem local_weyl_span (f : Cut I) :
    Submodule.span ℂ ((fun P : QuditPauli p (Site I I) => QuditPauli.toMatrix P) ''
      {P | P.support ⊆ f.ports}) =
      (ManyBody.supportedOperators (fun _ : Site I I => ZMod p) f.ports).toSubalgebra.toSubmodule :=
  GenPauli.span_toMatrix_support_subset (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p) f.ports

/-- Converting a gate replacement into a post-gate disturbance does
not introduce a new physical location. -/
theorem afterFault_of_replacement (f : Cut I) (F : Matrix (Input I p) (Input I p) ℂ) :
    let g := addressed (extractionGate (p := p) (f.report, f.wire))
    afterFault f (F * g.opᴴ) =
      eval (addressedExtraction f.post) * F * eval (addressedExtraction f.pre) := by
  let g := addressed (extractionGate (p := p) (f.report, f.wire))
  have hprefix : addressedExtraction (p := p) f.through =
      addressedExtraction f.pre ++ [g] := by
    simp only [addressedExtraction, extractionSchedule, Cut.through, List.map_append,
      List.map_cons, List.map_nil, g]
  change afterFault f (F * g.opᴴ) = _
  rw [afterFault, hprefix, eval_append, eval, eval, Matrix.one_mul]
  have hg : g.opᴴ * g.op = 1 := Matrix.mem_unitaryGroup_iff'.mp g.unitary
  calc
    _ = eval (addressedExtraction f.post) *
        (F * ((g.opᴴ * g.op) * eval (addressedExtraction f.pre))) := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [hg, Matrix.one_mul, Matrix.mul_assoc]

/-- Phase-free Weyl labels supported on the original two gate ports. -/
abbrev PortLabel (f : Cut I) (p : ℕ) :=
  {v : Symp (Site I I) (ZMod p) // Symp.support v ⊆ f.ports}

/-- The phase-free basis elements of the two-port operator space. -/
noncomputable def portWeyl (f : Cut I) (v : PortLabel f p) :
    Matrix (Input I p) (Input I p) ℂ :=
  QuditPauli.toMatrix (GenPauli.ofSymp v.val)

theorem portWeyl_independent (f : Cut I) : LinearIndependent ℂ (portWeyl (p := p) f) :=
  (GenPauli.linearIndependent_toMatrix_ofSymp (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p)).comp Subtype.val Subtype.val_injective

theorem portWeyl_span (f : Cut I) :
    Submodule.span ℂ (Set.range (portWeyl (p := p) f)) =
      (ManyBody.supportedOperators (fun _ : Site I I => ZMod p)
        f.ports).toSubalgebra.toSubmodule := by
  rw [← local_weyl_span]
  apply le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨v, rfl⟩
    exact Submodule.subset_span ⟨GenPauli.ofSymp v.val,
      by simpa [GenPauli.support_def] using v.property, rfl⟩
  · rintro _ ⟨P, hp, rfl⟩
    have hphase : QuditPauli.toMatrix P =
        QuditPauli.phaseChar p P.phase • portWeyl f ⟨P.toSymp, hp⟩ := by
      conv_lhs => rw [GenPauli.eq_scalar_mul_ofSymp P]
      rw [map_mul, QuditPauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]
      rfl
    change QuditPauli.toMatrix P ∈ _
    rw [hphase]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨P.toSymp, hp⟩, rfl⟩)

open scoped Classical in
/-- Finite expansion of a supported physical fault in its phase-free
Weyl basis. -/
theorem portWeyl_expansion (f : Cut I) (A : Matrix (Input I p) (Input I p) ℂ)
    (hA : A ∈ ManyBody.supportedOperators (fun _ : Site I I => ZMod p) f.ports) :
    ∃ coeff : PortLabel f p → ℂ, A = ∑ v, coeff v • portWeyl f v := by
  have h : A ∈ Submodule.span ℂ (Set.range (portWeyl (p := p) f)) := by
    rw [portWeyl_span]
    exact hA
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  exact ⟨c, hc.symm⟩

private theorem weyl_mem_rawWeylSpan {R : Type} (f : Cut I) (P : QuditPauli p (Site I I))
    (hP : P.support ⊆ f.ports) (hn : f.visits.Nodup) (hall : ∀ v, v ∈ f.visits)
    (α : Word I p) (hα : Function.Injective α) {k q : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I) (hq : 2 * q ≤ Fintype.card I - k)
    (e reserve : Word I p) (he : hammingNorm e + 1 ≤ q)
    (order : List I) (ho : order.Nodup) (hoa : ∀ j, j ∈ order)
    (ψ : R × reedSolomon α k → ℂ) :
    faultMap (reedSolomon α k) q order e reserve f ψ (QuditPauli.toMatrix P) ∈
      rawWeylSpan (reedSolomon α k) q reserve f.wire ψ := by
  rw [weyl_recovered f P hP hn hall α hα hk hkm hq e reserve he order ho hoa ψ]
  apply Submodule.sum_mem
  intro t _
  apply Submodule.smul_mem
  let a := P.x (none, f.wire)
  let b := P.x (some f.report, f.wire)
  exact Submodule.subset_span
    ⟨(observedReports f a b e t, dataResidue f a b, P.z (none, f.wire)), rfl⟩

/-- One arbitrary local replacement of a copy SUM produces a joint
ket in the single-data-site Weyl span after the actual private
recovery. No normalization or removal of cross terms is used. -/
theorem local_replacement_recovered {R : Type} (f : Cut I)
    (F : Matrix (Input I p) (Input I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Site I I => ZMod p) f.ports)
    (hn : f.visits.Nodup) (hall : ∀ v, v ∈ f.visits)
    (α : Word I p) (hα : Function.Injective α) {k q : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I) (hq : 2 * q ≤ Fintype.card I - k)
    (e reserve : Word I p) (he : hammingNorm e + 1 ≤ q)
    (order : List I) (ho : order.Nodup) (hoa : ∀ j, j ∈ order)
    (ψ : R × reedSolomon α k → ℂ) :
    let C := reedSolomon α k
    let g := addressed (extractionGate (p := p) (f.report, f.wire))
    faultMap C q order e reserve f ψ (F * g.opᴴ) ∈ rawWeylSpan C q reserve f.wire ψ := by
  classical
  let g := addressed (extractionGate (p := p) (f.report, f.wire))
  have hg : g.op ∈ ManyBody.supportedOperators (fun _ : Site I I => ZMod p) f.ports := by
    rw [← gate_ports (p := p) f]
    exact g.supported
  obtain ⟨coeff, hexp⟩ := portWeyl_expansion f (F * g.opᴴ) (mul_mem hF (star_mem hg))
  change faultMap _ _ _ _ _ _ _ (F * g.opᴴ) ∈ _
  rw [hexp, map_sum]
  apply Submodule.sum_mem
  intro v _
  rw [map_smul]
  apply Submodule.smul_mem
  exact weyl_mem_rawWeylSpan f (GenPauli.ofSymp v.val)
    (by simpa [GenPauli.support_def] using v.property) hn hall α hα hk hkm hq e reserve he
    order ho hoa ψ


/-- Select one physically recorded raw word, leaving its branch
unnormalized and every other live register present. -/
noncomputable def selectRaw {R : Type} (raw : Raw I p) :
    (R × Output I p → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) where
  toFun ψ y := if PrivateReports.readRaw y.2 = raw then ψ y else 0
  map_add' ψ φ := by
    funext y
    by_cases h : PrivateReports.readRaw y.2 = raw <;> simp [h]
  map_smul' c ψ := by
    funext y
    by_cases h : PrivateReports.readRaw y.2 = raw <;> simp [h]

/-- A contribution lies wholly in its labeled raw branch. -/
theorem selectRaw_contribution {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (reserve : Word I p) (i : I) (ψ : R × C → ℂ) (raw tag : Raw I p) (a z : ZMod p) :
    selectRaw raw (rawContribution C q reserve i ψ tag a z) =
      if tag = raw then rawContribution C q reserve i ψ tag a z else 0 := by
  funext y
  have hzero (h : PrivateReports.readRaw y.2 ≠ tag) :
      rawContribution C q reserve i ψ tag a z y = 0 := by
    unfold rawContribution
    apply Finset.sum_eq_zero
    intro c _
    apply ite_eq_right
    intro heq
    apply h
    rw [heq]
    rfl
  by_cases ht : tag = raw
  · subst tag
    by_cases h : PrivateReports.readRaw y.2 = raw
    · simp [selectRaw, h]
    · simp [selectRaw, h, hzero h]
  · by_cases h : PrivateReports.readRaw y.2 = raw
    · have hne : PrivateReports.readRaw y.2 ≠ tag := fun he => ht (he.symm.trans h)
      simp [selectRaw, h, ht, hzero hne]
    · simp [selectRaw, h, ht]

/-- Selecting a fixed raw record restricts the joint error span to the
single-site Weyl translates of that same record. Other branches do
not contribute to the selected ket. -/
theorem selectRaw_recovered {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (reserve : Word I p) (i : I) (ψ : R × C → ℂ) (raw : Raw I p)
    (w : R × Output I p → ℂ) (hw : w ∈ rawWeylSpan C q reserve i ψ) :
    selectRaw raw w ∈ Submodule.span ℂ (Set.range fun a : ZMod p × ZMod p =>
      rawContribution C q reserve i ψ raw a.1 a.2) := by
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨tag, a, z⟩, rfl⟩ := hy
    change selectRaw raw (rawContribution C q reserve i ψ tag a z) ∈ _
    rw [selectRaw_contribution]
    by_cases h : tag = raw
    · subst tag
      rw [ite_eq_left rfl]
      exact Submodule.subset_span ⟨(a, z), rfl⟩
    · rw [ite_eq_right h]
      exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- Fixed-record containment for a physical replacement of one copy SUM.
The retained ket includes the data, reference, raw words, and private sites. -/
theorem replacement_raw_recovered {R : Type} (f : Cut I)
    (F : Matrix (Input I p) (Input I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Site I I => ZMod p) f.ports)
    (hn : f.visits.Nodup) (hall : ∀ v, v ∈ f.visits)
    (α : Word I p) (hα : Function.Injective α) {k q : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I) (hq : 2 * q ≤ Fintype.card I - k)
    (e reserve : Word I p) (he : hammingNorm e + 1 ≤ q)
    (order : List I) (ho : order.Nodup) (hoa : ∀ j, j ∈ order)
    (ψ : R × reedSolomon α k → ℂ) (raw : Raw I p) :
    let C := reedSolomon α k
    let g := addressed (extractionGate (p := p) (f.report, f.wire))
    selectRaw raw (faultMap C q order e reserve f ψ (F * g.opᴴ)) ∈
      Submodule.span ℂ (Set.range fun a : ZMod p × ZMod p =>
        rawContribution C q reserve f.wire ψ raw a.1 a.2) :=
  selectRaw_recovered _ q reserve f.wire ψ raw _
    (local_replacement_recovered f F hF hn hall α hα hk hkm hq e reserve he order ho hoa ψ)

end FTQCLean.AharonovBenOr.JointExtractionFault
