/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.TailFaults
import FTQCLean.Circuit.AddressedFaultBudget

/-!
# Fault sets in the syndrome extraction

Histories of replaced SUM gates, the columns that remain correctable, and simultaneous faults in the
extraction and the tail.
-/

/-! ## Physical histories of copy-SUM replacements -/

section

open Matrix
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open AddressedFaultSupport FeedbackGate RepeatedExtraction RecoveryFaultLocations
open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Record" => JointExtractionFault.Raw I p
local notation "Wire" => RepeatedExtraction.Site I I
local notation "CopyGate" => Gate (fun _ : Wire => ZMod p)

noncomputable local instance codeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

/-- All data and report wires over a set of data coordinates. -/
def columns (D : Finset I) : Finset (RepeatedExtraction.Site I I) :=
  Finset.univ.filter fun s => s.2 ∈ D

@[simp] theorem mem_columns (D : Finset I) (s : RepeatedExtraction.Site I I) :
    s ∈ columns D ↔ s.2 ∈ D := by simp [columns]

/-- An addressed history on the actual complete extraction schedule. -/
structure ExtractionHistory (s : Schedule I) (p : ℕ) [Fact p.Prime] where
  steps : List (Step (fun _ : RepeatedExtraction.Site I I => ZMod p))
  schedule_eq : steps.map Step.gate = addressedExtraction s.visits

/-- Count each distinct data coordinate of an original fault once,
including when several of its couplings were replaced. -/
def ExtractionHistory.coordinates {s : Schedule I} (H : ExtractionHistory s p) : Finset I :=
  (faultPorts H.steps).image Prod.snd

theorem extraction_columns_closed (D : Finset I) (visits : List (I × I)) (g : CopyGate)
    (hg : g ∈ addressedExtraction visits) :
    Disjoint (columns D) g.ports ∨ g.ports ⊆ columns D := by
  obtain ⟨v, _, rfl⟩ : ∃ v ∈ visits, addressed (extractionGate v) = g := by
    rw [addressedExtraction, extractionSchedule, List.map_map] at hg
    exact List.mem_map.mp hg
  have hcoord (w : Wire) (hw : w ∈ (addressed (extractionGate (p := p) v)).ports) :
      w.2 = v.2 := by
    change w ∈ {(none, v.2), (some v.1, v.2)} at hw
    rcases Finset.mem_insert.mp hw with h | h
    · exact congrArg Prod.snd h
    · exact congrArg Prod.snd (Finset.mem_singleton.mp h)
  by_cases h : v.2 ∈ D
  · exact Or.inr fun w hw => (mem_columns _ _).mpr (hcoord _ hw ▸ h)
  · exact Or.inl (Finset.disjoint_left.mpr fun w hw hw' =>
      h (hcoord _ hw' ▸ (mem_columns _ _).mp hw))

/-- One exact output factor for all copy-SUM replacements. The ideal
suffix can spread a fault across the report banks in its own column. -/
theorem ExtractionHistory.factor {s : Schedule I} (H : ExtractionHistory s p) :
    ∃ E ∈ ManyBody.supportedOperators (fun _ : Wire => ZMod p) (columns H.coordinates),
      evalHistory H.steps = E * eval (addressedExtraction s.visits) := by
  obtain ⟨E, hE, hEq⟩ := evalHistory_factor H.steps
  have hf : faultPorts H.steps ⊆ columns H.coordinates :=
    fun w hw => (mem_columns _ _).mpr (Finset.mem_image_of_mem _ hw)
  have hc (g : CopyGate) (hg : g ∈ H.steps.map Step.gate) :
      Disjoint (columns H.coordinates) g.ports ∨ g.ports ⊆ columns H.coordinates :=
    extraction_columns_closed _ _ _ (H.schedule_eq ▸ hg)
  exact ⟨E, ManyBody.supportedOperators_mono (historyForward_subset_of_closed _ hf hc) hE,
    by rwa [H.schedule_eq] at hEq⟩

/-- Attach the resident reserve and clean workspace after extraction.
The input to this map already contains each actual raw wire. -/
def attachTail (b : W) (v : Input I p) : Output I p :=
  PrivateReports.prepared (((wordBasis v).1, b), (wordBasis v).2)

/-- Physical evaluation across the extraction-to-tail boundary. `A` is
the extraction operator and `T` the compiled tail operator. Supplied
uniform targets and the basis reserve are retained in the amplitudes. -/
noncomputable def runHalf {R : Type} (C : LinearCode (ZMod p) I) (e b : W)
    (ψ : R × C → ℂ) (A : Matrix (Input I p) (Input I p) ℂ)
    (T : Matrix (Output I p) (Output I p) ℂ) : R × Output I p → ℂ :=
  fun y => ∑ c : C, ∑ t : I → C,
    (T.submatrix id (attachTail b) * A) y.2 (inputBasis e c t) *
      (targetAmplitude C * ψ (y.1, c))

/-- Linearity in the entire extraction operator. -/
noncomputable def runHalfLinear {R : Type} (C : LinearCode (ZMod p) I) (e b : W)
    (ψ : R × C → ℂ) (T : Matrix (Output I p) (Output I p) ℂ) :
    Matrix (Input I p) (Input I p) ℂ →ₗ[ℂ] (R × Output I p → ℂ) where
  toFun A := runHalf C e b ψ A T
  map_add' A B := by
    funext y
    simp only [runHalf, Matrix.mul_add, Matrix.add_apply, add_mul, Pi.add_apply,
      Finset.sum_add_distrib]
  map_smul' t A := by
    funext y
    simp only [runHalf, Matrix.mul_smul, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc]

@[simp] theorem runHalfLinear_apply {R : Type} (C : LinearCode (ZMod p) I) (e b : W)
    (ψ : R × C → ℂ) (T : Matrix (Output I p) (Output I p) ℂ)
    (A : Matrix (Input I p) (Input I p) ℂ) :
    runHalfLinear C e b ψ T A = runHalf C e b ψ A T := rfl

/-- Moving a tail factor to its output keeps the same input and
spectator amplitudes. -/
theorem runHalf_tail_mul {R : Type} (C : LinearCode (ZMod p) I) (e b : W)
    (ψ : R × C → ℂ) (A : Matrix (Input I p) (Input I p) ℂ)
    (E T : Matrix (Output I p) (Output I p) ℂ) :
    runHalf C e b ψ A (E * T) = outputAction E (runHalf C e b ψ A T) := by
  classical
  have hsub : (E * T).submatrix id (attachTail b) = E * T.submatrix id (attachTail b) := rfl
  funext ⟨r, y⟩
  let U := T.submatrix id (attachTail b) * A
  let k (c : C) := targetAmplitude C * ψ (r, c)
  change (∑ c : C, ∑ t : I → C,
      ((E * T).submatrix id (attachTail b) * A) y (inputBasis e c t) * k c) =
    ∑ x, E y x * ∑ c : C, ∑ t : I → C, U x (inputBasis e c t) * k c
  rw [hsub, Matrix.mul_assoc]
  change (∑ c : C, ∑ t : I → C, (E * U) y (inputBasis e c t) * k c) =
    ∑ x, E y x * ∑ c : C, ∑ t : I → C, U x (inputBasis e c t) * k c
  have hm (v : Input I p) : (E * U) y v = ∑ x, E y x * U x v := by rw [Matrix.mul_apply]
  simp only [hm, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have h (c : C) :
      (∑ t : I → C, ∑ x : Output I p,
        E y x * (U x (inputBasis e c t) * k c)) =
      ∑ x : Output I p, ∑ t : I → C, E y x * (U x (inputBasis e c t) * k c) := Finset.sum_comm
  simp_rw [h]
  exact Finset.sum_comm

end FTQCLean.AharonovBenOr.RecoveryFaultSets

end

section

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

/-!
## Correctable columns through a faulty extraction

Recenter every uniform target by the data codeword. The report-side
Weyl phase is then a coefficient of its retained raw branch. A report
can be shifted anywhere in a charged column set. Its leader uses the
exact distinct-coordinate budget in that set.
-/

section

open AddressedFaultSupport FeedbackGate RepeatedExtraction RecoveryFaultLocations
open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Record" => JointExtractionFault.Raw I p
local notation "Wire" => RepeatedExtraction.Site I I
local notation "Pauli" => QuditPauli p Wire

noncomputable local instance columnCodeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

/-- Data component of an extraction word. -/
def dataWord (v : Input I p) : W := fun i => v (none, i)

/-- One report component of an extraction word. -/
def reportWord (v : Input I p) (j : I) : W := fun i => v (some j, i)

/-- Recentered raw report after the output Weyl. -/
def columnRaw {C : LinearCode (ZMod p) I} (P : Pauli) (e : W) (t : I → C) : Record :=
  fun j => (t j).val + e + reportWord P.x j

/-- Each lane subtracts the leader of its own report. -/
def columnResidue (P : Pauli) : W := fun i => dataWord P.x i - reportWord P.x i i

private theorem labels_off_columns {D : Finset I} {P : Pauli} (hp : P.support ⊆ columns D)
    (tag : Option I) (i : I) (hi : i ∉ D) : P.x (tag, i) = 0 ∧ P.z (tag, i) = 0 := by
  have hn : (tag, i) ∉ P.support := fun hs => hi ((mem_columns _ _).mp (hp hs))
  simpa only [GenPauli.mem_support, not_or, not_not] using hn

theorem columnResidue_support {D : Finset I} {P : Pauli} (hp : P.support ⊆ columns D) :
    wordSupport (columnResidue P) ⊆ D := by
  intro i hi
  by_contra hn
  have ha := (labels_off_columns hp none i hn).1
  have hb := (labels_off_columns hp (some i) i hn).1
  exact ((mem_wordSupport _ _).mp hi) (by simp only [columnResidue, dataWord, reportWord,
    ha, hb, sub_zero])

theorem reportShift_support {D : Finset I} {P : Pauli} (hp : P.support ⊆ columns D) (j : I) :
    wordSupport (reportWord P.x j) ⊆ D := by
  intro i hi
  by_contra hn
  exact ((mem_wordSupport _ _).mp hi) (labels_off_columns hp (some j) i hn).1

theorem dataPhase_support {D : Finset I} {P : Pauli} (hp : P.support ⊆ columns D) :
    wordSupport (dataWord P.z) ⊆ D := by
  intro i hi
  by_contra hn
  exact ((mem_wordSupport _ _).mp hi) (labels_off_columns hp none i hn).2

/-- The ideal extraction output after translation of every uniform target
by the negative data codeword. -/
def recentered {C : LinearCode (ZMod p) I} (c : C) (e : W) (t : I → C) : Input I p :=
  wordBasis.symm (c.val + e, fun j => (t j).val + e)

omit [Fintype I] in
theorem recentered_eq {C : LinearCode (ZMod p) I} (s : Schedule I) (c : C) (e : W)
    (t : I → C) :
    schedulePerm (extractionSchedule s.visits) (inputBasis e c (t - fun _ => c)) =
      recentered c e t := by
  apply wordBasis.injective
  rw [extraction_complete s.visits s.visits_nodup s.all_visits, recentered, Equiv.apply_symm_apply]
  apply Prod.ext
  · rfl
  · funext j
    change ((t j).val - c.val) + (c.val + e) = (t j).val + e
    abel

/-- Accept each report by its own radius. A union bound across
copies is sufficient but not necessary for this basis routing. -/
theorem recoveredColumns_basis_of_reportBudget
    (C : LinearCode (ZMod p) I) (q : ℕ) (s : Schedule I)
    (P : Pauli) (e b : W) (hr : ∀ j, hammingNorm (reportWord P.x j + e) ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (c : C) (t : I → C) :
    terminal C q s.order b (recentered c e t + P.x) =
      PrivateReports.reported C q ((c.val + columnResidue P, b), columnRaw P e t) := by
  let v := recentered c e t + P.x
  have hl (j : I) : correctionLeader C (reportWord v j) = reportWord P.x j + e := by
    have hdist : ((2 * hammingNorm (reportWord P.x j + e) + 1 : ℕ) : ℕ∞) ≤
        ((2 * q + 1 : ℕ) : ℕ∞) := by
      have hj := hr j
      exact_mod_cast (show 2 * hammingNorm (reportWord P.x j + e) + 1 ≤ 2 * q + 1 by omega)
    apply correctionLeader_eq_error C _ _ _ (hdist.trans hd)
    change (t j).val + e + reportWord P.x j - (reportWord P.x j + e) ∈ C
    rw [show (t j).val + e + reportWord P.x j - (reportWord P.x j + e) = (t j).val by abel]
    exact (t j).property
  have ha (j : I) : hammingNorm (correctionLeader C (reportWord v j)) ≤ q := by
    rw [hl]
    exact hr j
  change terminal C q s.order b v = _
  rw [terminal_accept C q s.order s.order_nodup s.all_lanes v b ha]
  congr 2
  apply Prod.ext
  · funext i
    change v (none, i) - correctionLeader C (reportWord v i) i =
      c.val i + columnResidue P i
    rw [hl]
    change c.val i + e i + dataWord P.x i - (reportWord P.x i i + e i) =
      c.val i + (dataWord P.x i - reportWord P.x i i)
    ring
  · rfl

theorem recoveredColumns_basis (C : LinearCode (ZMod p) I) (q : ℕ) (s : Schedule I)
    (D : Finset I) (P : Pauli) (hp : P.support ⊆ columns D)
    (e b : W) (he : phaseBudget D e ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (c : C) (t : I → C) :
    terminal C q s.order b (recentered c e t + P.x) =
      PrivateReports.reported C q ((c.val + columnResidue P, b), columnRaw P e t) :=
  recoveredColumns_basis_of_reportBudget C q s P e b
    (fun j => (hammingNorm_add_le_phaseBudget D e _ (reportShift_support hp j)).trans he)
    hd c t

private def dataOnly (x : W) : Input I p := wordBasis.symm (x, 0)

omit [DecidableEq I] in
private theorem dotProduct_dataOnly (w : Input I p) (x : W) :
    w ⬝ᵥ dataOnly x = dataWord w ⬝ᵥ x := by
  classical
  have h₁ (j : I) (i : I) : dataOnly x (some j, i) = 0 := rfl
  have h₀ (i : I) : dataOnly x (none, i) = x i := rfl
  simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_option, h₀, h₁,
    mul_zero, Finset.sum_const_zero, add_zero, dataWord]

/-- The exact scalar of the spectator factor. The raw target words
`t` have already been recentered. -/
noncomputable def columnSpectatorPhase {C : LinearCode (ZMod p) I}
    (P : Pauli) (e : W) (t : I → C) : ℂ :=
  QuditPauli.phaseChar p P.phase *
    QuditPauli.phaseChar p (P.z ⬝ᵥ wordBasis.symm (e, fun j => (t j).val + e))

omit [DecidableEq I] in
theorem column_phase_factor {C : LinearCode (ZMod p) I} (P : Pauli) (c : C) (e : W) (t : I → C) :
    QuditPauli.phaseChar p P.phase * QuditPauli.phaseChar p (P.z ⬝ᵥ recentered c e t) =
      columnSpectatorPhase P e t * QuditPauli.phaseChar p (dataWord P.z ⬝ᵥ c.val) := by
  have h : recentered c e t = wordBasis.symm (e, fun j => (t j).val + e) + dataOnly c.val := by
    funext ⟨tag, i⟩
    cases tag with
    | none => exact add_comm _ _
    | some j => exact (add_zero _).symm
  rw [h, dotProduct_add, dotProduct_dataOnly, AddChar.map_add_eq_mul, columnSpectatorPhase,
    mul_assoc]

private theorem mulPerm_apply (f : Equiv.Perm (Input I p))
    (M : Matrix (Output I p) (Input I p) ℂ) (y : Output I p) (x : Input I p) :
    (M * Qudit.permMatrix f) y x = M y (f x) := by
  simp only [Matrix.mul_apply, Qudit.permMatrix_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem extractionWeyl_entry (C : LinearCode (ZMod p) I) (q : ℕ) (s : Schedule I)
    (P : Pauli) (b : W) (x : Input I p) (y : Output I p) :
    let v := schedulePerm (extractionSchedule s.visits) x
    ((eval (tailGates C q s.order)).submatrix id (attachTail b) *
      (QuditPauli.toMatrix P * eval (addressedExtraction (p := p) s.visits)) :
      Matrix (Output I p) (Input I p) ℂ) y x =
      if y = terminal C q s.order b (v + P.x) then
        QuditPauli.phaseChar p P.phase * QuditPauli.phaseChar p (P.z ⬝ᵥ v) else 0 := by
  classical
  intro v
  rw [← Matrix.mul_assoc, addressedExtraction, eval_addressed, mulPerm_apply]
  change (∑ w, (eval (tailGates C q s.order)).submatrix id (attachTail b) y w *
    QuditPauli.toMatrix P w v) = _
  simp only [QuditPauli.toMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.submatrix_apply, id_eq, tailGates]
  rw [eval_addressed, Qudit.permMatrix_apply]
  change (if y = terminal C q s.order b (v + P.x) then 1 else 0) * _ = _
  split_ifs <;> simp only [one_mul, zero_mul]

/-- The exact extraction Weyl contribution through the complete
compiled ideal tail. A recentered target tuple determines the raw
record and the entire spectator phase. -/
theorem runHalf_extractionWeyl_of_reportBudget {R : Type}
    (C : LinearCode (ZMod p) I) (q : ℕ) (s : Schedule I)
    (P : Pauli) (e b : W) (hr : ∀ j, hammingNorm (reportWord P.x j + e) ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) :
    runHalf C e b ψ (QuditPauli.toMatrix P * eval (addressedExtraction s.visits))
      (eval (tailGates C q s.order)) =
    ∑ t : I → C, (targetAmplitude C * columnSpectatorPhase P e t) •
      atRaw C q b (columnRaw P e t)
        (dataWeyl (columnResidue P) (dataWord P.z) (extendCode C ψ)) := by
  classical
  let M : Matrix (Output I p) (Input I p) ℂ :=
    (eval (tailGates C q s.order)).submatrix id (attachTail b) *
      (QuditPauli.toMatrix P * eval (addressedExtraction (p := p) s.visits))
  funext y
  change (∑ c : C, ∑ t : I → C,
      M y.2 (inputBasis e c t) * (targetAmplitude C * ψ (y.1, c))) = _
  have ht (c : C) :
      (∑ t : I → C, M y.2 (inputBasis e c t) * (targetAmplitude C * ψ (y.1, c))) =
      ∑ t : I → C, M y.2 (inputBasis e c (t - fun _ => c)) *
        (targetAmplitude C * ψ (y.1, c)) := by
    let E := Equiv.addRight (-(fun _ : I => c))
    have h := Equiv.sum_comp E
      (fun t => M y.2 (inputBasis e c t) * (targetAmplitude C * ψ (y.1, c)))
    simpa only [show ∀ t : I → C, E t = t - (fun _ => c) from
      fun _ => (sub_eq_add_neg _ _).symm] using h.symm
  simp_rw [ht]
  rw [Finset.sum_comm]
  simp_rw [← atRaw_weyl_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro c _
  rw [show M y.2 (inputBasis e c (t - fun _ => c)) = _ from
    extractionWeyl_entry C q s P b _ _]
  rw [recentered_eq s c e t, recoveredColumns_basis_of_reportBudget C q s P e b hr hd c t,
    column_phase_factor P c e t]
  split_ifs <;> ring

/-- The shared coordinate budget implies the exact per-copy
formula without requiring callers to provide individual radii. -/
theorem runHalf_extractionWeyl {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ) (s : Schedule I)
    (D : Finset I) (P : Pauli) (hp : P.support ⊆ columns D)
    (e b : W) (he : phaseBudget D e ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) :
    runHalf C e b ψ (QuditPauli.toMatrix P * eval (addressedExtraction s.visits))
      (eval (tailGates C q s.order)) =
    ∑ t : I → C, (targetAmplitude C * columnSpectatorPhase P e t) •
      atRaw C q b (columnRaw P e t)
        (dataWeyl (columnResidue P) (dataWord P.z) (extendCode C ψ)) :=
  runHalf_extractionWeyl_of_reportBudget C q s P e b
    (fun j => (hammingNorm_add_le_phaseBudget D e _ (reportShift_support hp j)).trans he)
    hd ψ

private theorem runHalf_columnWeyl_mem {R : Type} (C : LinearCode (ZMod p) I)
    (q : ℕ) (s : Schedule I) (D : Finset I) (P : Pauli) (hp : P.support ⊆ columns D)
    (e b : W) (he : phaseBudget D e ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) :
    runHalf C e b ψ (QuditPauli.toMatrix P * eval (addressedExtraction s.visits))
      (eval (tailGates C q s.order)) ∈ weylSetSpan D (extendCode C ψ) := by
  rw [runHalf_extractionWeyl C q s D P hp e b he hd ψ]
  apply Submodule.sum_mem
  intro t _
  refine Submodule.smul_mem (weylSetSpan D (extendCode C ψ)) _ ?_
  rw [atRaw_dataSpectator]
  exact dataSpectator_weyl_mem D (extendCode C ψ) _ _
    (columnResidue_support hp) (dataPhase_support hp) _

/-- All column-supported extraction operators, including coherent
linear combinations of Weyls, preserve the coordinate-set bound
through the actual ideal reports and terminal gates. -/
theorem runHalf_columnFactor {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ) (s : Schedule I)
    (D : Finset I) (E : Matrix (Input I p) (Input I p) ℂ)
    (hE : E ∈ ManyBody.supportedOperators (fun _ : Wire => ZMod p) (columns D))
    (e b : W) (he : phaseBudget D e ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) :
    runHalf C e b ψ (E * eval (addressedExtraction s.visits)) (eval (tailGates C q s.order)) ∈
      weylSetSpan D (extendCode C ψ) := by
  classical
  let L : Matrix (Input I p) (Input I p) ℂ →ₗ[ℂ] (R × Output I p → ℂ) :=
    (runHalfLinear C e b ψ (eval (tailGates C q s.order))).comp
      (LinearMap.mulRight ℂ (eval (addressedExtraction (p := p) s.visits)))
  have hspan := GenPauli.span_toMatrix_support_subset (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p) (columns D)
  have hmem : E ∈ Submodule.span ℂ ((fun P : Pauli => QuditPauli.toMatrix P) ''
      {P | P.support ⊆ columns D}) := by
    rw [hspan]
    exact hE
  change E ∈ (weylSetSpan D (extendCode C ψ)).comap L
  refine (Submodule.span_le.mpr ?_) hmem
  rintro _ ⟨P, hP, rfl⟩
  change QuditPauli.toMatrix P ∈ (weylSetSpan D (extendCode C ψ)).comap L
  rw [Submodule.mem_comap]
  simp only [L, LinearMap.comp_apply, LinearMap.mulRight_apply, runHalfLinear_apply]
  exact runHalf_columnWeyl_mem C q s D P hP e b he hd ψ

/-- The complete half-round keeps its raw registers coherent. The
extraction set determines the margin, and the union of extraction
columns and tail lanes bounds the output data support. -/
theorem extraction_tail_recovered_coherent {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List (PrivateReports.Site I p)}
    (HX : ExtractionHistory s p) (HT : TailHistory C q s.order waits)
    (e b : W) (he : phaseBudget HX.coordinates e ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) :
    runHalf C e b ψ (evalHistory HX.steps) (evalHistory HT.steps) ∈
      weylSetSpan (HX.coordinates ∪ HT.coordinates) (extendCode C ψ) := by
  obtain ⟨M, hM, hx⟩ := HX.factor
  obtain ⟨E, hE, ht⟩ := HT.factor
  rw [hx, ht, runHalf_tail_mul]
  exact outputAction_union HX.coordinates HT.coordinates E hE (extendCode C ψ) _
    (runHalf_columnFactor C q s HX.coordinates M hM e b he hd ψ)

/-- Each unnormalized raw outcome inherits the complete half-round's
coordinate bound. Either fault history can change the actual record. -/
theorem extraction_tail_recovered {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List (PrivateReports.Site I p)}
    (HX : ExtractionHistory s p) (HT : TailHistory C q s.order waits)
    (e b : W) (he : phaseBudget HX.coordinates e ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) (raw : Record) :
    selectRaw raw (runHalf C e b ψ (evalHistory HX.steps) (evalHistory HT.steps)) ∈
      weylSetSpan (HX.coordinates ∪ HT.coordinates) (extendCode C ψ) :=
  selectRaw_weylSetSpan _ _ _ _ (extraction_tail_recovered_coherent HX HT e b he hd ψ)

/-- Stitch the noisy dit extraction and tail to the real supplied-target
complementary half with a possibly faulty tail. A fault in the first
extraction or tail can contribute a new incoming phase coordinate.
The second tail contributes to final support after ideal phase
extraction and leaves that earlier radius unchanged. -/
theorem extraction_tail_stitched {R : Type}
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List (PrivateReports.Site I p)}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ : W)
    (he : phaseBudget HX.coordinates e ≤ qX)
    (hX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hz : phaseBudget (HX.coordinates ∪ TX.coordinates) z ≤ qZ)
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (rawX rawZ : Record) :
    let ψ' : R × B → ℂ := fun y => dataWeyl 0 z ψ (y.1, y.2.val)
    let w := selectRaw rawX (runHalf B e bX ψ' (evalHistory HX.steps) (evalHistory TX.steps))
    selectRaw rawZ (TZ.phaseRun c bZ (keepEarlierPorts w)) ∈
      stitchedWeylSpan ((HX.coordinates ∪ TX.coordinates) ∪ TZ.coordinates) ψ := by
  intro ψ' w
  apply TZ.after_weylSetSpan c z bZ (HX.coordinates ∪ TX.coordinates) hz hZ ψ hF w _ rawZ
  have hψz : ∀ y, dataWeyl 0 z ψ y ≠ 0 → y.2 ∈ B := by
    rintro ⟨r, x⟩ hx
    apply hψ (r, x)
    intro h
    apply hx
    simp [dataWeyl, h]
  have h := extraction_tail_recovered HX TX e bX he hX ψ' rawX
  rwa [show extendCode B ψ' = _ from extendCode_restrict B _ hψz] at h

end

/-!
## Simultaneous extraction and tail faults in both recovery bases

The native weighted Fourier layers surround the same addressed extraction
and recovery tail used for dit correction. The second extraction uses
one set of coordinates for the earlier residual and its own replacements.
The second tail contributes to the final span after that radius test.
-/

section

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault
open RecoveryFaultLocations
open RepeatedExtraction (wordBasis)

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Env" => OtherPorts I p
local notation "Ports" => PrivateReports.Site I p

noncomputable local instance dualCodeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

/-- Ambient input to the same half-round with all supplied target
weights. Keeping the map linear on all words lets it act on a coherent
input assembled from earlier branches. -/
noncomputable def runHalfInput {R : Type} (C : LinearCode (ZMod p) I) (b : W)
    (A : Matrix (Input I p) (Input I p) ℂ) (T : Matrix (Output I p) (Output I p) ℂ) :
    (R × W → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) where
  toFun ψ y := ∑ x : W, ∑ t : I → C,
    (T.submatrix id (attachTail b) * A) y.2 (wordBasis.symm (x, fun j => (t j).val)) *
      (targetAmplitude C * ψ (y.1, x))
  map_add' _ _ := by
    funext y
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a _ := by
    funext y
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro t _
    ring

/-- The ambient map agrees exactly with the codeword-indexed physical
evaluation for a translated, code-supported input. -/
theorem runHalfInput_weyl {R : Type} (C : LinearCode (ZMod p) I) (e z b : W)
    (A : Matrix (Input I p) (Input I p) ℂ) (T : Matrix (Output I p) (Output I p) ℂ)
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C) :
    runHalfInput C b A T (dataWeyl e z ψ) =
      runHalf C e b (fun y => dataWeyl 0 z ψ (y.1, y.2.val)) A T := by
  classical
  funext ⟨r, y⟩
  let kernel (x : W) := ∑ t : I → C,
    (T.submatrix id (attachTail b) * A) y (wordBasis.symm (x, fun j => (t j).val)) *
      (targetAmplitude C * dataWeyl e z ψ (r, x))
  change (∑ x, kernel x) = _
  rw [← Equiv.sum_comp (Equiv.addRight e) kernel]
  let S : Finset W := Finset.univ.filter (· ∈ C)
  have hS (x : W) : x ∈ S ↔ x ∈ C := by simp [S]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_subtype S hS]
    apply Finset.sum_congr rfl
    intro x _
    simp [kernel, inputBasis, dataWeyl]
  · intro x _ hx
    have h : ψ (r, x) = 0 := by
      by_contra hne
      exact hx ((hS x).mpr (hψ (r, x) hne))
    simp [kernel, dataWeyl, h]

/-- The actual weighted Fourier, noisy extraction and tail, and inverse
weighted Fourier. Raw wires, workspace and reserve are retained. -/
noncomputable def dualHalfRun {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (b : W) :
    (R × W → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) :=
  (onData (weightedFourierCircuit p c).adjoint.op).comp
    ((runHalfInput C b (evalHistory H.steps) (evalHistory T.steps)).comp
      (wordAction (weightedFourierCircuit p c).op))

theorem phaseBudget_weightedFourierPhaseShift (c : I → (ZMod p)ˣ) (D : Finset I) (z : W) :
    phaseBudget D (weightedFourierPhaseShift p c z) = phaseBudget D z := by
  have h : wordSupport (weightedFourierPhaseShift p c z) = wordSupport z := by
    ext i
    simp [weightedFourierPhaseShift, div_eq_zero_iff, (c i).ne_zero]
  simp only [phaseBudget, h]

/-- A phase in the base ket can be included with the residual phase.
This preserves all coefficients and changes only the support bound. -/
theorem weylSetSpan_phase_base {R : Type} (D E F : Finset I) (t : W)
    (hE : E ⊆ F) (ht : wordSupport t ⊆ D) (hD : D ⊆ F) (ψ : R × W → ℂ) :
    weylSetSpan E (dataWeyl 0 t ψ) ≤ weylSetSpan F ψ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, z, ha, hz, η, rfl⟩
  rw [dataWeyl_phase_dataWeyl]
  exact dataSpectator_weyl_mem F ψ a (z + t) (ha.trans hE)
    ((wordSupport_add z t).trans (Finset.union_subset (hz.trans hE) (ht.trans hD))) η

/-- Transport the coherent dit-half containment through both actual
Fourier layers. An incoming dit disturbance becomes a retained phase
in the rotated basis, and the incoming phase uses the extraction radius. -/
theorem dualHalfRun_weyl {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (b a z : W) (D : Finset I) (ha : wordSupport a ⊆ D)
    (hz : phaseBudget H.coordinates z ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C) :
    dualHalfRun H T c b (dataWeyl a z ψ) ∈
      weylSetSpan ((D ∪ H.coordinates) ∪ T.coordinates) ψ := by
  let v := wordAction (weightedFourierCircuit p c).op ψ
  let e := weightedFourierPhaseShift p c z
  let t := forwardPhase c a
  have he : phaseBudget H.coordinates e ≤ q := by
    simpa only [e, phaseBudget_weightedFourierPhaseShift] using hz
  have ht : wordSupport t ⊆ D := by simpa only [t, wordSupport_forwardPhase] using ha
  have hv : ∀ y, dataWeyl 0 t v y ≠ 0 → y.2 ∈ C := by
    rintro ⟨r, x⟩ hx
    apply hψ (r, x)
    intro h
    apply hx
    simp [dataWeyl, v, h]
  have hF : wordAction (weightedFourierCircuit p c).op (dataWeyl a z ψ) =
      QuditPauli.phaseChar p (t ⬝ᵥ e) • dataWeyl e t v := forwardFourier_dataWeyl c a z ψ
  rw [dualHalfRun, LinearMap.comp_apply, LinearMap.comp_apply, hF, map_smul, map_smul]
  apply Submodule.smul_mem
  apply inverseFourier_weylSetSpan
  rw [runHalfInput_weyl C e t b _ _ v hψ]
  have h := extraction_tail_recovered_coherent H T e b he hd
    (fun y => dataWeyl 0 t v (y.1, y.2.val))
  rw [extendCode_restrict C _ hv] at h
  have hE : H.coordinates ∪ T.coordinates ⊆ (D ∪ H.coordinates) ∪ T.coordinates :=
    Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      Finset.subset_union_right
  exact weylSetSpan_phase_base D _ _ t hE ht
    (Finset.subset_union_left.trans Finset.subset_union_left) v h

/-- A noisy complementary half consumes a whole earlier span. The
second extraction radius charges the union of the earlier disturbance
and the second extraction columns. Both tails stay at their own sites. -/
theorem dualHalfRun_after_weylSetSpan {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (z b : W) (D : Finset I)
    (hz : phaseBudget (D ∪ H.coordinates) z ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (w : R × Output I p → ℂ) (hw : w ∈ weylSetSpan D (dataWeyl 0 z ψ))
    (raw : Raw I p) :
    selectRaw raw (dualHalfRun H T c b (keepEarlierPorts w)) ∈
      stitchedWeylSpan ((D ∪ H.coordinates) ∪ T.coordinates) ψ := by
  let L := (selectRaw (R := R × Env) raw).comp (dualHalfRun H T c b)
  apply branch_after_weylSetSpan c z D _ ψ hψ L _ w hw
  intro a t ha ht v hv
  exact selectRaw_weylSetSpan _ _ raw _
    (dualHalfRun_weyl H T c b a (t + z) D ha ((phaseBudget_add_le_union D _ z t ht).trans hz)
      hd v hv)

/-- Both physical half-rounds may have simultaneous arbitrary local
extraction and tail replacements. Each fixed pair of raw records keeps
the original joint amplitudes with both spectator banks and reference. -/
theorem stitched_extraction_tail_histories {R : Type}
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ : W)
    (he : phaseBudget HX.coordinates e ≤ qX)
    (hX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hz : phaseBudget ((HX.coordinates ∪ TX.coordinates) ∪ HZ.coordinates) z ≤ qZ)
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (rawX rawZ : Raw I p) :
    let ψ' : R × B → ℂ := fun y => dataWeyl 0 z ψ (y.1, y.2.val)
    let w := selectRaw rawX (runHalf B e bX ψ' (evalHistory HX.steps) (evalHistory TX.steps))
    selectRaw rawZ (dualHalfRun HZ TZ c bZ (keepEarlierPorts w)) ∈
      stitchedWeylSpan (((HX.coordinates ∪ TX.coordinates) ∪ HZ.coordinates) ∪ TZ.coordinates)
        ψ := by
  intro ψ' w
  apply dualHalfRun_after_weylSetSpan HZ TZ c z bZ _ hz hZ ψ hF w _ rawZ
  have hψz : ∀ y, dataWeyl 0 z ψ y ≠ 0 → y.2 ∈ B := by
    rintro ⟨r, x⟩ hx
    apply hψ (r, x)
    intro h
    apply hx
    simp [dataWeyl, h]
  have h := extraction_tail_recovered HX TX e bX he hX ψ' rawX
  rwa [show extendCode B ψ' = _ from extendCode_restrict B _ hψz] at h

omit [DecidableEq I] in
private theorem radius_le_minDist (α : W) (hα : Function.Injective α) {k q : ℕ}
    (hk : 1 ≤ k) (h : 2 * q + k ≤ Fintype.card I) :
    ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α k : Set W) := by
  have hm := minDist_reedSolomon hα hk (by omega : k ≤ Fintype.card I)
  have hcast : ((2 * q + 1 : ℕ) : ℕ∞) + (k : ℕ∞) ≤ Fintype.card I + 1 := by
    exact_mod_cast (show 2 * q + 1 + k ≤ Fintype.card I + 1 by omega)
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top k)).mp (hm ▸ hcast)

/-- At the published block length, both noisy halves act on the actual
polynomial logical/reference ket with radii `d` and `d / 2`. -/
theorem stitched_polynomial_extraction_tails {R : Type}
    (α : W) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    {sX sZ : Schedule I} {waitsX waitsZ : List Ports}
    (HX : ExtractionHistory sX p) (TX : TailHistory (reedSolomon α (d + 1)) d sX.order waitsX)
    (HZ : ExtractionHistory sZ p)
    (TZ : TailHistory (reedSolomon α (2 * d + 1)) (d / 2) sZ.order waitsZ)
    (e z bX bZ : W) (he : phaseBudget HX.coordinates e ≤ d)
    (hz : phaseBudget ((HX.coordinates ∪ TX.coordinates) ∪ HZ.coordinates) z ≤ d / 2)
    (ψ : R × ZMod p → ℂ) (rawX rawZ : Raw I p) :
    let c := polynomialFourierWeights p α hα hα₀
    let v := polynomialJointKet α hα₀ d ψ
    let ψ' : R × reedSolomon α (d + 1) → ℂ := fun y => dataWeyl 0 z v (y.1, y.2.val)
    let w := selectRaw rawX (runHalf (reedSolomon α (d + 1)) e bX ψ'
      (evalHistory HX.steps) (evalHistory TX.steps))
    selectRaw rawZ (dualHalfRun HZ TZ c bZ (keepEarlierPorts w)) ∈
      stitchedWeylSpan (((HX.coordinates ∪ TX.coordinates) ∪ HZ.coordinates) ∪ TZ.coordinates)
        v := by
  intro c v ψ' w
  exact stitched_extraction_tail_histories HX TX HZ TZ c e z bX bZ he
    (radius_le_minDist α hα (by omega) (by omega)) hz
    (radius_le_minDist α hα (by omega) (by omega)) v
    (polynomialJointKet_support α hα₀ d ψ)
    (by simpa only [show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α hα hα₀ (d := d) (by omega) ψ) rawX rawZ

end

end FTQCLean.AharonovBenOr.RecoveryFaultSets

end

/-!
## Shared physical occurrence charge for a dit recovery

A scheduled extraction gate stays in one column and a private terminal
gate stays in one lane. The proof charges marked time positions before
it projects to coordinates, so coincident spatial coordinates cannot
make independently occurring replacements free.
-/

section

open Matrix Finset

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open AddressedFaultSupport JointExtractionFault RecoveryLaneFault RecoveryFaultLocations
open RepeatedExtraction FeedbackGate QuantumCircuit

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "Ports" => PrivateReports.Site I p
local notation "W" => Word I p

theorem extraction_ports_column (visits : List (I × I))
    (g : Gate (fun _ : RepeatedExtraction.Site I I => ZMod p))
    (hg : g ∈ addressedExtraction visits) :
    ∃ i : I, ∀ x ∈ g.ports, x.2 = i := by
  obtain ⟨v, _, rfl⟩ : ∃ v ∈ visits, addressed (extractionGate v) = g := by
    rw [addressedExtraction, extractionSchedule, List.map_map] at hg
    exact List.mem_map.mp hg
  refine ⟨v.2, ?_⟩
  intro x hx
  change x ∈ {(none, v.2), (some v.1, v.2)} at hx
  rcases Finset.mem_insert.mp hx with h | h
  · exact congrArg Prod.snd h
  · exact congrArg Prod.snd (Finset.mem_singleton.mp h)

theorem ExtractionHistory.card_coordinates_le_replacements {s : Schedule I}
    (H : ExtractionHistory s p) : H.coordinates.card ≤ replacementCount H.steps := by
  unfold ExtractionHistory.coordinates
  refine card_image_faultPorts_le_count Prod.snd _ ?_
  intro g hg
  obtain ⟨i, hi⟩ := extraction_ports_column s.visits g (H.schedule_eq ▸ hg)
  exact card_image_ports_le_one_of_constant Prod.snd g i hi

theorem TailHistory.card_coordinates_le_replacements {C : LinearCode (ZMod p) I} {q : ℕ}
    {order : List I} {waits : List Ports} (T : TailHistory C q order waits) :
    T.coordinates.card ≤ replacementCount T.steps := by
  unfold TailHistory.coordinates
  refine card_image_faultPorts_le_count Prod.fst _ ?_
  intro g hg
  obtain ⟨i, hi⟩ := tailWithWaits_ports C q order waits g (T.schedule_eq ▸ hg)
  exact card_image_ports_le_one_of_constant Prod.fst g i
    (fun x hx => (PrivateReports.mem_laneSites i x).mp (hi hx))

/-- The append starts after the prefix; a marked position in one list
never gets deduplicated against an occurrence in the other list. -/
def appendCharge {s : Schedule I} {C : LinearCode (ZMod p) I} {q : ℕ}
    {waits : List Ports} (H : ExtractionHistory s p) (T : TailHistory C q s.order waits) : ℕ :=
  replacementCount H.steps + replacementCount T.steps

theorem card_union_coordinates_le_appendCharge {s : Schedule I}
    {C : LinearCode (ZMod p) I} {q : ℕ} {waits : List Ports}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits) :
    (H.coordinates ∪ T.coordinates).card ≤ appendCharge H T :=
  (Finset.card_union_le _ _).trans
    (Nat.add_le_add H.card_coordinates_le_replacements T.card_coordinates_le_replacements)

theorem extraction_card_le_appendCharge {s : Schedule I}
    {C : LinearCode (ZMod p) I} {q : ℕ} {waits : List Ports}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits) :
    H.coordinates.card ≤ appendCharge H T :=
  H.card_coordinates_le_replacements.trans (Nat.le_add_right _ _)

/-- If both stages are unmarked their matrices are exactly the scheduled
ideal matrices, including the identity contribution of scheduled waits. -/
theorem appendCharge_zero_evaluations {s : Schedule I}
    {C : LinearCode (ZMod p) I} {q : ℕ} {waits : List Ports}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (h : appendCharge H T = 0) :
    evalHistory H.steps = eval (addressedExtraction s.visits) ∧
      evalHistory T.steps = eval (tailGates C q s.order) := by
  obtain ⟨hX, hT⟩ := Nat.add_eq_zero_iff.mp h
  constructor
  · rw [evalHistory_eq_eval_of_replacementCount_eq_zero H.steps hX, H.schedule_eq]
  · rw [evalHistory_eq_eval_of_replacementCount_eq_zero T.steps hT, T.schedule_eq,
      eval_tailWithWaits]

/-- Accounting for an earlier window and this appended circuit using
one budget. An earlier charge of one forces all appended gates ideal;
a zero earlier charge leaves at most one appended coordinate. -/
theorem split_single_charge {s : Schedule I} {C : LinearCode (ZMod p) I} {q : ℕ}
    {waits : List Ports} (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (earlier : ℕ) (h : earlier + appendCharge H T ≤ 1) :
    (earlier = 0 ∧ (H.coordinates ∪ T.coordinates).card ≤ 1) ∨
      (earlier = 1 ∧ appendCharge H T = 0) := by
  by_cases h0 : earlier = 0
  · left
    exact ⟨h0, (card_union_coordinates_le_appendCharge H T).trans (by simpa [h0] using h)⟩
  · right
    omega

end FTQCLean.AharonovBenOr.RecoveryFaultSets

end
