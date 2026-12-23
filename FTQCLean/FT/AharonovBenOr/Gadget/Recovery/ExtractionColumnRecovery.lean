/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ExtractionFaultHistory

/-!
# Correctable columns through a faulty extraction

Recenter every uniform target by the data codeword. The report-side
Weyl phase is then a coefficient of its retained raw branch. A report
can be shifted anywhere in a charged column set. Its leader uses the
exact distinct-coordinate budget in that set.
-/

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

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

end FTQCLean.AharonovBenOr.RecoveryFaultSets
