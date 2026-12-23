/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryPreparedAttachment

/-!
# A single disturbed target in the repeated extraction

The existing compiler uses report j at output coordinate j. A target
confined to one report therefore has a one-lane computational action,
but the complete SUMs pull that target's quantum amplitudes back
through the entire data word before correction.
-/

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryResourceBoundary

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryFaultSets RecoveryLaneFault
open RepeatedExtraction (wordBasis addressedExtraction extractionSchedule
  coordinateInputs)
open FeedbackGate

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
variable {R : Type}

local notation "W" => Word I p
local notation "Raw" => JointExtractionFault.Raw I p
local notation "In" => Input I p
local notation "Out" => Output I p

/-- One report block supplies the independently prepared ket `β`.
The remaining copy words keep their exact ideal amplitudes. -/
noncomputable def oneTargetBank (C : LinearCode (ZMod p) I) (j : I) (β : W → ℂ) (t : Raw) : ℂ :=
  ∏ i, if i = j then β (t i) else syndromeTarget C.toAddSubgroup (t i)

theorem oneTargetBank_factor (C : LinearCode (ZMod p) I) (j : I) (f : W → ℂ) (t : Raw) :
    oneTargetBank C j (fun x => f x * syndromeTarget C.toAddSubgroup x) t =
      f (t j) * uniformBank C t := by
  classical
  rw [oneTargetBank, uniformBank, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ : Finset I) _ (Finset.mem_univ j),
    ite_eq_left rfl, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1)

/-- Relocate a one-site action on the marked prepared word to the
actual named target input port of the compiled half. -/
theorem loadedHalf_oneTarget_local (s : Schedule I) (C : LinearCode (ZMod p) I)
    (j i : I) (β : W → ℂ) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (hK : β = ManyBody.placeAt i K *ᵥ syndromeTarget C.toAddSubgroup)
    (q : ℕ) (b : W) (ψ : R × W → ℂ) :
    loadedHalf s C q b 1 1 (oneTargetBank C j β) ψ =
      loadedHalf s C q b (LoadFault.target j i K).inputOp 1 (uniformBank C) ψ := by
  classical
  let S := syndromeTarget C.toAddSubgroup
  apply loadedHalf_move_target
  intro r
  funext w
  obtain ⟨⟨x, t⟩, rfl⟩ :=
    (RepeatedExtraction.wordBasis (I := I) (J := I) (p := p)).symm.surjective w
  rw [targetLoad_apply, loadTargets, Equiv.apply_symm_apply]
  let rest := ∏ l ∈ Finset.univ.erase j, S (t l)
  have hleft : oneTargetBank C j β t = β (t j) * rest := by
    rw [oneTargetBank, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun l hl => ite_eq_right (Finset.mem_erase.mp hl).1
  have hright (v : ZMod p) :
      uniformBank C (Function.update t j (Function.update (t j) i v)) =
        S (Function.update (t j) i v) * rest := by
    rw [uniformBank, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun l hl =>
      congrArg S (Function.update_of_ne (Finset.mem_erase.mp hl).1 _ _)
  change ψ (r, x) * oneTargetBank C j β t =
    ψ (r, x) * ∑ v, K (t j i) v * uniformBank C (Function.update t j (Function.update (t j) i v))
  rw [hleft, hK, ManyBody.placeAt_mulVec_apply, Finset.sum_mul]
  apply congrArg (ψ (r, x) * ·)
  exact Finset.sum_congr rfl fun v _ => by rw [hright, mul_assoc]

/-- Report j directly drives the jth correction or reserve exchange.
There is no report-majority step in this compiled circuit. -/
theorem terminal_data_apply (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (x : In) (j : I) :
    readData (terminal C q s.order b x) j =
      if hammingNorm (correctionLeader C (fun i => x (some j, i))) ≤ q then
        x (none, j) - correctionLeader C (fun i => x (some j, i)) j else b j := by
  let z := coordinateInputs C q x b
  let e := correctionLeader C (fun i => x (some j, i))
  have h := congrFun
    (PrivateReports.reportAndUse_terminal C q s.order s.order_nodup s.all_lanes x b)
    (j, .data)
  change readData (terminal C q s.order b x) j =
    schedulePerm (CoordinateRecovery.recoverySchedule s.order) z (j, .data) at h
  rw [h, CoordinateRecovery.recoverySchedule_apply s.order s.order_nodup j (s.all_lanes j)]
  by_cases ha : hammingNorm e ≤ q
  · have hr : z (j, .reject) = 0 := ite_eq_right (not_lt_of_ge ha)
    rw [CoordinateRecovery.laneSchedule_accept j z hr rfl, Function.update_self, ite_eq_left ha]
    exact (sub_eq_add_neg _ _).symm
  · have hr : z (j, .reject) = 1 := ite_eq_left (Nat.lt_of_not_ge ha)
    rw [CoordinateRecovery.laneSchedule_reject j z hr rfl, Function.update_of_ne (by simp),
      Function.update_self, ite_eq_right ha]
    rfl

/-- For arbitrary corruption of one target's computational word,
every other output coordinate uses its own ideal report and is
corrected exactly. At the bad lane the result is the actual
leader subtraction or reserve exchange of `terminal_data_apply`. -/
theorem one_bad_target_data (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b c e : W) (t : Raw) (j : I) (hc : c ∈ C) (ht : ∀ i ≠ j, t i ∈ C)
    (he : hammingNorm e ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W)) :
    let x := schedulePerm (extractionSchedule s.visits) (wordBasis.symm (c + e, t))
    ∀ i ≠ j, readData (terminal C q s.order b x) i = c i := by
  intro x i hi
  have hx : wordBasis x = (c + e, fun j => t j + (c + e)) :=
    RepeatedExtraction.extraction_complete s.visits s.visits_nodup s.all_visits _
  have hx₁ : x (none, i) = (c + e) i := congrFun (congrArg Prod.fst hx) i
  have hx₂ : (fun l => x (some i, l)) = t i + c + e := by
    have h := congrFun (congrArg Prod.snd hx) i
    exact h.trans (add_assoc _ _ _).symm
  have hsmall : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W) := by
    apply le_trans _ hd
    exact_mod_cast (show 2 * hammingNorm e + 1 ≤ 2 * q + 1 by omega)
  have hl : correctionLeader C (t i + c + e) = e := by
    apply correctionLeader_eq_error C _ _ _ hsmall
    rw [add_sub_cancel_right]
    exact C.add_mem (ht i hi) hc
  rw [terminal_data_apply, hx₁, hx₂, hl, ite_eq_left he]
  exact add_sub_cancel_right _ _

/-- The injective physical routing of the entire input basis. -/
noncomputable def basisOutput (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (x : In) : Out :=
  terminal C q s.order b (schedulePerm (extractionSchedule s.visits) x)

theorem basisOutput_injective (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W) :
    Function.Injective (basisOutput s C q b) := by
  intro x y h
  apply (schedulePerm (extractionSchedule s.visits)).injective
  let v := schedulePerm (extractionSchedule s.visits) x
  let w := schedulePerm (extractionSchedule s.visits) y
  have he := (schedulePerm (PrivateReports.reportAndUse C q s.order)).injective h
  funext ⟨a, i⟩
  cases a with
  | none => exact congrFun he (i, .inr 0)
  | some j => exact congrFun he (PrivateReports.rawSite j i)

private theorem basisOutput_entry (s : Schedule I) (C : LinearCode (ZMod p) I)
    (q : ℕ) (b : W) (x : In) (y : Out) :
    ((eval (tailGates C q s.order)).submatrix id (attachTail b) *
      eval (addressedExtraction s.visits) : Matrix Out In ℂ) y x =
        if basisOutput s C q b x = y then 1 else 0 := by
  classical
  let T : Matrix Out Out ℂ := eval (tailGates C q s.order)
  change (T.submatrix id (attachTail b) * eval (addressedExtraction s.visits) :
    Matrix Out In ℂ) y x = _
  rw [addressedExtraction, eval_addressed]
  simp only [Matrix.mul_apply, Qudit.permMatrix_apply, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.submatrix_apply, id_eq]
  let w := attachTail b (schedulePerm (extractionSchedule s.visits) x)
  change (eval ((PrivateReports.reportAndUse C q s.order).map addressed) : Matrix Out Out ℂ)
    y w = _
  rw [eval_addressed, Qudit.permMatrix_apply]
  exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)

open scoped Classical in
/-- The actual clean extraction and terminal schedules carry a fixed
basis input to its physical output, with the complete joint amplitude
and no normalization. There are no amplitudes off this routing image. -/
theorem loadedHalf_basis_sum (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (β : Raw → ℂ) (ψ : R × W → ℂ) (r : R) (y : Out) :
    loadedHalf s C q b 1 1 β ψ (r, y) =
      ∑ x : In, if basisOutput s C q b x = y then loadTargets ψ β (r, x) else 0 := by
  classical
  let T : Matrix Out Out ℂ := eval (tailGates C q s.order)
  let S : Matrix In In ℂ := eval (addressedExtraction s.visits)
  let M : Matrix Out In ℂ := (T * 1).submatrix id (attachTail b) * (S * 1)
  let v : In → ℂ := fun x => loadTargets ψ β (r, x)
  have he (x : In) : M y x = if basisOutput s C q b x = y then 1 else 0 := calc
    M y x = (T.submatrix id (attachTail b) * S : Matrix Out In ℂ) y x :=
      congrArg (fun L : Matrix Out In ℂ => L y x)
        (congrArg₂ (· * ·) (congrArg (fun N : Matrix Out Out ℂ => N.submatrix id (attachTail b))
          (mul_one T)) (mul_one S))
    _ = _ := basisOutput_entry s C q b x y
  calc
    loadedHalf s C q b 1 1 β ψ (r, y) = (M *ᵥ v) y := rfl
    _ = ∑ x : In, if basisOutput s C q b x = y then v x else 0 := by
      change (∑ x, M y x * v x) = _
      exact Finset.sum_congr rfl fun x _ => by
        rw [he x]
        by_cases hx : basisOutput s C q b x = y
        · simp only [hx, ite_true, one_mul]
        · simp only [hx, ite_false, zero_mul]

theorem loadedHalf_basis_match (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (β : Raw → ℂ) (ψ : R × W → ℂ) (r : R) (x : In) :
    loadedHalf s C q b 1 1 β ψ (r, basisOutput s C q b x) = loadTargets ψ β (r, x) := by
  classical
  rw [loadedHalf_basis_sum]
  simp only [(basisOutput_injective s C q b).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The retained raw report is the exact shifted target word. Even
though the data may be corrected or exchanged, no raw digit is erased. -/
theorem basisOutput_raw (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (x : In) (j : I) :
    PrivateReports.readRaw (basisOutput s C q b x) j = (wordBasis x).2 j + (wordBasis x).1 := by
  change PrivateReports.readRaw (terminal C q s.order b
    (schedulePerm (extractionSchedule s.visits) x)) j = _
  rw [terminal, PrivateReports.reportAndUse_raw C q s.order s.order_nodup s.all_lanes]
  exact congrFun (congrArg Prod.snd
    (RepeatedExtraction.extraction_complete s.visits s.visits_nodup s.all_visits x)) j

/-- A phase in even one prepared target is seen by *all* data
coordinates where that phase has support. The record phase is a
spectator coefficient; the negative phase on data was already
imprinted by the transversal SUM and survives ideal feedback. -/
theorem target_phase_pullback (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (j : I) (z : W) (ψ : R × W → ℂ) (r : R) (y : Out) :
    loadedHalf s C q b 1 1
      (oneTargetBank C j (fun u => QuditPauli.phaseChar p (z ⬝ᵥ u) *
        syndromeTarget C.toAddSubgroup u)) ψ (r, y) =
      QuditPauli.phaseChar p (z ⬝ᵥ PrivateReports.readRaw y j) *
        loadedHalf s C q b 1 1 (uniformBank C) (dataWeyl 0 (-z) ψ) (r, y) := by
  classical
  rw [loadedHalf_basis_sum, loadedHalf_basis_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with hx
  · rw [← hx, basisOutput_raw, loadTargets, loadTargets, oneTargetBank_factor]
    simp only [dataWeyl, sub_zero]
    let a := (wordBasis x).1
    let t := (wordBasis x).2
    have hχ : QuditPauli.phaseChar p (z ⬝ᵥ (t j + a)) *
        QuditPauli.phaseChar p ((-z) ⬝ᵥ a) = QuditPauli.phaseChar p (z ⬝ᵥ t j) := by
      rw [← AddChar.map_add_eq_mul, dotProduct_add, neg_dotProduct, add_neg_cancel_right]
    calc
      _ = ψ (r, a) * ((QuditPauli.phaseChar p (z ⬝ᵥ (t j + a)) *
          QuditPauli.phaseChar p ((-z) ⬝ᵥ a)) * uniformBank C t) := by rw [hχ]
      _ = _ := by ring
  · rw [mul_zero]

/-- The report can be read from the spectator part alone. -/
private theorem raw_spectator (x : Out) :
    PrivateReports.readRaw (outputSplit.symm (0, (outputSplit x).2)) =
      PrivateReports.readRaw x := rfl

/-- The actual rotated half with one phased target and all other
locations ideal translates the physical output data. The independently
reported syndrome is computed in the rotated basis before this inverse
Fourier step. -/
theorem phase_target_inverse_output (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (c : I → (ZMod p)ˣ) (j : I) (z : W) (ψ : R × W → ℂ)
    (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W)) :
    let v := wordAction (weightedFourierCircuit p c).op ψ
    let targets := oneTargetBank C j (fun u => QuditPauli.phaseChar p (z ⬝ᵥ u) *
      syndromeTarget C.toAddSubgroup u)
    let η : OtherPorts I p → ℂ := fun u =>
      QuditPauli.phaseChar p (z ⬝ᵥ PrivateReports.readRaw (outputSplit.symm (0, u)) j) *
        idealSpectator C q 0 b u
    onData (weightedFourierCircuit p c).adjoint.op (loadedHalf s C q b 1 1 targets v) =
      dataSpectator (dataWeyl (inverseShift c (-z)) 0 ψ) η := by
  intro v targets η
  have hn : hammingNorm (0 : W) = 0 := by simp [hammingNorm_eq_support_card, wordSupport]
  have hhalf := CompiledRecoveryAttachment.ditRun_weyl p s C q 0 (-z) b
    (hn.le.trans (Nat.zero_le q)) hd v hψ
  change runInput C q s.visits s.order b (dataWeyl 0 (-z) v) =
    dataSpectator (dataWeyl 0 (-z) v) (idealSpectator C q 0 b) at hhalf
  have ha : loadedHalf s C q b 1 1 targets v =
      dataSpectator (dataWeyl 0 (-z) v) η := by
    funext ⟨r, y⟩
    rw [show loadedHalf s C q b 1 1 targets v (r, y) = _ from
      target_phase_pullback s C q b j z v r y, loadedHalf_clean, hhalf]
    change _ = dataWeyl 0 (-z) v (r, readData y) *
      (QuditPauli.phaseChar p (z ⬝ᵥ
        PrivateReports.readRaw (outputSplit.symm (0, (outputSplit y).2)) j) *
        idealSpectator C q 0 b (outputSplit y).2)
    rw [raw_spectator]
    simp only [dataSpectator]
    ring
  rw [ha, onData_dataSpectator, inverseFourier_dataWeyl, wordFourier_cancel]
  have h0 : inversePhase c (0 : W) = 0 := by funext i; simp [inversePhase]
  rw [h0, dotProduct_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]

end FTQCLean.AharonovBenOr.RecoveryResourceBoundary
