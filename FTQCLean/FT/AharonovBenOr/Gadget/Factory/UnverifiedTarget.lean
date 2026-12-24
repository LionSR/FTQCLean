/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.BackAction
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ResourceBoundary

/-!
# One disturbed target of repeated extraction

Preparation of the syndrome targets, and correction when one target is disturbed.
-/

open Matrix QuantumCircuit

/-!
## A native preparation for both uniform extraction target codes

The existing systematic zero-label preparation, followed by a layer of
onsite multiplicative basis permutations, gives the full evaluation
code. The preparation includes the exact normalization of the bank.
-/

namespace FTQCLean.AharonovBenOr.RecoveryResourceBoundary

open JointExtractionFault (Word Raw)

variable {I : Type} [Fintype I] [DecidableEq I] {p k : ℕ} [Fact p.Prime]

local notation "W" => Word I p

/-- The inverse node scaling is physically sitewise. The tensor of its
single-dit permutations is placed after the usual Fourier and SUM fill. -/
noncomputable def nodeUnscale (α : W) (h₀ : ∀ i, α i ≠ 0) :
    Matrix W W ℂ :=
  Matrix.piKronecker fun i =>
    Qudit.permMatrix (Equiv.divRight₀ (α i) (h₀ i))

omit [DecidableEq I] in
theorem nodeUnscale_eq (α : W) (h₀ : ∀ i, α i ≠ 0) :
    nodeUnscale α h₀ = Qudit.permMatrix (scaleByNodes α h₀).symm.toEquiv := by
  classical
  ext x y
  rw [nodeUnscale, Matrix.piKronecker_apply, Qudit.permMatrix_apply]
  by_cases h : x = (scaleByNodes α h₀).symm y
  · subst x
    simp [Qudit.permMatrix_apply, scaleByNodes]
  · rw [ite_eq_right (show x ≠ (scaleByNodes α h₀).symm.toEquiv y from h)]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Qudit.permMatrix_apply]
    exact ite_eq_right hi

omit [Fintype I] [DecidableEq I] in
theorem scale_mem_zeroLabel_iff (α : W) (h₀ : ∀ i, α i ≠ 0) (y : W) :
    scaleByNodes α h₀ y ∈ zeroLabelCode α h₀ k ↔ y ∈ reedSolomon α k := by
  change scaleByNodes α h₀ y ∈ (reedSolomon α k).map (scaleByNodes α h₀).toLinearMap ↔ _
  rw [Submodule.mem_map]
  exact ⟨fun ⟨x, hx, he⟩ => (LinearEquiv.injective (scaleByNodes α h₀) he) ▸ hx,
    fun hy => ⟨y, hy, rfl⟩⟩

/-- One target block starts in the all-zero basis state. -/
noncomputable def targetPrepare (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (s : Fin k ↪ I) : Matrix W W ℂ :=
  nodeUnscale α h₀ * FifthPreparation.preparationOp p α hα h₀ s

/-- The physical Fourier, native SUM fill and onsite unscale prepare
the exact uniform ket required by the recovery half. -/
theorem targetPrepare_zero (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (s : Fin k ↪ I) (x : W) :
    targetPrepare α hα h₀ s x 0 = syndromeTarget (reedSolomon α k).toAddSubgroup x := by
  classical
  let C := reedSolomon α k
  let D := zeroLabelCode α h₀ k
  let P := scaleByNodes α h₀
  let e : C ≃ D :=
    { toFun := fun a => ⟨P a.val, (scale_mem_zeroLabel_iff α h₀ a.val).mpr a.property⟩
      invFun := fun b => ⟨P.symm b.val,
        (scale_mem_zeroLabel_iff α h₀ _).mp
          ((P.apply_symm_apply b.val).symm ▸ b.property)⟩
      left_inv := fun a => Subtype.ext (P.symm_apply_apply a.val)
      right_inv := fun b => Subtype.ext (P.apply_symm_apply b.val) }
  have hcard : Nat.card D.toAddSubgroup = Nat.card C.toAddSubgroup := (Nat.card_congr e).symm
  rw [targetPrepare, nodeUnscale_eq, Qudit.permMatrix_mul_apply,
    FifthPreparation.preparationOp_zero, FactoryProbes.labelZero_eq]
  change syndromeTarget D.toAddSubgroup (P x) = syndromeTarget C.toAddSubgroup x
  unfold syndromeTarget syndromeAmplitude
  rw [hcard]
  exact ite_congr (propext (scale_mem_zeroLabel_iff α h₀ x)) (fun _ => rfl) (fun _ => rfl)

open PreparedFactory AddressedFaultSupport

end FTQCLean.AharonovBenOr.RecoveryResourceBoundary

section

open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryResourceBoundary

section

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault

/-!
## Input errors and prepared recovery resources

The two budgets are checked together at the appropriate extraction
boundaries. The compiled tail may add a residual without increasing
the earlier report's radius. Both report banks and all reference and
workspace amplitudes stay live.
-/

section

open RecoveryLaneFault RecoveryFaultLocations RecoveryFaultSets
open CompiledRecoveryAttachment (rotateRun selectBoth selectBoth_stitched
  radius_le_minDist)
open RepeatedExtraction (addressedExtraction)

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

variable {R : Type}

local notation "W" => Word I p
local notation "Env" => OtherPorts I p
local notation "Out" => Output I p

/-- Linear form of the loaded half, with its normalized bank and
initializer replacement matrices on their actual domains. -/
noncomputable def LoadFault.run (f : LoadFault I p)
    (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W) :
    (R × W → ℂ) →ₗ[ℂ] (R × Out → ℂ) :=
  runHalfInput C b (eval (addressedExtraction s.visits) * f.inputOp)
    (eval (tailGates C q s.order) * f.tailOp b)

theorem LoadFault.run_weyl (f : LoadFault I p) (s : Schedule I)
    (C : LinearCode (ZMod p) I) (q : ℕ) (b e z : W) (he : phaseBudget f.targetSites e ≤ q)
    (hD : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C) :
    f.run s C q b (dataWeyl e z ψ) ∈
      weylSetSpan (f.targetSites ∪ f.tailSites) (dataWeyl 0 z ψ) := by
  rw [LoadFault.run, ← loadedHalf_uniform]
  exact loadedHalf_weyl s C q b _ _ _ _ f.input_supported (f.tail_supported b) e z he hD ψ hψ

/-- A preparation fault can be in the first or the second half.
Each constructor keeps its own originally addressed initializer. -/
abbrev OneLoadFault (I : Type) (p : ℕ) [Fintype I] [Fact p.Prime] :=
  LoadFault I p ⊕ LoadFault I p

def OneLoadFault.first : OneLoadFault I p → LoadFault I p
  | .inl f => f
  | .inr _ => .clean

def OneLoadFault.second : OneLoadFault I p → LoadFault I p
  | .inl _ => .clean
  | .inr f => f

end

/-!
## A single disturbed target in the repeated extraction

The existing compiler uses report j at output coordinate j. A target
confined to one report therefore has a one-lane computational action,
but the complete SUMs pull that target's quantum amplitudes back
through the entire data word before correction.
-/

section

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

/-- The injective physical routing of the entire input basis. -/
noncomputable def basisOutput (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (x : In) : Out :=
  terminal C q s.order b (schedulePerm (extractionSchedule s.visits) x)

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

open scoped _root_.Classical in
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

end

end

/-!
## Native preparation cuts for a disturbed recovery target

An arbitrary replacement can occupy the original fill or onsite
unscale location. A phase on a fill output has an exact pullback
through the remaining SUMs, with support determined by that suffix.
-/

section

open PreparedFactory AddressedFaultSupport FeedbackGate
open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault
open RecoveryFaultLocations RecoveryFaultSets
open ZeroLabelEncoder (Outside readSeeds schedule_apply)

variable {I : Type} [Fintype I] [DecidableEq I] {p k : ℕ} [Fact p.Prime]

local notation "W" => Word I p

/-- The original fill schedule and native local replacement interface. -/
noncomputable abbrev TargetFill (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) : List (FeedbackGate I p) :=
  ZeroLabelEncoder.schedule seeds (ZeroLabelEncoder.encode α hα h₀ seeds)

/-- Replacing one unscale factor keeps every other onsite gate. -/
noncomputable def unscaleReplacement (α : W) (h₀ : ∀ i, α i ≠ 0) (i : I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) : Matrix W W ℂ :=
  Matrix.piKronecker (Function.update
    (fun j => Qudit.permMatrix (Equiv.divRight₀ (α j) (h₀ j))) i K)

/-- The three preparation cuts retain their original gate or
initializer; only one block is prepared by this faulty program. -/
inductive TargetFault (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) where
  | nonseed (i : Outside seeds) (a : ZMod p → ℂ)
  | fill (before after : List (FeedbackGate I p)) (g : FeedbackGate I p)
      (cut : TargetFill α hα h₀ seeds = before ++ g :: after)
      (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ)
  | unscale (i : I) (K : Matrix (ZMod p) (ZMod p) ℂ)

noncomputable def TargetFault.ket {α : I → ZMod p} {hα : Function.Injective α}
    {h₀ : ∀ i, α i ≠ 0} {seeds : Fin k ↪ I} :
    TargetFault α hα h₀ seeds → W → ℂ
  | .nonseed i a => targetPrepare α hα h₀ seeds *ᵥ seedInitializationKet p i.val a
  | .fill before after g _ K =>
    nodeUnscale α h₀ *ᵥ fourthReplacement p seeds before after g K
  | .unscale i K =>
    unscaleReplacement α h₀ i K *ᵥ (fun x => FifthPreparation.preparationOp p α hα h₀ seeds x 0)

/-- Prepare every actual copy target, with one marked location in
one target circuit. Its boundary ket can enter the existing recovery
without any assumption on its output support or phase. -/
noncomputable def nativeFaultBank (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (j : I) (f : TargetFault α hα h₀ seeds)
    (t : Raw I p) : ℂ :=
  ∏ i, if i = j then f.ket (t i) else targetPrepare α hα h₀ seeds (t i) 0

theorem nativeFaultBank_eq (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (j : I) (f : TargetFault α hα h₀ seeds) :
    nativeFaultBank α hα h₀ seeds j f = oneTargetBank (reedSolomon α k) j f.ket := by
  funext t
  simp only [nativeFaultBank, oneTargetBank, targetPrepare_zero]

private theorem perm_mulVec (e : Equiv.Perm W) (β : W → ℂ) (x : W) :
    (Qudit.permMatrix e *ᵥ β) x = β (e.symm x) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Qudit.permMatrix_apply, ← e.symm_apply_eq, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A literal phase on the target output of the indicated fill SUM.
This is one allowed replacement on that SUM's own ports. -/
noncomputable def fillPhaseOp (g : FeedbackGate I p) (a : ZMod p) : Matrix W W ℂ :=
  ManyBody.placeAt g.target (Matrix.diagonal fun x => QuditPauli.phaseChar p (a * x))

theorem fillPhase_at_location (g : FeedbackGate I p) (a : ZMod p) :
    ∃ K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ,
      fillPhaseOp g a * g.addressed.op = Matrix.placeOn g.ports K := by
  apply afterLocation_as_replacement p g (fillPhaseOp g a)
  exact ManyBody.supportedOperators_mono (Finset.singleton_subset_iff.mpr g.target_mem_ports)
    (ManyBody.placeAt_mem_supportedOperators _ _)

/-- The ideal suffix pulls the local phase back to the original
intermediate dit. This theorem uses a cut in the actual fill list
and keeps the full complex amplitude of the prepared target. -/
theorem fillPhase_ket (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (before after : List (FeedbackGate I p))
    (g : FeedbackGate I p) (cut : TargetFill α hα h₀ seeds = before ++ g :: after)
    (a : ZMod p) (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ)
    (hK : fillPhaseOp g a * g.addressed.op = Matrix.placeOn g.ports K) (x : W) :
    (TargetFault.fill before after g cut K : TargetFault α hα h₀ seeds).ket x =
      QuditPauli.phaseChar p (a * (schedulePerm after).symm (scaleByNodes α h₀ x) g.target) *
        syndromeTarget (reedSolomon α k).toAddSubgroup x := by
  classical
  let U : Matrix W W ℂ := (FifthPreparation.seedFourier p seeds).op
  let G : Matrix W W ℂ := g.addressed.op
  let B : Matrix W W ℂ := eval (before.map FeedbackGate.addressed)
  let D : Matrix W W ℂ := eval (after.map FeedbackGate.addressed)
  let β : W → ℂ := (G * B) *ᵥ (fun x => U x 0)
  let y := (schedulePerm after).symm (scaleByNodes α h₀ x)
  have hclean : syndromeTarget (reedSolomon α k).toAddSubgroup x = β y := by
    rw [← targetPrepare_zero α hα h₀ seeds x, targetPrepare, nodeUnscale_eq,
      Qudit.permMatrix_mul_apply, FifthPreparation.preparationOp]
    change (eval ((TargetFill α hα h₀ seeds).map FeedbackGate.addressed) *
      U : Matrix W W ℂ) (scaleByNodes α h₀ x) 0 = β y
    rw [cut, List.map_append, List.map_cons, eval_append, eval]
    change ((D * G) * B * U : Matrix W W ℂ) (scaleByNodes α h₀ x) 0 = β y
    have hm : ((D * G) * B) * U = D * ((G * B) * U) := by
      simp only [Matrix.mul_assoc]
    rw [hm]
    change (eval (after.map FeedbackGate.addressed) * ((G * B) * U) :
      Matrix W W ℂ) (scaleByNodes α h₀ x) 0 = β y
    rw [eval_addressed, Qudit.permMatrix_mul_apply]
    rfl
  have hstep :
      Matrix.placeOn g.ports K *ᵥ (B *ᵥ (fun x => U x 0)) = fillPhaseOp g a *ᵥ β := by
    rw [← hK]
    change (fillPhaseOp g a * G) *ᵥ (B *ᵥ fun x => U x 0) =
      fillPhaseOp g a *ᵥ ((G * B) *ᵥ fun x => U x 0)
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  change (nodeUnscale α h₀ *ᵥ (eval (after.map FeedbackGate.addressed) *ᵥ
    (Matrix.placeOn g.ports K *ᵥ (B *ᵥ fun x => U x 0)))) x = _
  rw [hstep, nodeUnscale_eq, perm_mulVec, eval_addressed, perm_mulVec]
  change (fillPhaseOp g a *ᵥ β) y = _
  rw [fillPhaseOp, ManyBody.placeAt_diagonal, Matrix.mulVec_diagonal, hclean]

end

end FTQCLean.AharonovBenOr.RecoveryResourceBoundary

end
