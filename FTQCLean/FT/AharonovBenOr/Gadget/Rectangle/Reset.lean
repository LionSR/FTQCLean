/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ChargedTail
import FTQCLean.FT.AharonovBenOr.Gadget.Target.NativeAccuracy

/-!
# Clean recovery resets arbitrary blocks

The polynomial recovery maps an arbitrary input to the error space of the code, and the noisy
leading correction repairs a damaged child block.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.NativeReset

open AddressedFaultSupport FeedbackGate JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultSets RecoveryFaultLocations RecoveryLaneFault CompiledRecoveryAttachment
open RepeatedExtraction (wordBasis extractionSchedule extraction_complete)
open CleanNativeReserve CleanReserveOutput

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "Cpy" => Matrix W W ℂ

/-!
## The actual clean private-report circuit on arbitrary input words

Every extracted copy has the coset of the input, even when that
coset has no correctable representative. The measured hidden record
fixes the discarded word and the private workspace. It does not
contain another copy of the retained data word.
-/

section

local instance ccfirstInst1 : DecidableEq Env := inferInstance

attribute [-instance] CompiledRecoveryAttachment.otherPortsFintype

local instance ccfirstInst2 : Fintype Env := inferInstance
local instance reportCodeSize (C : LinearCode (ZMod p) I) : Fintype C := Fintype.ofFinite C

variable (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)

def garbage (b : W) (raw : I → W) : Env :=
  (outputSplit (PrivateReports.reported C q ((0, b), raw))).2

theorem data_garbage (x b : W) (raw : I → W) :
    outputSplit (PrivateReports.reported C q ((x, b), raw)) =
      (x, garbage C q b raw) := by
  refine Prod.ext rfl ?_
  unfold garbage
  rw [← setData_reported C q x 0 b raw]
  funext a
  exact ite_eq_right a.property

def redirect (x b : W) : W × W :=
  wireAction (decide (q < hammingNorm (correctionLeader C x))) (correctionLeader C x) (x, b)

def copies (x : W) (t : I → C) : I → W := fun j => (t j).val + x

theorem common_action (x b : W) (t : I → C) :
    schedulePerm (PrivateReports.reportAndUse C q s.order)
      (loaded s.visits b (wordBasis.symm (x, fun j => (t j).val))) =
    PrivateReports.reported C q (redirect C q x b, copies C x t) := by
  let v := schedulePerm (extractionSchedule s.visits)
    (wordBasis.symm (x, fun j => (t j).val))
  have hv := extraction_complete s.visits s.visits_nodup s.all_visits
    (wordBasis.symm (x, fun j => (t j).val))
  rw [Equiv.apply_symm_apply] at hv
  have hd : (fun i => v (none, i)) = x := congrArg Prod.fst hv
  have hr : (fun j i => v (some j, i)) = copies C x t := congrArg Prod.snd hv
  let raw := copies C x t
  change schedulePerm (PrivateReports.reportAndUse C q s.order)
    (PrivateReports.prepared (((fun i => v (none, i)), b), fun j i => v (some j, i))) = _
  rw [hd, hr]
  have hw := native_common_wireAction C q s.order s.order_nodup s.all_lanes x b raw
    (fun j => by simpa only [raw, copies, add_sub_cancel_right] using (t j).property)
  have he := PrivateReports.reportAndUse_reported C q s.order s.order_nodup s.all_lanes (x, b) raw
  exact he.trans (congrArg (fun z => PrivateReports.reported C q (z, raw)) hw)

theorem clean_entry (x b y : W) (t : I → C) (k : Env) :
    eval (tailGates C q s.order) (outputSplit.symm (y, k))
      (loaded s.visits b (wordBasis.symm (x, fun j => (t j).val))) =
    if y = (redirect C q x b).1 ∧ k = garbage C q (redirect C q x b).2 (copies C x t)
    then 1 else 0 := by
  rw [tailGates, eval_addressed, Qudit.permMatrix_apply, common_action]
  apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
  apply propext
  rw [Equiv.symm_apply_eq, data_garbage, Prod.mk.injEq]

/-- Every work amplitude of one clean half with a coherent reserve. -/
def half (k : Env) (u v : W → ℂ) (y : W) : ℂ :=
  ∑ b, u b * ditRun p s C q b (fun a : Unit × W => v a.2) ((), outputSplit.symm (y, k))

theorem half_entry (k : Env) (u v : W → ℂ) (y : W) :
    half s C q k u v y =
      ∑ x, ∑ t : I → C, ∑ b,
        if y = (redirect C q x b).1 ∧ k = garbage C q (redirect C q x b).2 (copies C x t)
        then u b * (targetAmplitude C * v x) else 0 := by
  change (∑ b, u b * ∑ x : W, ∑ t : I → C,
      eval (tailGates C q s.order) (outputSplit.symm (y, k))
        (loaded s.visits b (wordBasis.symm (x, fun j => (t j).val))) *
          (targetAmplitude C * v x)) = _
  simp only [Finset.mul_sum, clean_entry, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

end

/-!
## Support and translation invariance after an arbitrary clean half

Separate the two branches of the physical controlled swap on each
fixed work slice. On acceptance the residual belongs to the code
by construction of the coset leader. On rejection the reserved
word supplies the output. Neither argument uses a correctable radius.
-/

section

local instance ccrangeInst1 : DecidableEq Env := inferInstance

attribute [-instance] CompiledRecoveryAttachment.otherPortsFintype

local instance ccrangeInst2 : Fintype Env := inferInstance
local instance ccrangeCodeSize (C : LinearCode (ZMod p) I) : Fintype C := Fintype.ofFinite C

variable (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)

def accepted (k : Env) (u v : W → ℂ) (y x : W) (t : I → C) : ℂ :=
  if q < hammingNorm (correctionLeader C x) then 0 else
    ∑ b, if y = x - correctionLeader C x ∧ k = garbage C q b (copies C x t)
      then u b * (targetAmplitude C * v x) else 0

def rejected (k : Env) (u v : W → ℂ) (y x : W) (t : I → C) : ℂ :=
  if q < hammingNorm (correctionLeader C x) ∧ k = garbage C q x (copies C x t)
    then u y * (targetAmplitude C * v x) else 0

theorem half_split (k : Env) (u v : W → ℂ) (y : W) :
    half s C q k u v y =
      (∑ x, ∑ t : I → C, accepted C q k u v y x t) +
      (∑ x, ∑ t : I → C, rejected C q k u v y x t) := by
  rw [half_entry, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : q < hammingNorm (correctionLeader C x)
  · by_cases hk : k = garbage C q x (copies C x t) <;>
      simp [accepted, rejected, redirect, h, hk]
  · simp [accepted, rejected, redirect, h]

def Inside (u : W → ℂ) : Prop := ∀ y, u y ≠ 0 → y ∈ C

def Invariant (u : W → ℂ) : Prop := ∀ x z, z ∈ C → u (x + z) = u x

theorem half_inside (k : Env) (u v : W → ℂ) (hu : Inside C u) :
    Inside C (half s C q k u v) := by
  intro y h
  by_contra hy
  have ha (x : W) : y ≠ x - correctionLeader C x := by
    rintro rfl
    exact hy (correctionLeader_same_coset C x)
  have hz : u y = 0 := Classical.byContradiction fun hn => hy (hu y hn)
  apply h
  simp [half_split, accepted, rejected, ha, hz]

variable {B : LinearCode (ZMod p) I}

theorem accepted_shift (hBC : B ≤ C) (k : Env) (u v : W → ℂ) (hv : Invariant B v)
    (y x z : W) (hz : z ∈ B) (t : I → C) :
    accepted C q k u v (y + z) (x + z) (t - fun _ => ⟨z, hBC hz⟩) =
      accepted C q k u v y x t := by
  have hc : correctionLeader C (x + z) = correctionLeader C x :=
    RecoveryCosetReserve.leader_eq_of_sub_mem C (by simpa using hBC hz)
  have hr : copies C (x + z) (t - fun _ => ⟨z, hBC hz⟩) = copies C x t := by
    funext j
    change ((t j).val - z) + (x + z) = (t j).val + x
    abel
  have he : y + z = x + z - correctionLeader C x ↔ y = x - correctionLeader C x := by
    rw [show x + z - correctionLeader C x = x - correctionLeader C x + z by abel,
      add_left_inj]
  simp only [accepted, hc, hr, he, hv x z hz]

theorem half_invariant (hBC : B ≤ C) (k : Env) (u v : W → ℂ) (hu : Invariant B u)
    (hv : Invariant B v) : Invariant B (half s C q k u v) := by
  intro y z hz
  rw [half_split, half_split]
  congr 1
  · rw [← Equiv.sum_comp (Equiv.addRight z)]
    refine sum_congr rfl fun x _ => ?_
    let Z : I → C := fun _ => ⟨z, hBC hz⟩
    rw [← Equiv.sum_comp (Equiv.subRight Z)]
    exact sum_congr rfl fun t _ => accepted_shift C q hBC k u v hv y x z hz t
  · simp only [rejected, hu y z hz]

end

/-!
## Reset on the actual source-conditioned work slice

Each clean syndrome factory can leave a different complex amplitude on
its own record. Those factors commute through the circuit. The reserved
block is a coherent sum in one Kraus operator, so one must sum the
amplitudes before checking invariance of the output.
-/

section

local instance ccattachInst1 : DecidableEq Env := inferInstance
local instance ccattachInst2 : Fintype Env := inferInstance
local instance ccattachCodeSize (C : LinearCode (ZMod p) I) : Fintype C := Fintype.ofFinite C

variable (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)

open FactoryNoisyCompiledDitTail FactoryChargedDitTail

local notation "In" => JointExtractionFault.Input I p

theorem prepared_scalar (d : I → Source I p) (h : Quality d C ∅) (a : (prepare d).Index) :
    ∃ c : ℂ, (prepare d).op a = c • install (stock C) := by
  choose c hc using fun j => h.1 j (notMem_empty j) (a j)
  refine ⟨∏ j, c j, ?_⟩
  change install (fun j => (d j).ket (a j)) = _
  rw [funext hc]
  ext i j
  simp only [install, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, prod_mul_distrib,
    Matrix.smul_apply]
  ring

variable {waits : List (PrivateReports.Site I p)} {s C q}
  (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)

theorem clean_cut (h : appendCharge H T = 0) (k : Env) (b v) :
    cut b (evalHistory T.steps) k (evalHistory H.steps * install (stock C)) *ᵥ v =
      fun x => ditRun p s C q b (fun a : Unit × W => v a.2) ((), outputSplit.symm (x, k)) := by
  have he := cut_eval b C (evalHistory H.steps) (evalHistory T.steps) k
    (fun a : Unit × W => v a.2) ()
  rw [← historyDit_eq_ditRun_of_charge_zero H T b h]
  exact he

theorem clean_attached (h : appendCharge H T = 0) (k : Env)
    (r : Source I p) (z : r.Label) (v : W → ℂ) :
    slice k (evalHistory T.steps * (attach r).op z * (evalHistory H.steps * install (stock C))) *ᵥ
      v = half s C q k (r.ket z) v := by
  rw [attached_slice, Matrix.sum_mulVec]
  funext y
  simp only [Matrix.smul_mulVec, clean_cut H T h, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, half]

/-- The scalar is independent of the data, including any external reference. -/
theorem clean_source (h : appendCharge H T = 0) (k : Env)
    (r : Source I p) (z : r.Label) (d : I → Source I p) (hd : Quality d C ∅)
    (a : (prepare d).Index) :
    ∃ c : ℂ, ∀ v : W → ℂ,
      slice k (evalHistory T.steps * (attach r).op z * (evalHistory H.steps * (prepare d).op a)) *ᵥ
        v = c • half s C q k (r.ket z) v := by
  obtain ⟨c, hc⟩ := prepared_scalar C d hd a
  refine ⟨c, fun v => ?_⟩
  rw [hc, Matrix.mul_smul, Matrix.mul_smul, map_smul, Matrix.smul_mulVec,
    clean_attached H T h]

variable (C : LinearCode (ZMod p) I)

omit [Fintype I] [DecidableEq I]

theorem inside_smul {v : W → ℂ} (hv : Inside C v) (c : ℂ) : Inside C (c • v) := by
  intro y h
  exact hv y (fun he => h (by simp [he]))

theorem invariant_smul {v : W → ℂ} (hv : Invariant C v) (c : ℂ) : Invariant C (c • v) := by
  intro y z hz
  simp only [Pi.smul_apply, hv y z hz]

theorem stock_inside (v : W → ℂ) (h : ∃ c : ℂ, v = c • syndromeTarget C.toAddSubgroup) :
    Inside C v := by
  obtain ⟨c, rfl⟩ := h
  exact inside_smul C (fun y hy => Classical.byContradiction fun hn =>
    hy (ite_eq_right (show y ∉ C.toAddSubgroup from hn))) c

theorem stock_invariant (v : W → ℂ) (h : ∃ c : ℂ, v = c • syndromeTarget C.toAddSubgroup) :
    Invariant C v := by
  obtain ⟨c, rfl⟩ := h
  classical
  refine invariant_smul C ?_ c
  intro y z hz
  have he : y + z ∈ C.toAddSubgroup ↔ y ∈ C.toAddSubgroup :=
    C.toAddSubgroup.add_mem_cancel_right hz
  exact ite_congr (propext he) (fun _ => rfl) (fun _ => rfl)

end

end

end FTQCLean.AharonovBenOr.NativeReset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeReset JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultSets RecoveryFaultLocations

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "M" => Matrix W W ℂ
local notation "C" => reedSolomon f.points (f.degree + 1)
local notation "D" => reedSolomon f.points (2 * f.degree + 1)
local notation "B" => zeroLabelCode f.points f.nz (2 * f.degree)
local notation "U" => weightedFourierCircuit p f.weights

/-!
## Recognition of clean output columns by the polynomial encoder

First the dit check confines the column to degree d. The physical
Fourier rotation turns this into a translation symmetry. After the
phase check this symmetry and the second support constraint determine
a complementary encoded word, so the inverse rotation lands in the
original quantum code.
-/

def encodeWord : Matrix W Q ℂ := Matrix.of fun x a =>
  polynomialLabelKet f.points f.nz f.degree a x

theorem encodeWord_gram : f.encodeWordᴴ * f.encodeWord = 1 := by
  ext a b
  rw [Matrix.one_apply]
  exact polynomialLabelKet_gram f.points f.inj f.nz (d := f.degree) (by
    have := f.length
    omega) a b

theorem code_orthogonal (z : W) (hz : z ∈ B) (x : W) (hx : x ∈ C) :
    x ⬝ᵥ weightedFourierWord f.weights z = 0 := by
  have he : 2 * f.degree < Fintype.card I := by rw [f.length]; omega
  have hd : Fintype.card I - 2 * f.degree = f.degree + 1 := by rw [f.length]; omega
  have hx' : x ∈ reedSolomon f.points (Fintype.card I - 2 * f.degree) := by rwa [hd]
  have h := (weightedAnnihilator_iff_reedSolomon f.points f.inj f.nz he x).mpr hx' z hz
  calc
    _ = z ⬝ᵥ weightedFourierWord f.weights x := by
      apply Finset.sum_congr rfl
      intro i _
      change x i * ((f.weights i : Q) * z i) = z i * ((f.weights i : Q) * x i)
      ring
    _ = 0 := h

theorem forward_invariant (v : W → ℂ) (h : Inside C v) :
    Invariant B ((U).op *ᵥ v) := by
  let ψ : Unit × W → ℂ := fun a => v a.2
  have ht := referenceFourier_invariant_of_support f.weights B C f.code_orthogonal ψ
    (fun a => h a.2)
  intro x z hz
  have he := ht () x z hz
  rw [referenceWeightedFourier, referenceWord_mulVec, referenceWord_mulVec] at he
  exact he

theorem inverse_encoded (v : W → ℂ) (h : Inside D v) (hv : Invariant B v) :
    ∃ a : Q → ℂ, (U).adjoint.op *ᵥ v = f.encodeWord *ᵥ a := by
  let ψ : Unit × W → ℂ := fun a => v a.2
  have he : 2 * f.degree < Fintype.card I := by rw [f.length]; omega
  have hd : f.degree < Fintype.card I := by omega
  have heq : Fintype.card I - f.degree - 1 = 2 * f.degree := by rw [f.length]; omega
  obtain ⟨η, hη⟩ := exists_jointKet_of_invariant f.points f.inj f.nz he ψ
    (fun a => h a.2) (fun _ => hv)
  obtain ⟨ξ, hξ⟩ := referenceInverseFourier_jointKet f.points f.inj f.nz hd η
  rw [heq, ← hη] at hξ
  refine ⟨fun a => ξ ((), a), ?_⟩
  funext x
  have hx := congrFun hξ ((), x)
  rw [referenceWeightedInverseFourier, referenceWord_mulVec] at hx
  refine hx.trans ?_
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Operator form of arbitrary-input clean reset. -/
def Resets (T : M) : Prop := ∃ L : Matrix Q W ℂ, T = f.encodeWord * L

theorem resets_of_columns (T : M) (h : ∀ v : W → ℂ, ∃ a, T *ᵥ v = f.encodeWord *ᵥ a) :
    f.Resets T := by
  choose a ha using fun i => h (fun x => (1 : M) x i)
  refine ⟨Matrix.of fun b i => a i b, ?_⟩
  ext x i
  calc
    _ = (T * (1 : M)) x i := by rw [Matrix.mul_one]
    _ = _ := congrFun (ha i) x

/-!
## Single-block error spaces for polynomial recovery

The objects of the span are matrices with a whole logical input
column index. A linear combination must use the same coefficients
for every logical value. This keeps the correction statement valid
on entanglement with arbitrary other wires and with an environment.
-/

section

open RecoveryLaneFault

local notation "Op" => Matrix W Q ℂ

def shiftWord (e z : W) : Matrix W W ℂ :=
  QuditPauli.toMatrix (⟨e, z, 0⟩ : QuditPauli p I)

theorem shiftWord_zero : shiftWord (0 : W) 0 = 1 :=
  (QuditPauli.toMatrix (d := p) (ι := I)).map_one

def disturbed (e z : W) : Op := shiftWord e z * f.encodeWord

theorem disturbed_apply (e z u : W) (q : Q) :
    f.disturbed e z u q =
      QuditPauli.phaseChar p (z ⬝ᵥ (u - e)) *
        polynomialLabelKet f.points f.nz f.degree q (u - e) := by
  change (shiftWord e z *ᵥ polynomialLabelKet f.points f.nz f.degree q) u = _
  rw [shiftWord, pauli_mulVec]
  simp

def sector (n : ℕ) : Submodule ℂ Op :=
  Submodule.span ℂ {E | ∃ (S : Finset I) (e z : W), S.card ≤ n ∧ wordSupport e ⊆ S ∧
    wordSupport z ⊆ S ∧ E = f.disturbed e z}

theorem disturbed_mem {S : Finset I} {n : ℕ} (hs : S.card ≤ n) (e z : W)
    (he : wordSupport e ⊆ S) (hz : wordSupport z ⊆ S) :
    f.disturbed e z ∈ f.sector n :=
  Submodule.subset_span ⟨S, e, z, hs, he, hz, rfl⟩

theorem encoder_mem (n : ℕ) : f.encodeWord ∈ f.sector n := by
  have h : wordSupport (0 : W) ⊆ ∅ := by simp [wordSupport]
  have he := f.disturbed_mem (by simp : (∅ : Finset I).card ≤ n) 0 0 h h
  rwa [disturbed, shiftWord_zero, Matrix.one_mul] at he

theorem sector_mono {a b : ℕ} (h : a ≤ b) : f.sector a ≤ f.sector b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨S, e, z, hs, he, hz, rfl⟩
  exact f.disturbed_mem (hs.trans h) _ _ he hz

omit [DecidableEq I] in
private theorem empty_word {e : W} (he : wordSupport e ⊆ ∅) : e = 0 := by
  funext i
  by_contra hn
  exact notMem_empty i (he ((mem_wordSupport e i).mpr hn))

theorem sector_zero {E : Op} (he : E ∈ f.sector 0) : ∃ a : ℂ, E = a • f.encodeWord := by
  suffices h : f.sector 0 ≤ Submodule.span ℂ ({f.encodeWord} : Set Op) by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h he)
    exact ⟨a, ha.symm⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨S, e, z, hs, hx, hz, rfl⟩
  have hS := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
  subst S
  rw [empty_word hx, empty_word hz, disturbed, shiftWord_zero, Matrix.one_mul]
  exact Submodule.subset_span (Set.mem_singleton _)

variable {w : Waits I p} {j : Bool} {n : ℕ}

local notation "Env" => OtherPorts I p

attribute [-instance] CompiledRecoveryAttachment.otherPortsFintype

local instance ccsectorInst1 : Fintype Env := inferInstance

theorem piece_on_shift (k : Piece (f.schedule w j)) (hk : k.masks.charge ≤ n) (hn : n ≤ f.budget)
    {S : Finset I} (hs : S.card ≤ f.budget) (e z : W) (he : wordSupport e ⊆ S)
    (hz : wordSupport z ⊆ S) : k.op f.weights * f.disturbed e z ∈ f.sector n := by
  obtain ⟨r⟩ := f.pieceResponse k hs (hk.trans hn) e z he hz
  have heq : k.op f.weights * f.disturbed e z =
      ∑ a, r.amp a (k.x, k.z) • f.disturbed (r.x a) (r.z a) := by
    ext u q
    rw [disturbed, ← Matrix.mul_assoc, Matrix.sum_apply]
    have h : (k.op f.weights * shiftWord e z) =
        (k.full f.weights e z).submatrix (fun x => ((k.x, k.z), x)) id := by
      rw [← k.mul f.weights e z]
      rfl
    rw [h]
    exact (r.evaluate q (k.x, k.z) u).trans <| sum_congr rfl fun a _ => by
      rw [Matrix.smul_apply, smul_eq_mul, disturbed_apply]
  rw [heq]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (f.disturbed_mem (k.masks.terminal_le_charge.trans hk) _ _ (r.xSupport a) (r.zSupport a))

/-- Operational form of fresh-error confinement, independent of the
arbitrary incoming coherent combination of correctable shifts. -/
theorem recovery_sector {T : M} (ht : T ∈ blockSpace (f.schedule w j) f.weights n)
    (hn : n ≤ f.budget) {E : Op} (he : E ∈ f.sector f.budget) :
    T * E ∈ f.sector n := by
  change E ∈ (f.sector n).comap (post T)
  refine (Submodule.span_le.mpr ?_) he
  rintro _ ⟨S, e, z, hs, hx, hz, rfl⟩
  change T ∈ (f.sector n).comap (pre (f.disturbed e z))
  refine (Submodule.span_le.mpr ?_) ht
  rintro _ ⟨k, hk, rfl⟩
  exact f.piece_on_shift k hk hn hs e z hx hz

end

/-!
## Leading double correction at the boundary of a damaged child

A clean pass has coded range on arbitrary inputs. A pass with faults
acts correctly on the correctable matrix space. With two consecutive
passes sharing a one-fault allowance, the first or the second one is
clean. The resulting operator has one factor acting as a decoder and
another supported on just the newly charged sites. No intermediate
syndrome measurement or extra ideal intervention is used.
-/

section

local notation "Out" => Matrix W Q ℂ
local notation "In" => Matrix Q W ℂ

/-- On every coherent correctable input the record cannot learn the
logical value. No restriction is made on a fully damaged input. -/
def Reads (L : In) : Prop :=
  ∀ E ∈ f.sector f.budget, ∃ c : ℂ, L * E = c • (1 : Matrix Q Q ℂ)

/-- The two factors are shared by all columns of the actual matrix.
In particular they do not depend on a later choice of input state. -/
def Handoff (n : ℕ) (T : M) : Prop :=
  ∃ (E : Out) (L : In), E ∈ f.sector n ∧ f.Reads L ∧ T = E * L

def Confining (n : ℕ) (T : M) : Prop :=
  ∀ E ∈ f.sector f.budget, T * E ∈ f.sector n

theorem reads_of_reset {T : M} (ht : f.Resets T) (hc : f.Confining 0 T) :
    ∃ L, f.Reads L ∧ T = f.encodeWord * L := by
  obtain ⟨L, hL⟩ := ht
  refine ⟨L, ?_, hL⟩
  intro E he
  obtain ⟨a, ha⟩ := f.sector_zero (hc E he)
  refine ⟨a, ?_⟩
  have hh := congrArg (fun F => f.encodeWordᴴ * F) ha
  rw [hL, ← Matrix.mul_assoc, ← Matrix.mul_assoc, f.encodeWord_gram, Matrix.one_mul,
    Matrix.mul_smul, f.encodeWord_gram] at hh
  exact hh

theorem reads_after {T : M} {L : In} {n : ℕ}
    (hl : f.Reads L) (ht : f.Confining n T) (hn : n ≤ f.budget) : f.Reads (L * T) := by
  intro E he
  rw [Matrix.mul_assoc]
  exact hl _ (f.sector_mono hn (ht E he))

theorem handoff_after_clean {T V : M} {n : ℕ}
    (ht : f.Resets T) (hc : f.Confining 0 T) (hv : f.Confining n V) :
    f.Handoff n (V * T) := by
  obtain ⟨L, hl, rfl⟩ := f.reads_of_reset ht hc
  exact ⟨_, L, hv _ (f.encoder_mem f.budget), hl, (Matrix.mul_assoc _ _ _).symm⟩

theorem handoff_before_clean {T V : M} {n : ℕ}
    (ht : f.Confining n T) (hn : n ≤ f.budget) (hv : f.Resets V) (hc : f.Confining 0 V) :
    f.Handoff 0 (V * T) := by
  obtain ⟨L, hl, rfl⟩ := f.reads_of_reset hv hc
  exact ⟨_, _, f.encoder_mem 0, f.reads_after hl ht hn, Matrix.mul_assoc _ _ _⟩

theorem handoff_good {T : M} {n : ℕ} (h : f.Handoff n T) : f.Confining n T := by
  obtain ⟨A, L, ha, hl, rfl⟩ := h
  intro E he
  obtain ⟨c, hc⟩ := hl E he
  rw [Matrix.mul_assoc, hc, Matrix.mul_smul, Matrix.mul_one]
  exact Submodule.smul_mem _ _ ha

/-- This form is also useful when the final physical stage costs zero
columns even though a reserve operation was marked. -/
theorem handoff_both {T V : M} {a b : ℕ} (ha : a ≤ f.budget)
    (ht : f.Confining a T) (hv : f.Confining b V)
    (h : (a = 0 ∧ f.Resets T) ∨ (b = 0 ∧ f.Resets V)) :
    f.Handoff b (V * T) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact f.handoff_after_clean h ht hv
  exact f.handoff_before_clean ht ha h hv

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

/-!
## Counting actual marked events before projecting their ports

This identifies the number of replacements on a branch with the
number of marked times. An idle and a gate on the same site are
charged separately. A replacement with the same operator as the
scheduled gate still counts.
-/

namespace FTQCLean.AharonovBenOr

open AddressedFaultSupport RecoveryFaultSets

section

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

private def stepCost : Step X → ℕ
  | .ideal _ => 0
  | .replaced _ _ _ => 1

private theorem cost_eq (l : List (Step X)) : replacementCount l = (l.map stepCost).sum := by
  induction l with
  | nil => rfl
  | cons g l h => cases g <;> simp [replacementCount, stepCost, h, add_comm]

private theorem marked_cost {K : Type} (b : Bool) (g : AddressedFaultSupport.Gate X)
    (F : K → Matrix (ManyBody.Config X) (ManyBody.Config X) ℂ)
    (h : ∀ k, F k ∈ ManyBody.supportedOperators X g.ports) (a : PatternLabel b K) :
    stepCost (nativePatternStep b g F h a) = if b then 1 else 0 := by
  cases b <;> rfl

variable {gs : List (AddressedFaultSupport.Gate X)} {A : Type} [DecidableEq A]

theorem Replacements.count (d : Replacements gs) (tag : Fin gs.length → A) (F : Finset A)
    (u : (d.realize tag F).Outcome) :
    replacementCount ((d.realize tag F).steps u) =
      (univ.filter fun i => tag i ∈ F).card := by
  rw [cost_eq, NativeKrausPattern.steps, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, NativeKrausPattern.step, marked_cost, marked,
    Finset.sum_boole, Nat.cast_id]

theorem Replacements.zero (d : Replacements gs) (tag : Fin gs.length → A) (F : Finset A)
    (u : (d.realize tag F).Outcome) (h : ∀ i, tag i ∉ F) :
    replacementCount ((d.realize tag F).steps u) = 0 := by
  rw [count]
  simp [h]

end

namespace TwoBlockSumBoundary

open JointExtractionFault RecoveryFaultLocations

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {A : Type} [DecidableEq A] {s : Bool → OwnedRecovery.NativeSchedule I p}
  {order : List I} {m : RecoveryMasks I} {v : OwnedRecovery.NativeSchedule I p}

def DrawFront.Clean (d : DrawFront v m) : Prop :=
  ∀ (a : d.X × d.T) (b : d.Z × d.V),
    appendCharge (d.physical.ditExtract (∅, ()) a.1) (d.physical.ditTail (∅, ()) a.2) = 0 ∧
    appendCharge (d.physical.phaseExtract (∅, ()) a b.1)
      (d.physical.phaseTail (∅, ()) a b.2) = 0

set_option maxHeartbeats 1000000 in
-- Identify all four dependent gate alphabets with their original clocks.
theorem clean_front (clock : PairedClock s order ↪ A) (j : Bool)
    (d : FrontDevices (s j)) (F : Finset A)
    (h : ∀ i : (s j).Clock, clock (.inl ⟨j, i⟩) ∉ F) :
    (realizeFront clock j d F).Clean := by
  let tag := (pairedIncoming clock).tag j
  intro a b
  constructor
  · exact Nat.add_eq_zero_iff.mpr ⟨d.dx.zero (fun i => tag (.inl i)) F a.1
      (fun i => h (.inl i)), d.tx.zero (fun i => tag (.inr (.inl i))) F a.2
        (fun i => h (.inr (.inl i)))⟩
  · exact Nat.add_eq_zero_iff.mpr ⟨d.dz.zero (fun i => tag (.inr (.inr (.inl i)))) F b.1
      (fun i => h (.inr (.inr (.inl i)))),
      d.tz.zero (fun i => tag (.inr (.inr (.inr i)))) F b.2
        (fun i => h (.inr (.inr (.inr i))))⟩

end TwoBlockSumBoundary

end FTQCLean.AharonovBenOr

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeReset JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultSets RecoveryFaultLocations

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "M" => Matrix W W ℂ
local notation "C" => reedSolomon f.points (f.degree + 1)
local notation "D" => reedSolomon f.points (2 * f.degree + 1)
local notation "B" => zeroLabelCode f.points f.nz (2 * f.degree)
local notation "U" => weightedFourierCircuit p f.weights

/-!
## Every clean two-stage work slice resets arbitrary input

This is a property of the concrete extraction, report, correction,
controlled reserve and uncomputation matrices. There is no assumption
on the received vector and no postselection on the syndrome.
-/

section

open AddressedFaultSupport RecoveryLaneFault

local notation "Env" => OtherPorts I p

local instance ccbranchInst1 : Fintype Env := inferInstance

variable {w : Waits I p} {j : Bool} {m : RecoveryMasks I}
  (d : DrawFront (f.schedule w j) m)
  (x z : I → Source I p) (rx rz : Source I p)

def Spare (r : Source I p) (L : LinearCode (ZMod p) I) : Prop :=
  ∀ a, ∃ c : ℂ, r.ket a = c • syndromeTarget L.toAddSubgroup

theorem dit_inside (hx : Quality x C ∅) (hr : Spare rx (zeroLabelCode f.points f.nz f.degree))
    (a : (d.suppliedDit x rx).Index)
    (h : appendCharge (d.physical.ditExtract (∅, ()) a.1.1.1)
      (d.physical.ditTail (∅, ()) a.1.2.1) = 0)
    (v : W → ℂ) : Inside C ((d.suppliedDit x rx).op a *ᵥ v) := by
  let H := d.physical.ditExtract (∅, ()) a.1.1.1
  let T := d.physical.ditTail (∅, ()) a.1.2.1
  obtain ⟨c, hc⟩ := clean_source H T h a.2 rx a.1.2.2 x hx a.1.1.2
  rw [show (d.suppliedDit x rx).op a *ᵥ v = _ from hc v]
  refine inside_smul _ (half_inside _ _ _ _ _ _ ?_) c
  intro y hy
  exact zeroLabelCode_le f.points f.nz f.degree (stock_inside _ _ (hr _) y hy)

theorem phase_in_code (hz : Quality z D ∅) (hr : Spare rz B) (i : d.X × d.T)
    (a : (d.suppliedPhase z rz i).Index)
    (h : appendCharge (d.physical.phaseExtract (∅, ()) i a.1.1.1)
      (d.physical.phaseTail (∅, ()) i a.1.2.1) = 0) (v : W → ℂ) (hv : Invariant B v) :
    Inside D ((d.suppliedPhase z rz i).op a *ᵥ v) ∧
      Invariant B ((d.suppliedPhase z rz i).op a *ᵥ v) := by
  let H := d.physical.phaseExtract (∅, ()) i a.1.1.1
  let T := d.physical.phaseTail (∅, ()) i a.1.2.1
  obtain ⟨c, hc⟩ := clean_source H T h a.2 rz a.1.2.2 z hz a.1.1.2
  rw [show (d.suppliedPhase z rz i).op a *ᵥ v = _ from hc v]
  have hb : B ≤ D := zeroLabelCode_le f.points f.nz (2 * f.degree)
  constructor
  · refine inside_smul _ (half_inside _ _ _ _ _ _ ?_) c
    intro y hy
    exact hb (stock_inside _ _ (hr _) y hy)
  exact invariant_smul _ (half_invariant _ _ _ hb _ _ _ (stock_invariant _ _ (hr _)) hv) c

theorem reset_supplied (h : d.Clean) (hx : Quality x C ∅) (hz : Quality z D ∅)
    (hrx : Spare rx (zeroLabelCode f.points f.nz f.degree)) (hrz : Spare rz B)
    (a : (d.supplied x z rx rz f.weights).Index) :
    f.Resets ((d.supplied x z rx rz f.weights).op a) := by
  let i := d.stage x rx a.1
  let l : d.Z × d.V := (a.2.1.1.1, a.2.1.2.1)
  obtain ⟨h₁, h₂⟩ := h i l
  apply f.resets_of_columns
  intro v
  let X := (d.suppliedDit x rx).op a.1
  let Z := (d.suppliedPhase z rz i).op a.2
  have hxv := f.dit_inside d x rx hx hrx a.1 h₁ v
  have hzv := f.phase_in_code d z rz hz hrz i a.2 h₂ _ (f.forward_invariant _ hxv)
  change ∃ a, ((U).adjoint.op * Z * (U).op * X) *ᵥ v = f.encodeWord *ᵥ a
  simp only [← Matrix.mulVec_mulVec]
  exact f.inverse_encoded _ hzv.1 hzv.2

end

/-!
## Clean reset from the native occurrence ledger

A silent physical window forces both syndrome banks, both reserve
sources, all four histories and the two onsite changes of data frame
to be clean. There is no assumption about measured flags. The
factorization includes every Kraus and private-work record.
-/

section

variable {A : Type} [DecidableEq A] {w : Waits I p} {G : Bool → Type} [∀ b, Fintype (G b)]

theorem quiet_hits {L : Type} [Fintype L] (c : L ↪ A) (F : Finset A) :
    (hits c F).card = 0 ↔ ∀ i, c i ∉ F := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  simp [hits]

theorem target_quiet (c : f.SuppliedClock w G ↪ A) (F : Finset A)
    (d : f.Workshop w G) (h : ∀ i, c i ∉ F) (j b : Bool) :
    Quality (f.ready c F d j b) (f.targetCode b) ∅ := by
  refine ⟨?_, fun i hi => (notMem_empty i hi).elim⟩
  intro i _
  have hx := (quiet_hits (sourcePart c j b i) F).mpr fun u => h (.inl (j, ⟨b, i, u⟩))
  rw [ready, SourceTable.select_clean _ (by omega)]
  exact (d.sources j b i).ideal

theorem prepared_reset (c : f.SuppliedClock w G ↪ A) (F : Finset A)
    (d : f.Workshop w G) (h : ∀ i, c i ∉ F) (j : Bool)
    (hx : Spare (d.reserves j false) (zeroLabelCode f.points f.nz f.degree))
    (hz : Spare (d.reserves j true) B) (a : (f.preparedFront c F d j).Index) :
    f.Resets ((f.preparedFront c F d j).op a) := by
  let t := f.front (bodyPart c) F d.rest j
  have ht : t.Clean :=
    clean_front (bodyPart c) j (d.rest.front j) F (fun i => h (.inr (.inl ⟨j, i⟩)))
  exact f.reset_supplied t _ _ _ _ ht (f.target_quiet c F d h j false)
    (f.target_quiet c F d h j true) hx hz a

/-- Physical recovery before the transversal operation. -/
def correction (c : f.SuppliedClock (withTurns w) G ↪ A) (F : Finset A)
    (d : f.Workshop (withTurns w) G) (j : Bool) : KrausFamily W W :=
  f.realFront (f.front (bodyPart c) F d.rest j) (f.ready c F d j false)
    (f.ready c F d j true) (d.reserves j false) (d.reserves j true)

theorem correction_eq (c : f.SuppliedClock (withTurns w) G ↪ A) (F : Finset A)
    (d : f.Workshop (withTurns w) G) (j : Bool) :
    f.correction c F d j = f.preparedFront c F d j :=
  f.realFront_eq _ _ _ _ _

theorem selected_clean {L : LinearCode (ZMod p) I} {S : Type}
    (d : SourceTable L S) (u : Finset S) (h : u.card = 0) : Spare (d.select u) L := by
  rw [SourceTable.select_clean _ (by omega)]
  exact d.ideal

variable [Nonempty I] (hp : 0 < f.degree)

theorem reserve_quiet (c : f.NativeClock w ↪ A) (F : Finset A) (d : f.NativeStation w)
    (h : ∀ i, c i ∉ F) (j b : Bool) :
    Spare ((f.runStation hp c F d).reserves j b)
      (zeroLabelCode f.points f.nz (f.sourceDegree (!b))) := by
  dsimp only [runStation]
  exact selected_clean _ _ ((quiet_hits (f.reserveClock c j b) F).mpr
    fun v => h (.inr (j, ⟨b, v⟩)))

variable (c : f.NativeClock (withTurns w) ↪ A) (F : Finset A) (d : f.NativeStation (withTurns w))

def liveRepair (j : Bool) :=
  f.correction (f.testedClock c) F (f.runStation hp c F d) j

theorem liveRepair_tp (j : Bool) : (f.liveRepair hp c F d j).IsTP := by
  rw [liveRepair, correction_eq]
  exact f.preparedFront_tp _ _ _ _

/-- Arbitrary-input range of the actual, noiselessly executed recovery. -/
theorem liveRepair_reset (h : (hits c F).card = 0) (j : Bool) :
    ∀ a, f.Resets ((f.liveRepair hp c F d j).op a) := by
  rw [liveRepair, correction_eq]
  have hc := (quiet_hits c F).mp h
  exact f.prepared_reset (f.testedClock c) F (f.runStation hp c F d) (fun i => hc (.inl i)) j
    (f.reserve_quiet hp c F d hc j false) (f.reserve_quiet hp c F d hc j true)

end

/-!
## Noisy leading correction with arbitrary incoming blocks

The strengthened rectangle uses two independent sets of physical
locations, under one joint fault draw. The input to the first pass
can be entangled with the rest of the machine and arbitrarily damaged.
The final support is bounded by the second pass alone.
-/

section

variable {A : Type} [DecidableEq A] {w : Waits I p}
  (c : f.NativeClock w ↪ A) (F : Finset A)

def repairCharge (j : Bool) := paid (f.testedClock c) F j

def gateCharge := (sumDrawColumns (bodyPart (f.testedClock c)) F).card

theorem tested_le : (hits (f.testedClock c) F).card ≤ (hits c F).card := by
  rw [hits, card_filter, hits, card_filter]
  conv_rhs => rw [Fintype.sum_sum_type]
  exact Nat.le_add_right _ _

theorem total_charge : f.repairCharge c F false + f.repairCharge c F true +
    f.gateCharge c F ≤ (hits c F).card :=
  (paid_le (f.testedClock c) F).trans (f.tested_le c F)

theorem repair_le (j : Bool) : f.repairCharge c F j ≤ (hits c F).card := by
  have h := f.total_charge c F
  cases j <;> omega

theorem no_double (h : (hits c F).card ≤ 1) : f.NoDouble (f.testedClock c) F := by
  intro j b i
  exact (source_le (f.testedClock c) F j b i).trans ((f.tested_le c F).trans h)

variable [Nonempty I] (hp : 0 < f.degree)
  (a b : f.NativeClock (withTurns w) ↪ A) (d e : f.NativeStation (withTurns w)) (j : Bool)

theorem liveRepair_space (h : (hits a F).card ≤ 1) :
    ∀ l, (f.liveRepair hp a F d j).op l ∈
      blockSpace (f.schedule (withTurns w) j) f.weights (f.repairCharge a F j) := by
  rw [liveRepair, correction_eq]
  exact f.preparedFront_mem _ _ _ (f.no_double a F h) j

theorem liveRepair_confines (h : (hits a F).card ≤ 1) (hk : 0 < f.budget)
    (l : (f.liveRepair hp a F d j).Index) :
    f.Confining (f.repairCharge a F j) ((f.liveRepair hp a F d j).op l) :=
  fun _ hx => f.recovery_sector (f.liveRepair_space F hp a d j h l)
    ((f.repair_le a F j).trans (h.trans hk)) hx

def doubleRepair :=
  (f.liveRepair hp b F e j).comp (f.liveRepair hp a F d j)

theorem doubleRepair_tp : (f.doubleRepair F hp a b d e j).IsTP :=
  (f.liveRepair_tp hp b F e j).comp (f.liveRepair_tp hp a F d j)

/-- Every physical history factors on the *entire* incoming block.
When the input is correctable, the decoder factor acts by a scalar
on the logical qudit, even if a site or a reserve was faulty. -/
theorem doubleRepair_handoff (hk : 0 < f.budget)
    (h : (hits a F).card + (hits b F).card ≤ 1)
    (l : (f.doubleRepair F hp a b d e j).Index) :
    f.Handoff (f.repairCharge b F j) ((f.doubleRepair F hp a b d e j).op l) := by
  have ha : (hits a F).card ≤ 1 := by omega
  have hb : (hits b F).card ≤ 1 := by omega
  refine f.handoff_both ((f.repair_le a F j).trans (ha.trans hk))
    (f.liveRepair_confines F hp a d j ha hk l.2) (f.liveRepair_confines F hp b e j hb hk l.1) ?_
  by_cases hz : (hits a F).card = 0
  · exact Or.inl ⟨Nat.eq_zero_of_le_zero ((f.repair_le a F j).trans hz.le),
      f.liveRepair_reset hp a F d hz j l.2⟩
  have hz' : (hits b F).card = 0 := by omega
  exact Or.inr ⟨Nat.eq_zero_of_le_zero ((f.repair_le b F j).trans hz'.le),
    f.liveRepair_reset hp b F e hz' j l.1⟩

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
