/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CompiledRecoveryFault

/-!
# Loading the resources of a compiled polynomial recovery half

Targets are supplied at the physical copy inputs. Reserve and private
workspace are initialized at the extraction-to-tail boundary. Exact
local changes to those loads keep their amplitudes and are transported
through the addressed schedules in their original coordinate sets.
-/

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryResourceBoundary

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryLaneFault RecoveryFaultLocations RecoveryFaultSets
open RepeatedExtraction (wordBasis addressedExtraction extractionSchedule)

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
variable {R : Type}

local notation "W" => Word I p
local notation "Raw" => JointExtractionFault.Raw I p
local notation "In" => Input I p
local notation "Out" => Output I p
local notation "Wire" => RepeatedExtraction.Site I I
local notation "Port" => PrivateReports.Site I p

noncomputable local instance codeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

/-- Allocate one uniform code target at each address of the actual
repeated schedule. This is a product of coherent amplitudes. -/
noncomputable def uniformBank (C : LinearCode (ZMod p) I) (t : Raw) : ℂ :=
  ∏ j, syndromeTarget C.toAddSubgroup (t j)

/-- Wire separate target and data kets to the configured input sites.
The external reference simply remains an output index. -/
def loadTargets (ψ : R × W → ℂ) (targets : Raw → ℂ) : R × In → ℂ :=
  fun y => ψ (y.1, (wordBasis y.2).1) * targets (wordBasis y.2).2

/-- Apply the addressed extraction, basis loading of the reserve and
blank tail workspace, and the tail at their actual named sites.
The boundary matrices allow replacements of the loaded resources. -/
noncomputable def loadedHalf (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (U : Matrix In In ℂ) (V : Matrix Out Out ℂ) (targets : Raw → ℂ) (ψ : R × W → ℂ) :
    R × Out → ℂ :=
  fun y =>
    (((eval (tailGates C q s.order) * V).submatrix id (attachTail b) *
      (eval (addressedExtraction s.visits) * U)) *ᵥ
        (fun w : In => loadTargets ψ targets (y.1, w))) y.2

/-- A prepared bank that equals the action of a target-input
operator is wired identically through the rest of the half. -/
theorem loadedHalf_move_target (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (U : Matrix In In ℂ) (V : Matrix Out Out ℂ) (targets faulty : Raw → ℂ) (ψ : R × W → ℂ)
    (h : ∀ r, (fun w : In => loadTargets ψ faulty (r, w)) =
      U *ᵥ (fun w => loadTargets ψ targets (r, w))) :
    loadedHalf s C q b 1 V faulty ψ = loadedHalf s C q b U V targets ψ := by
  funext ⟨r, y⟩
  let A : Matrix In In ℂ := eval (addressedExtraction s.visits)
  let T : Matrix Out In ℂ := (eval (tailGates C q s.order) * V).submatrix id (attachTail b)
  change ((T * (A * 1)) *ᵥ (fun w => loadTargets ψ faulty (r, w))) y =
    ((T * (A * U)) *ᵥ (fun w => loadTargets ψ targets (r, w))) y
  rw [mul_one, h r, Matrix.mulVec_mulVec, Matrix.mul_assoc]

open scoped Classical in
omit [DecidableEq I] in
/-- On the physical target basis the bank has a constant amplitude
precisely when each resident word belongs to the code. -/
theorem uniformBank_apply (C : LinearCode (ZMod p) I) (t : Raw) :
    uniformBank C t = if ∀ j, t j ∈ C then targetAmplitude C else 0 := by
  classical
  by_cases h : ∀ j, t j ∈ C
  · rw [ite_eq_left h]
    simp [uniformBank, targetAmplitude, syndromeTarget, h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The separately loaded product target is exactly the target-indexed
sum in the compiled half, for arbitrary upstream ket and both loaded
resource matrices. -/
theorem loadedHalf_uniform (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (U : Matrix In In ℂ) (V : Matrix Out Out ℂ) (ψ : R × W → ℂ) :
    loadedHalf s C q b U V (uniformBank C) ψ =
      runHalfInput C b (eval (addressedExtraction s.visits) * U)
        (eval (tailGates C q s.order) * V) ψ := by
  classical
  funext ⟨r, y⟩
  let M := (eval (tailGates C q s.order) * V).submatrix id (attachTail b) *
    (eval (addressedExtraction s.visits) * U)
  change (∑ w : In, M y w * loadTargets ψ (uniformBank C) (r, w)) = _
  rw [← Equiv.sum_comp wordBasis.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  let S := Finset.univ.filter (fun t : Raw => ∀ j, t j ∈ C)
  have hS (t : Raw) : t ∈ S ↔ ∀ j, t j ∈ C := by simp [S]
  let f (t : Raw) := M y (wordBasis.symm (x, t)) * (targetAmplitude C * ψ (r, x))
  have hterm (t : Raw) :
      M y (wordBasis.symm (x, t)) * loadTargets ψ (uniformBank C) (r, wordBasis.symm (x,t)) =
        if t ∈ S then f t else 0 := by
    rw [loadTargets, Equiv.apply_symm_apply, uniformBank_apply]
    by_cases h : ∀ j, t j ∈ C <;> simp [h, hS, f, mul_comm]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hfilter : Finset.univ.filter (· ∈ S) = S := by ext t; simp
  rw [hfilter, Finset.sum_subtype S hS]
  exact Equiv.sum_comp
    ({ toFun := fun t : {t : Raw // ∀ j, t j ∈ C} => fun j => ⟨t.val j, t.property j⟩
       invFun := fun t : I → C => ⟨fun j => (t j).val, fun j => (t j).property⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } : {t : Raw // ∀ j, t j ∈ C} ≃ (I → C))
    (fun t : I → C => f (fun j => (t j).val))

/-- With ideal initialization, the newly exposed resource wires
reproduce the existing compiled recovery map exactly. -/
theorem loadedHalf_clean (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (ψ : R × W → ℂ) :
    loadedHalf s C q b 1 1 (uniformBank C) ψ = runInput C q s.visits s.order b ψ := by
  classical
  rw [loadedHalf_uniform, mul_one, mul_one]
  let A : Matrix Out Out ℂ := eval (tailGates C q s.order)
  have hM (x : In) (y : Out) :
      (A.submatrix id (attachTail b) * eval (addressedExtraction s.visits) : Matrix Out In ℂ) y x =
        A y (loaded s.visits b x) := by
    rw [addressedExtraction, FeedbackGate.eval_addressed]
    simp only [Matrix.mul_apply, Qudit.permMatrix_apply, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.submatrix_apply, id_eq]
    rfl
  funext ⟨r, y⟩
  change (∑ x : W, ∑ t : I → C,
    (A.submatrix id (attachTail b) * eval (addressedExtraction s.visits) : Matrix Out In ℂ) y
      (wordBasis.symm (x, fun j => (t j).val)) * (targetAmplitude C * ψ (r, x))) = _
  simp_rw [hM]
  rfl

/-- Only reserve, padded inputs and workspace are newly allocated here.
The actual data and report words arrive from extraction. -/
abbrev TailResource (I : Type) (p : ℕ) [Fintype I] [Fact p.Prime] :=
  {s : PrivateReports.Site I p //
    s.2 ≠ .inr 0 ∧ ∀ j i, s ≠ PrivateReports.rawSite j i}

/-- One bad initialization, with its position distinguished from the
other load. A target bank entry acts at its original copy input. A
tail entry acts where its reserve value or blank was attached. -/
inductive LoadFault (I : Type) (p : ℕ) [Fintype I] [Fact p.Prime] where
  | clean
  | target (copy i : I) (K : Matrix (ZMod p) (ZMod p) ℂ)
  | tail (site : TailResource I p) (a : ZMod p → ℂ)

/-- The matrix for replacing a known fresh basis value by an arbitrary
ket, including one unnormalized Kraus column. -/
noncomputable def replaceBasis (b : ZMod p) (a : ZMod p → ℂ) :
    Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun y x => if x = b then a y else 0

def LoadFault.targetSites : LoadFault I p → Finset I
  | .target _ i _ => {i}
  | _ => ∅

def LoadFault.tailSites : LoadFault I p → Finset I
  | .tail s _ => {s.val.1}
  | _ => ∅

noncomputable def LoadFault.inputOp : LoadFault I p → Matrix In In ℂ
  | .target j i K => ManyBody.placeAt (some j, i) K
  | _ => 1

noncomputable def LoadFault.tailOp (b : W) : LoadFault I p → Matrix Out Out ℂ
  | .tail s a =>
    ManyBody.placeAt s.val (replaceBasis (if s.val.2 = .inr 1 then b s.val.1 else 0) a)
  | _ => 1

theorem LoadFault.input_supported (f : LoadFault I p) :
    f.inputOp ∈ ManyBody.supportedOperators (fun _ : Wire => ZMod p) (columns f.targetSites) := by
  cases f with
  | target j i K =>
    apply ManyBody.supportedOperators_mono _ (ManyBody.placeAt_mem_supportedOperators _ _)
    exact Finset.singleton_subset_iff.mpr ((mem_columns _ _).mpr (Finset.mem_singleton_self i))
  | clean | tail => exact one_mem _

theorem LoadFault.tail_supported (b : W) (f : LoadFault I p) :
    f.tailOp b ∈ ManyBody.supportedOperators (fun _ : Port => ZMod p) (laneRegion f.tailSites) := by
  cases f with
  | tail s a =>
    apply ManyBody.supportedOperators_mono _ (ManyBody.placeAt_mem_supportedOperators _ _)
    exact Finset.singleton_subset_iff.mpr ((mem_laneRegion _ _).mpr
      (Finset.mem_singleton_self s.val.1))
  | clean | target => exact one_mem _

/-- On every actual incoming raw record and data word, the selected
resource address has its specified reserved basis value or zero. -/
theorem tailResource_value (s : TailResource I p) (b : W) (x : In) :
    attachTail b x s.val = if s.val.2 = .inr 1 then b s.val.1 else 0 := by
  rcases s with ⟨⟨i, s⟩, hd, hr⟩
  rcases s with s | k
  · cases s with
    | raw j =>
      cases j with
      | none => rfl
      | some j => exact (hr i j rfl).elim
    | data j => rfl
    | product j => rfl
    | factor => rfl
    | coefficient => rfl
  · fin_cases k
    · exact (hd rfl).elim
    · rfl
    · rfl

open scoped Classical in
/-- The faulty column is a genuine replacement of the initialized
basis value. It preserves every still-live address and multiplies
each possible newly initialized dit by its original amplitude. -/
theorem tailLoad_column (s : TailResource I p) (b : W) (a : ZMod p → ℂ)
    (x : In) (y : Out) :
    (LoadFault.tail (I := I) (p := p) s a).tailOp b y (attachTail b x) =
      if ∀ u ≠ s.val, y u = attachTail b x u then a (y s.val) else 0 := by
  change ManyBody.placeAt s.val
    (replaceBasis (if s.val.2 = .inr 1 then b s.val.1 else 0) a) y (attachTail b x) = _
  rw [ManyBody.placeAt_apply, replaceBasis, Matrix.of_apply, tailResource_value, ite_eq_left rfl]

/-- A target replacement changes the ket at the specified copy
address. The data word and all other target entries stay live. -/
theorem targetLoad_apply (j i : I) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (ψ : R × W → ℂ) (targets : Raw → ℂ) (r : R) (x : W) (t : Raw) :
    (LoadFault.inputOp (.target j i K) *ᵥ (fun w => loadTargets ψ targets (r, w)))
      (wordBasis.symm (x, t)) =
    ψ (r, x) * ∑ a, K (t j i) a * targets (Function.update t j (Function.update (t j) i a)) := by
  change (ManyBody.placeAt (some j, i) K *ᵥ (fun w => loadTargets ψ targets (r, w)))
    (wordBasis.symm (x, t)) = _
  rw [ManyBody.placeAt_mulVec_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have he :
      Function.update (wordBasis.symm (x, t)) (some j, i) a =
        wordBasis.symm (x, Function.update t j (Function.update (t j) i a)) := by
    funext ⟨j', i'⟩
    cases j' with
    | none => simp [wordBasis, Function.update_of_ne]
    | some j' =>
      by_cases hj : j' = j
      · subst j'
        by_cases hi : i' = i
        · subst i'
          simp [wordBasis]
        · have hn : (some j, i') ≠ (some j, i) := fun h => hi (congrArg Prod.snd h)
          simp [wordBasis, Function.update_of_ne hn, Function.update_of_ne hi]
      · have hn : (some j', i') ≠ (some j, i) := fun h => hj (Option.some.inj (congrArg Prod.fst h))
        simp [wordBasis, Function.update_of_ne hn, Function.update_of_ne hj]
  rw [he, loadTargets, Equiv.apply_symm_apply]
  exact mul_left_comm _ _ _

private theorem commute_input (s : Schedule I) (D : Finset I) (U : Matrix In In ℂ)
    (hU : U ∈ ManyBody.supportedOperators (fun _ : Wire => ZMod p) (columns D)) :
    ∃ E ∈ ManyBody.supportedOperators (fun _ : Wire => ZMod p) (columns D),
      eval (addressedExtraction s.visits) * U = E * eval (addressedExtraction s.visits) := by
  let gs := addressedExtraction (p := p) s.visits
  let A := eval gs
  refine ⟨A * U * Aᴴ, ?_, ?_⟩
  · exact ManyBody.supportedOperators_mono
      (forward_subset_of_closed gs (Finset.Subset.rfl) (extraction_columns_closed D s.visits))
      (eval_conj_mem_forward gs hU)
  · change A * U = (A * U * Aᴴ) * A
    have h : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp (eval_unitary gs)
    rw [Matrix.mul_assoc (A * U), h, mul_one]

private theorem commute_tail (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (D : Finset I) (V : Matrix Out Out ℂ)
    (hV : V ∈ ManyBody.supportedOperators (fun _ : Port => ZMod p) (laneRegion D)) :
    ∃ E ∈ ManyBody.supportedOperators (fun _ : Port => ZMod p) (laneRegion D),
      eval (tailGates C q s.order) * V = E * eval (tailGates C q s.order) := by
  let gs := tailGates C q s.order
  let A := eval gs
  refine ⟨A * V * Aᴴ, ?_, ?_⟩
  · apply ManyBody.supportedOperators_mono _ (eval_conj_mem_forward gs hV)
    apply forward_subset_of_closed gs (Finset.Subset.rfl)
    intro g hg
    exact laneRegion_closed D g (tailWithWaits_ports C q s.order [] g (List.mem_append_left _ hg))
  · change A * V = (A * V * Aᴴ) * A
    have h : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp (eval_unitary gs)
    rw [Matrix.mul_assoc (A * V), h, mul_one]

/-- The target disturbance shares the incoming shift's radius budget.
Reserve and workspace disturbances occur after that test. Both types
of loaded resource error are charged to the outgoing coordinate set,
with actual raw amplitudes intact. -/
theorem loadedHalf_weyl (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (D F : Finset I) (U : Matrix In In ℂ) (V : Matrix Out Out ℂ)
    (hU : U ∈ ManyBody.supportedOperators (fun _ : Wire => ZMod p) (columns D))
    (hV : V ∈ ManyBody.supportedOperators (fun _ : Port => ZMod p) (laneRegion F))
    (e z : W) (he : phaseBudget D e ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C) :
    loadedHalf s C q b U V (uniformBank C) (dataWeyl e z ψ) ∈
      weylSetSpan (D ∪ F) (dataWeyl 0 z ψ) := by
  obtain ⟨M, hM, hEq⟩ := commute_input s D U hU
  obtain ⟨N, hN, hEq'⟩ := commute_tail s C q F V hV
  rw [loadedHalf_uniform, hEq, hEq', runHalfInput_weyl C e z b _ _ ψ hψ, runHalf_tail_mul]
  have ht : ∀ y, dataWeyl 0 z ψ y ≠ 0 → y.2 ∈ C := by
    rintro ⟨r, x⟩ hx
    apply hψ (r, x)
    intro h
    exact hx (by simp [dataWeyl, h])
  have h := runHalf_columnFactor C q s D M hM e b he hd
    (fun y => dataWeyl 0 z ψ (y.1, y.2.val))
  rw [extendCode_restrict C _ ht] at h
  exact outputAction_union D F N hN _ _ h

end FTQCLean.AharonovBenOr.RecoveryResourceBoundary
