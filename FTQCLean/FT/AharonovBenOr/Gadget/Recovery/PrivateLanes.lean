/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PhaseExtractionFaults

/-!
# Coherent faults in a private lane

Faults inside a private lane of the recovery, and the radius of the composition of the complementary
recoveries.
-/

/-!
## Radius for composing the complementary recovery halves

The ideal halves use the existing supplied-target SUM instrument and
reversible correction. Fixed branches retain their actual target
coefficients. The one faulty copy SUM is in the repeated-extraction
half. Both choices of faulty half require one unit of phase headroom.
-/

section

open Matrix QuantumCircuit FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.JointPhaseExtractionFault

open JointExtractionFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

/-- An ideal dit half, sliced at its actual raw result. The SUM target
is supplied and the existing reversible feedback is ideal. -/
noncomputable def idealDitBranch {R : Type} (C : LinearCode (ZMod p) I) (raw : Word I p) :
    (R × Word I p → ℂ) →ₗ[ℂ] (R × Word I p → ℂ) where
  toFun ψ y := (coherentDitCorrection (R := Unit) C).mulVec
    (fun x => ψ (y.1, x.2)) (((), y.2), raw)
  map_add' ψ φ := by
    funext ⟨r, x⟩
    exact congrFun (Matrix.mulVec_add _ _ _) (((), x), raw)
  map_smul' a ψ := by
    funext ⟨r, x⟩
    exact congrFun (Matrix.mulVec_smul _ _ _) (((), x), raw)

/-- An ideal dit half removes the shifts. The input phase remains on the
data, and the entire raw coefficient survives, including its zeros. -/
theorem idealDitBranch_dataWeyl {R : Type} (C : LinearCode (ZMod p) I) (raw a z : Word I p)
    (ψ : R × Word I p → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C)
    (ha : ((2 * hammingNorm a + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (Word I p))) :
    idealDitBranch C raw (dataWeyl a z ψ) =
      syndromeTarget C.toAddSubgroup (raw - a) • dataWeyl 0 z ψ := by
  funext ⟨r, x⟩
  let φ : Unit × Word I p → ℂ := fun u => dataWeyl 0 z ψ (r, u.2)
  have hφ (u : Unit × Word I p) (hu : φ u ≠ 0) : u.2 ∈ C := by
    apply hψ (r, u.2)
    intro h
    apply hu
    simp [φ, dataWeyl, h]
  have hin : (fun u : Unit × Word I p => dataWeyl a z ψ (r, u.2)) =
      (forwardMatrix (dataTranslation a)).mulVec φ := by
    funext ⟨u, d⟩
    rw [forwardMatrix_mulVec]
    change dataWeyl a z ψ (r, d) = dataWeyl 0 z ψ (r, d + -a)
    simp only [dataWeyl, sub_eq_add_neg, neg_zero, add_zero]
  change (coherentDitCorrection (R := Unit) C).mulVec _ (((), x), raw) =
    syndromeTarget C.toAddSubgroup (raw - a) * dataWeyl 0 z ψ (r, x)
  rw [hin, coherentDitCorrection_recovers C a φ hφ ha]
  exact mul_comm _ _

/-- One raw branch of the ideal conjugate half. The inverse Fourier
gate is applied to the data in every branch. -/
noncomputable def idealPhaseBranch {R : Type} (c : I → (ZMod p)ˣ)
    (C : LinearCode (ZMod p) I) (raw : Word I p) :
    (R × Word I p → ℂ) →ₗ[ℂ] (R × Word I p → ℂ) :=
  (wordAction (weightedFourierCircuit p c).adjoint.op).comp
    ((idealDitBranch C raw).comp (wordAction (weightedFourierCircuit p c).op))

/-- The ideal complementary half removes the phase label of a mixed Weyl
in radius, leaving its shift, the ordering phase and the raw coefficient. -/
theorem idealPhaseBranch_dataWeyl {R : Type} (c : I → (ZMod p)ˣ)
    (C : LinearCode (ZMod p) I) (raw a z : Word I p) (ψ : R × Word I p → ℂ)
    (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (hz : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (Word I p))) :
    let e := weightedFourierPhaseShift p c z
    idealPhaseBranch c C raw (dataWeyl a z ψ) =
      (QuditPauli.phaseChar p (forwardPhase c a ⬝ᵥ e) *
        syndromeTarget C.toAddSubgroup (raw - e)) • dataWeyl a 0 ψ := by
  intro e
  have he : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (C : Set (Word I p)) := by
    simpa [e, hammingNorm_weightedFourierPhaseShift] using hz
  have ha : inverseShift c (forwardPhase c a) = a := by
    funext i
    change (c i : ZMod p) * a i / (c i : ZMod p) = a i
    field_simp [(c i).ne_zero]
  have h0 : inversePhase c (0 : Word I p) = 0 := funext fun i => mul_zero _
  have hu : wordAction (weightedFourierCircuit p c).adjoint.op
      (wordAction (weightedFourierCircuit p c).op ψ) = ψ := by
    have h : (weightedFourierCircuit p c).opᴴ * (weightedFourierCircuit p c).op = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (weightedFourierCircuit p c).op_mem_unitaryGroup
    rw [← wordAction_mul, UnitaryCircuit.op_adjoint, h]
    funext ⟨r, x⟩
    exact congrFun (Matrix.one_mulVec _) x
  rw [idealPhaseBranch, LinearMap.comp_apply, LinearMap.comp_apply, forwardFourier_dataWeyl,
    map_smul, idealDitBranch_dataWeyl C _ e _ _ hψ he]
  simp only [map_smul]
  rw [inverseFourier_dataWeyl, hu, ha, h0]
  simp only [dotProduct_zero, neg_zero, AddChar.map_zero_eq_one, one_smul, smul_smul]
  rfl

/-- One extra data phase term at the faulty coordinate is enough headroom
for either ordering of the faulty and ideal halves. -/
theorem hammingNorm_add_single_le (z : Word I p) (i : I) (b : ZMod p) :
    hammingNorm (Pi.single i b + z) ≤ hammingNorm z + 1 := by
  have h : hammingNorm (Pi.single i b : Word I p) ≤ 1 := by
    by_cases hb : b = 0
    · simp [hb]
    · simp [hammingNorm_single i hb]
  exact (hammingNorm_add_le _ _).trans (by omega)

/-- Read the data of one physical raw branch, by its actual basis
inclusion. A composed branch can reattach the same record using `atRaw`. -/
noncomputable def branchData {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : Word I p) (raw : Raw I p) :
    (R × Output I p → ℂ) →ₗ[ℂ] (R × Word I p → ℂ) where
  toFun ψ y := ψ (y.1, PrivateReports.reported C q ((y.2, b), raw))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem branchData_atRaw {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : Word I p) (raw : Raw I p) (ψ : R × Word I p → ℂ) :
    branchData C q b raw (atRaw C q b raw ψ) = ψ := by
  funext ⟨r, x⟩
  change (if PrivateReports.reported C q ((x, b), raw) =
    PrivateReports.reported C q ((x, b), raw) then ψ (r, x) else 0) = ψ (r, x)
  rw [ite_eq_left rfl]

/-- With the dit half ideal, its exact first raw coefficient is carried
as part of the ket into the faulty phase half. This direction needs
phase headroom and the ordinary dit radius. -/
theorem idealDit_then_phase_input {R : Type} (c : I → (ZMod p)ˣ)
    (C : LinearCode (ZMod p) I) (raw e z : Word I p) (ψ : R × Word I p → ℂ)
    (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C)
    (he : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (Word I p))) :
    let ψ' := syndromeTarget C.toAddSubgroup (raw - e) • ψ
    wordAction (weightedFourierCircuit p c).op (idealDitBranch C raw (dataWeyl e z ψ)) =
      wordAction (forwardMatrix (Equiv.addRight (weightedFourierPhaseShift p c z)))
        (wordAction (weightedFourierCircuit p c).op ψ') := by
  intro ψ'
  rw [idealDitBranch_dataWeyl C raw e z ψ hψ he, ← phase_dataWeyl,
    ← map_smul (wordAction (syndromePhaseError p z)), forwardFourier_phaseInput]

end FTQCLean.AharonovBenOr.JointPhaseExtractionFault

end

/-!
## Coherent recovery faults within a private lane

A lane-local operator may change the raw records, reserve, or scratch.
Its data action on a recovered product ket is a single-coordinate Weyl
span with spectator-dependent coefficients. This span also supports a
final weighted inverse Fourier layer and selection of an actual record.
-/

section

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryLaneFault

open JointExtractionFault JointPhaseExtractionFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

/-- Apply a physical operator to a recovery output and keep the live reference. -/
def outputAction {R : Type} (M : Matrix (Output I p) (Output I p) ℂ) :
    (R × Output I p → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) where
  toFun ψ y := M.mulVec (fun x => ψ (y.1, x)) y.2
  map_add' ψ φ := by
    funext ⟨r, y⟩
    exact congrFun (Matrix.mulVec_add _ _ _) y
  map_smul' a ψ := by
    funext ⟨r, y⟩
    exact congrFun (Matrix.mulVec_smul _ _ _) y

/-- Read a product of the logical/reference ket and an arbitrary
coherent spectator ket in the physical output basis. -/
def dataSpectator {R : Type} (ψ : R × Word I p → ℂ) (η : OtherPorts I p → ℂ) :
    R × Output I p → ℂ :=
  fun y => ψ (y.1, readData y.2) * η (outputSplit y.2).2

/-- Each generator changes only the indicated data site. Its coefficient
can vary across the entire retained spectator configuration. -/
noncomputable def laneWeylSpan {R : Type} (i : I) (ψ : R × Word I p → ℂ) :
    Submodule ℂ (R × Output I p → ℂ) :=
  Submodule.span ℂ (Set.range fun d : (ZMod p × ZMod p) × (OtherPorts I p → ℂ) =>
    dataSpectator (dataWeyl (Pi.single i d.1.1) (Pi.single i d.1.2) ψ) d.2)

/-- Evaluate the exact Weyl phase and shift on any finite word. -/
theorem pauli_mulVec {S : Type} [Fintype S] [DecidableEq S] (P : QuditPauli p S)
    (ψ : (S → ZMod p) → ℂ) (y : S → ZMod p) :
    (QuditPauli.toMatrix P).mulVec ψ y =
      (QuditPauli.phaseChar p P.phase * QuditPauli.phaseChar p (P.z ⬝ᵥ (y - P.x))) *
        ψ (y - P.x) := by
  classical
  change (∑ x, QuditPauli.toMatrix P y x * ψ x) = _
  have h (x : S → ZMod p) : y = x + P.x ↔ x = y - P.x :=
    ⟨fun hx => eq_sub_of_add_eq hx.symm, fun hx => by rw [hx, sub_add_cancel]⟩
  simp only [QuditPauli.toMatrix_apply, h, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem readData_pauli {i : I} (P : QuditPauli p (PrivateReports.Site I p))
    (hP : P.support ⊆ PrivateReports.laneSites i) :
    readData P.x = Pi.single i (readData P.x i) ∧
      readData P.z = Pi.single i (readData P.z i) := by
  have hz (j : I) (hj : j ≠ i) :
      readData P.x j = 0 ∧ readData P.z j = 0 := by
    have ho : (j, .inr 0) ∉ P.support := fun hs =>
      hj ((PrivateReports.mem_laneSites i _).mp (hP hs))
    simpa only [GenPauli.mem_support, not_or, not_not, readData] using ho
  constructor
  · funext j
    by_cases h : j = i
    · subst j
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, (hz j h).1]
  · funext j
    by_cases h : j = i
    · subst j
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, (hz j h).2]

private def onlyData (x : Word I p) : Output I p := setData 0 x

omit [DecidableEq I] in
private theorem readData_sub (x y : Output I p) : readData (x - y) = readData x - readData y := rfl

private theorem data_split (y : Output I p) : y = onlyData (readData y) + setData y 0 := by
  funext ⟨i, s⟩
  by_cases h : s = .inr 0
  · subst s
    simp [onlyData, setData, readData]
  · simp [onlyData, setData, h]

private theorem dotProduct_onlyData (v : Output I p) (x : Word I p) :
    v ⬝ᵥ onlyData x = readData v ⬝ᵥ x := by
  classical
  simp only [dotProduct, Fintype.sum_prod_type, onlyData, setData, Pi.zero_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, readData]

private theorem spectator_rebuild (y : Output I p) :
    (outputSplit (I := I) (p := p)).symm (0, (outputSplit y).2) = setData y 0 := by
  funext ⟨i, s⟩
  by_cases h : s = .inr 0
  · subst s
    rfl
  · simp [outputSplit, setData, h]

private theorem setData_sub (y a : Output I p) :
    setData (setData y 0 - a) 0 = setData (y - a) 0 := by
  funext ⟨i, s⟩
  by_cases h : s = .inr 0 <;> simp [setData, h]

private theorem spectator_sub (y a : Output I p) :
    (outputSplit (setData y 0 - a)).2 = (outputSplit (y - a)).2 := by
  funext s
  change setData y 0 s.val - a s.val = y s.val - a s.val
  rw [setData]
  simp only [ite_eq_right s.property]

/-- A physical Weyl factors across the data coordinates and every other
output port. Each coefficient includes the full spectator Weyl phase. -/
theorem outputPauli_dataSpectator {R : Type} (P : QuditPauli p (PrivateReports.Site I p))
    (ψ : R × Word I p → ℂ) (η : OtherPorts I p → ℂ) :
    ∃ ζ : OtherPorts I p → ℂ,
      outputAction (QuditPauli.toMatrix P) (dataSpectator ψ η) =
        dataSpectator (dataWeyl (readData P.x) (readData P.z) ψ) ζ := by
  classical
  let ζ : OtherPorts I p → ℂ := fun w =>
    let v := outputSplit.symm (0, w) - P.x
    QuditPauli.phaseChar p P.phase *
      QuditPauli.phaseChar p (P.z ⬝ᵥ setData v 0) * η (outputSplit v).2
  refine ⟨ζ, ?_⟩
  funext ⟨r, y⟩
  change (QuditPauli.toMatrix P).mulVec (fun w => dataSpectator ψ η (r, w)) y = _
  rw [pauli_mulVec]
  have hdot : P.z ⬝ᵥ (y - P.x) =
      (readData P.z ⬝ᵥ readData (y - P.x)) + P.z ⬝ᵥ setData (y - P.x) 0 := by
    conv_lhs => rw [data_split (y - P.x)]
    rw [dotProduct_add, dotProduct_onlyData]
  simp only [dataSpectator, dataWeyl, ζ, spectator_rebuild, setData_sub, spectator_sub,
    hdot, readData_sub, AddChar.map_add_eq_mul]
  ring

private theorem lanePauli_action {R : Type} (i : I)
    (P : QuditPauli p (PrivateReports.Site I p)) (hP : P.support ⊆ PrivateReports.laneSites i)
    (ψ : R × Word I p → ℂ) (η : OtherPorts I p → ℂ) :
    outputAction (QuditPauli.toMatrix P) (dataSpectator ψ η) ∈ laneWeylSpan i ψ := by
  obtain ⟨hx, hz⟩ := readData_pauli P hP
  obtain ⟨ζ, heq⟩ := outputPauli_dataSpectator P ψ η
  rw [heq, hx, hz]
  exact Submodule.subset_span ⟨((readData P.x i, readData P.z i), ζ), rfl⟩

/-- A physical lane fault, with arbitrary local operator and arbitrary
live reference, takes the factored recovery output into the Weyl span. -/
theorem outputAction_mem_laneWeylSpan {R : Type} (i : I)
    (M : Matrix (Output I p) (Output I p) ℂ)
    (hM : M ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
      (PrivateReports.laneSites i))
    (ψ : R × Word I p → ℂ) (η : OtherPorts I p → ℂ) :
    outputAction M (dataSpectator ψ η) ∈ laneWeylSpan i ψ := by
  classical
  let L : Matrix (Output I p) (Output I p) ℂ →ₗ[ℂ] (R × Output I p → ℂ) :=
    { toFun := fun A => outputAction A (dataSpectator ψ η)
      map_add' := by
        intro A B
        funext ⟨r, y⟩
        exact congrFun (Matrix.add_mulVec _ _ _) y
      map_smul' := by
        intro a A
        funext ⟨r, y⟩
        exact congrFun (Matrix.smul_mulVec _ _ _) y }
  have hs := GenPauli.span_toMatrix_support_subset (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p) (PrivateReports.laneSites (p := p) i)
  have hm : M ∈ Submodule.span ℂ ((fun P : QuditPauli p (PrivateReports.Site I p) =>
      QuditPauli.toMatrix P) '' {P | P.support ⊆ PrivateReports.laneSites i}) := by
    rw [hs]
    exact hM
  change M ∈ (laneWeylSpan i ψ).comap L
  refine (Submodule.span_le.mpr ?_) hm
  rintro _ ⟨P, hP, rfl⟩
  exact lanePauli_action i P hP ψ η

/-- The spectator ket recording one uncompromised report and reserve. -/
noncomputable def intactSpectator (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : Word I p) (raw : Raw I p) : OtherPorts I p → ℂ :=
  fun x => if x = (outputSplit (PrivateReports.reported C q ((0, b), raw))).2 then 1 else 0

theorem atRaw_dataSpectator {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : Word I p) (raw : Raw I p) (ψ : R × Word I p → ℂ) :
    atRaw C q b raw ψ = dataSpectator ψ (intactSpectator C q b raw) := by
  classical
  funext ⟨r, y⟩
  have hent (x : Word I p) :
      (outputSplit (PrivateReports.reported C q ((x, b), raw))).2 =
        (outputSplit (PrivateReports.reported C q ((0, b), raw))).2 := by
    rw [← setData_reported C q x 0 b raw]
    funext s
    exact ite_eq_right s.property
  have hh : y = PrivateReports.reported C q ((readData y, b), raw) ↔
      (outputSplit y).2 = (outputSplit (PrivateReports.reported C q ((0, b), raw))).2 := by
    constructor
    · intro he
      exact (congrArg (fun w => (outputSplit w).2) he).trans (hent _)
    · intro he
      apply outputSplit.injective
      exact Prod.ext rfl (he.trans (hent _).symm)
  change (if y = PrivateReports.reported C q ((readData y, b), raw)
    then ψ (r, readData y) else 0) = ψ (r, readData y) * intactSpectator C q b raw (outputSplit y).2
  rw [if_congr hh rfl rfl]
  unfold intactSpectator
  split_ifs <;> simp only [mul_one, mul_zero]

/-- An intact-record #93 branch is also in the span that allows
arbitrary changes to that record's spectator sites. -/
theorem recordedDataSpan_le_laneWeylSpan {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : Word I p) (raw : Raw I p) (i : I) (ψ : R × Word I p → ℂ) :
    recordedDataSpan C q b raw i ψ ≤ laneWeylSpan i ψ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨a, z⟩, rfl⟩
  change atRaw C q b raw (dataWeyl (Pi.single i a) (Pi.single i z) ψ) ∈ _
  rw [atRaw_dataSpectator]
  exact Submodule.subset_span ⟨((a, z), intactSpectator C q b raw), rfl⟩

theorem onData_dataSpectator {R : Type} (M : Matrix (Word I p) (Word I p) ℂ)
    (ψ : R × Word I p → ℂ) (η : OtherPorts I p → ℂ) :
    onData M (dataSpectator ψ η) = dataSpectator (wordAction M ψ) η := by
  funext ⟨r, y⟩
  have henv (x : Word I p) : (outputSplit (setData y x)).2 = (outputSplit y).2 := by
    funext s
    exact ite_eq_right s.property
  have hd (x : Word I p) : readData (setData y x) = x := by
    funext j
    simp [readData, setData]
  change M.mulVec (fun x => ψ (r, readData (setData y x)) * η (outputSplit (setData y x)).2)
    (readData y) = (M.mulVec fun x => ψ (r, x)) (readData y) * η (outputSplit y).2
  simp only [hd, henv, Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem inverseFourier_laneWeylSpan {R : Type} (c : I → (ZMod p)ˣ) (i : I)
    (ψ : R × Word I p → ℂ) (w : R × Output I p → ℂ)
    (hw : w ∈ laneWeylSpan i (wordAction (weightedFourierCircuit p c).op ψ)) :
    onData (weightedFourierCircuit p c).adjoint.op w ∈ laneWeylSpan i ψ := by
  let L := onData (R := R) (weightedFourierCircuit p c).adjoint.op
  change w ∈ (laneWeylSpan i ψ).comap L
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨⟨⟨a, z⟩, η⟩, rfl⟩
  change onData _ (dataSpectator (dataWeyl (Pi.single i a) (Pi.single i z)
    (wordAction (weightedFourierCircuit p c).op ψ)) η) ∈ laneWeylSpan i ψ
  rw [onData_dataSpectator, inverseFourier_dataWeyl, wordFourier_cancel,
    inverseShift_single, inversePhase_single]
  have hs (scalar : ℂ) (v : R × Word I p → ℂ) : dataSpectator (scalar • v) η =
      scalar • dataSpectator v η := by
    funext y
    simp only [dataSpectator, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hs]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨((z / (c i : ZMod p), -(c i : ZMod p) * a), η), rfl⟩)

/-- A fixed raw projection filters the spectator ket of a factorized
input while preserving its data/reference ket. -/
theorem selectRaw_dataSpectator {R : Type} (raw : Raw I p) (ψ : R × Word I p → ℂ)
    (η : OtherPorts I p → ℂ) :
    ∃ ζ : OtherPorts I p → ℂ, selectRaw raw (dataSpectator ψ η) = dataSpectator ψ ζ := by
  classical
  let ζ : OtherPorts I p → ℂ := fun u =>
    if PrivateReports.readRaw (outputSplit.symm (0, u)) = raw then η u else 0
  refine ⟨ζ, ?_⟩
  have hr (y : Output I p) :
      PrivateReports.readRaw (outputSplit.symm (0, (outputSplit y).2)) =
        PrivateReports.readRaw y := by
    rw [spectator_rebuild]
    rfl
  funext ⟨r, y⟩
  simp only [selectRaw, LinearMap.coe_mk, AddHom.coe_mk, dataSpectator, ζ, hr, mul_ite, mul_zero]

/-- Selecting the actual raw record only restricts spectator coefficients.
This includes branches whose raw report was changed by the fault. -/
theorem selectRaw_laneWeylSpan {R : Type} (i : I) (ψ : R × Word I p → ℂ)
    (raw : Raw I p) (w : R × Output I p → ℂ) (hw : w ∈ laneWeylSpan i ψ) :
    selectRaw raw w ∈ laneWeylSpan i ψ := by
  classical
  change w ∈ (laneWeylSpan i ψ).comap (selectRaw raw)
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨⟨⟨a, z⟩, η⟩, rfl⟩
  change selectRaw raw (dataSpectator (dataWeyl (Pi.single i a) (Pi.single i z) ψ) η) ∈
    laneWeylSpan i ψ
  obtain ⟨ζ, h⟩ := selectRaw_dataSpectator raw (dataWeyl (Pi.single i a) (Pi.single i z) ψ) η
  rw [h]
  exact Submodule.subset_span ⟨((a, z), ζ), rfl⟩

end FTQCLean.AharonovBenOr.RecoveryLaneFault

end
