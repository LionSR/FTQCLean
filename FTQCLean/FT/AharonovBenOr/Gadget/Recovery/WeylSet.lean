/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.StitchedRecoveryLocations

/-!
# Coherent Weyl spans on sets of data coordinates

The coefficient of a Weyl may be an arbitrary joint spectator ket.
The span preserves all interference in every selected raw result.
-/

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
