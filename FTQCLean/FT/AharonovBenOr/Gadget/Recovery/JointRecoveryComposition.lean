/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.JointPhaseExtractionFault

/-!
# Radius for composing the complementary recovery halves

The ideal halves use the existing supplied-target SUM instrument and
reversible correction. Fixed branches retain their actual target
coefficients. The one faulty copy SUM is in the repeated-extraction
half. Both choices of faulty half require one unit of phase headroom.
-/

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

/-- A faulty dit half can introduce a data phase at the same coordinate
as its shift. The ideal complementary half absorbs that phase with one
unit of phase headroom, so only single-coordinate shifts survive.
The earlier raw result, reserve and workspace are reattached intact. -/
theorem idealPhase_after_dit_replacement {R : Type} (f : Cut I)
    (F : Matrix (Input I p) (Input I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : RepeatedExtraction.Site I I => ZMod p) f.ports)
    (hn : f.visits.Nodup) (hall : ∀ v, v ∈ f.visits)
    (α : Word I p) (hα : Function.Injective α) {k q : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I) (hq : 2 * q ≤ Fintype.card I - k)
    (c : I → (ZMod p)ˣ) (D : LinearCode (ZMod p) I) (qZ : ℕ)
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set (Word I p)))
    (e z b : Word I p) (he : hammingNorm e + 1 ≤ q) (hz : hammingNorm z + 1 ≤ qZ)
    (order : List I) (ho : order.Nodup) (hoa : ∀ j, j ∈ order)
    (ψ : R × Word I p → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ reedSolomon α k)
    (hψF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ D)
    (raw : Raw I p) (rawZ : Word I p) :
    let C := reedSolomon α k
    let g := FeedbackGate.addressed (RepeatedExtraction.extractionGate (p := p) (f.report, f.wire))
    let ψ' : R × C → ℂ := fun y => dataWeyl 0 z ψ (y.1, y.2.val)
    let w := selectRaw raw (faultMap C q order e b f ψ' (F * g.opᴴ))
    atRaw C q b raw (idealPhaseBranch c D rawZ (branchData C q b raw w)) ∈
      Submodule.span ℂ (Set.range fun a : ZMod p =>
        atRaw C q b raw (dataWeyl (Pi.single f.wire a) 0 ψ)) := by
  classical
  intro C g ψ' w
  have h := replacement_raw_recovered f F hF hn hall α hα hk hkm hq e b he order ho hoa ψ' raw
  change w ∈ Submodule.span ℂ (Set.range fun az : ZMod p × ZMod p =>
    rawContribution C q b f.wire ψ' raw az.1 az.2) at h
  have hψz : ∀ y, dataWeyl 0 z ψ y ≠ 0 → y.2 ∈ C := by
    rintro ⟨r, x⟩ hx
    apply hψ (r, x)
    intro hzero
    apply hx
    simp [dataWeyl, hzero]
  have hcode : extendCode C ψ' = dataWeyl 0 z ψ := extendCode_restrict C _ hψz
  let K := (atRaw (R := R) C q b raw).comp
    ((idealPhaseBranch c D rawZ).comp (branchData C q b raw))
  let S := Submodule.span ℂ (Set.range fun a : ZMod p =>
    atRaw C q b raw (dataWeyl (Pi.single f.wire a) 0 ψ))
  change w ∈ S.comap K
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨⟨a, s⟩, rfl⟩
  have hh : hammingNorm (Pi.single f.wire s + z) ≤ qZ :=
    (hammingNorm_add_single_le z f.wire s).trans hz
  have hnat : 2 * hammingNorm (Pi.single f.wire s + z) + 1 ≤ 2 * qZ + 1 := by omega
  have hcast : ((2 * hammingNorm (Pi.single f.wire s + z) + 1 : ℕ) : ℕ∞) ≤
      ((2 * qZ + 1 : ℕ) : ℕ∞) := by exact_mod_cast hnat
  have hdist := hcast.trans hD
  change atRaw C q b raw (idealPhaseBranch c D rawZ
    (branchData C q b raw (rawContribution C q b f.wire ψ' raw a s))) ∈ S
  rw [rawContribution_atRaw, branchData_atRaw, hcode, dataWeyl_phase_dataWeyl,
    idealPhaseBranch_dataWeyl c D rawZ _ _ ψ hψF hdist, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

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

/-- An ideal dit half followed by one arbitrary faulty extraction SUM
in the complementary half, at fixed raw records of both stages. The
first record's unnormalized amplitude is part of the reference ket. -/
theorem phase_replacement_after_idealDit {R : Type} (f : Cut I)
    (F : Matrix (Input I p) (Input I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : RepeatedExtraction.Site I I => ZMod p) f.ports)
    (hn : f.visits.Nodup) (hall : ∀ v, v ∈ f.visits)
    (α : Word I p) (hα : Function.Injective α) {k q : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I) (hq : 2 * q ≤ Fintype.card I - k)
    (c : I → (ZMod p)ˣ) (C : LinearCode (ZMod p) I)
    (e z b : Word I p)
    (he : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (Word I p)))
    (hz : hammingNorm z + 1 ≤ q)
    (order : List I) (ho : order.Nodup) (hoa : ∀ j, j ∈ order)
    (ψ : R × Word I p → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C)
    (hψF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 →
      y.2 ∈ reedSolomon α k)
    (rawX : Word I p) (raw : Raw I p) :
    let D := reedSolomon α k
    let eZ := weightedFourierPhaseShift p c z
    let ψX := syndromeTarget C.toAddSubgroup (rawX - e) • ψ
    let rotated := wordAction (weightedFourierCircuit p c).op ψX
    let ψ' : R × D → ℂ := fun y => rotated (y.1, y.2.val)
    let g := FeedbackGate.addressed (RepeatedExtraction.extractionGate (p := p) (f.report, f.wire))
    wordAction (weightedFourierCircuit p c).op (idealDitBranch C rawX (dataWeyl e z ψ)) =
        wordAction (forwardMatrix (Equiv.addRight eZ)) rotated ∧
      selectRaw raw (onData (weightedFourierCircuit p c).adjoint.op
        (faultMap D q order eZ b f ψ' (F * g.opᴴ))) ∈
          recordedDataSpan D q b raw f.wire ψX := by
  intro D eZ ψX rotated ψ' g
  refine ⟨idealDit_then_phase_input c C rawX e z ψ hψ he, ?_⟩
  rw [selectRaw_onData]
  refine phase_replacement_raw_recovered f F hF hn hall α hα hk hkm hq c z b hz
    order ho hoa ψX ?_ raw
  intro y hy
  apply hψF y
  intro hy0
  apply hy
  change wordAction (weightedFourierCircuit p c).op
    (syndromeTarget C.toAddSubgroup (rawX - e) • ψ) y = 0
  rw [map_smul, Pi.smul_apply, hy0, smul_zero]

end FTQCLean.AharonovBenOr.JointPhaseExtractionFault
