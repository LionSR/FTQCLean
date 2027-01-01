/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Hadamard.Overlap

/-!
# The Steane Hadamard rectangle with an ideal leading EC on all incoming sectors

The 64 CSS syndrome sectors each carry an entire logical qubit. The concrete,
two-round scheduled EC selects one of those logical components on a fixed raw branch.
The two Hamming decoders specify the representative of every sector, including the
sectors whose two corrections occupy different wires. Logical Paulis in the incoming
error survive in the corresponding logical component.
-/

open Matrix Finset Steane713.Ancilla
open Steane713.Syndrome.Layout

namespace Steane713.Syndrome.HadamardRect

abbrev Sector := Report × Report
def representative (s : Sector) := xz (Hamming743.decoder s.1) (Hamming743.decoder s.2)
def syndromeOf (P : Pauli Wire) : Sector := (report P.x, report P.z)

theorem report_decoder : ∀ t : Report, report (Hamming743.decoder t) = t := by decide

/-- Removing the representative of the actual syndrome leaves a normalizer Pauli,
possibly with nontrivial logical action. No weight restriction is imposed. -/
theorem residual_normalizes (P : Pauli Wire) :
    (representative (syndromeOf P))⁻¹ * P ∈ code.normalizer := by
  have component (x : Word) : Hamming743.decoder (report x) + x ∈ Hamming743.code :=
    (mem_translate _ _).mpr (report_decoder _)
  have neg (v : Word) : -v = v := funext fun j => F2.neg_eq (v j)
  apply CSSCode.mem_normalizer_toStabCode.mpr
  simpa [representative, syndromeOf, xz, Pauli.inv_x, Pauli.inv_z, css, LinearCode.dual_dual, neg]
    using And.intro (component P.x) (component P.z)

noncomputable def assemble : (Sector → code.codeSpace) →ₗ[ℂ] Ket :=
  ∑ s : Sector, ((Pauli.toMatrix (representative s)).mulVecLin.comp code.codeSpace.subtype).comp
    (LinearMap.proj s)

theorem assemble_apply (z : Sector → code.codeSpace) :
    assemble z = ∑ s, act (representative s) (z s).val := by
  simp only [assemble, LinearMap.sum_apply, LinearMap.comp_apply]
  rfl

theorem assemble_single (s : Sector) (v : code.codeSpace) :
    assemble (Pi.single s v) = act (representative s) v.val := by
  rw [assemble_apply, Finset.sum_eq_single s]
  · rw [Pi.single_eq_same]
  · intro t _ ht
    simp [Pi.single_eq_of_ne ht, act]
  · simp

/-- Every physical ket is a coherent sum of encoded components in these sectors.
The proof expands an operator taking the normalized zero ancilla to the requested
ket in the actual seven-qubit Pauli basis. -/
theorem assemble_surjective : Function.Surjective assemble := by
  intro d
  change d ∈ LinearMap.range assemble
  have clean : zeroKet ∈ code.codeSpace :=
    code.codeSpace.smul_mem scale (Gadget.steaneZeroState_mem_codeSpace css)
  have mem (P : Pauli Wire) : act P zeroKet ∈ LinearMap.range assemble := by
    let s := syndromeOf P
    let N := (representative s)⁻¹ * P
    let v : code.codeSpace := ⟨act N zeroKet,
      StabCode.toMatrix_mulVec_mem_codeSpace (residual_normalizes P) clean⟩
    refine ⟨Pi.single s v, ?_⟩
    rw [assemble_single]
    change Pauli.toMatrix (representative s) *ᵥ (Pauli.toMatrix N *ᵥ zeroKet) = _
    rw [Matrix.mulVec_mulVec, ← map_mul, show representative s * N = P by simp [N]]
  let M := Matrix.vecMulVec d (star zeroKet)
  have hM : M *ᵥ zeroKet = d := by
    simp [M, Matrix.vecMulVec_mulVec, zeroKet_norm]
  rw [← hM, Pauli.eq_sum_trace_smul_toMatrix_herm M, Matrix.sum_mulVec]
  apply (LinearMap.range assemble).sum_mem
  intro i _
  rw [Matrix.smul_mulVec]
  exact (LinearMap.range assemble).smul_mem _ (mem _)

private def sampleSector (s : Sector) : RoundRecord :=
  ⟨0, Hamming743.decoder s.1, 0, Hamming743.decoder s.2⟩

private theorem sample_reports (s : Sector) : (sampleSector s).reports = s := by
  simp [sampleSector, RoundRecord.reports, report_decoder]

/-- The correction of a sector undoes its representative error. -/
theorem _root_.Steane713.Syndrome.frame_act_representative (s : Sector) (v : Ket) :
    frame s (act (representative s) v) = v := by
  change Pauli.toMatrix (representative s)⁻¹ *ᵥ (Pauli.toMatrix (representative s) *ᵥ v) = v
  rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]

/-- A single ideal raw syndrome projection separates the sectors even when their
joint input is entangled with the logical qubit. -/
theorem perfect_assemble (r : RoundRecord) (z : Sector → code.codeSpace) :
    perfect r (assemble z) = amplitude r • act (representative r.reports) (z r.reports).val := by
  rw [assemble_apply, map_sum]
  simp_rw [representative, perfect_pauli _ _ _ (z _).property, report_decoder]
  rw [Finset.sum_eq_single r.reports]
  · simp
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

/-- Concrete syndrome coordinates for arbitrary physical data. -/
noncomputable def sectorCoordinates : Ket ≃ₗ[ℂ] (Sector → code.codeSpace) :=
  (LinearEquiv.ofBijective assemble ⟨by
    intro v w eq
    funext s
    have hs := congrArg (fun d => frame s (perfect (sampleSector s) d)) eq
    have ha : amplitude (sampleSector s) ≠ 0 := by
      simp [amplitude, sampleSector, zeroKet_apply, scale_ne_zero]
    simp only [perfect_assemble, sample_reports, map_smul,
      Steane713.Syndrome.frame_act_representative] at hs
    exact Subtype.ext ((smul_right_injective _ ha) hs), assemble_surjective⟩).symm

@[simp] theorem assemble_coordinates (d : Ket) : assemble (sectorCoordinates d) = d :=
  sectorCoordinates.symm_apply_apply d

/-- The Kraus amplitude of an ideal scheduled leading EC, including the four measured
spectator banks and both syndrome rounds. Mismatched reports give the zero map. -/
noncomputable def Boundary.amplitude (b : Boundary) : ℂ :=
  if b.first.selected.reports = b.second.selected.reports then
    (RoundFault.ideal.coeff b.second * RoundFault.ideal.coeff b.first) *
      (Syndrome.amplitude b.second.selected * Syndrome.amplitude b.first.selected)
  else 0

theorem leading_all_sectors (b : Boundary) (d : Ket) :
    b.run .ideal d = b.amplitude • (sectorCoordinates d b.first.selected.reports).val := by
  let z := sectorCoordinates d
  calc b.run .ideal d = b.run .ideal (assemble z) :=
          congrArg (b.run .ideal) (assemble_coordinates d).symm
       _ = _ := by
         rw [Boundary.run, Circuit.refines]
         change (RoundFault.ideal.coeff b.second * RoundFault.ideal.coeff b.first) •
           feedback _ _ (perfect b.second.selected (perfect b.first.selected (assemble z))) = _
         rw [perfect_assemble, map_smul, representative, perfect_pauli _ _ _ (z _).property]
         simp only [report_decoder, Prod.mk.eta]
         by_cases h : b.first.selected.reports = b.second.selected.reports
         · rw [← h]
           simp only [feedback, ↓reduceIte, map_smul]
           rw [show frame _ (act (xz _ _) _) = _ from Steane713.Syndrome.frame_act_representative _
             (z _).val]
           simp [Boundary.amplitude, h, z, smul_smul, mul_assoc, mul_comm]
         · simp [Boundary.amplitude, feedback, h, Ne.symm h]

/-- A matched transcript with nonzero amplitude exists for every incoming sector,
even when the bit and phase representatives occupy different physical sites. -/
theorem matched_sector (s : Sector) :
    ∃ (b : Boundary) (c : ℂ), c ≠ 0 ∧ ∀ v : code.codeSpace,
      b.run .ideal (act (representative s) v.val) = c • v.val := by
  let raw (t : Report) : Record := ⟨fun _ => 0, Hamming743.decoder t, 0⟩
  let r : Log := ⟨raw s.1, raw s.2⟩
  let b : Boundary := ⟨r,r⟩
  have hs : r.selected.reports = s := by simp [r, raw, Log.selected, RoundRecord.reports,
    report_decoder]
  refine ⟨b, b.amplitude, ?_, fun v => ?_⟩
  · simp [b, Boundary.amplitude, RoundFault.coeff, RoundFault.phaseEvent, RoundFault.bitEvent,
      Event.coeff, Event.spectator, idealBranch_eq, r, raw, Record.spare, Syndrome.amplitude,
      Log.selected, Record.used, zeroKet_apply, scale_ne_zero]
  · have hz : sectorCoordinates (act (representative s) v.val) = Pi.single s v := by
      apply sectorCoordinates.symm.injective
      change assemble (sectorCoordinates _) = assemble _
      rw [assemble_coordinates, assemble_single]
    rw [leading_all_sectors, hz, show b.first.selected.reports = s from hs, Pi.single_eq_same]

/-- Truncation immediately after the seven Hadamards. Every conditional data ket
has the same residual Pauli coefficients, allowing a fault in the gate. -/
theorem truncated_all_sectors (g : Gate) (b : Boundary) :
    ∃ a : Shift → ℂ, ∀ d : Ket,
      (Prefix.gate g).run b d = b.amplitude •
        ∑ e, a e • act e.pauli (H *ᵥ (sectorCoordinates d b.first.selected.reports).val) := by
  obtain ⟨a, ha⟩ := common_error g.matrix.mulVecLin (fun ψ _ => g.clean ψ)
  refine ⟨a, fun d => ?_⟩
  rw [Prefix.run, leading_all_sectors, Matrix.mulVec_smul]
  exact congrArg (b.amplitude • ·) (ha _ (sectorCoordinates d _).property)

/-- The same suffix error operator works for every physical input. Only the recorded
syndrome chooses its logical component; the leading EC must be ideal. -/
theorem suffix_all_sectors (q : Suffix) (b t : Boundary) :
    ∃ a : Shift → ℂ, ∀ d : Ket,
      q.run t (b.run .ideal d) = b.amplitude •
        ∑ e, a e • act e.pauli (H *ᵥ (sectorCoordinates d b.first.selected.reports).val) := by
  let L := match q with
    | .ec c => (t.linear c).comp H.mulVecLin
    | .gate g => (t.linear .ideal).comp g.matrix.mulVecLin
  have hL (d : Ket) : L d = q.run t d := by cases q <;> rfl
  have contain (ψ : Ket) (hψ : ψ ∈ code.codeSpace) : L ψ ∈ errorSpan (H *ᵥ ψ) := by
    rw [hL]
    cases q with
    | gate g =>
      exact ((Submodule.span_singleton_le_iff_mem ..).mpr (self_mem _))
        (t.corrects (hadamard_encoded hψ) (g.clean ψ))
    | ec c => exact t.contains c (hadamard_encoded hψ)
  obtain ⟨a, ha⟩ := common_error L contain
  refine ⟨a, fun d => ?_⟩
  rw [← hL, leading_all_sectors, map_smul, ha _ (sectorCoordinates d _).property]

end Steane713.Syndrome.HadamardRect
