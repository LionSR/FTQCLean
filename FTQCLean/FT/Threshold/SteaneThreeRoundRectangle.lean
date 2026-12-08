/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneThreeRoundEC

/-!
# A Steane Hadamard extended rectangle with three-round EC boundaries

Each boundary runs all six scheduled extractions. A truncated predecessor ends
immediately after the physical Hadamard layer. Branches are complex-linear on the
whole data block and retain the scalar of every raw record, including zero branches.
-/

open Matrix Steane713.Ancilla
open Steane713.Syndrome.HadamardRect
open Steane713.Syndrome.Layout (Log RoundFault)

namespace Steane713.Syndrome.Layout.ThreeRound.Hadamard

structure Transcript where
  first : Log
  middle : Log
  last : Log

private theorem physical_add (q : RoundFault) (r : Log) (d e : Ket) :
    q.run r (d + e) = q.run r d + q.run r e := by
  simp only [RoundFault.refines, round_add, smul_add]

private noncomputable def evaluated (p q u : RoundFault) (r : Transcript) : Ket →ₗ[ℂ] Ket where
  toFun := evaluate p q u r.first r.middle r.last
  map_add' _ _ := by simp only [evaluate, physical_add, map_add]
  map_smul' _ _ := by simp only [evaluate, ThreeRound.run_smul, map_smul, RingHom.id_apply]

/-- The linear map for exactly this scheduled EC path. -/
noncomputable def Transcript.branch (r : Transcript) : Circuit → Ket →ₗ[ℂ] Ket
  | .ideal => evaluated .ideal .ideal .ideal r
  | .fault .first a l F => evaluated (active a l F) .ideal .ideal r
  | .fault .middle a l F => evaluated .ideal (active a l F) .ideal r
  | .fault .last a l F => evaluated .ideal .ideal (active a l F) r

theorem Transcript.branch_apply (r : Transcript) (c : Circuit) (d : Ket) :
    r.branch c d = c.run r.first r.middle r.last d := by
  cases c with
  | ideal => rfl
  | fault k a l F => cases k <;> rfl

noncomputable def Transcript.amplitude (r : Transcript) : ℂ :=
  if sector r.first = sector r.middle ∧ sector r.middle = sector r.last
  then scalar r.last * scalar r.middle * scalar r.first else 0

theorem Transcript.ideal_sector (r : Transcript) (d : Ket) :
    r.branch .ideal d = r.amplitude • (sectorCoordinates d (sector r.first)).val := by
  exact (r.branch_apply _ _).trans (ideal_all_sectors ..)

theorem Transcript.ideal_code (r : Transcript) (d : Ket) : r.branch .ideal d ∈ code.codeSpace := by
  rw [r.ideal_sector]
  exact code.codeSpace.smul_mem _ (sectorCoordinates d _).property

theorem Transcript.corrects (r : Transcript) {ψ d : Ket} (hψ : ψ ∈ code.codeSpace)
    (hd : d ∈ errorSpan ψ) : r.branch .ideal d ∈ ℂ ∙ ψ := by
  rw [r.branch_apply]
  exact ideal_corrects _ _ _ hψ hd

theorem Transcript.clean (r : Transcript) (c : Circuit) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    r.branch c ψ ∈ errorSpan ψ := by
  rw [r.branch_apply]
  exact clean_one_fault _ _ _ _ hψ

/-- One fault among an EC and a Hadamard. These two components occur in opposite
orders on the outer sides of two overlapping rectangles. -/
inductive Arm
  | ec (c : Circuit)
  | gate (g : Gate)

def Arm.correction : Arm → Circuit
  | .ec c => c
  | .gate _ => .ideal

def Arm.gateAt : Arm → Gate
  | .gate g => g
  | .ec _ => .ideal

noncomputable def Arm.prefix (f : Arm) (r : Transcript) : Ket →ₗ[ℂ] Ket :=
  f.gateAt.matrix.mulVecLin.comp (r.branch f.correction)

noncomputable def Arm.suffix (f : Arm) (r : Transcript) : Ket →ₗ[ℂ] Ket :=
  (r.branch f.correction).comp f.gateAt.matrix.mulVecLin

theorem Arm.prefix_clean (f : Arm) (b : Transcript) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    f.prefix b ψ ∈ errorSpan (H *ᵥ ψ) := by
  cases f with
  | ec c => exact hadamard_preserves_errors (b.clean c hψ)
  | gate g =>
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (b.corrects hψ (self_mem ψ))
    change g.matrix *ᵥ b.branch .ideal ψ ∈ _
    rw [← hk, Matrix.mulVec_smul]
    exact (errorSpan _).smul_mem _ (g.clean ψ)

private theorem line_subset (d : Ket) : ℂ ∙ d ≤ errorSpan d :=
  (Submodule.span_singleton_le_iff_mem ..).mpr (self_mem d)

theorem Arm.suffix_clean (f : Arm) (b : Transcript) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    f.suffix b ψ ∈ errorSpan (H *ᵥ ψ) := by
  cases f with
  | ec c => exact b.clean c (hadamard_encoded hψ)
  | gate g =>
    change b.branch .ideal (g.matrix *ᵥ ψ) ∈ _
    apply line_subset (H *ᵥ ψ)
    exact (b.corrects (hadamard_encoded hψ) (g.clean ψ))

private theorem H_filter {d : Ket} (h : d ∈ code.errorSpace 1) : H *ᵥ d ∈ code.errorSpace 1 := by
  have incl : code.errorSpace 1 ≤ (code.errorSpace 1).comap H.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨P, hP, ψ, hψ, rfl⟩
    exact errorSpan_le_filter (hadamard_encoded hψ) (hadamard_preserves_errors (act_mem hP ψ))
  exact incl h

/-- A truncated predecessor with arbitrary incoming data has a one-error-filtered
output even if its leading EC is faulty. -/
theorem Arm.prefix_arbitrary (f : Arm) (b : Transcript) (d : Ket) :
    f.prefix b d ∈ code.errorSpace 1 := by
  cases f with
  | ec c =>
    apply H_filter
    rw [b.branch_apply]
    exact arbitrary_input _ _ _ _ _
  | gate g => exact errorSpan_le_filter (hadamard_encoded (b.ideal_code d)) (g.clean _)

/-- Arbitrary input with a fault confined to the Hadamard layer. The leading EC
selects one logical component and the gate acts on it with its actual matrix. -/
theorem gate_prefix_all_sectors (g : Gate) (b : Transcript) (d : Ket) :
    (Arm.gate g).prefix b d =
      b.amplitude • (g.matrix *ᵥ (sectorCoordinates d (sector b.first)).val) := by
  change g.matrix *ᵥ b.branch .ideal d = _
  rw [b.ideal_sector, Matrix.mulVec_smul]

/-- The three ECs in a pair have distinct physical occurrences. Within a single
full rectangle there is at most one internal fault. -/
inductive Fault
  | leading (c : Circuit)
  | remaining (f : Arm)

noncomputable def Fault.full : Fault → Transcript → Transcript → Ket →ₗ[ℂ] Ket
  | .leading c, b, t => (t.branch .ideal).comp ((Arm.ec c).prefix b)
  | .remaining f, b, t => (f.suffix t).comp (b.branch .ideal)

/-- With faulty leading EC the ideal trailing EC returns arbitrary physical data
to the codespace. It may select a different logical ket for each incoming sector. -/
theorem leading_arbitrary (c : Circuit) (b t : Transcript) (d : Ket) :
    (Fault.leading c).full b t d ∈ code.codeSpace :=
  t.ideal_code ((Arm.ec c).prefix b d)

theorem Fault.full_arbitrary (f : Fault) (b t : Transcript) (d : Ket) :
    f.full b t d ∈ code.errorSpace 1 := by
  cases f with
  | leading c => exact errorSpan_le_filter (leading_arbitrary c b t d) (self_mem _)
  | remaining f =>
    exact errorSpan_le_filter (hadamard_encoded (b.ideal_code d))
      (f.suffix_clean t (b.ideal_code d))

theorem Fault.full_clean (f : Fault) (b t : Transcript) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    f.full b t ψ ∈ errorSpan (H *ᵥ ψ) := by
  cases f with
  | leading c =>
    change t.branch .ideal ((Arm.ec c).prefix b ψ) ∈ _
    apply line_subset (H *ᵥ ψ)
    exact (t.corrects (hadamard_encoded hψ) ((Arm.ec c).prefix_clean b hψ))
  | remaining f =>
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (b.corrects hψ (self_mem ψ))
    change f.suffix t (b.branch .ideal ψ) ∈ _
    rw [← hk, map_smul]
    exact (errorSpan _).smul_mem _ (f.suffix_clean t hψ)

/-- With an ideal leading EC, arbitrary incoming data contribute exactly their
record-selected component. The residual coefficients are common to all logical
inputs. The three factory rounds retain their full complex amplitude. -/
theorem remaining_all_sectors (f : Arm) (b t : Transcript) :
    ∃ a : Shift → ℂ, ∀ d : Ket, (Fault.remaining f).full b t d = b.amplitude •
      ∑ e, a e • act e.pauli (H *ᵥ (sectorCoordinates d (sector b.first)).val) := by
  obtain ⟨a, ha⟩ := common_error (f.suffix t) (fun _ hψ => f.suffix_clean t hψ)
  refine ⟨a, fun d => ?_⟩
  rw [Fault.full, LinearMap.comp_apply, b.ideal_sector, map_smul,
    ha _ (sectorCoordinates d _).property]

/-- An ideal leading EC removes an incoming correctable error before a later
internal fault acts. This contract places the internal fault in the gate or trailing EC. -/
theorem remaining_filtered (f : Arm) (b t : Transcript) {ψ d : Ket}
    (hψ : ψ ∈ code.codeSpace) (hd : d ∈ errorSpan ψ) :
    (Fault.remaining f).full b t d ∈ errorSpan (H *ᵥ ψ) := by
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (b.corrects hψ hd)
  change f.suffix t (b.branch .ideal d) ∈ _
  rw [← hk, map_smul]
  exact (errorSpan _).smul_mem k (f.suffix_clean t hψ)

/-- Every good branch has a single residual Pauli operator on the encoded logical
qubit. This identity applies before recording or discarding later data. -/
theorem full_replacement (f : Fault) (b t : Transcript) :
    ∃ a : Shift → ℂ, ∀ ψ ∈ code.codeSpace, f.full b t ψ = ∑ e, a e • act e.pauli (H *ᵥ ψ) :=
  common_error _ (fun _ hψ => f.full_clean b t hψ)

/-- Without internal faults a coherent input in the one-error span of a specified
logical ket is corrected even when truncated immediately after the Hadamards. -/
theorem ideal_prefix_corrects (b : Transcript) {ψ d : Ket} (hψ : ψ ∈ code.codeSpace)
    (hd : d ∈ errorSpan ψ) : (Arm.ec .ideal).prefix b d ∈ ℂ ∙ (H *ᵥ ψ) := by
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (b.corrects hψ hd)
  exact Submodule.mem_span_singleton.mpr ⟨k, by
    change _ = H *ᵥ b.branch .ideal d
    rw [← hk, Matrix.mulVec_smul]⟩

/-- For a specified incoming one-wire matrix, both ECs and the gate are ideal.
The transcript scalar is independent of the logical state. -/
theorem ideal_filtered_replacement (i : Wire) (F : Matrix F2 F2 ℂ) (b t : Transcript) :
    ∃ k : ℂ, ∀ ψ ∈ code.codeSpace,
      (Fault.leading .ideal).full b t ((onWire i F).val *ᵥ ψ) = k • (H *ᵥ ψ) := by
  let L := ((Fault.leading .ideal).full b t).comp (onWire i F).val.mulVecLin
  change ∃ k : ℂ, ∀ ψ ∈ code.codeSpace, L ψ = k • _
  apply uniform_scalar L
  intro ψ hψ
  change t.branch .ideal ((Arm.ec .ideal).prefix b ((onWire i F).val *ᵥ ψ)) ∈ _
  exact t.corrects (hadamard_encoded hψ) (line_subset (H *ᵥ ψ)
    (ideal_prefix_corrects b hψ (local_act_mem (onWire i F).property ψ)))

end Steane713.Syndrome.Layout.ThreeRound.Hadamard
