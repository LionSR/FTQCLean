/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalInstances
import FTQCLean.FT.Threshold.SteaneScheduledEC
import QICLean.Circuit.Core.Parallel

/-!
# Full and trailing-EC-truncated Steane Hadamard rectangles

The gate is a QICLean circuit with seven onsite Hadamards. Both boundaries use the
two-round, first-success EC on its fixed layout, including its record-dependent frame.
A truncated rectangle ends immediately after the gate. Its right-hand neighbour owns
the shared EC (Gottesman, Chapter 14, Definition 14.3).
-/

open Matrix Steane713.Ancilla
open Steane713.Syndrome.Layout

namespace Steane713.Syndrome.HadamardRect

/-- A local operator after the ideal Hadamard, at one physical wire in the parallel layer. -/
inductive Gate
  | ideal
  | fault (i : Wire) (F : Matrix F2 F2 ℂ)

noncomputable def Gate.siteOp : Gate → Wire → Matrix F2 F2 ℂ
  | .ideal, _ => Qubit.hadamard
  | .fault i F, j => Function.update (fun _ : Wire => (1 : Matrix F2 F2 ℂ)) i F j * Qubit.hadamard

open QuantumCircuit in
noncomputable def Gate.circuit (g : Gate) : QuantumCircuit.Circuit (Geometry.sites Wire)
    KrausGate (fun _ => F2) (fun _ => F2) :=
  QuantumCircuit.Circuit.ofLayer (Layer.ofOnsite fun i => KrausFamily.single (g.siteOp i))

noncomputable def Gate.matrix (g : Gate) : Matrix Word Word ℂ := piKronecker g.siteOp

/-- Equality of the actual seven-site Kraus matrix, before it acts on any input. -/
theorem Gate.kraus_eq (g : Gate) (p : g.circuit.Index) :
    g.circuit.kraus QuantumCircuit.KrausGate.ev p = g.matrix := by
  unfold Gate.circuit at p ⊢
  rw [QuantumCircuit.Circuit.kraus_ofLayer, QuantumCircuit.Layer.kraus_ofOnsite]
  rfl

theorem Gate.matrix_fault (i : Wire) (F : Matrix F2 F2 ℂ) :
    (Gate.fault i F).matrix = (onWire i F).val * H := by
  rw [show (onWire i F).val = Qubit.onSite i F from rfl, Qubit.onSite_eq_piKronecker]
  exact (piKronecker_mul _ _).symm

theorem hadamard_encoded {ψ : Ket} (hψ : ψ ∈ code.codeSpace) : H *ᵥ ψ ∈ code.codeSpace := by
  rw [← Steane713.map_codeSpace_transversalH]
  exact ⟨ψ, hψ, rfl⟩

theorem hadamard_preserves_errors {ψ d : Ket} (hd : d ∈ errorSpan ψ) :
    H *ᵥ d ∈ errorSpan (H *ᵥ ψ) := by
  apply map_errorSpan (L := H.mulVecLin) _ hd
  intro x z hw
  let P := PauliAut.transversalH Wire (xz x z)
  have hwt : P.weight = (xz x z).weight := by
    simp only [GenPauli.weight_eq_card_support]
    apply congrArg Finset.card
    ext i
    simp [P, GenPauli.mem_support, Pauli.transversalHFun, or_comm]
  change H *ᵥ act (xz x z) ψ ∈ _
  rw [act, Matrix.mulVec_mulVec, Clifford.transversalH_mul_toMatrix, ← Matrix.mulVec_mulVec]
  exact act_mem (P := P) (hwt.le.trans hw) _

theorem Gate.clean (g : Gate) (ψ : Ket) : g.matrix *ᵥ ψ ∈ errorSpan (H *ᵥ ψ) := by
  cases g with
  | ideal => exact self_mem _
  | fault i F =>
    rw [Gate.matrix_fault, ← Matrix.mulVec_mulVec]
    exact local_act_mem (onWire i F).property _

/-- Both rounds and their full raw transcripts at one EC boundary. -/
structure Boundary where
  first : Log
  second : Log

noncomputable def Boundary.run (b : Boundary) (c : Layout.Circuit) (d : Ket) :=
  c.run b.first b.second d

theorem Boundary.run_smul (b : Boundary) (c : Layout.Circuit) (a : ℂ) (d : Ket) :
    b.run c (a • d) = a • b.run c d := by
  simp only [Boundary.run, Circuit.refines, twice, Round.run_smul, map_smul]
  exact smul_comm ..

theorem Boundary.corrects (b : Boundary) {ψ d : Ket} (hψ : ψ ∈ code.codeSpace)
    (hd : d ∈ errorSpan ψ) : b.run .ideal d ∈ ℂ ∙ ψ :=
  scheduled_ideal_corrects _ _ hψ hd

theorem Boundary.contains (b : Boundary) (c : Layout.Circuit) {ψ : Ket}
    (hψ : ψ ∈ code.codeSpace) : b.run c ψ ∈ errorSpan ψ :=
  scheduled_one_fault _ _ _ hψ

/-- One total physical fault in the retained leading-EC/gate prefix. -/
inductive Prefix
  | ec (c : Layout.Circuit)
  | gate (g : Gate)

noncomputable def Prefix.run : Prefix → Boundary → Ket → Ket
  | .ec c, b, d => H *ᵥ b.run c d
  | .gate g, b, d => g.matrix *ᵥ b.run .ideal d

/-- One explicit physical log. Both verifiers, the discarded block, and the syndrome
read zero in each extraction. -/
def zeroLog : Log :=
  let record : Record := ⟨fun _ => 0, 0, 0⟩
  ⟨record, record⟩

theorem zero_branch_amplitude :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ ψ ∈ code.codeSpace, Circuit.ideal.run zeroLog zeroLog ψ = a • ψ := by
  have hp {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
      twice .ideal .ideal zeroLog.selected zeroLog.selected ψ =
        (amplitude zeroLog.selected * amplitude zeroLog.selected) • ψ := by
    have h := twice_ideal_pauli zeroLog.selected zeroLog.selected 0 0 (by simp [xz]) hψ
    simpa [xz, act, zeroLog, Log.selected, RoundRecord.reports, report] using h
  refine ⟨(RoundFault.ideal.coeff zeroLog * RoundFault.ideal.coeff zeroLog) *
    (amplitude zeroLog.selected * amplitude zeroLog.selected), ?_, fun ψ hψ => ?_⟩
  · simp [RoundFault.coeff, RoundFault.phaseEvent, RoundFault.bitEvent, Event.coeff,
      Event.spectator, idealBranch_eq, zeroLog, Record.spare, amplitude, Log.selected, Record.used,
      zeroKet_apply, scale_ne_zero]
  · rw [Circuit.refines]
    change _ • twice .ideal .ideal zeroLog.selected zeroLog.selected ψ = _
    rw [hp hψ, smul_smul]
    rfl

/-- On this transcript the arbitrary one-wire deviation acts with a nonzero common
prefactor, including all leading-factory and syndrome amplitudes. -/
theorem gate_fault_zero_transcript :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ (i : Wire) (F : Matrix F2 F2 ℂ) ψ, ψ ∈ code.codeSpace →
      (Prefix.gate (.fault i F)).run ⟨zeroLog, zeroLog⟩ ψ =
        a • ((onWire i F).val *ᵥ (H *ᵥ ψ)) := by
  obtain ⟨a, hn, ha⟩ := zero_branch_amplitude
  refine ⟨a, hn, fun i F ψ hψ => ?_⟩
  rw [Prefix.run, Gate.matrix_fault, ← Matrix.mulVec_mulVec, Boundary.run, ha ψ hψ,
    Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- A good, truncated predecessor passes at most one data error to the shared boundary.
The shared EC has not been run or assigned a fictitious raw record. -/
theorem Prefix.contains (p : Prefix) (b : Boundary) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    p.run b ψ ∈ errorSpan (H *ᵥ ψ) := by
  cases p with
  | ec c => exact hadamard_preserves_errors (b.contains c hψ)
  | gate g =>
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (b.corrects hψ (self_mem ψ))
    rw [Prefix.run, ← ha, Matrix.mulVec_smul]
    exact (errorSpan _).smul_mem a (g.clean ψ)

/-- A fault-free prefix corrects a filtered input even before the trailing EC. -/
theorem prefix_ideal_corrects (b : Boundary) {ψ d : Ket} (hψ : ψ ∈ code.codeSpace)
    (hd : d ∈ errorSpan ψ) : (Prefix.ec .ideal).run b d ∈ ℂ ∙ (H *ᵥ ψ) := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (b.corrects hψ hd)
  exact Submodule.mem_span_singleton.mpr ⟨a, by rw [Prefix.run, ← ha, Matrix.mulVec_smul]⟩

/-- In a full rectangle a fault belongs to the prefix or the trailing scheduled EC. -/
inductive Full
  | prefix (p : Prefix)
  | trailing (c : Layout.Circuit)

noncomputable def Full.run : Full → Boundary → Boundary → Ket → Ket
  | .prefix p, b, t, d => t.run .ideal (p.run b d)
  | .trailing c, b, t, d => t.run c ((Prefix.ec .ideal).run b d)

/-- A clean trailing EC removes any single fault in the prefix. -/
theorem Full.prefix_corrects (p : Prefix) (b t : Boundary) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    (Full.prefix p).run b t ψ ∈ ℂ ∙ (H *ᵥ ψ) :=
  t.corrects (hadamard_encoded hψ) (p.contains b hψ)

/-- With an ideal prefix, an incoming correctable error is removed before even a faulty
trailing EC. The remaining error is relative to the intended encoded Hadamard output. -/
theorem Full.trailing_contains (c : Layout.Circuit) (b t : Boundary) {ψ d : Ket}
    (hψ : ψ ∈ code.codeSpace) (hd : d ∈ errorSpan ψ) :
    (Full.trailing c).run b t d ∈ errorSpan (H *ᵥ ψ) := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (prefix_ideal_corrects b hψ hd)
  rw [Full.run, ← ha, Boundary.run_smul]
  exact (errorSpan _).smul_mem a (t.contains c (hadamard_encoded hψ))

theorem Full.contains (f : Full) (b t : Boundary) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    f.run b t ψ ∈ errorSpan (H *ᵥ ψ) := by
  cases f with
  | «prefix» p =>
    exact ((Submodule.span_singleton_le_iff_mem ..).mpr (self_mem _))
      (Full.prefix_corrects p b t hψ)
  | trailing c => exact Full.trailing_contains c b t hψ (self_mem ψ)

end Steane713.Syndrome.HadamardRect
