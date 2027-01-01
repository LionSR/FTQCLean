/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Factory.Frames

/-! # Physical resident consumption of two noisy QICLean factories -/

open Matrix Finset Steane713.Syndrome Steane713.Syndrome.Layout
open Steane713.Syndrome.WaitHistory Steane713.Syndrome.PauliHistory
open GateTeleportation (tensorBlock)

namespace Steane713.Ancilla.FactoryHistory

/-- One complete 692-location half-round, in the original hardware coordinates. -/
structure HalfHistory where
  attempts : Bool → History
  waits : Waits
  extraction : Extraction.Labels

def HalfHistory.half (h : HalfHistory) : Half :=
  ⟨fun b => detectorLabel (h.attempts b),h.waits⟩

def HalfHistory.words (h : HalfHistory) (b : Bool) := candidate (h.attempts b)

def HalfHistory.check (h : HalfHistory) (a : Axis) : Check :=
  ⟨h.half,some (compiled h.extraction h.words a h.half.backup)⟩

/-- Both destructive verifier outcomes are evaluated at native Kraus paths.
The candidate coupled to the data is selected by the primary *raw* word, even
on an exhausted transcript. The spare candidate is contracted at its own Z row. -/
noncomputable def HalfHistory.run (h : HalfHistory) (a : Axis) (r : HalfRaw) (d : Ket) : Ket :=
  let b := (halfRecord r).port
  let factory (j : Bool) := output (h.attempts j) ((halfRecord r).verifier j)
  let data := clockRun h.waits (early b) d
  let state := Extraction.coupled h.extraction a b (tensorBlock data (basis a (factory b)))
  let spare := act (Extraction.spareWord h.extraction b) (factory (!b))
  clockRun h.waits (late b) (observe a b r.2.2.1 r.2.2.2 (place b (cells state) spare))

theorem HalfHistory.run_port (h : HalfHistory) (C : Bool → Pauli Wire)
    (valid : ∀ b, act (C b) zeroKet = act (h.words b) zeroKet) (a : Axis) (r : HalfRaw) (d : Ket) :
    let b := (halfRecord r).port
    h.run a r d = Extraction.resident h.half (compiled h.extraction C a b) a r d := by
  dsimp only
  let b := (halfRecord r).port
  have eff (v : Bool) : output (h.attempts v) ((halfRecord r).verifier v) =
      act (C v) (Extraction.prepared h.half r v) := candidate_representative _ _ (valid v) _
  have waits : h.half.waits = h.waits := rfl
  simp only [HalfHistory.run, Extraction.resident, waits, eff, ← act_mul]
  rw [coupled_input h.extraction C a b, (input_frames h.extraction C a b).2.2]

/-- The algebraic controller choice agrees on each surviving primary record.
When it disagrees, both matrices are zero even for arbitrary physical data. -/
theorem HalfHistory.run_representative (h : HalfHistory) (C : Bool → Pauli Wire)
    (valid : ∀ b, act (C b) zeroKet = act (h.words b) zeroKet) (a : Axis) (r : HalfRaw) (d : Ket) :
    h.run a r d = Extraction.resident h.half (compiled h.extraction C a h.half.backup) a r d := by
  rw [h.run_port C valid]
  by_cases port : (halfRecord r).port = h.half.backup
  · rw [port]
  have zero : verifier (h.half.detector false) r.1 = 0 := by
    by_contra pos
    exact port (port_of_primary h.half r pos)
  have gone (f : Extraction.Labels) : Extraction.resident h.half f a r d = 0 := by
    rw [Extraction.resident_eq]
    simp [Extraction.instrument, PauliHistory.half, factor, Extraction.pull, zero]
  rw [gone, gone]

theorem HalfHistory.run_eq (h : HalfHistory) (a : Axis) (r : HalfRaw) (d : Ket) :
    h.run a r d = (h.check a).run a r d := h.run_representative h.words (fun _ => rfl) a r d

theorem HalfHistory.transfer (h : HalfHistory) (a : Axis) (r : HalfRaw) (P : Pauli Wire)
    {d : Ket} (hd : d ∈ code.codeSpace) :
    h.run a r (act P d) = (h.check a).weight a P r • act ((h.check a).exiting a P) d := by
  rw [h.run_eq, Check.transfer _ _ _ _ hd]

theorem HalfHistory.mass (h : HalfHistory) (a : Axis) (P : Pauli Wire) :
    ∑ r, Complex.normSq ((h.check a).weight a P r) = 1 := (h.check a).mass a P

theorem HalfHistory.reported (h : HalfHistory) (a : Axis) (P : Pauli Wire) (r : HalfRaw)
    (nz : (h.check a).weight a P r ≠ 0) :
    report r.2.2.1 = report ((h.check a).word a P) := Check.reported nz

end Steane713.Ancilla.FactoryHistory
