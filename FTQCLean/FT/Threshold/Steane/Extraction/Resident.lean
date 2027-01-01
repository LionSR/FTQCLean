/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Extraction.Record

/-!
# Evaluation of the faulty resident half-round

The gate acts on the resident candidate selected by the actual primary verifier
word. The other candidate stays at its original bank and its final Z result is
part of the same record. The equality below holds on arbitrary physical input.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.Layout
open Steane713.Syndrome.WaitHistory Steane713.Syndrome.PauliHistory
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.Extraction

noncomputable def prepared (h : Half) (r : HalfRaw) (b : Bool) : Ket :=
  detectorFactory (h.detector b) ((halfRecord r).verifier b)

noncomputable def resident (h : Half) (f : Labels) (a : Axis) (r : HalfRaw) (d : Ket) : Ket :=
  let b := (halfRecord r).port
  let data := clockRun h.waits (early b) d
  let state := coupled f a b (tensorBlock data (basis a (prepared h r b)))
  let spare := act (spareWord f b) (prepared h r (!b))
  clockRun h.waits (late b) (observe a b r.2.2.1 r.2.2.2 (place b (cells state) spare))

private theorem half_row (h : Half) (a : Axis) (r : HalfRaw) (d : Ket) :
    let b := (halfRecord r).port
    half h.detector a r d = prepared h r (!b) r.2.2.2 •
      row a r.2.2.1 (gate a *ᵥ tensorBlock d (basis a (prepared h r b))) := by
  dsimp only
  rw [← half_physical, physicalHalf]
  dsimp only
  rw [fixed_pair, observe_place, row_measure]
  rfl

set_option maxHeartbeats 800000 in
-- Compare two whole-register linear maps while keeping the raw record and its basis explicit.
theorem resident_eq (h : Half) (f : Labels) (a : Axis) (r : HalfRaw) (d : Ket) :
    resident h f a r d = instrument h f a r d := by
  let b := (halfRecord r).port
  let A := measuredWord f a b
  let S := spareWord f b
  let t := pull f a b r
  have pos : (halfRecord t).port = b := rfl
  have prep (j : Bool) : prepared h t j = prepared h r j := rfl
  have clock (cs : List Clock) (v : Ket) :
      clockRun h.waits cs v = act (accumulate h.waits cs 1) v := by
    simpa only [act, map_one, one_mulVec] using clock_run h.waits cs 1 v
  rw [resident]
  dsimp only
  rw [observe_place, ← row_measure, coupled_eq f a b,
    row_pair a r.2.2.1 (dataWord f a b) (candidateWord f b)]
  change clockRun h.waits (late b) (act S (prepared h r (!b)) r.2.2.2 •
    (coefficient A r.2.2.1 • act _ _)) = _
  rw [show act S (prepared h r (!b)) r.2.2.2 =
    coefficient S r.2.2.2 * prepared h r (!b) (r.2.2.2 - S.x) from
      measured_pauli .bit S _ _, clock, clock]
  simp only [instrument, LinearMap.smul_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply]
  change _ = scalar f a b r • act _ (act _ (half h.detector a t _))
  rw [half_row h a t, pos, prep, prep]
  simp only [act, mulVec_smul, smul_smul]
  apply congrArg (fun c : ℂ => c • _)
  change (coefficient S r.2.2.2 * _) * coefficient A r.2.2.1 =
    (coefficient A r.2.2.1 * coefficient S r.2.2.2) * prepared h r (!b) (r.2.2.2 - S.x)
  ring

/-- The production branch executes `resident` on its input. Its evaluated
matrix identity supplies the linearity of this physical implementation. -/
noncomputable def residentMap (h : Half) (f : Labels) (a : Axis) (r : HalfRaw) : CNOT.EndBlock :=
  (instrument h f a r).copy (resident h f a r) (funext (resident_eq h f a r))

end Steane713.Syndrome.Extraction
