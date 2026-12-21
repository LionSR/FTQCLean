/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeBoundary
import FTQCLean.FT.SurfaceSyndromeReadFault

/-!
# Expose the two terminal measurements of a protected memory

Both terminal scans have their own inputs for faults. The protected
interface uses precisely the zero marks there. Even when a report is
flipped, the controller acts on the reported word on the tape.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector

namespace MemoryDraw

variable {m T : ℕ}

noncomputable def beforeTerminal (f : MemoryDraw m T) (o : Reports m T) :=
  shift (fun q => (finalMark f q).1) * (zph (fun q => (finalMark f q).2) *
    (pairRound m).run f o (Fin.last T))

noncomputable def correctX (r : Tape m T) :=
  FrameDem.final ((memProblem m T).minWeightDecoder.decode
    (FrameDem.detect T (memRecord (fun i => (r.1.1 i).1) r.1.2)))

noncomputable def correctZ (r : Tape m T) :=
  FrameDem.final ((memZProblem m T).minWeightDecoder.decode
    (zDetect (fun i => (r.1.1 i).2) r.2))

noncomputable def expanded (f : MemoryDraw m T) (u : Draw (Patches m) (OldZ m))
    (v : Draw (Patches m) (SurfaceMergeXCheck m)) (r : Tape m T) :=
  zph (correctZ r) * ((pairRound m).sx.recordX v r.2 *
    (shift (correctX r) * ((pairRound m).sz.record u r.1.2 * beforeTerminal f r.1.1)))

theorem perfect_terminal (f : MemoryDraw m T) : expanded f 0 0 = circuit f := by
  funext r
  rw [expanded, Scan.cleanX, Scan.clean, project_eq]
  simp only [circuit, memKraus, zMemKraus, correctX, correctZ, beforeTerminal, Matrix.mul_assoc]
  rfl

theorem x_zero {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    xSynProj 0 *ᵥ ψ = ψ := by
  simpa using xSynProj_zph 0 0 enc

theorem clean_before {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    beforeTerminal (0 : MemoryDraw m T) 0 *ᵥ ψ = ψ := by
  have h (i : Fin (T + 1)) :
      (pairRound m).record (atRound (0 : MemoryDraw m T) i) 0 0 *ᵥ ψ = ψ := by
    change (pairRound m).record 0 0 0 *ᵥ ψ = _
    rw [Round.clean, project_eq, ← Matrix.mulVec_mulVec, zero_syndrome enc]
    exact x_zero enc
  have k (i : Fin (T + 1)) :
      (pairRound m).run (0 : MemoryDraw m T) 0 i *ᵥ ψ = ψ := by
    induction i using Fin.induction with
    | zero =>
      simp only [Round.run, Fin.induction_zero]
      exact h _
    | succ j ih =>
      rw [Round.run, Fin.induction_succ, ← Matrix.mulVec_mulVec]
      rw [Round.run] at ih
      rw [ih]
      exact h _
  change (shift (0 : Early.Word m) * (zph 0 *
    (pairRound m).run (0 : MemoryDraw m T) 0 (Fin.last T))) *ᵥ ψ = _
  simpa using k (Fin.last T)

end MemoryDraw

end LatticeSurgery.Seam.Parallel.Memory.Extraction
