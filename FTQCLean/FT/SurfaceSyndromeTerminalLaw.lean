/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeNormalization
import FTQCLean.FT.SurfaceSyndromeObstruction

/-!
# A normalized experiment with faults in the terminal scans

Faulty terminal extraction still defines a complete instrument.
Completeness alone cannot supply the exact code-space postcondition
used by the protected-tick proof. A single flipped report illustrates
the distinction without selecting a zero-weight branch.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Parallel.Register
open LatticeSurgery.Seam.Parallel.Register.Factory

namespace MemoryDraw

variable {m T : ℕ}

theorem expanded_tp (f : MemoryDraw m T) (u : Draw (Patches m) (OldZ m))
    (v : Draw (Patches m) (SurfaceMergeXCheck m)) : Kraus.IsTP (expanded f u v) := by
  have z := tp_correct ((pairRound m).repeated f)
    (A := fun _ => zph (fun q => (finalMark f q).2)) (fun _ =>
      (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
  have x : Kraus.IsTP (beforeTerminal f) := tp_correct z
    (A := fun _ => shift (fun q => (finalMark f q).1)) (fun _ =>
      (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
  have a := tp_pair x (L := fun _ => (pairRound m).sz.record u)
    (fun _ => (pairRound m).sz.complete u)
  have b := tp_correct a (A := fun p => shift (correctX (p, 0)))
    (fun _ => (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
  have c := tp_pair b (L := fun _ => (pairRound m).sx.recordX v)
    (fun _ => (pairRound m).sx.completeX v)
  exact tp_correct c (A := fun p => zph (correctZ p)) (fun _ =>
    (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))

theorem unit_failure (a T : ℕ) :
    let s := wrong a
    let K := expanded (0 : MemoryDraw (a + 1) T) (readFault s) 0
    let ψ := Hold.initial (resetZero (a + 1))
    ¬ (induced (0 : MemoryDraw (a + 1) T)).Fails ∧ Kraus.IsTP K ∧
    ψ ∈ (incoming (a + 1)).codeSpace ∧ mass ψ = 1 ∧
    (∑ r, mass (K r *ᵥ ψ)) = 1 ∧ mass (K (terminalTape T s) *ᵥ ψ) = 1 ∧
      K (terminalTape T s) *ᵥ ψ ∉ (incoming (a + 1)).codeSpace := by
  intro s K ψ
  have enc := Hold.initial_mem (resetZero (a + 1))
  have unit : mass ψ = 1 := Hold.initial_unit _
  have tp : Kraus.IsTP K := expanded_tp _ _ _
  exact ⟨clean_good _ _, tp, enc, unit, (mass_tp tp ψ).trans unit,
    read_obstruction T a enc unit⟩

end MemoryDraw

end LatticeSurgery.Seam.Parallel.Memory.Extraction
