/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157PauliB

/-!
# Lemma 15.7: the ideal run of the simulation with waits

The simulation with waits (`QHam.ftW`) is the Steane simulation with its locations sorted by
time and a wait at every idle qubit. Its ideal run is the ideal run of the simulation at the
configurations whose wait cells are `0` (`QHam.runC_ftW`), so a Pauli frame that fixes the
ideal run of the simulation fixes that of the simulation with waits (`QHam.act_runC_ftW`).
The gadgets are then studied in the program of the simulation, block after block.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

-- SKEL unit=g15.ls_fill size=M route=runC_idealM_apply on both circuits and skprod_sortP: the waits have the Kraus operator 1 at the value 0 and 0 at the value 1, and the sorted program of the gadget locations has the product of the program
/-- **The ideal run of the simulation with waits** is the ideal run of the simulation at the
configurations whose wait cells are `0`, and `0` elsewhere. -/
theorem runC_ftW (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    runC (ftW E σ).prog (idealM (ftW E σ)) p =
      if ∀ c : WCell (sft E.fixC).prog (sftTime E.fixC σ), p.1 (Sum.inr c) = false then
        runC (sft E.fixC).prog (idealM (sft E.fixC)) (fun l => p.1 (Sum.inl l), p.2)
      else 0 := by
  sorry

-- SKEL unit=g15.ls_fill size=S route=act_eq_mono on both sides and runC_ftW: the phase is a product over the cells of the simulation, the shift keeps the wait cells
/-- **A frame that fixes the ideal run of the simulation fixes that of the simulation with
waits**, with no flip and no phase on the wait cells. -/
theorem act_runC_ftW (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (U : PFrame (sft E.fixC).L (sft E.fixC).Q)
    (hU : U.act (runC (sft E.fixC).prog (idealM (sft E.fixC))) =
      runC (sft E.fixC).prog (idealM (sft E.fixC))) :
    (⟨Sum.elim U.flip fun _ => false, Sum.elim U.cph fun _ _ => 1, U.pauli⟩ :
        PFrame (ftW E σ).L (ftW E σ).Q).act (runC (ftW E σ).prog (idealM (ftW E σ))) =
      runC (ftW E σ).prog (idealM (ftW E σ)) := by
  sorry

end QHam
