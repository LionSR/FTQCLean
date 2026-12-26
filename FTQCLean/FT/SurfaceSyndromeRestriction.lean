/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromePadding
import FTQCLean.FT.SurfaceSyndromeGrowth

/-!
# The repeated instruments factor through real occurrences

These equalities are exact, including the global sign. They apply to
the recovery and to either orientation of a rectangular growth stage.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open CodeGrowth
open LatticeSurgery.Seam.Parallel.Register.Factory

variable {m T : ℕ}

theorem MemoryDraw.circuit_congr {f g : MemoryDraw m T} (h : (pairRound m).Agree f g) :
    MemoryDraw.circuit f = MemoryDraw.circuit g := by
  funext r
  rw [MemoryDraw.circuit, MemoryDraw.circuit, (pairRound m).final_congr h,
    (pairRound m).run_congr h]

theorem MemoryDraw.induced_congr {f g : MemoryDraw m T} (h : (pairRound m).Agree f g) :
    MemoryDraw.induced f = MemoryDraw.induced g := by
  have a : (pairRound m).xHistory f = (pairRound m).xHistory g := by
    funext u
    rw [Round.xHistory, Round.xHistory, (pairRound m).series_congr h]
  have b : (pairRound m).zHistory f = (pairRound m).zHistory g := by
    funext u
    rw [Round.zHistory, Round.zHistory, (pairRound m).series_congr h]
  rw [induced, induced, a, b]

variable {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]
  [DecidableEq P] [DecidableEq Z] [DecidableEq X]

theorem Round.growth_congr (R : Round P Z X) {f g : Ledger P Z X T} (h : R.Agree f g)
    (G : Growth P X Z) (dx : Decoder (prob G.HZ G.oldZ G.zL T))
    (dz : Decoder (prob G.HX G.oldX G.xL T)) :
    R.growth f G dx dz = R.growth g G dx dz := by
  funext r
  rw [growth, growth, R.final_congr h, R.run_congr h]

end LatticeSurgery.Seam.Parallel.Memory.Extraction
