/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Signal
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Decision

/-!
# Closing a shortened sign problem

Only the Z reports through the chosen deadline enter the solve.
The terminal data slots of the detector graph are set to zero in
the witness history. No such data bits are measured or estimated.
Later reports in the physical experiment remain unrestricted.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis Rows)

variable {m T : ℕ}

namespace Short

variable {r : ℕ} (hr : r ≤ T)

def index (j : Fin (r + 1)) := j.castLE (Nat.succ_le_succ hr)

def shorten (h : Time.History m T) : Time.History m r where
  data i := h.data (index hr i)
  flip i := h.flip (index hr i)
  terminal := h.terminal

def take (o : Time.Tape m T) : Time.Tape m r := fun i => o (index hr i)

theorem agree (h : Time.History m T) (i : Fin (r + 1)) :
    Time.accumulated (shorten hr h) i = Time.accumulated h (index hr i) := by
  induction i using Fin.induction with
  | zero =>
    rw [show index hr 0 = 0 from rfl, Time.accumulated_zero, Time.accumulated_zero]
    rfl
  | succ j ih =>
    rw [Time.accumulated_succ, ih,
      show index hr j.succ = (j.castLE hr).succ from rfl, Time.accumulated_succ]
    rfl

theorem front (h : Time.History m T) (s : Rows m) :
    take hr (Time.tape h s) = Time.tape (shorten hr h) s := by
  funext i
  rw [take, Time.tape, Time.tape, agree]
  rfl

noncomputable def decide (o : Reports m T) := Frontier.label (take hr (stream o))

theorem early : Commits (r + 1) (decide (m := m) hr) := by
  intro o v h
  apply congrArg Frontier.label
  exact funext fun i => congrArg Prod.fst (h (index hr i) i.isLt)

noncomputable def rule (m : ℕ) : Decision m T (r + 1) := deterministic (early (m := m) hr)

theorem right {f : Ledger m T} {b : F2} {o : Reports m T}
    (ok : ¬ Frontier.AtRisk (shorten hr (errors f))) (h : born f b o ≠ 0) :
    decide hr o = b := by
  obtain ⟨s, e, rfl⟩ := signal h
  rw [decide, e, front]
  exact Frontier.correct (Frontier.safe ok) s

end Short

end LatticeSurgery.Seam.Parallel.Merged.Deadline
