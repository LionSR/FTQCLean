/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Wires
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.DiscardColumn
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.BlankColumn
import FTQCLean.FT.AharonovBenOr.Computation.Code.PaperRectangle

/-!
# Parallel preparation and release with timed waits on the data
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

namespace Reserve

variable {W : SetUp Q} {c : Code Q S} {D : Type}

variable [Nonempty S]

def wait (G : Alphabet Q) (S : Ports) [Nonempty S] (t : ℕ) :
    Program G.clocked (block Q S) (block Q S) :=
  ⟨passes (delayBlock G S) (t - 1), passes_timed (delayBlock_timed G S) _⟩

theorem wait_time {X Y : Type} {L : LevelReduction.Layout Q X}
    {N : LevelReduction.Layout Q Y} (P : Program G.clocked L N) :
    (wait G S P.time).time = P.time := by
  change (passes (delayBlock G S) (P.time - 1)).ticks = P.time
  rw [passes_time, delayBlock_ticks, mul_one, Nat.sub_add_cancel]
  exact P.net.ticks_pos

theorem wait_bound {M : Act Q S S} (h : (wait G S t).act n M) :
    LimitedSites M n := by
  obtain ⟨R, hr, rfl⟩ := h
  exact waits_limited (t - 1) hr

def erase (W : SetUp Q) (S : Ports) [Nonempty S] :
    Program (alphabet W).clocked (block Q S) (LevelReduction.Layout.nil Q) :=
  ⟨(discardLine W S).wires (Panel.oneRow S).symm (emptyInput S).symm, discard_timed W S⟩

variable [Fintype D] [DecidableEq D] [Nonempty D]

def spreadOut {X Y : Type} {L : LevelReduction.Layout Q X} {N : LevelReduction.Layout Q Y}
    (P : Program G L N) (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] :
    Program.Batch (fun _ : D => P) P.time :=
  Program.Batch.assemble _ (fun _ => rfl)

def seed (h : Definition20 G W S q ℓ) :
    Program G.clocked (LevelReduction.Layout.nil Q) (block Q S) :=
  ⟨h.prepare, h.prepareSpread.choose⟩

def allocate (h : Definition20 G W S q ℓ) (e : A ≃ Unit ⊕ D) :
    Program G.clocked (block Q S) (blocksPort Q A S) :=
  let v := (spreadOut (seed h) D).program
  ((wait G S v.time).par v (wait_time v)).route (free Q S D) (grouped Q S e)

def release (W : SetUp Q) (S : Ports) [Nonempty S] (e : A ≃ Unit ⊕ D) :
    Program (alphabet W).clocked (blocksPort Q A S) (block Q S) :=
  let v := (spreadOut (erase W S) D).program
  ((wait (alphabet W) S v.time).par v (wait_time v)).route (grouped Q S e) (free Q S D)

def run (h : Definition20 G W S q ℓ) (g : W.letters) :
    Program G.clocked (blocksPort Q W.arity S) (blocksPort Q W.arity S) :=
  ⟨h.step g, h.step_timed g⟩

omit [Nonempty S] in
theorem run_act (h : Definition20 G W S q ℓ) (g : W.letters)
    {M : Act (words S Q) W.arity W.arity} (hm : (run h g).act n M) :
    ∃ R, Branch (h.step g) n R ∧ M = blocks R := hm

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
