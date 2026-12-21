/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitMachine
import Mathlib.Tactic.DeriveCountable

/-!
# Finite descriptions of closed bit machines
-/

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

open Turing StateTransition FinitePrecision.BitTime

variable {α β L J : Type} {n m k : ℕ}

/-- The instructions actually evaluated after closing a bit machine.
A label is encoded by an address. All functions in one instruction have
finite domain and codomain. -/
inductive Instruction (n : ℕ)
  | push (k : Lane) (a : Bool → Bool) (s : Instruction n)
  | peek (k : Lane) (a : Bool → Option Bool → Bool) (s : Instruction n)
  | pop (k : Lane) (a : Bool → Option Bool → Bool) (s : Instruction n)
  | load (a : Bool → Bool) (s : Instruction n)
  | branch (a : Bool → Bool) (s t : Instruction n)
  | goto (a : Bool → Fin n)
  | halt
  deriving Countable

def pack (e : L → Fin n) : Statement L → Instruction n
  | .push k a s => .push k a (pack e s)
  | .peek k a s => .peek k a (pack e s)
  | .pop k a s => .pop k a (pack e s)
  | .load a s => .load a (pack e s)
  | .branch a s t => .branch a (pack e s) (pack e t)
  | .goto f => .goto (e ∘ f)
  | .halt => .halt

def Instruction.read : Instruction n → Statement (Fin n)
  | .push k a s => .push k a s.read
  | .peek k a s => .peek k a s.read
  | .pop k a s => .pop k a s.read
  | .load a s => .load a s.read
  | .branch a s t => .branch a s.read t.read
  | .goto f => .goto f
  | .halt => .halt

abbrev ProgramCode := Σ n : ℕ, Fin n × (Fin n → Instruction n)

theorem countable_programs : Countable ProgramCode := by infer_instance

def program (B : FinitePrecision.BitTime.Block) : ProgramCode :=
  let e := Fintype.equivFin (Option B.Lab)
  ⟨_, e (some B.entry), fun i => pack e (B.bundle.m (e.symm i))⟩

end

end FTQCLean.AharonovBenOr.GateNames
