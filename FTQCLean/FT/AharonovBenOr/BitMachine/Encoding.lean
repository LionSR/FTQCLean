/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Comparison
import FTQCLean.FT.AharonovBenOr.BitMachine.Multiply
import FTQCLean.FT.AharonovBenOr.BitMachine.NatRec
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Output

/-!
# The complete input and output encodings for synthesis

The precision is unary. Matrix coordinates are binary. Every
address belongs to a fixed finite alphabet.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

def signed := both binary binary

def digitCode := both signed signed

def grid (d : ℕ) := array d (array d digitCode)

def gates (m d : ℕ) := lists (array m (grid d))

def targets (d : ℕ) := lists (grid d)

def tape (m d : ℕ) := both unary (both (gates m d) (targets d))

def word (m : ℕ) := lists (index m)

def table (m : ℕ) := lists (word m)

def history (m : ℕ) := lists (table m)

theorem fixed_address (f : Fin n → Fin m) : Fast (index n) (index m) f :=
  Fast.fixed f _

theorem Fast.addresses {l : α → List (Fin m)} {f : Fin m → Fin n}
    (hl : Fast a (word m) l) : Fast a (word n) fun x => (l x).map f :=
  hl.map ((fixed_address f).comp Fast.snd)

theorem Fast.grid_entry {X : α → Grid d} (h : Fast a (grid d) X) (i j : Fin d) :
    Fast a digitCode fun x => X x i j :=
  (Fast₂.apply d _).comp ((Fast₂.apply d _).comp h (Fast.const i)) (Fast.const j)

theorem Fast.make_grid {X : α → Grid d}
    (h : ∀ i j, Fast a digitCode fun x => X x i j) : Fast a (grid d) X :=
  Fast.array fun i => Fast.array fun j => h i j

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
