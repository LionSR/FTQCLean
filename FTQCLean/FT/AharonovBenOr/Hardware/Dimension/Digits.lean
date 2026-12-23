/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Source
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Readout

/-!
# Packing one local alphabet into another

Loading and reporting have no implicit quantum gates. They specify
the basis preparation supplied to the experiment and the deterministic
interpretation of the measured digits.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

namespace Adapter

variable (a : Adapter Q (words S T))

def load (x : Wire A Q) : Wire (grid A S) T := (collect A S T).symm (a.input x)

def read (y : Wire (grid B S) T) : Wire B Q := a.output (collect B S T y)

theorem read_load (x : Wire A Q) : a.read (a.load x) = x := a.output_input x

def gates (G : Alphabet Q) : Alphabet T := (G.guard a).unroll

def expand (u : Net G J A B) : Net (a.gates G) J (grid A S) (grid B S) :=
  (u.guard a).unroll

theorem bounded [Nonempty S] (h : G.Bounded b) :
    (a.gates G).Bounded (b * Fintype.card S) := (h.guard a).unroll

theorem events (u : Net G J A B) : (a.expand u).events = u.events :=
  (Net.unroll_events (u.guard a)).trans (u.guard_events a)

theorem ticks (u : Net G J A B) : (a.expand u).ticks = u.ticks :=
  (Net.unroll_ticks (u.guard a)).trans (u.guard_ticks a)

theorem timed (u : Net G J A B) : (a.expand u).Timed ↔ u.Timed :=
  (Net.unroll_timed (u.guard a)).trans (u.guard_timed a)

theorem space (u : Net G J A B) : (a.expand u).space = u.space * Fintype.card S :=
  (Net.unroll_space (u.guard a)).trans (congrArg (· * Fintype.card S) (u.guard_space a))

theorem expected [DecidableEq O] (u : Net G J A B) (x : Wire A Q) (f : Wire B Q → O) :
    Entrance.expected (a.expand u) (a.load x) (f ∘ a.read) = Entrance.expected u x f :=
  (Entrance.expected_unroll (u.guard a) (a.input x) (f ∘ a.output)).trans
    (Entrance.expected_guard a u x f)

end Adapter

end

end FTQCLean.AharonovBenOr.LevelReduction
