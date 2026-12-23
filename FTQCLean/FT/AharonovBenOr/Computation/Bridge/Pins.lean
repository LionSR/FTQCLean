/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Deployment

/-!
# Literal copies at the physical interface, including the first-gate recoding
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

open Seam SignedClock

variable {c : Code Q S} {v : Script H S S} {P : Book G S m} {R : Reader G S m}
    {E : Ports}

variable (g : Adapter Q (words E T)) (a : Adapter T (words X Q)) {Y : Alphabet T}

def pins (E : Ports) (j : C → grid A X) : grid C E → A :=
  fun i => (j i.1).1

def recode (j : C → grid A X) : InputMap.Plan T (grid C E) :=
  some fun i y => g.embed (a.embed y (j i.1).2) i.2

theorem recode_load (j : C → grid A X) (x : Wire A T) :
    InputMap.value (recode g a j) (x ∘ pins E j) = g.load (a.load x ∘ j) := rfl

variable [DecidableEq J]

def install (u : Net G J C B) (j : C → grid A X) :=
  (adapt g u (recode g a j)).packed

theorem install_numbered (u : Net G J C B) (j : C → grid A X) (hn : u.events.Nodup) :
    (install g a u j).Numbered := by
  apply Net.packed_numbered
  rwa [adapt_events]

theorem install_timed (u : Net G J C B) (j : C → grid A X) (ht : u.Timed) :
    (install g a u j).Timed := by
  rw [install, Net.packed_timed, adapt, Net.prime_timed, g.timed]
  exact ht

theorem install_sizes (u : Net G J C B) (j : C → grid A X) :
    (install g a u j).space = u.space * Fintype.card E ∧
    (install g a u j).ticks = u.ticks ∧
    (install g a u j).events.length = u.events.length := by
  rw [install, Net.packed_space, Net.packed_ticks, Net.packed_length,
    adapt_events, adapt, Net.prime_space, Net.prime_ticks, g.space, g.ticks]
  exact ⟨rfl, rfl, rfl⟩

def display (u : Net G J C B) (j : C → grid A X) (f : Wire B Q → Wire (grid F X) Q)
    (Z : JointBackend (InputMap.alphabet (g.gates G)) Y n)
    (q : Z.compiler.Schedule (install g a u j) true) : Seam.Panel Y A F :=
  ⟨_, _, Ports.of _, q.rows, pins E j, a.read ∘ f ∘ g.read⟩

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
