/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionBasisThreshold

/-!
# The simulation does not require event names from the caller

The source may give the same name to all occurrences of a
gate. Canonical numbering distinguishes the syntactic vertices
and changes neither semantics nor resources.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Entrance

variable (u : Net G J A B)

def canonical := (Script.tag u.forget).net.packed

theorem canonical_numbered : (canonical u).Numbered :=
  Net.packed_numbered (Script.tag u.forget).once

theorem canonical_forget : (canonical u).forget = u.forget :=
  (Net.forget_index _ _).trans (Script.tag u.forget).erases

theorem canonical_timed : (canonical u).Timed ↔ u.Timed := by
  rw [← Net.forget_timed, canonical_forget, Net.forget_timed]

theorem canonical_ticks : (canonical u).ticks = u.ticks := by
  rw [← Net.forget_ticks, canonical_forget, Net.forget_ticks]

theorem canonical_space : (canonical u).space = u.space := by
  rw [← Net.forget_space, canonical_forget, Net.forget_space]

theorem forget_length : u.forget.events.length = u.events.length := by
  rw [Net.forget, Net.events_index, List.length_map]

theorem canonical_length : (canonical u).events.length = u.events.length := by
  rw [← forget_length, canonical_forget, forget_length]

theorem canonical_volume : volume (canonical u) = volume u := by
  rw [volume, volume, canonical_length]

theorem canonical_ideal : (canonical u).ideal = u.ideal := by
  calc
    _ = (canonical u).forget.ideal := (Net.ideal_index _ _).symm
    _ = u.forget.ideal := congrArg Net.ideal (canonical_forget u)
    _ = _ := Net.ideal_index _ _

theorem canonical_expected [DecidableEq O] (x : Wire A Q) (f : Wire B Q → O) :
    expected (canonical u) x f = expected u x f := by
  rw [expected, expected, canonical_ideal]

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
