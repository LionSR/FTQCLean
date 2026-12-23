/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.Release

/-!
# Termination at disjoint output ports after arbitrary interleavings
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q}

namespace Released

variable {u : Net (alphabet W).clocked J A B} {v : Net (alphabet W).clocked J X Y}

def pair (d : Released u) (e : Released v) : Released (u.both v) where
  endPorts := side d.endPorts e.endPorts
  empty := ⟨Sum.elim d.empty.false e.empty.false⟩
  net := d.net.both e.net
  events := congrArg₂ List.append d.events e.events
  ticks := congrArg₂ max d.ticks e.ticks
  space := Nat.add_le_add d.space e.space
  timed h := ⟨d.timed h.1, e.timed h.2.1, d.ticks.trans (h.2.2.trans e.ticks.symm)⟩
  shadow f := by
    let a : d.endPorts → B := fun i => (d.empty.false i).elim
    let b : e.endPorts → Y := fun i => (e.empty.false i).elim
    have h := (d.shadow a).both (e.shadow b)
    have he : onBoth (id : A → A) (id : X → X) = id := by funext x; cases x <;> rfl
    have ho : onBoth a b = f := by
      funext x
      rcases x with x | y
      · exact (d.empty.false x).elim
      exact (e.empty.false y).elim
    rwa [he, ho] at h

theorem exists_of_tail (h : WaitTail u) : Nonempty (Released u) := by
  induction u with
  | gate j g =>
    change g = none at h
    subst g
    exact ⟨leaf W j⟩
  | thenDo u _ _ ih => exact ⟨(Classical.choice (ih h)).before u⟩
  | both _ _ a b => exact ⟨(Classical.choice (a h.1)).pair (Classical.choice (b h.2))⟩
  | wires _ i o ih => exact ⟨(Classical.choice (ih h)).routed i o⟩

end Released

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
