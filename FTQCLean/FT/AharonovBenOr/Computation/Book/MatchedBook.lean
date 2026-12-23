/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.ReleaseTensor

/-!
# One physical book whose discard and retained versions have the same working period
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

variable {P : Book (alphabet W).clocked S m} (d : Released (P.recipe none))

def outgoing : grid start S ≃ d.endPorts :=
  ⟨fun x => Empty.elim x.1, fun y => (d.empty.false y).elim,
    fun x => Empty.elim x.1, fun y => (d.empty.false y).elim⟩

def book : Book (alphabet W).clocked S m where
  recipe g := by
    rcases g with _ | (x | _ | _ | _)
    · exact (P.recipe none).wires (Equiv.refl _) (Equiv.refl _)
    · exact P.recipe (some (Instruction.apply x))
    · exact P.recipe (some Instruction.wait)
    · exact P.recipe (some Instruction.fresh)
    exact d.net.wires (Equiv.refl _) d.outgoing

theorem aligned : d.book.Aligned (counterpart W) := by
  intro g f i o h
  change ReleasePair W g f i o at h
  cases h
  exact (d.shadow fun x => (d.empty.false x).elim).wires (Equiv.refl _) d.outgoing
    (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun x => Empty.elim x.1)

theorem schedule (hp : P.Schedule w b) : d.book.Schedule w b where
  once g := by
    rcases g with _ | (x | _ | _ | _)
    · exact hp.once none
    · exact hp.once (some (Instruction.apply x))
    · exact hp.once (some Instruction.wait)
    · exact hp.once (some Instruction.fresh)
    change d.net.events.Nodup
    rw [d.events]
    exact hp.once none
  timed g := by
    rcases g with _ | (x | _ | _ | _)
    · exact hp.timed none
    · exact hp.timed (some (Instruction.apply x))
    · exact hp.timed (some Instruction.wait)
    · exact hp.timed (some Instruction.fresh)
    exact d.timed (hp.timed none)
  ticks g := by
    rcases g with _ | (x | _ | _ | _)
    · exact hp.ticks none
    · exact hp.ticks (some (Instruction.apply x))
    · exact hp.ticks (some Instruction.wait)
    · exact hp.ticks (some Instruction.fresh)
    exact d.ticks.trans (hp.ticks none)
  space g := by
    rcases g with _ | (x | _ | _ | _)
    · exact hp.space none
    · exact hp.space (some (Instruction.apply x))
    · exact hp.space (some Instruction.wait)
    · exact hp.space (some Instruction.fresh)
    have he : max (Fintype.card one) (Fintype.card one) =
        max (Fintype.card one) (Fintype.card start) := by decide
    change d.net.space ≤ max (Fintype.card one) (Fintype.card start) * b
    rw [← he]
    exact d.space.trans (hp.space none)

end Released

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
