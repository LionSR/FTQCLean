/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.Basic
import FTQCLean.FT.AharonovBenOr.Network.Response.Alignment
import FTQCLean.FT.AharonovBenOr.Network.Response.Completion

/-!
# The wait that retains a discarded symbol has exactly the same address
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

def releaseSymbol (W : SetUp Q) : (alphabet W).clocked.Symbol := some Instruction.discard

def emptyMap : start → one := Empty.elim

inductive ReleasePair (W : SetUp Q) :
    ∀ g e : (alphabet W).clocked.Symbol,
      (((alphabet W).clocked.input g) → ((alphabet W).clocked.input e)) →
      (((alphabet W).clocked.output g) → ((alphabet W).clocked.output e)) → Prop
  | discard : ReleasePair W (releaseSymbol W) none id emptyMap

def counterpart (W : SetUp Q) : Companion (alphabet W).clocked where
  paired := ReleasePair W
  empty := by
    intro g f i o h
    cases h
    exact ⟨fun x => Empty.elim x⟩

theorem source_completed (u : Net (alphabet W).clocked J A B) : Completed (counterpart W) u := by
  classical
  apply Completed.of_symbols _ u
  intro j g
  let idle : Net (alphabet W).clocked J one one := Net.gate (G := (alphabet W).clocked) j none
  have hi : idle.Simple := single_line (1 : Act Q one one)
  by_cases he : g = releaseSymbol W
  · subst g
    refine ⟨one, .wires idle (Equiv.refl _) (hideAll one), hi, ?_, idle, hi⟩
    have ht : Shadow (counterpart W) id emptyMap
        (Net.gate (G := (alphabet W).clocked) j (releaseSymbol W)) idle :=
      Shadow.sink (R := counterpart W) j (ReleasePair.discard (W := W))
    exact ht.reroute _ _ (fun _ => rfl) (fun x => Empty.elim x)
  have hs : (Net.gate (G := (alphabet W).clocked) j g).Simple := by
    rcases g with _ | (x | _ | _ | _)
    · exact hi
    · exact single_line x.val.val
    · exact hi
    · exact single_line (loadWord (A := one) (Q := Q) (fun _ => W.blank))
    exact False.elim (he rfl)
  exact Spare.simple hs (Net.gate (G := (alphabet W).clocked) j (some Instruction.fresh))
    (single_line (loadWord (A := one) (Q := Q) (fun _ => W.blank))) idle hi

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
