/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Draft

/-!
# From synchronized scripts to a numbered book

Both the number of child slots and the workspace constant are taken
from the constructed circuits. Unused slots do not add occurrences
or artificially change the duration.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

structure ScriptBook (G : Alphabet Q) (S : Ports) (w : ℕ) where
  code : ∀ g, Draft G S (G.input g) (G.output g)
  timed : ∀ g, (code g).Timed
  ticks : ∀ g, (code g).ticks = w

namespace ScriptBook

variable {w : ℕ} (D : ScriptBook G S w) [Fintype G.Symbol]

def slots : ℕ := max 1 (univ.sup fun g => (D.code g).events.length)

def capacity : ℕ := max 1 (univ.sup fun g => (D.code g).space)

theorem slots_pos : 1 ≤ D.slots := le_max_left _ _

theorem capacity_pos : 1 ≤ D.capacity := le_max_left _ _

theorem fits (g : G.Symbol) : (D.code g).events.length ≤ D.slots :=
  (Finset.le_sup (f := fun x => (D.code x).events.length) (mem_univ g)).trans
    (le_max_right _ _)

def book : Book G S D.slots where
  recipe g := Script.place (D.code g) (D.fits g)

theorem schedule (used : ∀ g, 1 ≤ max (Fintype.card (G.input g)) (Fintype.card (G.output g))) :
    D.book.Schedule w D.capacity where
  once g := Script.place_once _ _
  timed g := (Script.place_timed _ _).mpr (D.timed g)
  ticks g := (Script.place_ticks _ _).trans (D.ticks g)
  space g := by
    have he : (D.code g).space ≤ D.capacity :=
      (Finset.le_sup (f := fun x => (D.code x).space) (mem_univ g)).trans (le_max_right _ _)
    exact (Script.place_space (D.code g) (D.fits g)).le.trans
      (he.trans (Nat.le_mul_of_pos_left _ (used g)))

variable {D}

theorem procedures {c : Coding Q S}
    (h : ∀ g, Checks c (alphabetSpace G g) (D.code g)) :
    Procedures D.book c := fun g => Checks.place (h g) (D.fits g)

end ScriptBook

end

end FTQCLean.AharonovBenOr.LevelReduction
