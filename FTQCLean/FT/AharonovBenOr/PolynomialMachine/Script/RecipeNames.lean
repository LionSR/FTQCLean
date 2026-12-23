/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.PairedScript
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.ScriptBook

/-!
# Choosing compatible names without changing the recipes

Names are injections on actual events. A renaming preserves the
physical schedule, workspace bound and one-level procedure proofs.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

namespace ScriptBook

variable {w : ℕ} (D : ScriptBook G S w) [Fintype G.Symbol]

structure Naming (g : G.Symbol) where
  loc : (Script.tag (D.code g)).keys → Fin D.slots
  once : (Script.name (D.code g) loc).events.Nodup

def first (g : G.Symbol) : D.Naming g :=
  ⟨Script.slot _ (D.fits g), Script.place_once _ _⟩

def named (n : ∀ g, D.Naming g) : Book G S D.slots where
  recipe g := Script.name (D.code g) (n g).loc

theorem erases (n : ∀ g, D.Naming g) (g : G.Symbol) :
    ((D.named n).recipe g).forget = D.code g := Script.name_forget _ _

theorem named_schedule (n : ∀ g, D.Naming g)
    (used : ∀ g, 1 ≤ max (Fintype.card (G.input g)) (Fintype.card (G.output g))) :
    (D.named n).Schedule w D.capacity where
  once g := (n g).once
  timed g := by rw [← Net.forget_timed, erases]; exact D.timed g
  ticks g := by rw [← Net.forget_ticks, erases]; exact D.ticks g
  space g := by
    have he : (D.code g).space ≤ D.capacity :=
      (Finset.le_sup (f := fun x => (D.code x).space) (mem_univ g)).trans (le_max_right _ _)
    rw [← Net.forget_space, erases]
    exact he.trans (Nat.le_mul_of_pos_left _ (used g))

theorem named_procedures (n : ∀ g, D.Naming g) {c : Coding Q S}
    (h : ∀ g, Checks c (alphabetSpace G g) (D.code g)) :
    Procedures (D.named n) c := fun g => h g _ (n g).once

end ScriptBook

end

end FTQCLean.AharonovBenOr.LevelReduction
