/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Permutation

/-!
# The protected preparation bank and its matching continuation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open Selector Release

variable (P : Book G S m) (r : ℕ) (u : Net G J start (grid Q A))
    (p : Net G J (grid Q A) B)

def bankOut (B : Ports) :=
  (P.compile r (u.index (Sum.inl : J → J ⊕ B))).wires (Equiv.refl _) (columns Q S r A)

def receiving := (P.compile r (front p)).wires (columns Q S r A) (Equiv.refl _)

theorem chosen_full (x : Q) (b : Wire A Q) (h : sites m r (J ⊕ B) → Bool) :
    (chosenRun (bankOut P r u B) x (Entrance.repetition S r b) (receiving P r p)).full
      (G.intact _) h ≤ (P.compile r (front (chosenRun u x b p))).full (G.intact _) h := by
  change _ ≤ (P.compile r (((u.index (Sum.inl : J → J ⊕ B)).wires
    (.refl _) (choice x b)).thenDo (front p))).full _ _
  rw [Entrance.compile_then, compile_wires, raised_refl]
  exact route_full _ _ _ _ _ (columns_select S r x b) h

theorem prepared_pair :
    P.compile r (front (u.thenDo p)) =
      (P.compile r (u.index (Sum.inl : J → J ⊕ B))).thenDo (P.compile r (front p)) :=
  Entrance.compile_then P r _ _

theorem chosen_once (x : Q) (b : Wire A Q) :
    (chosenRun u x b p).events = (u.thenDo p).events := rfl

theorem chosen_time (x : Q) (b : Wire A Q) :
    (chosenRun u x b p).Timed ↔ (u.thenDo p).Timed := Iff.rfl

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
