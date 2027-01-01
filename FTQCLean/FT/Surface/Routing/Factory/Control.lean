/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Visits

/-!
# Nonanticipation for a measured instruction stream

Agreement on the first j reported bits fixes the first j+1
instructions. When a block is complete it fixes the return
value as well. Composition may inspect only that return value.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace PatchWire

open Calendar (Key)

open Relay.Tree (slot child)

variable {d t : ℕ}

namespace Bench

namespace Control

abbrev Record := List (Step 6) × List F2

def join (x y : Record) : Record := (x.1 ++ y.1, x.2 ++ y.2)

def Aligned (n : ℕ) (x : Record) := x.1.length = n ∧ x.2.length = n

def Before {A : Type} (n : ℕ) (x y : Record) (a b : A) :=
  ∀ j : ℕ, x.2.take j = y.2.take j →
    x.1.take (j + 1) = y.1.take (j + 1) ∧ (n ≤ j → a = b)

variable {A B : Type} {x y v w : Record} {a b : A} {c d : B}

theorem fixed (n : ℕ) (x : Record) (a : A) : Before n x x a a :=
  fun _ _ => ⟨rfl, fun _ => rfl⟩

theorem seen (u : Step 6) (a b : F2) : Before 1 ([u], [a]) ([u], [b]) a b := by
  intro j e
  exact ⟨rfl, fun h => by
    change [a].take j = [b].take j at e
    rw [List.take_of_length_le (by simpa using h), List.take_of_length_le (by simpa using h)] at e
    exact (List.cons.inj e).1⟩

theorem Aligned.join {l r : ℕ} (h : Aligned l x) (g : Aligned r v) :
    Aligned (l + r) (join x v) := by
  simp only [Control.join, Aligned, List.length_append, h.1, h.2, g.1, g.2, and_self]

theorem Before.join {l r : ℕ} (h : Before l x y a b) (g : a = b → Before r v w c d)
    (hx : Aligned l x) (hy : Aligned l y) :
    Before (l + r) (join x v) (join y w) c d := by
  intro j e
  change (x.2 ++ v.2).take j = (y.2 ++ w.2).take j at e
  change (x.1 ++ v.1).take (j + 1) = (y.1 ++ w.1).take (j + 1) ∧ _
  have ⟨_, _⟩ := hx
  have ⟨_, _⟩ := hy
  by_cases p : j < l
  · rw [List.take_append_of_le_length (by omega : j ≤ x.2.length),
      List.take_append_of_le_length (by omega : j ≤ y.2.length)] at e
    rw [List.take_append_of_le_length (by omega : j + 1 ≤ x.1.length),
      List.take_append_of_le_length (by omega : j + 1 ≤ y.1.length)]
    exact ⟨(h j e).1, fun z => by omega⟩
  have e₁ := congrArg (List.take l) e
  rw [List.take_take, List.take_take, min_eq_left (by omega : l ≤ j),
    List.take_append_of_le_length hx.2.ge, List.take_append_of_le_length hy.2.ge] at e₁
  obtain ⟨u, z⟩ := h l e₁
  rw [List.take_of_length_le (by omega : x.1.length ≤ l + 1),
    List.take_of_length_le (by omega : y.1.length ≤ l + 1)] at u
  rw [List.take_of_length_le hx.2.le, List.take_of_length_le hy.2.le] at e₁
  rw [List.take_append, List.take_append,
    List.take_of_length_le (by omega : x.2.length ≤ j),
    List.take_of_length_le (by omega : y.2.length ≤ j), hx.2, hy.2, e₁] at e
  obtain ⟨s, t⟩ := g (z le_rfl) (j - l) (List.append_cancel_left e)
  rw [List.take_append, List.take_append,
    List.take_of_length_le (by omega : x.1.length ≤ j + 1),
    List.take_of_length_le (by omega : y.1.length ≤ j + 1), hx.1, hy.1, u,
    show j + 1 - l = j - l + 1 by omega, s]
  exact ⟨rfl, fun z => t (by omega)⟩

end Control

end Bench

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
