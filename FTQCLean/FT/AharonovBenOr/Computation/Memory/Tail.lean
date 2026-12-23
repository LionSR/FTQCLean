/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Schedule
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Reduce

/-!
# Recovering one raw control at any of the three clock residues
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

def step (x : Q) (j : Fin 3) : Circuit x (Fin 3) one one :=
  Net.gate (G := alphabet x) j Op.rest

def pad (u : Circuit x (Fin 3) A one) : Fin 3 → Circuit x (Fin 3) A one
  | 0 => u
  | 1 => u.thenDo (step x 1)
  | 2 => (u.thenDo (step x 1)).thenDo (step x 2)

def idle (x : Q) : Circuit x (Fin 3) one one := step x 0

def shrink (x : Q) : Circuit x (Fin 3) (grid one Cell) one :=
  (Net.gate (G := alphabet x) 0 Op.vote).wires
    ⟨Prod.snd, fun j => ((), j), fun _ => rfl, fun _ => rfl⟩ (.refl _)

structure EndCap (u : Circuit x (Fin 3) A one) (k : ℕ) : Prop where
  once : u.events.Nodup
  timed : u.Timed
  clock : u.ticks = k + 1
  width : u.space ≤ 5

theorem idle_clock (x : Q) (k : Fin 3) : EndCap (pad (idle x) k) k.val := by
  fin_cases k <;> constructor
  all_goals
    first
    | rfl
    | trivial
    | exact (by decide : 1 ≤ 5)
    | exact (by decide : [0, 1, (2 : Fin 3)].Nodup)
    | exact (by decide : [0, (1 : Fin 3)].Nodup)
    | exact List.nodup_singleton _

theorem shrink_clock (x : Q) (k : Fin 3) : EndCap (pad (shrink x) k) k.val := by
  fin_cases k <;> constructor
  all_goals
    first
    | rfl
    | trivial
    | exact (by decide : [0, 1, (2 : Fin 3)].Nodup)
    | exact (by decide : [0, (1 : Fin 3)].Nodup)
    | exact List.nodup_singleton _

theorem padded {u : Circuit x (Fin 3) A one} (k : Fin 3)
    {p : A → Prop} {h : Fin 3 → Bool} (hh : ∀ i, h i = false) (hu : pass h u p ()) :
    pass h (pad u k) p () := by
  fin_cases k
  · exact hu
  · exact ⟨hh _, hu⟩
  exact ⟨hh _, hh _, hu⟩

theorem end_pass (u : Circuit x J A one) (h : J × Fin 55 → Bool)
    (hh : pass (Book.promote 1 h) u (fun _ => True) ()) (k : Fin 3)
    (f : Fin 3 → Bool) (hf : ∀ i, f i = false) :
    pass f (pad (shrink x) k) (pass h ((book x).grow u) (fun _ => True)) () :=
  padded k hf ⟨hf 0, voted_output u h hh⟩

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
