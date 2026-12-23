/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Slots

/-!
# Physical fanout, permuted vote, then a layer of the requested operation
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

def detach (A : Ports) : grid A Cell ≃ grid one (grid A Cell) :=
  ⟨fun z => ((), z), Prod.snd, fun _ => rfl, fun _ => rfl⟩

/-- Each vote takes one symbol from each old coordinate, using
a separate fanout output at each new coordinate. -/
def braid (A : Ports) : grid Cell (grid A Cell) ≃ grid Cell (grid A Cell) where
  toFun z := (z.2.2, z.2.1, z.1)
  invFun z := (z.2.2, z.2.1, z.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Nonempty A]

local instance cellPins : Nonempty Cell.Carrier :=
  inferInstanceAs (Nonempty (Fin 5))

local instance rowPins : Nonempty (grid A Cell).Carrier :=
  inferInstanceAs (Nonempty (A × Cell))

def repair (x : Q) (e : Slots A ↪ Fin m) :
    Circuit x (Fin m) (grid A Cell) (grid A Cell) :=
  let u := lineOf (G := alphabet x) Op.copy (first e)
  let v := lineOf (G := alphabet x) Op.vote (second e)
  (u.wires (detach A) (braid A)).thenDo (v.wires (.refl _) (detach A))

theorem input_pins (g : Op) : Nonempty g.take := by
  cases g <;> exact ⟨by first | exact () | exact (0 : Fin 5)⟩

def body (x : Q) (g : Op) (e : Slots g.take ↪ Fin m) :
    Circuit x (Fin m) (grid g.take Cell) (grid g.give Cell) :=
  let _ := input_pins g
  (repair x e).thenDo (lineOf (G := alphabet x) g (third e))

def book (x : Q) : Book (alphabet x) Cell 55 :=
  ⟨fun g => body x g (assign g)⟩

theorem repair_pass (x : Q) (h : Fin m → Bool) (e : Slots A ↪ Fin m)
    (p : grid A Cell → Prop) (a : A) (j : Cell) :
    pass h (repair x e) p (a, j) ↔ h (second e (a, j)) = false ∧
      Except 2 (fun i => h (first e (a, i)) = false ∧ p (a, i)) := by
  let u := lineOf (G := alphabet x) Op.copy (first e)
  let t (i : grid Cell (grid A Cell)) :=
    pass h u (p ∘ (detach A).symm) (braid A i)
  apply (line_pass x Op.vote h (second e) t () (a, j)).trans
  refine and_congr_right fun _ => ?_
  change Except 2 (fun i => t (i, a, j)) ↔ Except 2 _
  have he (i : Cell) : t (i, a, j) ↔ h (first e (a, i)) = false ∧ p (a, i) :=
    line_pass x Op.copy h (first e) _ j (a, i)
  exact iff_of_eq (congrArg (Except 2) (funext fun i => propext (he i)))

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
