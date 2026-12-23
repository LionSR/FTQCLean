/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Transfer

/-!
# Physical columns of a recursively encoded bank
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

open Selector

def raised (S : Ports) : (r : ℕ) → {A B : Ports} → (A ≃ B) →
    region S r A ≃ region S r B
  | 0, _, _, e => e
  | r + 1, _, _, e => raised S r (gridMove S e)

theorem raised_refl (S A : Ports) (r : ℕ) :
    raised S r (Equiv.refl A) = Equiv.refl _ := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih => exact ih (grid A S)

theorem raised_square (S : Ports) (r : ℕ) (e : A ≃ A) (f : B ≃ B) (j : A ≃ B)
    (h : ∀ i, j (e i) = f (j i)) (i : region S r A) :
    raised S r j (raised S r e i) = raised S r f (raised S r j i) := by
  induction r generalizing A B with
  | zero => exact h i
  | succ r ih =>
    exact ih (gridMove S e) (gridMove S f) (gridMove S j)
      (fun i => Prod.ext (h i.1) rfl) i

def columns (Q S : Ports) : (r : ℕ) → (A : Ports) →
    grid Q (region S r A) ≃ region S r (grid Q A)
  | 0, _ => Equiv.refl _
  | r + 1, A => (columns Q S r (grid A S)).trans
      (raised S r (A := grid Q (grid A S)) (B := grid (grid Q A) S)
        (Equiv.prodAssoc Q A S).symm)

theorem columns_select (S : Ports) (r : ℕ) (x : Q) (b : Wire A Q)
    (i : grid Q (region S r A)) :
    columns Q S r A (choice x (Entrance.repetition S r b) i) =
      raised S r (choice x b) (columns Q S r A i) := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih =>
    let j : grid Q (grid A S) ≃ grid (grid Q A) S := (Equiv.prodAssoc Q A S).symm
    let y := Entrance.duplicate (S := S) b
    change raised S r j (columns Q S r (grid A S) (choice x (Entrance.repetition S r y) i)) =
      raised S r (gridMove S (choice x b)) (raised S r j (columns Q S r (grid A S) i))
    refine (congrArg (raised S r j) (ih y i)).trans ?_
    exact raised_square S r (choice x y) (gridMove S (choice x b)) j (fun _ => rfl) _

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
