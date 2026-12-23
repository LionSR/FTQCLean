/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Serial
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Parallel
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Route

/-!
# A local decision reads finitely many child rows
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

abbrev Record (J : Type) (m : ℕ) := J × Fin m → Bool

def slot (a : Record J m) (j : J) : Fin m → Bool := a ∘ Prod.mk j

structure Rule (J : Type) (m w : ℕ) where
  run : Record J m → Bool
  rows : Finset J
  bound : rows.card ≤ w
  localizes : ∀ a b, (∀ j ∈ rows, slot a j = slot b j) → run a = run b

def Rule.zero : Rule J m w := ⟨fun _ => false, ∅, by simp, fun _ _ _ => rfl⟩

def Rule.fromSlot (j : J) (p : (Fin m → Bool) → Bool) : Rule J m 1 :=
  ⟨fun a => p (slot a j), {j}, by simp, fun _ _ h => congrArg p (h j (by simp))⟩

def flags (f : J → Rule I m w) (a : Record I m) (j : J) := (f j).run a

def heat (f : A → Rule J m 1) (a : Record J m) := ∑ i, ((f i).run a).toNat

def level (ℓ : ℕ) (f : A → Rule J m 1) (a : Record J m) :=
  fun i => if (f i).run a then ℓ else 1

def paid (z : J → Bool) (s : Finset J) := ∑ j ∈ s, (z j).toNat

def strikes (a : Record J m) (s : Finset J) := ∑ j ∈ s, tally (slot a j)

theorem heat_side (f : A → Rule J m 1) (g : B → Rule J m 1) (a : Record J m) :
    heat (A := side A B) (Sum.elim f g) a = heat f a + heat g a :=
  Fintype.sum_sum_type (fun i : A ⊕ B => ((Sum.elim f g i).run a).toNat)

theorem level_side (f : A → Rule J m 1) (g : B → Rule J m 1) (a : Record J m) :
    level (A := side A B) ℓ (Sum.elim f g) a = Sum.elim (level ℓ f a) (level ℓ g a) := by
  funext i
  cases i <;> rfl

theorem heat_comp (f : A → Rule J m 1) (e : B ≃ A) (a : Record J m) :
    heat (f ∘ e) a = heat f a := e.sum_comp (fun i => ((f i).run a).toNat)

theorem heat_zero (a : Record J m) :
    heat (fun _ : A => Rule.zero) a = 0 := by simp [heat, Rule.zero]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
