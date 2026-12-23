/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.Intertwining
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Freedom

/-!
# Combining freedom on two sets of output sites
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {β γ : B → Bool} {U : Space Q B A} {V : Space T B A} {D : Act Q B B}
    {a : Adapter Q T}

def unionMask (β γ : B → Bool) : B → Bool := fun i => β i || γ i

theorem closed_union (h : LeftClosed U β) (g : LeftClosed U γ) :
    LeftClosed U (unionMask β γ) := by
  intro M hm L hl
  let R : B → Mat Q Q := fun i => if β i then L i else 1
  let T : B → Mat Q Q := fun i => if β i then 1 else L i
  have hr : Allows Scalar β R := by
    intro i hi
    exact ⟨1, by simp [R, hi]⟩
  have ht : Allows Scalar γ T := by
    intro i hi
    cases hβ : β i
    · simpa only [T, hβ, Bool.false_eq_true, ite_false] using
        hl i (by simp [unionMask, hβ, hi])
    exact ⟨1, by simp [T, hβ]⟩
  have he : bank R * bank T = bank L := by
    rw [bank_mul]
    exact congrArg bank (funext fun i => by cases hβ : β i <;> simp [R, T, hβ])
  rw [← he, Matrix.mul_assoc]
  exact h (g hm ht) hr

theorem digit_pull (a : Adapter Q T) {R : B → Mat T Q}
    (ht : Allows a.cut.write β R) {M : Act Q B A} (hm : M ∈ U)
    (hd : CommutesOn U β D) :
    (a.unpack B).adjoint.map D * (bank R * M) = bank R * (D * M) := by
  apply pull_intertwining (X := T) (a.unpack_tp B)
  intro j
  let L : B → Mat Q T := fun i => a.decoder.op (j i)
  change D * (bank L * (bank R * M)) = bank L * (bank R * (D * M))
  rw [← Matrix.mul_assoc (bank L), ← Matrix.mul_assoc (bank L), bank_mul]
  exact hd hm (fun i hi => a.cut.pair ⟨_, rfl⟩ (ht i hi))

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
