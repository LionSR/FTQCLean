/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.ReadPanel

/-!
# Selecting an observable on the output of a fault path

No disjoint-support or computational-basis assumption is made on the
encoded symbols. The selectors act by matrix multiplication.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {α : A → Bool} {β : B → Bool} {U : Space Q B A}
    {V : Space (words S Q) B A} {c : Code Q S}
    {W : Space Q (grid B S) (grid A S)}
    {P : Book G S m} {R : Reader G S m}

variable {D : Act Q B B} {v : Script H S S}

def CommutesOn (U : Space Q B A) (β : B → Bool) (D : Act Q B B) : Prop :=
  ∀ {M : Act Q B A}, M ∈ U → ∀ {L : B → Mat Q Q}, Allows Scalar β L →
    D * (bank L * M) = bank L * (D * M)

def StableTest (U : Space Q B A) (D : Act Q B B) : Prop :=
  ∀ β, LeftClosed U β → CommutesOn U β D

theorem commutes_clean (U : Space Q B A) (D : Act Q B B) : CommutesOn U (Clean B) D := by
  intro M _ L hl
  obtain ⟨a, ha⟩ := scalar_bank hl
  rw [ha, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul]

def applyTest (D : Act Q B B) : Act Q B A →ₗ[ℂ] Act Q B A where
  toFun M := D * M
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

def filtered (D : Act Q B B) (U : Space Q B A) : Space Q B A :=
  U.map (applyTest D)

theorem filtered_mem (D : Act Q B B) {M : Act Q B A} (hm : M ∈ U) :
    D * M ∈ filtered D U := ⟨_, hm, rfl⟩

theorem filtered_left (h : LeftClosed U β) (hd : CommutesOn U β D) :
    LeftClosed (filtered D U) β := by
  rintro _ ⟨M, hm, rfl⟩ L hl
  change bank L * (D * M) ∈ _
  rw [← hd hm hl]
  exact filtered_mem _ (h hm hl)

theorem filtered_right (h : RightClosed U α) (D : Act Q B B) :
    RightClosed (filtered D U) α := by
  rintro _ ⟨M, hm, rfl⟩ L hl
  change D * M * bank L ∈ _
  rw [Matrix.mul_assoc]
  exact filtered_mem _ (h hm hl)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
