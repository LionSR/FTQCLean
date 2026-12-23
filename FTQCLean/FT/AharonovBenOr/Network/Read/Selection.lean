/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Population

/-!
# Diagonal selection at a simulation cut

Selecting a report commutes with arbitrary operators on a damaged
interface whenever its populated words are insensitive there. The
selected subspace therefore has the same permitted input and output
masks.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}


variable [DecidableEq O] {f : Wire B Q → O} {z : O}

def selectReport (f : Wire B Q → O) (z : O) : Act Q B A →ₗ[ℂ] Act Q B A where
  toFun M := test f z * M
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

def selected (f : Wire B Q → O) (z : O) (U : Space Q B A) : Space Q B A :=
  U.map (selectReport f z)

theorem selected_mem (f : Wire B Q → O) (z : O) {M : Act Q B A} (hm : M ∈ U) :
    test f z * M ∈ selected f z U := ⟨_, hm, rfl⟩

omit [DecidableEq O] in
theorem off_of_bank {L : B → Mat Q Q} (hl : Allows Scalar β L)
    {x y : Wire B Q} (h : bank L x y ≠ 0) : Off β y x := by
  intro i hi
  obtain ⟨a, ha⟩ := hl i hi
  have hh := bank_nonzero h i
  rw [ha, Matrix.smul_apply, Matrix.one_apply] at hh
  by_contra hne
  simp [Ne.symm hne] at hh

theorem test_through {L : Matrix (Wire B Q) (Wire C D) ℂ} {M : Act D C A}
    {g : Wire C D → O}
    (h : ∀ x y a, L x y ≠ 0 → M y a ≠ 0 → g y = f x) :
    test f z * (L * M) = L * (test g z * M) := by
  ext x a
  rw [test, test, Matrix.diagonal_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.diagonal_mul]
  by_cases hl : L x y = 0
  · simp [hl]
  by_cases hm : M y a = 0
  · simp [hm]
  rw [h x y a hl hm, mul_left_comm]

theorem LeftClosed.selected (h : LeftClosed U β) (hf : Insensitive U β f) (z : O) :
    LeftClosed (LevelReduction.selected f z U) β := by
  rintro _ ⟨M, hm, rfl⟩ L hl
  change bank L * (test f z * M) ∈ _
  have he := test_through (L := bank L) (M := M) (g := f) (f := f) (z := z)
    (fun x y a hl' hm' => hf y x ⟨M, hm, a, hm'⟩ (off_of_bank hl hl'))
  rw [← he]
  exact selected_mem _ _ (h hm hl)

theorem RightClosed.selected (h : RightClosed U α) (f : Wire B Q → O) (z : O) :
    RightClosed (LevelReduction.selected f z U) α := by
  rintro _ ⟨M, hm, rfl⟩ L hl
  change test f z * M * bank L ∈ _
  rw [Matrix.mul_assoc]
  exact selected_mem _ _ (h hm hl)

end

end FTQCLean.AharonovBenOr.LevelReduction
