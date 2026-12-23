/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Tensor

/-!
# The leakage reset on an entire density matrix
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

variable (a : Adapter Q T)

def enter : Mat (grid Q Q) (grid T T) := Matrix.of fun z y =>
  if a.mark y.1 = a.mark y.2 ∧ z.1 = a.report y.1 ∧ z.2 = a.report y.2 then 1 else 0

def leave : Mat (grid T T) (grid Q Q) := Matrix.of fun y z =>
  if y.1 = a.embed z.1 ∧ y.2 = a.embed z.2 then 1 else 0

theorem returns : enter a * leave a = 1 := by
  ext i j
  let b : grid T T := (a.embed j.1, a.embed j.2)
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem b (mem_univ _)]
  · have hs : i = j ↔ i.1 = j.1 ∧ i.2 = j.2 := Prod.ext_iff
    rw [enter, leave, Matrix.of_apply, Matrix.of_apply, Matrix.one_apply]
    simp only [b, a.mark_embed, a.report_embed, true_and, hs, ite_true, mul_one]
  intro y _ h
  simp [leave, show ¬ (y.1 = a.embed j.1 ∧ y.2 = a.embed j.2) from
    fun e => h (Prod.ext e.1 e.2)]

def border : Boundary (grid Q Q) (grid T T) where
  read L := L = enter a
  write M := M = leave a
  pair := by
    rintro _ _ rfl rfl
    exact ⟨1, (returns a).trans (one_smul _ _).symm⟩

theorem matrix_unpack (A : Ports) :
    matrix (a.unpack A).adjoint.map = bank (fun _ : A => enter a) := by
  ext x y
  rw [matrix_apply, a.unpack_pull, Matrix.single_apply, bank, Matrix.piKron_apply]
  simp only [enter, Matrix.of_apply, Fintype.prod_boole, forall_and, ← funext_iff, ← ite_and]
  rfl

theorem matrix_pack (A : Ports) :
    matrix (a.pack A).adjoint.map = bank (fun _ : A => leave a) := by
  ext x y
  rw [matrix_apply, a.pack_pull, Matrix.single_apply, bank, Matrix.piKron_apply]
  simp only [leave, Matrix.of_apply, Fintype.prod_boole, forall_and,
    ← funext_iff]
  rfl

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
