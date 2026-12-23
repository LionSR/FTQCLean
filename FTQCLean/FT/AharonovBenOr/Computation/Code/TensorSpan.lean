/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.InputCost
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Expanding the tensor of subspaces with different error sets per block
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem matrix_terms {D : Set (Mat X Y)} {M : Mat X Y}
    (hm : M ∈ Submodule.span ℂ D) :
    ∃ (s : Finset D) (f : D → ℂ), M = ∑ j : s, f j.val • j.val.val := by
  classical
  obtain ⟨l, rfl⟩ := (Finsupp.mem_span_iff_linearCombination ℂ D M).mp hm
  refine ⟨l.support, l, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact (sum_attach l.support (fun j => l j • j.val)).symm

theorem bank_span {D : A → Set (Mat X Y)} {L : A → Mat X Y}
    (hl : ∀ i, L i ∈ Submodule.span ℂ (D i)) :
    bank L ∈ Submodule.span ℂ {M | ∃ T : A → Mat X Y, (∀ i, T i ∈ D i) ∧ M = bank T} := by
  classical
  choose s f hf using fun i => matrix_terms (hl i)
  let a := fun (t : ∀ i, s i) => ∏ i, f i (t i).val
  let R := fun (t : ∀ i, s i) i => (t i).val.val
  have he : bank L = ∑ t : ∀ i, s i, a t • bank (R t) := by
    ext x y
    rw [bank, Matrix.piKron_apply, Matrix.sum_apply]
    simp only [hf, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun t _ => prod_mul_distrib
  rw [he]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨R t, fun i => (t i).val.property, rfl⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
