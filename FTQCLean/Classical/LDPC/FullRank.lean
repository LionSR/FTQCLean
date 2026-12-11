/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.InformationTheory.Hamming

/-!
# Removing redundant checks

Every binary parity-check matrix has a subset of its rows that is linearly independent and spans
the same row space (`exists_independent_rows`). The pruned matrix has the same code, its
transpose has zero kernel, and its rows and columns are no heavier than those of the original.
The hypergraph product needs the distance of `ker Hᵀ`; for a pruned matrix this kernel is zero.
-/

open Matrix

namespace LDPC

variable {κ ι : Type*} [Finite κ] [Fintype ι]

/-- **A spanning set of independent rows.** For every binary matrix `H` there are `m` distinct
rows `e 0, …, e (m - 1)` such that the submatrix has the same code as `H` and its transpose has
zero kernel. -/
theorem exists_independent_rows (H : Matrix κ ι F2) :
    ∃ (m : ℕ) (e : Fin m → κ), Function.Injective e ∧
      (∀ x, H.submatrix e id *ᵥ x = 0 ↔ H *ᵥ x = 0) ∧
      ∀ y : Fin m → F2, (H.submatrix e id)ᵀ *ᵥ y = 0 → y = 0 := by
  obtain ⟨κ', a, ha, hsp, hli⟩ := exists_linearIndependent' F2 (fun i => H i)
  have : Finite κ' := Finite.of_injective a ha
  let eq := Finite.equivFin κ'
  refine ⟨Nat.card κ', a ∘ eq.symm, ha.comp eq.symm.injective, fun x => ?_, fun y hy => ?_⟩
  · constructor
    · intro h
      let Lx : (ι → F2) →ₗ[F2] F2 :=
        { toFun := fun v => v ⬝ᵥ x
          map_add' := fun u v => add_dotProduct u v x
          map_smul' := fun c v => smul_dotProduct c v x }
      have hle : Submodule.span F2 (Set.range ((fun i => H i) ∘ a)) ≤ LinearMap.ker Lx := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        have := congrFun h (eq k)
        simpa [Lx, mulVec, submatrix] using this
      funext i
      have hi : H i ∈ Submodule.span F2 (Set.range ((fun i => H i) ∘ a)) := by
        rw [hsp]; exact Submodule.subset_span ⟨i, rfl⟩
      exact hle hi
    · intro h
      funext k
      have := congrFun h (a (eq.symm k))
      simpa [mulVec, submatrix] using this
  · have hli' : LinearIndependent F2 ((fun i => H i) ∘ a ∘ eq.symm) :=
      hli.comp eq.symm eq.symm.injective
    have hsum : ∑ k, y k • ((fun i => H i) ∘ a ∘ eq.symm) k = 0 := by
      funext j
      have := congrFun hy j
      simpa [mulVec, dotProduct, transpose, submatrix, Finset.sum_apply, mul_comm] using this
    funext k
    exact Fintype.linearIndependent_iff.1 hli' y hsum k

end LDPC
