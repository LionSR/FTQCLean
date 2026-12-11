/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Ranks of flattenings of a tensor

A tensor with several indices can be read as a matrix in several ways, by grouping its indices
into a row index and a column index; these matrices are its flattenings. This file compares the
ranks of flattenings and proves the rank inequality behind the quantum Singleton bound.

## Main statements

* `Matrix.rank_add_le`, `Matrix.rank_sum_le`: the rank is subadditive.
* `Matrix.rank_le_card_mul_rank_flatten`: splitting the row index `b × c` of a matrix into
  `b` and moving `c` to the columns divides the rank by at most `card c`.
* `Matrix.card_mul_rank_le_rank_of_eq_ite`: the rank of a block-diagonal matrix with `card R`
  equal blocks `Γ` is at least `card R * rank Γ`.
* `Matrix.card_le_card_of_partialTrace_eq_ite`: a nonzero tensor `M (x, y, z) r` whose partial
  traces over `(y, z)` and over `(x, z)` are, as matrices indexed by `r`, diagonal with constant
  diagonal, has at most as many values of `r` as of `z`.
-/

open Matrix
open scoped ComplexOrder

namespace Matrix

variable {𝕜 : Type*} [Field 𝕜] {m n : Type*}

/-- The rank of a sum is at most the sum of the ranks. -/
theorem rank_add_le [Finite n] (A B : Matrix m n 𝕜) : (A + B).rank ≤ A.rank + B.rank := by
  have := Fintype.ofFinite n
  simp only [← finrank_range_mulVecLin]
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The rank of a finite sum is at most the sum of the ranks. -/
theorem rank_sum_le [Finite n] {κ : Type*} (s : Finset κ) (A : κ → Matrix m n 𝕜) :
    (∑ k ∈ s, A k).rank ≤ ∑ k ∈ s, (A k).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- A nonzero matrix has positive rank. -/
theorem rank_pos_of_ne_zero [Finite n] {A : Matrix m n 𝕜} (hA : A ≠ 0) : 0 < A.rank := by
  have := Fintype.ofFinite n
  refine Nat.pos_of_ne_zero fun h ↦ hA ?_
  rw [← finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  exact Matrix.mulVecLin_injective (by rw [mulVecLin_zero]; exact h)

/-- Moving the index `c` of the rows of `W : Matrix (b × c) n` to the columns divides the rank
by at most `card c`. -/
theorem rank_le_card_mul_rank_flatten [Finite n] {b c : Type*} [Finite b] [Fintype c]
    (W : Matrix (b × c) n 𝕜) :
    W.rank ≤ Fintype.card c * (of fun (y : b) (q : c × n) ↦ W (y, q.1) q.2).rank := by
  classical
  have := Fintype.ofFinite b
  have := Fintype.ofFinite n
  set F : Matrix b (c × n) 𝕜 := of fun y q ↦ W (y, q.1) q.2
  have hW : W = ∑ z, diagonal (fun p : b × c ↦ if p.2 = z then (1 : 𝕜) else 0) *
      F.submatrix (Prod.fst : b × c → b) (fun j : n ↦ (z, j)) := by
    ext ⟨y, z'⟩ j
    simp [F, Matrix.sum_apply, diagonal_mul]
  calc W.rank ≤ ∑ z : c, (diagonal (fun p : b × c ↦ if p.2 = z then (1 : 𝕜) else 0) *
        F.submatrix (Prod.fst : b × c → b) (fun j : n ↦ (z, j))).rank := hW ▸ rank_sum_le _ _
    _ ≤ ∑ _z : c, F.rank := Finset.sum_le_sum fun z _ ↦
        (rank_mul_le_right _ _).trans (rank_submatrix_le _ _ _)
    _ = Fintype.card c * F.rank := by simp

/-- A matrix indexed by `R × a` that is block diagonal with all blocks equal to `Γ` has rank at
least `card R * rank Γ`. -/
theorem card_mul_rank_le_rank_of_eq_ite {R a : Type*} [Fintype R] [DecidableEq R] [Finite a]
    (Γ : Matrix a a 𝕜) (P : Matrix (R × a) (R × a) 𝕜)
    (hP : ∀ r x r' x', P (r, x) (r', x') = if r = r' then Γ x x' else 0) :
    Fintype.card R * Γ.rank ≤ P.rank := by
  have := Fintype.ofFinite a
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin]
  set U := LinearMap.range Γ.mulVecLin
  let f : (R → U) →ₗ[𝕜] (R × a → 𝕜) :=
    LinearMap.pi fun p ↦ (LinearMap.proj p.2) ∘ₗ U.subtype ∘ₗ (LinearMap.proj p.1)
  have hf : ∀ g, f g ∈ LinearMap.range P.mulVecLin := by
    intro g
    choose u hu using fun r ↦ (g r).property
    refine ⟨fun p ↦ u p.1 p.2, ?_⟩
    funext ⟨r, x⟩
    have := congrFun (hu r) x
    simp only [mulVecLin_apply, mulVec, dotProduct] at this
    simp [f, mulVec, dotProduct, Fintype.sum_prod_type, hP, ← this]
  have hinj : Function.Injective (f.codRestrict _ hf) := by
    intro g g' h
    funext r
    ext x
    exact congrFun (congrArg Subtype.val h) (r, x)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this

section Flattening

variable {R a b c : Type*} [Fintype R] [DecidableEq R] [Fintype a] [Fintype b] [Fintype c]

/-- One half of `Matrix.card_le_card_of_partialTrace_eq_ite`: under its hypotheses,
`card R * rank ΓA ≤ card c * rank ΓB`. -/
theorem card_mul_rank_le_of_partialTrace_eq_ite (M : Matrix (a × b × c) R ℂ)
    (ΓA : Matrix a a ℂ) (ΓB : Matrix b b ℂ)
    (hA : ∀ r r' x x', ∑ y, ∑ z, M (x, y, z) r * star (M (x', y, z) r') =
      if r = r' then ΓA x x' else 0)
    (hB : ∀ r r' y y', ∑ x, ∑ z, M (x, y, z) r * star (M (x, y', z) r') =
      if r = r' then ΓB y y' else 0) :
    Fintype.card R * ΓA.rank ≤ Fintype.card c * ΓB.rank := by
  set F : Matrix (R × a) (b × c) ℂ := of fun p q ↦ M (p.2, q.1, q.2) p.1
  set G : Matrix b (c × R × a) ℂ := of fun y q ↦ M (q.2.2, y, q.1) q.2.1
  have hF : Fintype.card R * ΓA.rank ≤ F.rank := by
    rw [← rank_self_mul_conjTranspose F]
    refine card_mul_rank_le_rank_of_eq_ite (R := R) ΓA _ fun r x r' x' ↦ ?_
    simp only [F, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type]
    exact hA r r' x x'
  have hG : G * Gᴴ = (Fintype.card R : ℂ) • ΓB := by
    ext y y'
    simp only [G, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
      Matrix.smul_apply, smul_eq_mul]
    have h : ∀ r, ∑ z, ∑ x, M (x, y, z) r * star (M (x, y', z) r) = ΓB y y' := fun r ↦ by
      rw [Finset.sum_comm]; simpa using hB r r y y'
    rw [Finset.sum_comm]
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hGr : G.rank ≤ ΓB.rank := by
    classical
    rw [← rank_self_mul_conjTranspose, hG, ← smul_one_mul]
    exact rank_mul_le_right _ _
  calc Fintype.card R * ΓA.rank ≤ F.rank := hF
    _ = Fᵀ.rank := (rank_transpose F).symm
    _ ≤ Fintype.card c * G.rank := rank_le_card_mul_rank_flatten Fᵀ
    _ ≤ Fintype.card c * ΓB.rank := Nat.mul_le_mul_left _ hGr

omit [Fintype R] [Fintype a] in
/-- Under the hypothesis `hA` of `Matrix.card_le_card_of_partialTrace_eq_ite`, the partial
trace `ΓA` of a nonzero tensor is nonzero. -/
theorem ne_zero_of_partialTrace_eq_ite {M : Matrix (a × b × c) R ℂ} (hM : M ≠ 0)
    {ΓA : Matrix a a ℂ}
    (hA : ∀ r r' x x', ∑ y, ∑ z, M (x, y, z) r * star (M (x', y, z) r') =
      if r = r' then ΓA x x' else 0) : ΓA ≠ 0 := by
  intro h0
  refine hM (ext fun ⟨x, y, z⟩ r ↦ ?_)
  have h := hA r r x x
  rw [ite_eq_left rfl, h0, Matrix.zero_apply, ← Fintype.sum_prod_type'] at h
  have h' : (fun q : b × c ↦ M (x, q.1, q.2) r) ⬝ᵥ star (fun q ↦ M (x, q.1, q.2) r) = 0 := h
  exact congrFun (dotProduct_self_star_eq_zero.mp h') (y, z)

/-- **Rank form of the quantum Singleton argument.** Let `M (x, y, z) r` be a nonzero tensor
whose partial trace over `(y, z)` is `δ_{r r'} ΓA` and whose partial trace over `(x, z)` is
`δ_{r r'} ΓB`. Then the index `r` takes at most as many values as `z`. -/
theorem card_le_card_of_partialTrace_eq_ite (M : Matrix (a × b × c) R ℂ) (hM : M ≠ 0)
    (ΓA : Matrix a a ℂ) (ΓB : Matrix b b ℂ)
    (hA : ∀ r r' x x', ∑ y, ∑ z, M (x, y, z) r * star (M (x', y, z) r') =
      if r = r' then ΓA x x' else 0)
    (hB : ∀ r r' y y', ∑ x, ∑ z, M (x, y, z) r * star (M (x, y', z) r') =
      if r = r' then ΓB y y' else 0) :
    Fintype.card R ≤ Fintype.card c := by
  set M' : Matrix (b × a × c) R ℂ := of fun p r ↦ M (p.2.1, p.1, p.2.2) r
  have hM' : M' ≠ 0 := fun h ↦ hM (ext fun ⟨x, y, z⟩ r ↦ congrFun (congrFun h (y, x, z)) r)
  have h1 := card_mul_rank_le_of_partialTrace_eq_ite M ΓA ΓB hA hB
  have h2 := card_mul_rank_le_of_partialTrace_eq_ite M' ΓB ΓA hB hA
  have hA0 := rank_pos_of_ne_zero (ne_zero_of_partialTrace_eq_ite hM hA)
  have hB0 := rank_pos_of_ne_zero (ne_zero_of_partialTrace_eq_ite hM' hB)
  by_contra hlt
  rw [not_le] at hlt
  have := Nat.mul_lt_mul_of_pos_right hlt hB0
  have := Nat.mul_lt_mul_of_pos_right hlt hA0
  omega

end Flattening

end Matrix
