/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Sylvester equation

For square matrices `A : n × n` and `B : m × m` over an algebraically closed field, the Sylvester
operator `X ↦ A X - X B` on `n × m` matrices is bijective if and only if `A` and `B` have no
common eigenvalue (Sylvester 1884; Rosenblum 1956).

* `Sylvester.eq_zero_of_disjoint` : if `σ(A) ∩ σ(B) = ∅` and `A X = X B` then `X = 0`. Let
  `p = χ_B`. From `A X = X B` we get `p(A) X = X p(B) = 0` (Cayley–Hamilton), and by the spectral
  mapping theorem `σ(p(A)) = p(σ(A))` does not contain `0`, so `p(A)` is invertible.
* `Sylvester.exists_ne_zero_of_mem` : if `λ ∈ σ(A) ∩ σ(B)`, with `A v = λ v` and `wᵀ B = λ wᵀ`,
  then `X = v wᵀ ≠ 0` solves `A X = X B`.
* `Sylvester.bijective_iff` : the Sylvester operator is bijective iff `σ(A)` and `σ(B)` are
  disjoint; then `A X - X B = C` has a unique solution for every `C`.
-/

open Matrix Polynomial

namespace Sylvester

variable {K : Type*} [Field K] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m]

lemma pow_mul_eq {A : Matrix n n K} {B : Matrix m m K} {X : Matrix n m K} (h : A * X = X * B)
    (k : ℕ) : A ^ k * X = X * B ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

lemma aeval_mul_eq {A : Matrix n n K} {B : Matrix m m K} {X : Matrix n m K} (h : A * X = X * B)
    (p : K[X]) : aeval A p * X = X * aeval B p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial k c =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_smul, pow_mul_eq h]

variable [IsAlgClosed K]

omit [DecidableEq m] in
/-- If `σ(A)` and `σ(B)` are disjoint then `χ_B(A)` is invertible. -/
theorem isUnit_aeval_charpoly [DecidableEq m] [Nonempty m] {A : Matrix n n K} {B : Matrix m m K}
    (hd : Disjoint (spectrum K A) (spectrum K B)) : IsUnit (aeval A B.charpoly) := by
  have hdeg : 0 < degree B.charpoly := by
    rw [charpoly_degree_eq_dim]
    exact_mod_cast Fintype.card_pos
  rw [← spectrum.zero_notMem_iff K, spectrum.map_polynomial_aeval_of_degree_pos A _ hdeg]
  rintro ⟨μ, hμA, hμ⟩
  exact Set.disjoint_left.mp hd hμA (mem_spectrum_iff_isRoot_charpoly.mpr hμ)

/-- **Sylvester–Rosenblum.** If `A` and `B` have no common eigenvalue, the only solution of
`A X = X B` is `X = 0`. -/
theorem eq_zero_of_disjoint {A : Matrix n n K} {B : Matrix m m K} {X : Matrix n m K}
    (hd : Disjoint (spectrum K A) (spectrum K B)) (h : A * X = X * B) : X = 0 := by
  cases isEmpty_or_nonempty m
  · ext i j; exact isEmptyElim j
  have h1 := aeval_mul_eq h B.charpoly
  rw [aeval_self_charpoly, Matrix.mul_zero] at h1
  obtain ⟨u, hu⟩ := isUnit_aeval_charpoly hd
  calc X = ((u⁻¹ : (Matrix n n K)ˣ) : Matrix n n K) * ((u : Matrix n n K) * X) := by
        rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    _ = 0 := by rw [hu, h1, Matrix.mul_zero]

omit [IsAlgClosed K] [DecidableEq n] in
/-- Every eigenvalue has an eigenvector. -/
lemma exists_eigvec [DecidableEq n] {M : Matrix n n K} {μ : K} (hM : μ ∈ spectrum K M) :
    ∃ v : n → K, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hM
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr hM
  refine ⟨v, hv0, ?_⟩
  rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_eq_zero] at hv
  exact hv.symm

omit [IsAlgClosed K] in
/-- A common eigenvalue gives a nonzero solution `X = v wᵀ` of `A X = X B`. -/
theorem exists_ne_zero_of_mem {A : Matrix n n K} {B : Matrix m m K} {μ : K}
    (hA : μ ∈ spectrum K A) (hB : μ ∈ spectrum K B) :
    ∃ X : Matrix n m K, X ≠ 0 ∧ A * X = X * B := by
  obtain ⟨v, hv0, hv⟩ := exists_eigvec hA
  obtain ⟨w, hw0, hw⟩ := exists_eigvec (M := Bᵀ) (by rwa [spectrum_transpose])
  rw [mulVec_transpose] at hw
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
  refine ⟨vecMulVec v w, fun h0 => ?_, ?_⟩
  · have := congrFun (congrFun h0 i) j
    rw [vecMulVec_apply] at this
    exact mul_ne_zero hi hj this
  · ext a b
    have ha := congrFun hv a
    have hb := congrFun hw b
    simp only [mulVec, dotProduct, vecMul, Pi.smul_apply, smul_eq_mul] at ha hb
    simp only [Matrix.mul_apply, vecMulVec_apply]
    calc ∑ k, A a k * (v k * w b) = (∑ k, A a k * v k) * w b := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = v a * ∑ k, w k * B k b := by rw [ha, hb]; ring
      _ = ∑ k, v a * w k * B k b := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring

variable (K) in
/-- The Sylvester operator `X ↦ A X - X B`. -/
def op (A : Matrix n n K) (B : Matrix m m K) : Matrix n m K →ₗ[K] Matrix n m K where
  toFun X := A * X - X * B
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub]

/-- **The Sylvester equation `A X - X B = C` is uniquely solvable for every `C` iff `A` and `B`
have no common eigenvalue.** -/
theorem bijective_iff {A : Matrix n n K} {B : Matrix m m K} :
    Function.Bijective (op K A B) ↔ Disjoint (spectrum K A) (spectrum K B) := by
  constructor
  · intro hb
    rw [Set.disjoint_left]
    intro μ hA hB
    obtain ⟨X, hX0, hX⟩ := exists_ne_zero_of_mem hA hB
    refine hX0 (hb.1 (?_ : op K A B X = op K A B 0))
    rw [map_zero]
    change A * X - X * B = 0
    rw [hX, sub_self]
  · intro hd
    have hinj : Function.Injective (op K A B) := by
      rw [injective_iff_map_eq_zero]
      intro X hX
      exact eq_zero_of_disjoint hd (sub_eq_zero.mp hX)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end Sylvester
