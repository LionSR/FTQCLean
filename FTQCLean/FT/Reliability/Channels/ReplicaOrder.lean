/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import QICLean.Algebra.Kronecker.MatrixRealignment
import QICLean.Algebra.Kronecker.PartialTranspose
import QICLean.Analysis.Order.FiniteKroneckerOrder
import QICLean.Analysis.TraceNorm.TraceNormContractivity

/-!
# Comparing quadratic forms on positive matrices

A test on two copies of a matrix can be written as an expectation on
two copies, on one copy and its transpose, or on its vectorization.
A two-sided inequality in any one of these orders gives an inequality
of quadratic forms at every length, including on entangled inputs.

This is the tensor argument of Correia, *Weak additivity of coherent
information for depolarizing channels in dimensions 2, 3, and 4*,
Proposition 1 (Zenodo 25260795, version 2.0). We work on two copies, before the qubit
change of basis that yields the four smaller matrices.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace Reliability.ReplicaOrder

noncomputable section

/-- An observable acting on two copies. -/
abbrev Pair (ι : Type*) := Matrix (ι × ι) (ι × ι) ℂ

/-- The order on the two copies, after transposing the second,
or after realigning into a form on matrix entries. -/
inductive View
  | direct
  | second
  | entries

variable {ι : Type*}

/-- The observable in one of the three orders. -/
def test (v : View) (A : Pair ι) : Pair ι :=
  match v with
  | .direct => A
  | .second => Aᵀ.partialTransposeFst
  | .entries => A.realign.submatrix id Prod.swap

/-- The corresponding test state. The outer product is unnormalized. -/
def copies (v : View) (X : Matrix ι ι ℂ) : Pair ι :=
  match v with
  | .direct => X ⊗ₖ X
  | .second => X ⊗ₖ Xᵀ
  | .entries =>
    let w : ι × ι → ℂ := fun p ↦ X p.1 p.2
    vecMulVec w (star w)

theorem copies_pos (v : View) {X : Matrix ι ι ℂ} (h : X.PosSemidef) :
    (copies v X).PosSemidef := by
  cases v with
  | direct => exact h.kronecker h
  | second => exact h.kronecker h.transpose
  | entries => exact posSemidef_vecMulVec_self_star _

variable [Fintype ι]

private theorem expanded (A B : Pair ι) :
    trace (A * B) = ∑ i, ∑ u, ∑ j, ∑ v, A (i,u) (j,v) * B (j,v) (i,u) := by
  change (∑ p : ι × ι, ∑ q : ι × ι, A p q * B q p) = _
  simp only [Fintype.sum_prod_type]

private theorem second_form (A : Pair ι) (X : Matrix ι ι ℂ) :
    trace (test .second A * copies .second X) = trace (A * (X ⊗ₖ X)) := by
  rw [expanded, expanded]
  simp only [test, copies,
    partialTransposeFst_apply, transpose_apply, kroneckerMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

private theorem entries_form (A : Pair ι) (X : Matrix ι ι ℂ) (h : X.IsHermitian) :
    trace (test .entries A * copies .entries X) = trace (A * (X ⊗ₖ X)) := by
  have he (i j : ι) : star (X i j) = X j i := h.apply j i
  rw [expanded, expanded]
  simp only [test, copies,
    submatrix_apply, id_eq, Prod.swap_prod_mk, realign_apply, vecMulVec_apply,
    Pi.star_apply, he, kroneckerMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm (X _ _)]

/-- All three expressions have the same value against a Hermitian input. -/
theorem forms (v : View) (A : Pair ι) {X : Matrix ι ι ℂ} (h : X.IsHermitian) :
    trace (test v A * copies v X) = trace (A * (X ⊗ₖ X)) := by
  cases v with
  | direct => rfl
  | second => exact second_form A X
  | entries => exact entries_form A X h

/-- Order in any one representation compares the quadratic forms. -/
theorem compare (v : View) {A B : Pair ι} (h : (test v B - test v A).PosSemidef)
    {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    (trace (A * (X ⊗ₖ X))).re ≤ (trace (B * (X ⊗ₖ X))).re := by
  have he := h.re_trace_mul_nonneg (copies_pos v hX)
  rw [sub_mul, trace_sub, Complex.sub_re, forms v B hX.isHermitian, forms v A hX.isHermitian,
    sub_nonneg] at he
  exact he

variable {n : ℕ}

/-- The product of the pair observables, with the two copies grouped. -/
def grouped (A : Fin n → Pair ι) : Pair (Fin n → ι) :=
  let p : (Fin n → ι) × (Fin n → ι) → Fin n → ι × ι := fun z i ↦ (z.1 i, z.2 i)
  (piKronecker (ι := fun _ ↦ ι × ι) (κ := fun _ ↦ ι × ι) A).submatrix p p

omit [Fintype ι] in
theorem test_grouped (v : View) (A : Fin n → Pair ι) :
    test v (grouped A) = grouped (fun i ↦ test v (A i)) := by
  cases v <;> ext x y <;> rfl

/-- A common choice of order at all sites suffices. The two observables
and the state may otherwise be different at each site. The state may
also be entangled across sites. -/
theorem tensor (v : View) (A B : Fin n → Pair ι)
    (hp : ∀ i, (test v (B i) + test v (A i)).PosSemidef)
    (hm : ∀ i, (test v (B i) - test v (A i)).PosSemidef)
    {X : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hX : X.PosSemidef) :
    (trace (grouped A * (X ⊗ₖ X))).re ≤ (trace (grouped B * (X ⊗ₖ X))).re := by
  apply compare v _ hX
  rw [test_grouped, test_grouped]
  have h := (piKronecker_add_sub_posSemidef (I := fun _ ↦ ι × ι)
    (fun i ↦ test v (B i)) (fun i ↦ test v (A i)) hp hm).2
  exact h.submatrix (fun (z : (Fin n → ι) × (Fin n → ι)) i ↦ (z.1 i, z.2 i))


/-- One step of a certificate on two copies at one site. -/
def Step (A B : Pair ι) : Prop :=
  ∃ v, (test v B + test v A).PosSemidef ∧ (test v B - test v A).PosSemidef

/-- At each step a different arrangement of the four indices may be used. -/
theorem chain {A B : Pair ι} (h : Relation.ReflTransGen Step A B)
    {X : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hX : X.PosSemidef) :
    (trace (grouped (fun _ ↦ A) * (X ⊗ₖ X))).re ≤
    (trace (grouped (fun _ ↦ B) * (X ⊗ₖ X))).re := by
  induction h with
  | refl => exact le_rfl
  | @tail C D _ h ih =>
    obtain ⟨v, hp, hm⟩ := h
    exact ih.trans (tensor v (fun _ ↦ C) (fun _ ↦ D) (fun _ ↦ hp) (fun _ ↦ hm) hX)


end

end Reliability.ReplicaOrder
