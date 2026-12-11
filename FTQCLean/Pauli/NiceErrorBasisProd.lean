/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.GaloisQudit
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Products of nice error bases and registers of any dimension

Two registers with nice error bases `E g` and `F h` give a nice error basis `E g ⊗ F h` of the
joint register, whose index group is the product of the two index groups.

This realizes the first approach of the book to registers of a dimension `q` that is not a
prime power: write `q = ∏ p_i^{m_i}` and treat each factor `p_i^{m_i}` as a sub-register with
the Pauli group of the Galois qudit over `GF(p_i^{m_i})`. The index group of the resulting
basis is abelian, and every element has order dividing the product of the distinct primes of
`q`; for the Heisenberg–Weyl basis of the same register it is `q` (`QuditPauli.niceErrorBasis`),
so the two approaches differ when `q` is not squarefree.

Source: Gottesman, Section 8.1.3 (p. 130) and Section 8.1.4 (Definitions 8.4, 8.5, p. 131).

## Main definitions

* `NiceErrorBasis.prod`: the tensor product of two nice error bases.
* `NiceErrorBasis.indexGroupProdEquiv`: its index group is the product of the index groups.

## Main statements

* `NiceErrorBasis.exists_of_primeFactorization`: a register of every dimension `q ≥ 1` carries
  a nice error basis assembled from Galois qudits, with abelian index group of exponent dividing
  the product of the primes of `q`.
-/

open Matrix
open scoped Kronecker

namespace NiceErrorBasis

variable {G₁ D₁ G₂ D₂ : Type*} [Fintype G₁] [DecidableEq G₁] [Fintype D₁] [DecidableEq D₁]
  [Fintype G₂] [DecidableEq G₂] [Fintype D₂] [DecidableEq D₂]

/-- The tensor product of two nice error bases: the operators `E g ⊗ F h` on the joint register
of two sub-registers, each with its own error basis (Gottesman, Section 8.1.3, p. 130, and
Definition 8.4, p. 131). -/
noncomputable def prod (B₁ : NiceErrorBasis G₁ D₁) (B₂ : NiceErrorBasis G₂ D₂) :
    NiceErrorBasis (G₁ × G₂) (D₁ × D₂) where
  E g := B₁.E g.1 ⊗ₖ B₂.E g.2
  idx := (B₁.idx, B₂.idx)
  E_idx := by rw [B₁.E_idx, B₂.E_idx, one_kronecker_one]
  mem_unitaryGroup g := kronecker_mem_unitary (B₁.mem_unitaryGroup _) (B₂.mem_unitaryGroup _)
  trace_conjTranspose_mul g h := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, trace_kronecker,
      B₁.trace_conjTranspose_mul, B₂.trace_conjTranspose_mul, Fintype.card_prod, Nat.cast_mul]
    by_cases h1 : g.1 = h.1 <;> by_cases h2 : g.2 = h.2 <;> simp [h1, h2, Prod.ext_iff]
  card_eq := by rw [Fintype.card_prod, Fintype.card_prod, B₁.card_eq, B₂.card_eq, mul_pow]
  mulIdx g h := (B₁.mulIdx g.1 h.1, B₂.mulIdx g.2 h.2)
  coeff g h := B₁.coeff g.1 h.1 * B₂.coeff g.2 h.2
  mul_eq g h := by
    rw [← mul_kronecker_mul, B₁.mul_eq, B₂.mul_eq, smul_kronecker, kronecker_smul, smul_smul]

@[simp] theorem prod_E (B₁ : NiceErrorBasis G₁ D₁) (B₂ : NiceErrorBasis G₂ D₂) (g : G₁ × G₂) :
    (B₁.prod B₂).E g = Matrix.kroneckerMap (· * ·) (B₁.E g.1) (B₂.E g.2) :=
  rfl

/-- The index group of a tensor product of nice error bases is the product of the index
groups. -/
noncomputable def indexGroupProdEquiv (B₁ : NiceErrorBasis G₁ D₁) (B₂ : NiceErrorBasis G₂ D₂) :
    (B₁.prod B₂).IndexGroup ≃* B₁.IndexGroup × B₂.IndexGroup where
  toFun g := (B₁.toIndex ((B₁.prod B₂).toIndex.symm g).1,
    B₂.toIndex ((B₁.prod B₂).toIndex.symm g).2)
  invFun g := (B₁.prod B₂).toIndex (B₁.toIndex.symm g.1, B₂.toIndex.symm g.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The index group of a tensor product of nice error bases with abelian index groups is
abelian. -/
theorem prod_mul_comm {B₁ : NiceErrorBasis G₁ D₁} {B₂ : NiceErrorBasis G₂ D₂}
    (h₁ : ∀ g h : B₁.IndexGroup, g * h = h * g) (h₂ : ∀ g h : B₂.IndexGroup, g * h = h * g)
    (g h : (B₁.prod B₂).IndexGroup) : g * h = h * g :=
  (indexGroupProdEquiv B₁ B₂).injective (by
    rw [map_mul, map_mul, Prod.ext_iff, Prod.fst_mul, Prod.fst_mul, Prod.snd_mul, Prod.snd_mul]
    exact ⟨h₁ _ _, h₂ _ _⟩)

/-- If every element of the index groups of `B₁` and `B₂` has order dividing `r₁`, resp. `r₂`,
then every element of the index group of their tensor product has order dividing `r₁ r₂`. -/
theorem prod_pow_eq_one {B₁ : NiceErrorBasis G₁ D₁} {B₂ : NiceErrorBasis G₂ D₂} {r₁ r₂ : ℕ}
    (h₁ : ∀ g : B₁.IndexGroup, g ^ r₁ = 1) (h₂ : ∀ g : B₂.IndexGroup, g ^ r₂ = 1)
    (g : (B₁.prod B₂).IndexGroup) : g ^ (r₁ * r₂) = 1 :=
  (indexGroupProdEquiv B₁ B₂).injective (by
    rw [map_pow, map_one, Prod.ext_iff, Prod.pow_fst, Prod.pow_snd, pow_mul, mul_comm, pow_mul,
      h₁, h₂, one_pow, one_pow]
    exact ⟨rfl, rfl⟩)

/-- The Pauli basis of one Galois qudit over `GF(p^m)` has an abelian index group in which every
element has order dividing `p`. -/
theorem exists_of_prime_pow (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    ∃ (G D : Type) (_ : Fintype G) (_ : DecidableEq G) (_ : Fintype D) (_ : DecidableEq D)
      (B : NiceErrorBasis G D), Fintype.card D = p ^ m ∧
        (∀ g h : B.IndexGroup, g * h = h * g) ∧ ∀ g : B.IndexGroup, g ^ p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p m) := Fintype.ofFinite _
  classical
  refine ⟨_, _, _, _, _, _, FieldPauli.niceErrorBasis p (GaloisField p m) Unit, ?_,
    GenPauli.indexGroup_mul_comm _ _ _ _, fun g => ?_⟩
  · rw [Fintype.card_fun, Fintype.card_unit, pow_one, ← Nat.card_eq_fintype_card,
      GaloisField.card p m hm.ne']
  · refine (FieldPauli.indexGroupEquiv p (GaloisField p m) Unit).injective ?_
    rw [map_pow, map_one]
    generalize FieldPauli.indexGroupEquiv p (GaloisField p m) Unit g = x
    rw [← ofAdd_toAdd x, ← ofAdd_nsmul, ← ofAdd_zero]
    congr 1
    funext i
    simp [nsmul_eq_mul]

/-- A nice error basis of one state. -/
theorem exists_of_one :
    ∃ (G D : Type) (_ : Fintype G) (_ : DecidableEq G) (_ : Fintype D) (_ : DecidableEq D)
      (B : NiceErrorBasis G D), Fintype.card D = 1 ∧
        (∀ g h : B.IndexGroup, g * h = h * g) ∧ ∀ g : B.IndexGroup, g ^ 1 = 1 := by
  refine ⟨_, _, _, _, _, _, QuditPauli.niceErrorBasis 1 Unit, by simp,
    GenPauli.indexGroup_mul_comm _ _ _ _, fun g => ?_⟩
  have h := (QuditPauli.niceErrorBasis 1 Unit).card_indexGroup
  rw [Fintype.card_fun, ZMod.card, one_pow, one_pow, Nat.card_eq_one_iff_unique] at h
  have := h.1
  exact Subsingleton.elim _ _

/-- **§8.1.3, first approach** (Gottesman, p. 130): a register of any dimension `q ≥ 1` is the
product of sub-registers, one Galois qudit over `GF(p^m)` for each prime power `p^m` of the
factorization of `q`, and the tensor product of their Pauli bases is a nice error basis of the
register. Its index group is abelian and every element has order dividing the product of the
distinct primes of `q`.

**Scope restriction (existence form):** the register is assembled by induction on coprime
factors; the statement asserts the existence of such a basis with these properties rather than
naming one. -/
theorem exists_of_primeFactorization (q : ℕ) (hq : 0 < q) :
    ∃ (G D : Type) (_ : Fintype G) (_ : DecidableEq G) (_ : Fintype D) (_ : DecidableEq D)
      (B : NiceErrorBasis G D), Fintype.card D = q ∧ (∀ g h : B.IndexGroup, g * h = h * g) ∧
        ∀ g : B.IndexGroup, g ^ (∏ p ∈ q.primeFactors, p) = 1 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p m hp hm =>
    rw [Nat.primeFactors_pow p hm.ne', hp.primeFactors, Finset.prod_singleton]
    exact exists_of_prime_pow p m hp hm
  | zero => exact absurd hq (lt_irrefl 0)
  | one => simpa using exists_of_one
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨G₁, D₁, _, _, _, _, B₁, hD₁, hc₁, hr₁⟩ := iha (by omega)
    obtain ⟨G₂, D₂, _, _, _, _, B₂, hD₂, hc₂, hr₂⟩ := ihb (by omega)
    refine ⟨_, _, _, _, _, _, B₁.prod B₂, by rw [Fintype.card_prod, hD₁, hD₂],
      prod_mul_comm hc₁ hc₂, ?_⟩
    rw [hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors]
    exact prod_pow_eq_one hr₁ hr₂

end NiceErrorBasis
