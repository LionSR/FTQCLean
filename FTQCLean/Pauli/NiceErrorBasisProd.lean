/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.GaloisQudit
import FTQCLean.Quantum.Register.Basic
import Mathlib.Data.Nat.Factorization.Basic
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
* `NiceErrorBasis.pi`, `NiceErrorBasis.indexGroupPiEquiv`: the same for a finite family.
* `NiceErrorBasis.PrimeFactorField`, `NiceErrorBasis.primeFactorBasis`: the Galois field of each
  prime factor of `q`, and the tensor product of their Pauli bases.

## Main statements

* `NiceErrorBasis.card_primeFactorBasis`, `NiceErrorBasis.primeFactorBasis_mul_comm`,
  `NiceErrorBasis.primeFactorBasis_pow_eq_one`: the register of `primeFactorBasis q` has dimension
  `q`, and its index group is abelian of exponent dividing the product of the primes of `q`.
* `NiceErrorBasis.exists_of_primeFactorization`: a register of every dimension `q ≥ 1` carries
  such a nice error basis.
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

/-! ### Finite families of registers -/

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G D : ι → Type*} [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

/-- The tensor product of a finite family of nice error bases: the operators `⨂ i, E_i (g i)` on
the joint register of sub-registers, each with its own error basis (Gottesman, Section 8.1.3,
p. 130, and Definition 8.4, p. 131). -/
noncomputable def pi (B : ∀ i, NiceErrorBasis (G i) (D i)) :
    NiceErrorBasis (∀ i, G i) (∀ i, D i) where
  E g := Matrix.piKron fun i => (B i).E (g i)
  idx i := (B i).idx
  E_idx := by
    simp only [(B _).E_idx]
    exact Matrix.piKron_one
  mem_unitaryGroup g := by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, Matrix.piKron_conjTranspose,
      Matrix.piKron_mul]
    simp only [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem ((B _).mem_unitaryGroup _)]
    exact Matrix.piKron_one
  trace_conjTranspose_mul g h := by
    rw [Matrix.piKron_conjTranspose, Matrix.piKron_mul, Matrix.trace_piKron]
    simp only [(B _).trace_conjTranspose_mul, Finset.prod_ite_zero, Finset.mem_univ,
      forall_const, ← funext_iff, Fintype.card_pi, Nat.cast_prod]
  card_eq := by
    rw [Fintype.card_pi, Fintype.card_pi, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => (B i).card_eq
  mulIdx g h i := (B i).mulIdx (g i) (h i)
  coeff g h := ∏ i, (B i).coeff (g i) (h i)
  mul_eq g h := by
    rw [Matrix.piKron_mul]
    ext x y
    simp only [(B _).mul_eq, Matrix.piKron_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib]

/-- The operators of the tensor product are the product operators. -/
@[simp] theorem pi_E (B : ∀ i, NiceErrorBasis (G i) (D i)) (g : ∀ i, G i) :
    (pi B).E g = Matrix.piKron fun i => (B i).E (g i) :=
  rfl

/-- The index group of the tensor product of a finite family of nice error bases is the product
of the index groups. -/
noncomputable def indexGroupPiEquiv (B : ∀ i, NiceErrorBasis (G i) (D i)) :
    (pi B).IndexGroup ≃* ∀ i, (B i).IndexGroup where
  toFun g i := (B i).toIndex ((pi B).toIndex.symm g i)
  invFun g := (pi B).toIndex fun i => (B i).toIndex.symm (g i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The index group of the tensor product of a family of nice error bases with abelian index
groups is abelian. -/
theorem pi_mul_comm {B : ∀ i, NiceErrorBasis (G i) (D i)}
    (hB : ∀ i, ∀ g h : (B i).IndexGroup, g * h = h * g) (g h : (pi B).IndexGroup) :
    g * h = h * g :=
  (indexGroupPiEquiv B).injective (by
    rw [map_mul, map_mul]
    exact funext fun i => hB i _ _)

/-- If every element of the index group of `B i` has order dividing `r i`, then every element of
the index group of the tensor product has order dividing `∏ i, r i`. -/
theorem pi_pow_eq_one {B : ∀ i, NiceErrorBasis (G i) (D i)} {r : ι → ℕ}
    (hB : ∀ i, ∀ g : (B i).IndexGroup, g ^ r i = 1) (g : (pi B).IndexGroup) :
    g ^ (∏ i, r i) = 1 :=
  (indexGroupPiEquiv B).injective (by
    rw [map_pow, map_one]
    exact funext fun i => orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one (hB i _)).trans
      (Finset.dvd_prod_of_mem r (Finset.mem_univ i))))

end Pi

/-! ### Galois qudits -/

/-- In the Pauli basis of Galois qudits over a field `F` of characteristic `p`, every element of
the index group has order dividing `p`. -/
theorem fieldPauli_pow_eq_one (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] [CharP F p] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (g : (FieldPauli.niceErrorBasis p F ι).IndexGroup) : g ^ p = 1 := by
  refine (FieldPauli.indexGroupEquiv p F ι).injective ?_
  rw [map_pow, map_one]
  generalize FieldPauli.indexGroupEquiv p F ι g = x
  rw [← ofAdd_toAdd x, ← ofAdd_nsmul, ← ofAdd_zero]
  congr 1
  funext i
  simp [nsmul_eq_mul]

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
    GenPauli.indexGroup_mul_comm _ _ _ _, fieldPauli_pow_eq_one p _ Unit⟩
  rw [Fintype.card_fun, Fintype.card_unit, pow_one, ← Nat.card_eq_fintype_card,
    GaloisField.card p m hm.ne']

/-! ### The register of a dimension from its prime factorization -/

section PrimeFactors

/-- A prime factor of `q` is prime. -/
instance fact_prime_primeFactors (q : ℕ) (p : q.primeFactors) : Fact (p : ℕ).Prime :=
  ⟨Nat.prime_of_mem_primeFactors p.property⟩

/-- The field of the sub-register of the prime `p` of `q`: the Galois field `GF(p^m)`, `p^m` the
largest power of `p` dividing `q` (Gottesman, Section 8.1.3, p. 130). -/
def PrimeFactorField (q : ℕ) (p : q.primeFactors) : Type :=
  GaloisField (p : ℕ) (q.factorization p)

variable (q : ℕ) (p : q.primeFactors)

/-- The field structure of the Galois field. -/
noncomputable instance : Field (PrimeFactorField q p) :=
  inferInstanceAs (Field (GaloisField _ _))

/-- The Galois field is an algebra over its prime field. -/
noncomputable instance : Algebra (ZMod p) (PrimeFactorField q p) :=
  inferInstanceAs (Algebra (ZMod p) (GaloisField _ _))

/-- The Galois field has characteristic `p`. -/
instance : CharP (PrimeFactorField q p) p :=
  inferInstanceAs (CharP (GaloisField _ _) _)

/-- The Galois field is finite. -/
noncomputable instance : Fintype (PrimeFactorField q p) :=
  @Fintype.ofFinite _ (inferInstanceAs (Finite (GaloisField _ _)))

/-- Equality in the Galois field, decided classically. -/
noncomputable instance : DecidableEq (PrimeFactorField q p) :=
  Classical.decEq _

/-- The field of the prime `p` of `q` has `p^m` elements, `p^m` the largest power of `p` dividing
`q`. -/
theorem card_primeFactorField :
    Fintype.card (PrimeFactorField q p) = (p : ℕ) ^ q.factorization p := by
  rw [← Nat.card_eq_fintype_card]
  refine GaloisField.card (p : ℕ) _ ?_
  rw [← Finsupp.mem_support_iff, Nat.support_factorization]
  exact p.property

/-- **The nice error basis of a register of dimension `q` from the prime factorization of `q`**
(Gottesman, Section 8.1.3, p. 130, first approach): writing `q = ∏ p^{m_p}`, the register is the
product of one Galois qudit over `GF(p^{m_p})` for each prime `p` of `q`, and the basis is the
tensor product of their Pauli bases. -/
noncomputable def primeFactorBasis :
    NiceErrorBasis (∀ p : q.primeFactors, Symp Unit (PrimeFactorField q p))
      (∀ p : q.primeFactors, Unit → PrimeFactorField q p) :=
  pi fun p => FieldPauli.niceErrorBasis (p : ℕ) (PrimeFactorField q p) Unit

/-- The register of `primeFactorBasis q` has dimension `q`. -/
theorem card_primeFactorBasis (hq : q ≠ 0) :
    Fintype.card (∀ p : q.primeFactors, Unit → PrimeFactorField q p) = q := by
  simp only [Fintype.card_pi, card_primeFactorField, Finset.univ_unique, Finset.prod_singleton]
  exact (Nat.prod_primeFactors_coe_pow_factorization hq).symm

/-- The index group of `primeFactorBasis q` is abelian. -/
theorem primeFactorBasis_mul_comm (g h : (primeFactorBasis q).IndexGroup) : g * h = h * g :=
  pi_mul_comm (fun _ => GenPauli.indexGroup_mul_comm _ _ _ _) g h

/-- Every element of the index group of `primeFactorBasis q` has order dividing the product of the
distinct primes of `q`. -/
theorem primeFactorBasis_pow_eq_one (g : (primeFactorBasis q).IndexGroup) :
    g ^ (∏ p ∈ q.primeFactors, p) = 1 := by
  rw [← Finset.prod_coe_sort]
  exact pi_pow_eq_one
    (fun p : q.primeFactors => fieldPauli_pow_eq_one (p : ℕ) (PrimeFactorField q p) Unit) g

end PrimeFactors

/-- **§8.1.3, first approach** (Gottesman, p. 130): a register of any dimension `q ≥ 1` is the
product of sub-registers, one Galois qudit over `GF(p^m)` for each prime power `p^m` of the
factorization of `q`, and the tensor product of their Pauli bases, `primeFactorBasis q`, is a nice
error basis of the register. Its index group is abelian and every element has order dividing the
product of the distinct primes of `q`. -/
theorem exists_of_primeFactorization (q : ℕ) (hq : 0 < q) :
    ∃ (G D : Type) (_ : Fintype G) (_ : DecidableEq G) (_ : Fintype D) (_ : DecidableEq D)
      (B : NiceErrorBasis G D), Fintype.card D = q ∧ (∀ g h : B.IndexGroup, g * h = h * g) ∧
        ∀ g : B.IndexGroup, g ^ (∏ p ∈ q.primeFactors, p) = 1 :=
  ⟨_, _, _, _, _, _, primeFactorBasis q, card_primeFactorBasis q hq.ne',
    primeFactorBasis_mul_comm q, primeFactorBasis_pow_eq_one q⟩

end NiceErrorBasis
