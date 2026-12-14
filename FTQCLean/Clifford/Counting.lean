/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Quotient
import FTQCLean.Clifford.Tableau
import FTQCLean.ForMathlib.Symplectic.Basis
import FTQCLean.ForMathlib.Symplectic.Counting
import FTQCLean.Symplectic.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Counting in symplectic spaces: the orders of the symplectic and Clifford groups

Let `B` be a nondegenerate alternating form on a space `V` of dimension `N` over a finite field
with `q` elements. This file counts

* the symplectic families `(x, z)` of length `k`: `∏_{i < k} (q^(N - 2i) - 1) q^(N - 2i - 1)`;
* the linearly independent isotropic families of length `k`: `∏_{i < k} (q^(N - i) - q^i)`;
* the isotropic subspaces of dimension `k`, whose number `I_k` satisfies
  `I_k ∏_{i < k} (q^(i+1) - 1) = ∏_{i < k} (q^(N - 2i) - 1)`; for `N = 2n` the Lagrangian
  subspaces number `∏_{i < n} (q^(i+1) + 1)`;
* the isotropic subspaces of dimension `k` whose orthogonal complement contains a given nonzero
  vector but which do not contain it. Since the isometries act transitively on nonzero vectors
  this number `C` does not depend on the vector, and double counting gives
  `(q^N - 1) C = I_k (q^(N - k) - q^k)`.

For the standard symplectic space `Symp ι K` the columns of a matrix of
`Matrix.symplecticGroup ι K` are exactly a symplectic family indexed by `ι`, so

`|Sp(2n, K)| = q^(n²) ∏_{j = 1}^n (q^(2j) - 1)`.

Through the exact sequence `Pauli → PauliAut → Sp(2n, F2)` of Section 6.1.5 (Proposition 6.2 and
Theorem 6.3: the kernel of `PauliAut.toSymplectic` is the group of conjugations by Pauli
operators, which is the Pauli group modulo its four phases), the Clifford group modulo phases
`Ĉ_n` has `4^n |Sp(2n, F2)| = 2^(n² + 2n) ∏_{j = 1}^n (4^j - 1)` elements, and the same holds for
the matrix Clifford group modulo phases. On one qubit this is `24`, on two qubits `11520`.

Source: Gottesman, Section 6.1.2 (Definition 6.2), Section 6.1.5 (eqs. (6.51)-(6.54),
Proposition 6.2, Theorem 6.3), and Section 7.1 (the counting of stabilizer codes behind
eq. (7.3), "we can evaluate `N` exactly if we like"). The order of the symplectic group is not
written out in the book.

## Main definitions

* `Matrix.symplecticGroupEquiv`: a symplectic matrix is the same as a symplectic family of its
  columns.

## Main statements

* `LinearMap.BilinForm.card_isSymplecticFamily`: the number of symplectic families.
* `LinearMap.BilinForm.card_isotropicFamily`: the number of independent isotropic families.
* `LinearMap.BilinForm.card_isotropic_mul_prod`, `LinearMap.BilinForm.card_isotropic_mul_prod'`:
  the number of isotropic subspaces of each dimension.
* `LinearMap.BilinForm.card_isLagrangian`: the number of Lagrangian subspaces.
* `LinearMap.BilinForm.exists_isometry_apply_eq`: the isometries act transitively on nonzero
  vectors.
* `LinearMap.BilinForm.card_sub_one_mul_card_orthogonal`: `(q^N - 1) C = I_k (q^(N-k) - q^k)`.
* `Symp.card_isSelfDual`: the number of self-dual subspaces of `Symp ι K`.
* `Matrix.card_symplecticGroup`: `|Sp(2n, K)| = q^(n²) ∏ (q^(2j) - 1)`; for instance
  `|Sp(2, F2)| = 6`, `|Sp(4, F2)| = 720`, `|Sp(6, F2)| = 1451520`, `|Sp(2, Z_3)| = 24`.
* `PauliAut.card_range_inner`: the conjugations by Pauli operators form a group of order `4^n`.
* `PauliAut.card_eq`, `PauliAut.card_eq_prod`: `|Ĉ_n| = 4^n |Sp(2n, F2)|`; `24` and `11520` on
  one and two qubits (`PauliAut.card_fin_one`, `PauliAut.card_fin_two`).
* `Clifford.card_quotient_ker_conjAut`, `Clifford.card_quotient_ker_toSymplectic`: the orders of
  the groups `Ĉ_n` and `Č_n` of Definition 6.2 for the matrix Clifford group.
-/

open Module Finset
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : BilinForm K V}

/-! ### Elementary counting facts -/

/-- If `r` implies `p`, the elements satisfying `p` split into those satisfying `r` and those
satisfying `p` but not `r`. -/
theorem card_and_not_add_card {α : Type*} [Finite α] (p r : α → Prop) (h : ∀ a, r a → p a) :
    Nat.card {a // p a ∧ ¬ r a} + Nat.card {a // r a} = Nat.card {a // p a} := by
  classical
  have := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← card_union_of_disjoint (disjoint_filter.2 fun a _ h1 h2 => h1.2 h2)]
  congr 1
  ext a
  simp only [mem_union, mem_filter, mem_univ, true_and]
  by_cases hr : r a
  · simp [hr, h a hr]
  · simp [hr]

/-- The cardinality of a finite type is the sum of the cardinalities of the fibers of a map to a
finite type. -/
theorem card_eq_sum_card_fiber {α β : Type*} [Fintype β] [Finite α] (f : α → β) :
    Nat.card α = ∑ b, Nat.card {a // f a = b} := by
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv f)]

section Counting

variable [Finite K] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem card_field_pos : 0 < Nat.card K := Nat.card_pos

/-- The number of solutions of the linear conditions `B (v i) w = s i` for an independent family
`v` indexed by `m`: `q ^ (N - |m|)` (Gottesman, Lemma 3.15, p. 57, in a general symplectic
space). -/
theorem card_forall_apply_eq_pow (hB : B.Nondegenerate) {m : Type*} [Fintype m] (v : m → V)
    (hv : LinearIndependent K v) (s : m → K) :
    Nat.card {w : V // ∀ i, B (v i) w = s i} =
      Nat.card K ^ (finrank K V - Fintype.card m) := by
  have h := card_forall_apply_eq hB v hv s
  have hle := hv.fintype_card_le_finrank
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V), ← Nat.sub_add_cancel hle, pow_add] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos card_field_pos _) h

omit [Finite K] in
/-- A subspace of dimension `k` has `q ^ k` elements. -/
theorem card_submodule (W : Submodule K V) : Nat.card W = Nat.card K ^ finrank K W :=
  Module.natCard_eq_pow_finrank (K := K)

/-! ### Isotropic families -/

omit [Finite K] [FiniteDimensional K V] in
/-- Prepending a vector `w` to an isotropic family `t` keeps it isotropic exactly when `w` is
orthogonal to the family. -/
theorem forall_apply_cons_eq_zero (hA : B.IsAlt) {k : ℕ} (w : V) (t : Fin k → V) :
    (∀ i j, B ((Fin.cons w t : Fin (k + 1) → V) i)
        ((Fin.cons w t : Fin (k + 1) → V) j) = 0) ↔
      (∀ i, B (t i) w = 0) ∧ ∀ i j, B (t i) (t j) = 0 := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h i.succ 0, fun i j => by simpa using h i.succ j.succ⟩
  · rintro ⟨h1, h2⟩ i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · simpa using hA w
    · simpa using hA.isRefl _ _ (h1 _)
    · simpa using h1 _
    · simpa using h2 _ _

omit [Finite K] [FiniteDimensional K V] in
theorem cons_isotropic_iff (hA : B.IsAlt) {k : ℕ} (w : V) (t : Fin k → V) :
    (LinearIndependent K (Fin.cons w t : Fin (k + 1) → V) ∧
        ∀ i j, B ((Fin.cons w t : Fin (k + 1) → V) i)
          ((Fin.cons w t : Fin (k + 1) → V) j) = 0) ↔
      (LinearIndependent K t ∧ ∀ i j, B (t i) (t j) = 0) ∧
        (∀ i, B (t i) w = 0) ∧ w ∉ Submodule.span K (Set.range t) := by
  rw [linearIndependent_finCons, forall_apply_cons_eq_zero hA]
  tauto

/-- Independent isotropic families of length `k + 1` are independent isotropic families of
length `k` together with a vector orthogonal to them and outside their span. -/
def isotropicFamilySuccEquiv (hA : B.IsAlt) (k : ℕ) :
    {s : Fin (k + 1) → V // LinearIndependent K s ∧ ∀ i j, B (s i) (s j) = 0} ≃
      Σ t : {t : Fin k → V // LinearIndependent K t ∧ ∀ i j, B (t i) (t j) = 0},
        {w : V // (∀ i, B (t.val i) w = 0) ∧ w ∉ Submodule.span K (Set.range t.val)} where
  toFun s :=
    have h := (cons_isotropic_iff hA (s.val 0) (Fin.tail s.val)).1
      (by rw [Fin.cons_self_tail]; exact s.property)
    ⟨⟨Fin.tail s.val, h.1⟩, ⟨s.val 0, h.2⟩⟩
  invFun p := ⟨Fin.cons p.2.val p.1.val, (cons_isotropic_iff hA _ _).2 ⟨p.1.property, p.2.property⟩⟩
  left_inv s := Subtype.ext (Fin.cons_self_tail s.val)
  right_inv _ := rfl

/-- The vectors that extend an independent isotropic family of length `k` are
`q ^ (N - k) - q ^ k` in number: those orthogonal to the family, minus its span. -/
theorem card_isotropic_extension (hB : B.Nondegenerate) {k : ℕ} (t : Fin k → V)
    (ht : LinearIndependent K t ∧ ∀ i j, B (t i) (t j) = 0) :
    Nat.card {w : V // (∀ i, B (t i) w = 0) ∧ w ∉ Submodule.span K (Set.range t)} =
      Nat.card K ^ (finrank K V - k) - Nat.card K ^ k := by
  have : Finite V := Module.finite_of_finite K
  have hsub : ∀ w, w ∈ Submodule.span K (Set.range t) → ∀ i, B (t i) w = 0 := by
    intro w hw i
    have hle : Submodule.span K (Set.range t) ≤ LinearMap.ker (B (t i)) :=
      Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ht.2 i j)
    exact hle hw
  have h := card_and_not_add_card _ _ hsub
  have h1 : Nat.card {w : V // ∀ i, B (t i) w = 0} = Nat.card K ^ (finrank K V - k) := by
    have := card_forall_apply_eq_pow hB t ht.1 0
    simpa using this
  have h2 : Nat.card {w : V // w ∈ Submodule.span K (Set.range t)} = Nat.card K ^ k := by
    have := card_submodule (Submodule.span K (Set.range t))
    rw [finrank_span_eq_card ht.1, Fintype.card_fin] at this
    exact this
  rw [h1, h2] at h
  omega

/-- The number of linearly independent isotropic families of length `k` for a nondegenerate
alternating form on a space of dimension `N` over a field with `q` elements:
`∏_{i < k} (q ^ (N - i) - q ^ i)`. These are the ordered lists of independent commuting
generators of a stabilizer, up to the signs. -/
theorem card_isotropicFamily (hB : B.Nondegenerate) (hA : B.IsAlt) (k : ℕ) :
    Nat.card {s : Fin k → V // LinearIndependent K s ∧ ∀ i j, B (s i) (s j) = 0} =
      ∏ i ∈ Finset.range k, (Nat.card K ^ (finrank K V - i) - Nat.card K ^ i) := by
  have : Finite V := Module.finite_of_finite K
  induction k with
  | zero =>
    rw [prod_range_zero, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩,
      ⟨⟨Fin.elim0, linearIndependent_empty_type, fun i => i.elim0⟩⟩⟩
  | succ k ih =>
    classical
    let _ : Fintype {t : Fin k → V // LinearIndependent K t ∧ ∀ i j, B (t i) (t j) = 0} :=
      Fintype.ofFinite _
    rw [Nat.card_congr (isotropicFamilySuccEquiv hA k), Nat.card_sigma,
      sum_congr rfl fun t _ => card_isotropic_extension hB t.val t.property, sum_const, card_univ,
      ← Nat.card_eq_fintype_card, ih, prod_range_succ, smul_eq_mul]

/-! ### Isotropic subspaces -/

/-- The span of an independent isotropic family of length `k`, as an isotropic subspace of
dimension `k`. -/
def isotropicSpan {k : ℕ}
    (s : {s : Fin k → V // LinearIndependent K s ∧ ∀ i j, B (s i) (s j) = 0}) :
    {W : Submodule K V // B.IsTotallyIsotropic W ∧ finrank K W = k} :=
  ⟨Submodule.span K (Set.range s.val),
    isTotallyIsotropic_span_iff.2 (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact s.property.2 i j),
    by rw [finrank_span_eq_card s.property.1, Fintype.card_fin]⟩

/-- The independent isotropic families spanning a given isotropic subspace `W` of dimension `k`
are the ordered bases of `W`. -/
def isotropicSpanFiberEquiv {k : ℕ}
    (W : {W : Submodule K V // B.IsTotallyIsotropic W ∧ finrank K W = k}) :
    {s : {s : Fin k → V // LinearIndependent K s ∧ ∀ i j, B (s i) (s j) = 0} //
        isotropicSpan s = W} ≃ {t : Fin k → W.val // LinearIndependent K t} where
  toFun s :=
    have hmem : ∀ i, s.val.val i ∈ W.val := fun i => by
      rw [← congrArg Subtype.val s.property]
      exact Submodule.subset_span ⟨i, rfl⟩
    ⟨fun i => ⟨s.val.val i, hmem i⟩, LinearIndependent.of_comp W.val.subtype s.val.property.1⟩
  invFun t := ⟨⟨fun i => (t.val i : V), t.property.map' _ W.val.ker_subtype,
      fun i j => W.property.1.apply_eq_zero (t.val i).property (t.val j).property⟩, Subtype.ext (by
        have hr : Set.range (fun i => (t.val i : V)) = W.val.subtype '' Set.range t.val := by
          rw [← Set.range_comp]; rfl
        have htop : Submodule.span K (Set.range t.val) = ⊤ :=
          t.property.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, W.property.2])
        change Submodule.span K (Set.range fun i => (t.val i : V)) = W.val
        rw [hr, Submodule.span_image, htop, Submodule.map_top, Submodule.range_subtype])⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number `I_k` of isotropic subspaces of dimension `k` for a nondegenerate alternating
form on a space of dimension `N` over a field with `q` elements satisfies
`I_k ∏_{i < k} (q^k - q^i) = ∏_{i < k} (q^(N - i) - q^i)`: both sides count the ordered bases of
isotropic subspaces of dimension `k`. -/
theorem card_isotropic_mul_prod (hB : B.Nondegenerate) (hA : B.IsAlt) (k : ℕ) :
    Nat.card {W : Submodule K V // B.IsTotallyIsotropic W ∧ finrank K W = k} *
        ∏ i ∈ Finset.range k, (Nat.card K ^ k - Nat.card K ^ i) =
      ∏ i ∈ Finset.range k, (Nat.card K ^ (finrank K V - i) - Nat.card K ^ i) := by
  classical
  have : Finite V := Module.finite_of_finite K
  have : Finite (Submodule K V) := Finite.of_injective _ SetLike.coe_injective
  let _ : Fintype {W : Submodule K V // B.IsTotallyIsotropic W ∧ finrank K W = k} :=
    Fintype.ofFinite _
  have := Fintype.ofFinite K
  have hfib : ∀ W : {W : Submodule K V // B.IsTotallyIsotropic W ∧ finrank K W = k},
      Nat.card {s // isotropicSpan s = W} =
        ∏ i ∈ Finset.range k, (Nat.card K ^ k - Nat.card K ^ i) := by
    intro W
    rw [Nat.card_congr (isotropicSpanFiberEquiv W), card_linearIndependent (by rw [W.property.2]),
      W.property.2, Fin.prod_univ_eq_prod_range (fun i => Fintype.card K ^ k - Fintype.card K ^ i),
      Nat.card_eq_fintype_card (α := K)]
  rw [← card_isotropicFamily hB hA k, card_eq_sum_card_fiber isotropicSpan,
    sum_congr rfl fun W _ => hfib W, sum_const, card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card]

/-! ### Closed forms -/

/-- `q ^ (N - i) - q ^ i = q ^ i (q ^ (N - 2 i) - 1)`, also when `2 i > N`, where both sides
vanish. -/
theorem pow_sub_pow_eq_mul {q : ℕ} (hq : 0 < q) (N i : ℕ) :
    q ^ (N - i) - q ^ i = q ^ i * (q ^ (N - 2 * i) - 1) := by
  by_cases h : 2 * i ≤ N
  · rw [show N - i = N - 2 * i + i by omega, pow_add, mul_tsub, mul_one, mul_comm (q ^ i)]
  · rw [show N - 2 * i = 0 by omega, pow_zero, Nat.sub_self, mul_zero]
    exact Nat.sub_eq_zero_of_le (Nat.pow_le_pow_right hq (by omega))

/-- Reflection of the product `∏_{i < k} (q ^ (k - i) - 1)`. -/
theorem prod_range_pow_sub_one_reflect (q k : ℕ) :
    ∏ i ∈ Finset.range k, (q ^ (k - i) - 1) = ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1) := by
  rw [← prod_range_reflect (fun i => q ^ (i + 1) - 1) k]
  refine prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  show q ^ (k - i) - 1 = q ^ (k - 1 - i + 1) - 1
  rw [show k - 1 - i + 1 = k - i by omega]

/-- `∑_{i < n} (2 i + 1) = n²`. -/
theorem sum_range_two_mul_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

/-- The number `I_k` of isotropic subspaces of dimension `k`, in the form
`I_k ∏_{i < k} (q^(i+1) - 1) = ∏_{i < k} (q^(N - 2i) - 1)`. For `N = 2n` the right side is
`∏_{j = n - k + 1}^{n} (q^(2j) - 1)`. -/
theorem card_isotropic_mul_prod' (hB : B.Nondegenerate) (hA : B.IsAlt) (k : ℕ) :
    Nat.card {W : Submodule K V // B.IsTotallyIsotropic W ∧ finrank K W = k} *
        ∏ i ∈ Finset.range k, (Nat.card K ^ (i + 1) - 1) =
      ∏ i ∈ Finset.range k, (Nat.card K ^ (finrank K V - 2 * i) - 1) := by
  have h := card_isotropic_mul_prod hB hA k
  have hq := card_field_pos (K := K)
  have h1 : ∏ i ∈ Finset.range k, (Nat.card K ^ k - Nat.card K ^ i) =
      (∏ i ∈ Finset.range k, Nat.card K ^ i) *
        ∏ i ∈ Finset.range k, (Nat.card K ^ (i + 1) - 1) := by
    rw [← prod_range_pow_sub_one_reflect, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [mul_tsub, mul_one, ← pow_add, Nat.add_sub_cancel' hi.le]
  have h2 : ∏ i ∈ Finset.range k, (Nat.card K ^ (finrank K V - i) - Nat.card K ^ i) =
      (∏ i ∈ Finset.range k, Nat.card K ^ i) *
        ∏ i ∈ Finset.range k, (Nat.card K ^ (finrank K V - 2 * i) - 1) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => pow_sub_pow_eq_mul hq _ _
  rw [h1, h2, mul_left_comm] at h
  exact Nat.eq_of_mul_eq_mul_left (prod_pos fun i _ => pow_pos hq i) h

/-- In a space of dimension `2 n` with a nondegenerate alternating form over a field with `q`
elements there are `∏_{i < n} (q^(i+1) + 1)` isotropic subspaces of dimension `n`. -/
theorem card_isotropic_half (hB : B.Nondegenerate) (hA : B.IsAlt) {n : ℕ}
    (hn : finrank K V = 2 * n) :
    Nat.card {W : Submodule K V // B.IsTotallyIsotropic W ∧ finrank K W = n} =
      ∏ i ∈ Finset.range n, (Nat.card K ^ (i + 1) + 1) := by
  have h := card_isotropic_mul_prod' hB hA n
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have h2 : ∏ i ∈ Finset.range n, (Nat.card K ^ (finrank K V - 2 * i) - 1) =
      (∏ i ∈ Finset.range n, (Nat.card K ^ (i + 1) + 1)) *
        ∏ i ∈ Finset.range n, (Nat.card K ^ (i + 1) - 1) := by
    rw [hn, ← prod_mul_distrib]
    have h3 : ∏ i ∈ Finset.range n, (Nat.card K ^ (2 * n - 2 * i) - 1) =
        ∏ i ∈ Finset.range n, ((Nat.card K ^ 2) ^ (n - i) - 1) :=
      prod_congr rfl fun i _ => by rw [← pow_mul, show 2 * (n - i) = 2 * n - 2 * i by omega]
    rw [h3, prod_range_pow_sub_one_reflect (Nat.card K ^ 2)]
    refine prod_congr rfl fun i _ => ?_
    obtain ⟨b, hb⟩ : ∃ b, Nat.card K ^ (i + 1) = b + 1 :=
      ⟨Nat.card K ^ (i + 1) - 1, by have := Nat.one_le_pow (i + 1) (Nat.card K) (by omega); omega⟩
    rw [← pow_mul, mul_comm 2, pow_mul, hb, Nat.add_sub_cancel,
      show (b + 1) ^ 2 = (b + 1 + 1) * b + 1 by ring, Nat.add_sub_cancel]
  rw [h2] at h
  exact Nat.eq_of_mul_eq_mul_right
    (prod_pos fun i _ => Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero i) hq)) h

/-- The number of Lagrangian subspaces of a space of dimension `2 n` with a nondegenerate
alternating form over a field with `q` elements is `∏_{i < n} (q^(i+1) + 1)`. -/
theorem card_isLagrangian (hB : B.Nondegenerate) (hA : B.IsAlt) {n : ℕ}
    (hn : finrank K V = 2 * n) :
    Nat.card {W : Submodule K V // B.IsLagrangian W} =
      ∏ i ∈ Finset.range n, (Nat.card K ^ (i + 1) + 1) := by
  rw [← card_isotropic_half hB hA hn]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun W => by
    rw [isLagrangian_iff_two_mul_finrank hB, hn]
    exact and_congr_right fun _ => by omega)

/-! ### Transitivity on nonzero vectors and the count of `(7.3)` -/

omit [Finite K] in
/-- The isometries of a nondegenerate alternating form on a finite-dimensional space act
transitively on the nonzero vectors (Gottesman, proof of Theorem 7.1, p. 110: "for any two
errors `E, F ≠ I` there exists some Clifford group element `U` with `U(E) = F`"). -/
theorem exists_isometry_apply_eq (hB : B.Nondegenerate) (hA : B.IsAlt) {v w : V} (hv : v ≠ 0)
    (hw : w ≠ 0) : ∃ f : V ≃ₗ[K] V, (∀ a b, B (f a) (f b) = B a b) ∧ f v = w := by
  classical
  have mkFam : ∀ u : V, u ≠ 0 →
      ∃ x : V, B.IsSymplecticFamily (fun _ : Unit => x) (fun _ : Unit => u) := by
    intro u hu
    obtain ⟨x, hx⟩ := exists_forall_apply_eq hB (fun _ : Unit => u)
      (linearIndependent_unique_iff.2 hu) (fun _ => (1 : K))
    exact ⟨x, ⟨fun _ _ => hA x, fun _ _ => hA u, fun _ => hx (), fun _ _ h => absurd rfl h⟩⟩
  obtain ⟨x, hx⟩ := mkFam v hv
  obtain ⟨y, hy⟩ := mkFam w hw
  obtain ⟨m, x', z', hfv, hcard_v⟩ := hx.exists_extend_basis hB hA
  obtain ⟨m', y', w', hfw, hcard_w⟩ := hy.exists_extend_basis hB hA
  have hm : m' = m := by omega
  subst hm
  have hcard : finrank K V = 2 * Fintype.card (Unit ⊕ Fin m') := by
    simpa [Fintype.card_sum] using hcard_v
  let bv := hfv.basis hA hcard
  let bw := hfw.basis hA hcard
  let f : V ≃ₗ[K] V := bv.equiv bw (Equiv.refl _)
  have hbasis : ∀ i j, B (bw i) (bw j) = B (bv i) (bv j) := by
    rintro (i | i) (j | j)
    · simp [bv, bw, hfv.apply_x_x, hfw.apply_x_x]
    · simp [bv, bw, hfv.apply_x_z hA, hfw.apply_x_z hA]
    · simp [bv, bw, hfv.apply_z_x, hfw.apply_z_x]
    · simp [bv, bw, hfv.apply_z_z, hfw.apply_z_z]
  refine ⟨f, fun a b => ?_, ?_⟩
  · rw [← bv.sum_repr a, ← bv.sum_repr b]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      f, Module.Basis.equiv_apply, Equiv.refl_apply]
    refine sum_congr rfl fun i _ => congrArg (_ * ·) (sum_congr rfl fun j _ => ?_)
    rw [hbasis j i]
  · have hv' : v = bv (Sum.inr (Sum.inl ())) := by simp [bv]
    have hw' : w = bw (Sum.inr (Sum.inl ())) := by simp [bw]
    rw [hv', hw']
    simp [f]

omit [Finite K] [FiniteDimensional K V] in
/-- An isometry maps totally isotropic subspaces to totally isotropic subspaces. -/
theorem isTotallyIsotropic_map_iff {f : V ≃ₗ[K] V} (hf : ∀ a b, B (f a) (f b) = B a b)
    (W : Submodule K V) :
    B.IsTotallyIsotropic (W.map (f : V →ₗ[K] V)) ↔ B.IsTotallyIsotropic W := by
  simp only [isTotallyIsotropic_iff]
  constructor
  · intro h a ha b hb
    rw [← hf]
    exact h _ (Submodule.mem_map_of_mem ha) _ (Submodule.mem_map_of_mem hb)
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    simp only [LinearEquiv.coe_toLinearMap]
    rw [hf]
    exact h a ha b hb

omit [Finite K] [FiniteDimensional K V] in
/-- An isometry maps orthogonal complements to orthogonal complements. -/
theorem mem_orthogonal_map_iff {f : V ≃ₗ[K] V} (hf : ∀ a b, B (f a) (f b) = B a b)
    (W : Submodule K V) (u : V) :
    f u ∈ B.orthogonal (W.map (f : V →ₗ[K] V)) ↔ u ∈ B.orthogonal W := by
  simp only [mem_orthogonal_iff]
  constructor
  · intro h a ha
    rw [← hf]
    exact h _ (Submodule.mem_map_of_mem ha)
  · rintro h _ ⟨a, ha, rfl⟩
    simp only [LinearEquiv.coe_toLinearMap]
    rw [hf]
    exact h a ha

omit [Finite K] [FiniteDimensional K V] in
theorem mem_map_equiv_apply_iff (f : V ≃ₗ[K] V) (W : Submodule K V) (u : V) :
    f u ∈ W.map (f : V →ₗ[K] V) ↔ u ∈ W := by
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

omit [Finite K] in
/-- The number of isotropic subspaces of dimension `k` whose orthogonal complement contains `u`
but which do not contain `u` is the same for all nonzero vectors `u` (Gottesman, proof of
Theorem 7.1, p. 110: all nontrivial errors are undetectable by the same number `C` of
codes). -/
theorem card_orthogonal_not_mem_eq (hB : B.Nondegenerate) (hA : B.IsAlt) {u v : V} (hu : u ≠ 0)
    (hv : v ≠ 0) (k : ℕ) :
    Nat.card {W : Submodule K V //
        B.IsTotallyIsotropic W ∧ finrank K W = k ∧ u ∈ B.orthogonal W ∧ u ∉ W} =
      Nat.card {W : Submodule K V //
        B.IsTotallyIsotropic W ∧ finrank K W = k ∧ v ∈ B.orthogonal W ∧ v ∉ W} := by
  obtain ⟨f, hf, rfl⟩ := exists_isometry_apply_eq hB hA hu hv
  have hfin : ∀ W : Submodule K V,
      finrank K ((Submodule.orderIsoMapComap f) W) = finrank K W := fun W =>
    LinearEquiv.finrank_map_eq f W
  refine Nat.card_congr (Equiv.subtypeEquiv (Submodule.orderIsoMapComap f).toEquiv fun W => ?_)
  simp only [RelIso.coe_fn_toEquiv, Submodule.orderIsoMapComap_apply,
    isTotallyIsotropic_map_iff hf, hfin, mem_orthogonal_map_iff hf,
    mem_map_equiv_apply_iff]

/-- The orthogonal complement of a totally isotropic subspace `W` of dimension `r` contains
`q^(N - r) - q^r` vectors outside `W`. -/
theorem card_orthogonal_diff (hB : B.Nondegenerate) {W : Submodule K V}
    (hW : B.IsTotallyIsotropic W) :
    Nat.card {u : V // u ∈ B.orthogonal W ∧ u ∉ W} =
      Nat.card K ^ (finrank K V - finrank K W) - Nat.card K ^ finrank K W := by
  have : Finite V := Module.finite_of_finite K
  have h := card_and_not_add_card (fun u => u ∈ B.orthogonal W) (fun u => u ∈ W)
    (fun u hu => hW hu)
  have h1 : Nat.card {u // u ∈ B.orthogonal W} =
      Nat.card K ^ (finrank K V - finrank K W) := by
    have h3 := card_submodule (B.orthogonal W)
    have h4 := finrank_add_finrank_orthogonal_of_nondegenerate hB W
    rw [show finrank K (B.orthogonal W) = finrank K V - finrank K W by omega] at h3
    exact h3
  have h2 : Nat.card {u // u ∈ W} = Nat.card K ^ finrank K W := card_submodule W
  rw [h1, h2] at h
  omega

/-- Double counting of the pairs `(W, u)` of an isotropic subspace `W` of dimension `k` and a
vector `u` of `W^⊥` outside `W`: with `C` the number of such `W` for a fixed nonzero `u`,
`(q^N - 1) C = I_k (q^(N - k) - q^k)` (Gottesman, eq. (7.3), p. 110, for `q = 2`,
`N = 2n` and `k = n - k'`, where `k'` is the number of encoded qubits). -/
theorem card_sub_one_mul_card_orthogonal (hB : B.Nondegenerate) (hA : B.IsAlt) {v : V}
    (hv : v ≠ 0) (k : ℕ) :
    (Nat.card K ^ finrank K V - 1) * Nat.card {W : Submodule K V //
        B.IsTotallyIsotropic W ∧ finrank K W = k ∧ v ∈ B.orthogonal W ∧ v ∉ W} =
      Nat.card {W : Submodule K V // B.IsTotallyIsotropic W ∧ finrank K W = k} *
        (Nat.card K ^ (finrank K V - k) - Nat.card K ^ k) := by
  classical
  have : Finite V := Module.finite_of_finite K
  have : Finite (Submodule K V) := Finite.of_injective _ SetLike.coe_injective
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Submodule K V) := Fintype.ofFinite _
  let R : Submodule K V → V → Prop := fun W u =>
    (B.IsTotallyIsotropic W ∧ finrank K W = k) ∧ (u ∈ B.orthogonal W ∧ u ∉ W)
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (Submodule K V))) (t := (univ : Finset V)) (r := R)
  have hleft : ∀ W : Submodule K V, #((univ : Finset V).bipartiteAbove R W) =
      if B.IsTotallyIsotropic W ∧ finrank K W = k then
        Nat.card K ^ (finrank K V - k) - Nat.card K ^ k else 0 := by
    intro W
    split_ifs with hW
    · simp only [bipartiteAbove, R, hW, true_and]
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_orthogonal_diff hB hW.1,
        hW.2]
    · simp [bipartiteAbove, R, hW]
  have hright : ∀ u : V, #((univ : Finset (Submodule K V)).bipartiteBelow R u) =
      if u = 0 then 0 else Nat.card {W : Submodule K V //
        B.IsTotallyIsotropic W ∧ finrank K W = k ∧ v ∈ B.orthogonal W ∧ v ∉ W} := by
    intro u
    split_ifs with hu
    · subst hu
      simp [bipartiteBelow, R]
    · rw [← card_orthogonal_not_mem_eq hB hA hu hv k, Nat.card_eq_fintype_card,
        Fintype.card_subtype, bipartiteBelow]
      congr 1
      ext W
      simp [R, and_assoc]
  rw [sum_congr rfl fun W _ => hleft W, sum_congr rfl fun u _ => hright u, sum_ite, sum_ite,
    sum_const_zero, sum_const_zero, add_zero, zero_add, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul, filter_ne', card_erase_of_mem (mem_univ _), card_univ,
    ← Nat.card_eq_fintype_card, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hsum
  rw [← Module.natCard_eq_pow_finrank (K := K) (V := V), ← hsum]

/-! ### Symplectic families -/

omit [Finite K] [FiniteDimensional K V] in
/-- Prepending a pair `(x', z')` to a symplectic family gives a symplectic family exactly when
`x'` and `z'` are orthogonal to the family and `B z' x' = 1`. -/
theorem isSymplecticFamily_cons_iff (hA : B.IsAlt) {k : ℕ} (x' z' : V) (x z : Fin k → V) :
    B.IsSymplecticFamily (Fin.cons x' x : Fin (k + 1) → V) (Fin.cons z' z) ↔
      B.IsSymplecticFamily x z ∧ (∀ a, B (Sum.elim x z a) x' = 0) ∧
        (∀ a, B (Sum.elim x z a) z' = 0) ∧ B z' x' = 1 := by
  constructor
  · intro h
    refine ⟨⟨fun i j => by simpa using h.apply_x_x i.succ j.succ,
      fun i j => by simpa using h.apply_z_z i.succ j.succ,
      fun i => by simpa using h.apply_z_x_self i.succ,
      fun i j hij => by simpa using h.apply_z_x_of_ne i.succ j.succ (by simpa using hij)⟩,
      ?_, ?_, by simpa using h.apply_z_x_self 0⟩
    · rintro (i | i)
      · simpa using h.apply_x_x i.succ 0
      · simpa using h.apply_z_x_of_ne i.succ 0 (Fin.succ_ne_zero i)
    · rintro (i | i)
      · simpa using h.apply_x_z_of_ne hA (Fin.succ_ne_zero i)
      · simpa using h.apply_z_z i.succ 0
  · rintro ⟨h, hx, hz, h1⟩
    have hx' : ∀ i, B x' (x i) = 0 := fun i => hA.isRefl _ _ (hx (Sum.inl i))
    have hzx : ∀ i, B z' (x i) = 0 := fun i => hA.isRefl _ _ (hz (Sum.inl i))
    have hz' : ∀ i, B z' (z i) = 0 := fun i => hA.isRefl _ _ (hz (Sum.inr i))
    refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_, fun i j hij => ?_⟩
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simpa using hA x'
        | succ j => simpa using hx' j
      | succ i =>
        cases j using Fin.cases with
        | zero => simpa using hx (Sum.inl i)
        | succ j => simpa using h.apply_x_x i j
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simpa using hA z'
        | succ j => simpa using hz' j
      | succ i =>
        cases j using Fin.cases with
        | zero => simpa using hz (Sum.inr i)
        | succ j => simpa using h.apply_z_z i j
    · cases i using Fin.cases with
      | zero => simpa using h1
      | succ i => simpa using h.apply_z_x_self i
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa using hzx j
      | succ i =>
        cases j using Fin.cases with
        | zero => simpa using hx (Sum.inr i)
        | succ j => simpa using h.apply_z_x_of_ne i j (fun e => hij (by rw [e]))

/-- Symplectic families of length `k + 1` are symplectic families of length `k` together with a
new pair orthogonal to them. -/
def symplecticFamilySuccEquiv (hA : B.IsAlt) (k : ℕ) :
    {p : (Fin (k + 1) → V) × (Fin (k + 1) → V) // B.IsSymplecticFamily p.1 p.2} ≃
      Σ t : {p : (Fin k → V) × (Fin k → V) // B.IsSymplecticFamily p.1 p.2},
        {e : V × V // (∀ a, B (Sum.elim t.val.1 t.val.2 a) e.1 = 0) ∧
          (∀ a, B (Sum.elim t.val.1 t.val.2 a) e.2 = 0) ∧ B e.2 e.1 = 1} where
  toFun p :=
    have h := (isSymplecticFamily_cons_iff hA (p.val.1 0) (p.val.2 0) (Fin.tail p.val.1)
      (Fin.tail p.val.2)).1 (by rw [Fin.cons_self_tail, Fin.cons_self_tail]; exact p.property)
    ⟨⟨(Fin.tail p.val.1, Fin.tail p.val.2), h.1⟩, ⟨(p.val.1 0, p.val.2 0), h.2⟩⟩
  invFun t := ⟨(Fin.cons t.2.val.1 t.1.val.1, Fin.cons t.2.val.2 t.1.val.2),
    (isSymplecticFamily_cons_iff hA _ _ _ _).2 ⟨t.1.property, t.2.property⟩⟩
  left_inv p := Subtype.ext (Prod.ext (Fin.cons_self_tail _) (Fin.cons_self_tail _))
  right_inv _ := rfl

/-- A symplectic family of length `k` in a space of dimension `N ≥ 2 (k + 1)` extends by
`(q^(N - 2k) - 1) q^(N - 2k - 1)` pairs: a nonzero `z'` orthogonal to the family, then an `x'`
orthogonal to the family with `B z' x' = 1`. -/
theorem card_symplectic_extension (hB : B.Nondegenerate) (hA : B.IsAlt) {k : ℕ}
    (x z : Fin k → V) (h : B.IsSymplecticFamily x z) (hk : 2 * (k + 1) ≤ finrank K V) :
    Nat.card {e : V × V // (∀ a, B (Sum.elim x z a) e.1 = 0) ∧
        (∀ a, B (Sum.elim x z a) e.2 = 0) ∧ B e.2 e.1 = 1} =
      (Nat.card K ^ (finrank K V - 2 * k) - 1) * Nat.card K ^ (finrank K V - 2 * k - 1) := by
  classical
  have : Finite V := Module.finite_of_finite K
  have hG := h.linearIndependent hA
  let e1 : {e : V × V // (∀ a, B (Sum.elim x z a) e.1 = 0) ∧
        (∀ a, B (Sum.elim x z a) e.2 = 0) ∧ B e.2 e.1 = 1} ≃
      Σ z' : {z' : V // ∀ a, B (Sum.elim x z a) z' = 0},
        {x' : V // (∀ a, B (Sum.elim x z a) x' = 0) ∧ B z'.val x' = 1} :=
    { toFun := fun e => ⟨⟨e.val.2, e.property.2.1⟩, ⟨e.val.1, e.property.1, e.property.2.2⟩⟩
      invFun := fun p => ⟨(p.2.val, p.1.val), p.2.property.1, p.1.property, p.2.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hW : Nat.card {z' : V // ∀ a, B (Sum.elim x z a) z' = 0} =
      Nat.card K ^ (finrank K V - 2 * k) := by
    have := card_forall_apply_eq_pow hB (Sum.elim x z) hG 0
    simpa [Fintype.card_sum, two_mul] using this
  have hfib : ∀ z' : {z' : V // ∀ a, B (Sum.elim x z a) z' = 0}, z'.val ≠ 0 →
      Nat.card {x' : V // (∀ a, B (Sum.elim x z a) x' = 0) ∧ B z'.val x' = 1} =
        Nat.card K ^ (finrank K V - 2 * k - 1) := by
    intro z' hz'
    let H : Option (Fin k ⊕ Fin k) → V := fun o => o.elim z'.val (Sum.elim x z)
    have hH : LinearIndependent K H := by
      rw [linearIndependent_option]
      refine ⟨hG, fun hmem => hz' ?_⟩
      refine eq_zero_of_mem_span_of_biorthogonal _ (h.dualFamily_apply hA) hmem fun a => ?_
      rcases a with i | i
      · simpa [IsSymplecticFamily.dualFamily] using z'.property (Sum.inr i)
      · simpa [IsSymplecticFamily.dualFamily] using z'.property (Sum.inl i)
    have := card_forall_apply_eq_pow hB H hH (fun o => o.elim 1 0)
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at this
    rw [show finrank K V - 2 * k - 1 = finrank K V - (k + k + 1) by omega, ← this]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x' => by
      simp [H, Option.forall, and_comm])
  have hfib0 : ∀ z' : {z' : V // ∀ a, B (Sum.elim x z a) z' = 0}, z'.val = 0 →
      Nat.card {x' : V // (∀ a, B (Sum.elim x z a) x' = 0) ∧ B z'.val x' = 1} = 0 := by
    intro z' hz'
    rw [Nat.card_eq_zero]
    exact Or.inl ⟨fun x' => by simpa [hz'] using x'.property.2⟩
  let _ : Fintype {z' : V // ∀ a, B (Sum.elim x z a) z' = 0} := Fintype.ofFinite _
  have h0 : (⟨0, fun a => by simp⟩ : {z' : V // ∀ a, B (Sum.elim x z a) z' = 0}) ∈ univ :=
    mem_univ _
  rw [Nat.card_congr e1, Nat.card_sigma, ← add_sum_erase _ _ h0, hfib0 _ rfl, zero_add,
    sum_congr rfl fun z' hz' => hfib z' fun h' => (mem_erase.1 hz').1 (Subtype.ext h'),
    sum_const, card_erase_of_mem h0, card_univ, ← Nat.card_eq_fintype_card, hW, smul_eq_mul]

/-- The number of symplectic families `(x, z)` of length `k` for a nondegenerate alternating
form on a space of dimension `N ≥ 2k` over a field with `q` elements:
`∏_{i < k} (q^(N - 2i) - 1) q^(N - 2i - 1)`. -/
theorem card_isSymplecticFamily (hB : B.Nondegenerate) (hA : B.IsAlt) (k : ℕ)
    (hk : 2 * k ≤ finrank K V) :
    Nat.card {p : (Fin k → V) × (Fin k → V) // B.IsSymplecticFamily p.1 p.2} =
      ∏ i ∈ Finset.range k, (Nat.card K ^ (finrank K V - 2 * i) - 1) *
        Nat.card K ^ (finrank K V - 2 * i - 1) := by
  have : Finite V := Module.finite_of_finite K
  induction k with
  | zero =>
    rw [prod_range_zero, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩,
      ⟨⟨(Fin.elim0, Fin.elim0),
        ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩⟩⟩
  | succ k ih =>
    classical
    let _ : Fintype {p : (Fin k → V) × (Fin k → V) // B.IsSymplecticFamily p.1 p.2} :=
      Fintype.ofFinite _
    rw [Nat.card_congr (symplecticFamilySuccEquiv hA k), Nat.card_sigma,
      sum_congr rfl fun t _ => card_symplectic_extension hB hA t.val.1 t.val.2 t.property hk,
      sum_const, card_univ, ← Nat.card_eq_fintype_card, ih (by omega), prod_range_succ, smul_eq_mul]

/-- A symplectic family can be reindexed along a bijection. -/
def isSymplecticFamilyEquivOfEquiv {κ μ : Type*} (e : κ ≃ μ) :
    {p : (κ → V) × (κ → V) // B.IsSymplecticFamily p.1 p.2} ≃
      {p : (μ → V) × (μ → V) // B.IsSymplecticFamily p.1 p.2} where
  toFun p := ⟨(p.val.1 ∘ e.symm, p.val.2 ∘ e.symm), p.property.comp e.symm.injective⟩
  invFun p := ⟨(p.val.1 ∘ e, p.val.2 ∘ e), p.property.comp e.injective⟩
  left_inv p := Subtype.ext (Prod.ext (funext fun i => by simp) (funext fun i => by simp))
  right_inv p := Subtype.ext (Prod.ext (funext fun i => by simp) (funext fun i => by simp))

omit [Finite K] [FiniteDimensional K V] in
/-- A symplectic family has its Gram matrix equal to Mathlib's `Matrix.J`, for an alternating
form. -/
theorem isSymplecticFamily_iff_J {κ : Type*} [DecidableEq κ] (hA : B.IsAlt) {x z : κ → V} :
    B.IsSymplecticFamily x z ↔
      ∀ a b, B (Sum.elim x z a) (Sum.elim x z b) = Matrix.J κ K a b := by
  constructor
  · intro h a b
    rcases a with i | i <;> rcases b with j | j <;>
      simp [Matrix.J, h.apply_x_x, h.apply_z_z, h.apply_z_x, h.apply_x_z hA, Matrix.one_apply,
        apply_ite]
  · intro h
    refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_, fun i j hij => ?_⟩
    · simpa [Matrix.J] using h (Sum.inl i) (Sum.inl j)
    · simpa [Matrix.J] using h (Sum.inr i) (Sum.inr j)
    · simpa [Matrix.J] using h (Sum.inr i) (Sum.inl i)
    · simpa [Matrix.J, Matrix.one_apply, hij] using h (Sum.inr i) (Sum.inl j)

end Counting

end LinearMap.BilinForm

/-! ### The order of the symplectic group -/

namespace Matrix

open LinearMap.BilinForm

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The entries of `Aᵀ J A` are the values of the standard symplectic form on the columns of
`A`. -/
theorem transpose_mul_J_mul_apply (A : Matrix (ι ⊕ ι) (ι ⊕ ι) K) (a b : ι ⊕ ι) :
    (Aᵀ * J ι K * A) a b = Symp.form (fun r => A r a) (fun r => A r b) := by
  rw [Symp.form_apply_eq_dotProduct_J, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]

/-- A matrix is symplectic exactly when its columns form a symplectic family for the standard
form: the columns at `Sum.inl j` are the `x j` and those at `Sum.inr j` the `z j`
(Gottesman, eq. (6.54), p. 92, column by column). -/
theorem mem_symplecticGroup_iff_isSymplecticFamily (A : Matrix (ι ⊕ ι) (ι ⊕ ι) K) :
    A ∈ symplecticGroup ι K ↔ Symp.form.IsSymplecticFamily (fun j r => A r (Sum.inl j))
      (fun j r => A r (Sum.inr j)) := by
  rw [isSymplecticFamily_iff_J Symp.form_isAlt, SymplecticGroup.mem_iff', ← Matrix.ext_iff]
  refine forall₂_congr fun a b => ?_
  rw [transpose_mul_J_mul_apply]
  rcases a with i | i <;> rcases b with j | j <;> exact Iff.rfl

/-- A symplectic matrix is the same as the symplectic family of its columns. -/
def symplecticGroupEquiv :
    symplecticGroup ι K ≃
      {p : (ι → Symp ι K) × (ι → Symp ι K) // Symp.form.IsSymplecticFamily p.1 p.2} where
  toFun A := ⟨(fun j r => A.val r (Sum.inl j), fun j r => A.val r (Sum.inr j)),
    (mem_symplecticGroup_iff_isSymplecticFamily A.val).1 A.property⟩
  invFun p := ⟨Matrix.of fun r c => Sum.elim p.val.1 p.val.2 c r,
    (mem_symplecticGroup_iff_isSymplecticFamily _).2 p.property⟩
  left_inv A := Subtype.ext (Matrix.ext fun r c => by rcases c with j | j <;> rfl)
  right_inv _ := rfl

omit [DecidableEq ι] in
theorem _root_.Symp.finrank_eq : finrank K (Symp ι K) = 2 * Fintype.card ι := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, two_mul]

variable [Finite K]

omit [DecidableEq ι] in
/-- The number of self-dual (Lagrangian) subspaces of the standard symplectic space on `n` sites
over a field with `q` elements is `∏_{i < n} (q^(i+1) + 1)`; for `q = 2` these are the classes
of the stabilizer states (Gottesman, Definition 3.13). -/
theorem _root_.Symp.card_isSelfDual :
    Nat.card {V : Submodule K (Symp ι K) // Symp.IsSelfDual V} =
      ∏ i ∈ range (Fintype.card ι), (Nat.card K ^ (i + 1) + 1) :=
  card_isLagrangian Symp.form_nondegenerate Symp.form_isAlt Symp.finrank_eq

/-- The order of the symplectic group as a product over the successive choices of the columns:
`|Sp(2n, K)| = ∏_{i < n} (q^(2n - 2i) - 1) q^(2n - 2i - 1)`. -/
theorem card_symplecticGroup_eq_prod :
    Nat.card (symplecticGroup ι K) = ∏ i ∈ Finset.range (Fintype.card ι),
      (Nat.card K ^ (2 * Fintype.card ι - 2 * i) - 1) *
        Nat.card K ^ (2 * Fintype.card ι - 2 * i - 1) := by
  rw [Nat.card_congr (symplecticGroupEquiv.trans
    (isSymplecticFamilyEquivOfEquiv (Fintype.equivFin ι))),
    card_isSymplecticFamily Symp.form_nondegenerate Symp.form_isAlt _ (by rw [Symp.finrank_eq]),
    Symp.finrank_eq]

/-- The order of the symplectic group over a finite field with `q` elements:
`|Sp(2n, K)| = q^(n²) ∏_{j = 1}^{n} (q^(2j) - 1)`. For `K = F2` this is the group `Č_n` of
Gottesman, Definition 6.2 and Theorem 6.3, p. 93. -/
theorem card_symplecticGroup :
    Nat.card (symplecticGroup ι K) = Nat.card K ^ (Fintype.card ι ^ 2) *
      ∏ i ∈ Finset.range (Fintype.card ι), (Nat.card K ^ (2 * (i + 1)) - 1) := by
  rw [card_symplecticGroup_eq_prod]
  generalize Fintype.card ι = n
  rw [← prod_range_reflect (fun i => (Nat.card K ^ (2 * n - 2 * i) - 1) *
    Nat.card K ^ (2 * n - 2 * i - 1)) n]
  have h : ∀ i ∈ Finset.range n, (Nat.card K ^ (2 * n - 2 * (n - 1 - i)) - 1) *
      Nat.card K ^ (2 * n - 2 * (n - 1 - i) - 1) =
      (Nat.card K ^ (2 * (i + 1)) - 1) * Nat.card K ^ (2 * i + 1) := fun i hi => by
    rw [Finset.mem_range] at hi
    rw [show 2 * n - 2 * (n - 1 - i) = 2 * (i + 1) by omega,
      show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
  rw [prod_congr rfl h, prod_mul_distrib, prod_pow_eq_pow_sum, sum_range_two_mul_add_one,
    mul_comm]

/-- `|Sp(2, F2)| = 6`. -/
theorem card_symplecticGroup_fin_one : Nat.card (symplecticGroup (Fin 1) F2) = 6 := by
  rw [card_symplecticGroup, Nat.card_zmod]
  decide

/-- `|Sp(4, F2)| = 720`. -/
theorem card_symplecticGroup_fin_two : Nat.card (symplecticGroup (Fin 2) F2) = 720 := by
  rw [card_symplecticGroup, Nat.card_zmod]
  decide

/-- `|Sp(6, F2)| = 1451520`. -/
theorem card_symplecticGroup_fin_three : Nat.card (symplecticGroup (Fin 3) F2) = 1451520 := by
  rw [card_symplecticGroup, Nat.card_zmod]
  simp [prod_range_succ]

/-- `|Sp(2, Z_3)| = |SL(2, Z_3)| = 24`, the group `Č_1` for qutrits (Gottesman, Section 8.3). -/
theorem card_symplecticGroup_fin_one_zmod_three :
    Nat.card (symplecticGroup (Fin 1) (ZMod 3)) = 24 := by
  rw [card_symplecticGroup, Nat.card_zmod]
  decide

end Matrix

/-! ### The order of the Clifford group -/

namespace PauliAut

open Pauli

variable {ι : Type*} [Fintype ι]

/-- Conjugation by `Q` is trivial exactly when `Q` is central, that is, a phase. -/
theorem ker_inner : (inner (ι := ι)).ker = Subgroup.center (Pauli ι) := by
  ext Q
  rw [MonoidHom.mem_ker, inner_eq_one_iff, Pauli.center_eq, MonoidHom.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨Multiplicative.ofAdd k, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a.toAdd, rfl⟩

/-- The Pauli group has four central elements, the phases `±1, ±i`. -/
theorem card_center : Nat.card (Subgroup.center (Pauli ι)) = 4 := by
  rw [Pauli.center_eq]
  have hinj : Function.Injective (GenPauli.scalarHom ι F2.toPhase) := fun a b h =>
    Multiplicative.toAdd.injective (GenPauli.scalar_injective h)
  rw [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The conjugations by Pauli operators form a group with `4 ^ n` elements: the Pauli group
modulo its phases (Gottesman, the group `P̂_n` of Definition 6.2). -/
theorem card_range_inner : Nat.card (inner (ι := ι)).range = 4 ^ Fintype.card ι := by
  classical
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (inner (ι := ι)).ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange inner).toEquiv, ker_inner,
    card_center, Nat.card_eq_fintype_card, Pauli.card, pow_succ] at h
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) h.symm

/-- The order of the Clifford group modulo phases is `4 ^ n |Sp(2n, F2)|`: by Theorem 6.3 and
Proposition 6.2 (Gottesman, p. 93), `PauliAut ι → Sp(2n, F2)` is surjective with kernel the
conjugations by Pauli operators. -/
theorem card_eq [DecidableEq ι] :
    Nat.card (PauliAut ι) = 4 ^ Fintype.card ι * Nat.card (Matrix.symplecticGroup ι F2) := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (toSymplectic (ι := ι)).ker,
    Nat.card_congr quotientEquivSymplectic.toEquiv, ker_toSymplectic, card_range_inner,
    mul_comm]

/-- The order of the Clifford group modulo phases:
`|Ĉ_n| = 2^(n² + 2n) ∏_{j = 1}^{n} (4^j - 1)`. -/
theorem card_eq_prod : Nat.card (PauliAut ι) = 2 ^ (Fintype.card ι ^ 2 + 2 * Fintype.card ι) *
    ∏ i ∈ Finset.range (Fintype.card ι), (4 ^ (i + 1) - 1) := by
  classical
  rw [card_eq, Matrix.card_symplecticGroup, Nat.card_zmod]
  have h : ∀ i ∈ Finset.range (Fintype.card ι), (2 : ℕ) ^ (2 * (i + 1)) - 1 = 4 ^ (i + 1) - 1 :=
    fun i _ => by rw [pow_mul]; norm_num
  rw [Finset.prod_congr rfl h, pow_add, show (4 : ℕ) ^ Fintype.card ι = 2 ^ (2 * Fintype.card ι)
    by rw [pow_mul]; norm_num]
  ring

/-- The Clifford group modulo phases is finite. -/
instance : Finite (PauliAut ι) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [card_eq_prod]
  refine mul_ne_zero (pow_ne_zero _ two_ne_zero)
    (Finset.prod_ne_zero_iff.2 fun i _ => Nat.sub_ne_zero_of_lt ?_)
  exact Nat.one_lt_pow (Nat.succ_ne_zero i) (by norm_num)

/-- The single-qubit Clifford group modulo phases has `24` elements. -/
theorem card_fin_one : Nat.card (PauliAut (Fin 1)) = 24 := by
  rw [card_eq_prod]
  decide

/-- The two-qubit Clifford group modulo phases has `11520` elements. -/
theorem card_fin_two : Nat.card (PauliAut (Fin 2)) = 11520 := by
  rw [card_eq_prod]
  decide

/-- Tableaux are as many as phase-fixing automorphisms (Gottesman, Theorem 6.3, second form). -/
theorem _root_.Tableau.card_eq : Nat.card (Tableau ι) = Nat.card (PauliAut ι) := by
  classical
  exact Nat.card_congr equivTableau.symm

end PauliAut

namespace Clifford

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix Clifford group modulo phases, the group `Ĉ_n` of Gottesman, Definition 6.2,
has `4 ^ n |Sp(2n, F2)|` elements. -/
theorem card_quotient_ker_conjAut :
    Nat.card (Clifford ι ⧸ (conjAut (ι := ι)).ker) =
      4 ^ Fintype.card ι * Nat.card (Matrix.symplecticGroup ι F2) := by
  rw [Nat.card_congr quotientEquivPauliAut.toEquiv, PauliAut.card_eq]

/-- The matrix Clifford group modulo phases and Pauli operators, the group `Č_n` of Gottesman,
Definition 6.2, has `|Sp(2n, F2)| = 2^(n²) ∏_{j = 1}^n (4^j - 1)` elements. -/
theorem card_quotient_ker_toSymplectic :
    Nat.card (Clifford ι ⧸ (toSymplectic (ι := ι)).ker) =
      2 ^ (Fintype.card ι ^ 2) * ∏ i ∈ Finset.range (Fintype.card ι), (4 ^ (i + 1) - 1) := by
  rw [Nat.card_congr quotientEquivSymplectic.toEquiv, Matrix.card_symplecticGroup,
    Nat.card_zmod]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  rw [pow_mul]
  norm_num

end Clifford
