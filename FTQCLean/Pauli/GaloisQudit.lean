/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Matrix.Qudit
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.FieldTheory.Finite.Basic

/-!
# Galois qudits: trace-alternating products and nice error bases

This file treats two pieces of Section 8.1 of the book.

**The trace-alternating product (Sections 8.1.1 and 8.1.2).** A Pauli operator `X^x Z^z` over a
field `F` (`F = GF(p)` for prime qudits, `F = GF(q)` for Galois qudits) is encoded as a vector
`a = x + α z` over a quadratic extension `L` of `F` (`GF(p²)`, resp. `GF(q²)`), with `α ∈ L ∖ F`
(eqs. (8.18), (8.40)). The symplectic form is then recovered as

`a * b = (a · b^q - b · a^q) / (α - α^q)`

(Definition 8.2 for `q = p`, eq. (8.41) for general `q`). We prove this for every `F`-algebra
automorphism `σ` of `L` in place of the Frobenius `x ↦ x^q`, provided `σ α ≠ α`
(`Symp.altProd_toExt`), and specialise to the Frobenius of a finite field. For prime qudits
the product is the commutation phase `c(P, Q)` of Proposition 8.1 (Theorem 8.2,
`QuditPauli.mul_eq_scalar_mul_mul_iff_frobStar`); for Galois qudits the commutation phase is
the trace from `GF(q)` to `GF(p)` of the product, which lies in `GF(q)` (Theorem 8.3,
`FieldPauli.mul_eq_scalar_mul_mul_iff_traceStar`). When `L` has dimension two over `F`, the
encoding `(x | z) ↦ x + α z` is a linear equivalence (`Symp.toExtEquiv`), so every pair of
vectors over `L` arises from a pair of Pauli operators.

**Nice error bases (Section 8.1.4).** A nice error basis on a register `D` is a family of
`|D|²` unitary matrices `E g`, containing the identity, orthogonal for the trace inner product,
and closed under multiplication up to phases: `E g * E h = ω g h • E (f g h)`
(Definition 8.4, `NiceErrorBasis`). The indices form a group under `f` (Proposition 8.4,
`NiceErrorBasis.instGroupIndexGroup`), the index group (Definition 8.5,
`NiceErrorBasis.IndexGroup`); the matrices form a basis of all matrices on `D`
(`NiceErrorBasis.basis`). The Pauli matrices without phase of every Pauli group of this library
form a nice error basis whose index group is the symplectic space under addition
(`GenPauli.niceErrorBasis`, `GenPauli.indexGroupEquiv`): `ZMod d × ZMod d` per site for the
Heisenberg-Weyl group, `GF(q) × GF(q)` per site for Galois qudits, and `Z₂ × Z₂` for qubits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 8.1: eqs. (8.17)-(8.29), Definition 8.2, Theorem 8.2, eqs. (8.40)-(8.42),
Theorem 8.3, Definition 8.4, Proposition 8.4 (eqs. (8.46)-(8.49)), Definition 8.5.

## Main definitions

* `Symp.toExt α`: the encoding `(x | z) ↦ x + α z` of eqs. (8.18) and (8.40).
* `Symp.altProd σ α`: the alternating product `(a · σ b - b · σ a) / (α - σ α)`.
* `Symp.frobStar q α`: the product of Definition 8.2 and eq. (8.41) with `σ = (· ^ q)`.
* `Symp.traceStar p F α`: the trace-alternating product of eq. (8.41).
* `NiceErrorBasis G D`: nice error bases (Definition 8.4).
* `NiceErrorBasis.IndexGroup`: the index group (Definition 8.5).
* `GenPauli.niceErrorBasis`: the Pauli matrices without phase as a nice error basis.

## Main statements

* `Symp.altProd_toExt`: `a * b` is the symplectic form of the encoded vectors.
* `Symp.frobStar_toExt`: the same for the Frobenius of a finite field.
* `Symp.toExt_bijective`, `Symp.toExtEquiv`: the encoding is a linear equivalence.
* `QuditPauli.mul_eq_scalar_mul_mul_iff_frobStar`, `QuditPauli.commute_iff_frobStar_eq_zero`:
  Theorem 8.2.
* `FieldPauli.mul_eq_scalar_mul_mul_iff_traceStar`, `FieldPauli.commute_iff_traceStar_eq_zero`:
  Theorem 8.3.
* `NiceErrorBasis.mulIdx_assoc`, `NiceErrorBasis.mulIdx_idx_left`,
  `NiceErrorBasis.exists_mulIdx_eq_idx`, `NiceErrorBasis.instGroupIndexGroup`: Proposition 8.4.
* `NiceErrorBasis.linearIndependent`, `NiceErrorBasis.basis`: a nice error basis is a basis.
* `GenPauli.indexGroupEquiv`, `FieldPauli.indexGroupEquiv`, `QuditPauli.indexGroupEquiv`,
  `Pauli.indexGroupEquiv`: the index groups of the Pauli bases.
-/

open Matrix

/-! ### The encoding into the quadratic extension and the alternating product -/

namespace Symp

section Encoding

variable {ι F L : Type*} [Field F] [Field L] [Algebra F L]

/-- The encoding of a symplectic vector `(x | z)` over `F` as the vector `x + α z` over the
extension `L` (Gottesman, eqs. (8.18), (8.21) and (8.40), pp. 127-130). -/
def toExt (α : L) : Symp ι F →ₗ[F] (ι → L) where
  toFun v j := algebraMap F L (x v j) + α * algebraMap F L (z v j)
  map_add' v w := by
    funext j
    simp only [map_add, Pi.add_apply]
    ring
  map_smul' c v := by
    funext j
    change algebraMap F L (c * x v j) + α * algebraMap F L (c * z v j) =
      c • (algebraMap F L (x v j) + α * algebraMap F L (z v j))
    rw [Algebra.smul_def, map_mul, map_mul]
    ring

@[simp] theorem toExt_apply (α : L) (v : Symp ι F) (j : ι) :
    toExt α v j = algebraMap F L (x v j) + α * algebraMap F L (z v j) :=
  rfl

/-- The encoding is injective as soon as `α` does not lie in `F`. -/
theorem toExt_injective {α : L} (hα : α ∉ Set.range (algebraMap F L)) :
    Function.Injective (toExt (ι := ι) (F := F) α) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hz : z v = 0 := by
    funext j
    by_contra hj
    apply hα
    refine ⟨-(x v j) / z v j, ?_⟩
    have h := congrFun hv j
    rw [toExt_apply, Pi.zero_apply] at h
    have hz' : algebraMap F L (z v j) ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (algebraMap F L).injective]
    rw [map_div₀, map_neg, div_eq_iff hz']
    linear_combination -h
  have hx : x v = 0 := by
    funext j
    have h := congrFun hv j
    rw [toExt_apply, Pi.zero_apply, hz, Pi.zero_apply, map_zero, mul_zero, add_zero,
      map_eq_zero_iff _ (algebraMap F L).injective] at h
    exact h
  exact eq_zero_iff.2 ⟨hx, hz⟩

section Bijective

variable [Finite ι]

/-- If `L` has dimension two over `F` and `α ∉ F`, every vector over `L` is the encoding of
exactly one symplectic vector over `F` (Gottesman, eqs. (8.17), (8.18), p. 127). -/
theorem toExt_bijective [FiniteDimensional F L] (hL : Module.finrank F L = 2) {α : L}
    (hα : α ∉ Set.range (algebraMap F L)) : Function.Bijective (toExt (ι := ι) (F := F) α) := by
  cases nonempty_fintype ι
  refine ⟨toExt_injective hα, ?_⟩
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  · exact toExt_injective hα
  · rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Module.finrank_pi_fintype]
    simp only [hL, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring

/-- The encoding `(x | z) ↦ x + α z` as an `F`-linear equivalence, when `L` has dimension two
over `F` and `α ∉ F`. -/
noncomputable def toExtEquiv [FiniteDimensional F L] (hL : Module.finrank F L = 2) {α : L}
    (hα : α ∉ Set.range (algebraMap F L)) : Symp ι F ≃ₗ[F] (ι → L) :=
  LinearEquiv.ofBijective (toExt α) (toExt_bijective hL hα)

@[simp] theorem toExtEquiv_apply [FiniteDimensional F L] (hL : Module.finrank F L = 2) {α : L}
    (hα : α ∉ Set.range (algebraMap F L)) (v : Symp ι F) :
    toExtEquiv hL hα v = toExt α v :=
  rfl

end Bijective

variable [Fintype ι]

/-- The alternating product `a * b = (a · σ b - b · σ a) / (α - σ α)` of two vectors over `L`,
for a map `σ : L → L` (Gottesman, Definition 8.2 and eq. (8.41), pp. 128-130, with `σ` the
Frobenius). -/
def altProd (σ : L → L) (α : L) (a b : ι → L) : L :=
  (a ⬝ᵥ (fun j => σ (b j)) - b ⬝ᵥ (fun j => σ (a j))) / (α - σ α)

/-- The numerator of the alternating product of two encoded vectors is `(α - σ α)` times the
symplectic form (Gottesman, eqs. (8.24)-(8.28), p. 128). -/
theorem altProd_numerator_toExt (σ : L →ₐ[F] L) (α : L) (v w : Symp ι F) :
    toExt α v ⬝ᵥ (fun j => σ (toExt α w j)) - toExt α w ⬝ᵥ (fun j => σ (toExt α v j)) =
      (α - σ α) * algebraMap F L (form v w) := by
  simp only [dotProduct, toExt_apply, map_add, map_mul, AlgHom.commutes, form_apply, map_sub,
    map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The alternating product is the symplectic form.** For an `F`-algebra endomorphism `σ` of
`L` moving `α`, the product `a * b` of the encodings `a = x + α z`, `b = x' + α z'` is the
symplectic form `z · x' - x · z'` (Gottesman, proof of Theorem 8.2, eqs. (8.21)-(8.29),
p. 128). -/
theorem altProd_toExt (σ : L →ₐ[F] L) {α : L} (hα : σ α ≠ α) (v w : Symp ι F) :
    altProd σ α (toExt α v) (toExt α w) = algebraMap F L (form v w) := by
  rw [altProd, altProd_numerator_toExt, mul_div_cancel_left₀ _ (sub_ne_zero.2 hα.symm)]

/-- The alternating product is antisymmetric. -/
theorem altProd_swap (σ : L → L) (α : L) (a b : ι → L) :
    altProd σ α a b = -altProd σ α b a := by
  rw [altProd, altProd, ← neg_div, neg_sub]

end Encoding

/-! ### The Frobenius product of Definition 8.2 and eq. (8.41) -/

section Frobenius

variable {ι : Type*} [Fintype ι] {p : ℕ} {F : Type*} [Field F] [Fintype F] {L : Type*} [Field L]
  [Algebra F L]

/-- The product `a * b = (a · b^q - b · a^q) / (α - α^q)` of Definition 8.2 (`q = p`) and of the
parenthesised term of eq. (8.41) (Gottesman, pp. 128 and 130). -/
def frobStar (q : ℕ) (α : L) (a b : ι → L) : L :=
  altProd (· ^ q) α a b

theorem frobStar_def (q : ℕ) (α : L) (a b : ι → L) :
    frobStar q α a b =
      (a ⬝ᵥ (fun j => b j ^ q) - b ⬝ᵥ (fun j => a j ^ q)) / (α - α ^ q) :=
  rfl

/-- An element of `L` fixed by the `|F|`-th power map is not outside `F`: the elements of `F`
are fixed. Hence `α ^ q ≠ α` forces `α ∉ F`. -/
theorem notMem_range_of_pow_card_ne {α : L} (hα : α ^ Fintype.card F ≠ α) :
    α ∉ Set.range (algebraMap F L) := by
  rintro ⟨c, rfl⟩
  exact hα (by rw [← map_pow, FiniteField.pow_card])

/-- **The Frobenius product is the symplectic form** (Gottesman, Theorem 8.2 and the first step
of Theorem 8.3, pp. 128-130): for `α` not fixed by `x ↦ x ^ q`, `q = |F|`, the product of the
encodings of two symplectic vectors over `F` is (the image in `L` of) their symplectic form. In
particular it lies in `F`. -/
theorem frobStar_toExt {α : L} (hα : α ^ Fintype.card F ≠ α) (v w : Symp ι F) :
    frobStar (Fintype.card F) α (toExt α v) (toExt α w) = algebraMap F L (form v w) :=
  altProd_toExt (FiniteField.frobeniusAlgHom F L) hα v w

/-- When `L` has dimension two over `F`, the Frobenius product of any two vectors over `L` lies
in `F` (Gottesman, text after eq. (8.41), p. 130). -/
theorem frobStar_mem_range [FiniteDimensional F L] (hL : Module.finrank F L = 2) {α : L}
    (hα : α ^ Fintype.card F ≠ α) (a b : ι → L) :
    frobStar (Fintype.card F) α a b ∈ Set.range (algebraMap F L) := by
  obtain ⟨v, rfl⟩ := (toExt_bijective hL (notMem_range_of_pow_card_ne hα)).2 a
  obtain ⟨w, rfl⟩ := (toExt_bijective hL (notMem_range_of_pow_card_ne hα)).2 b
  exact ⟨form v w, (frobStar_toExt hα v w).symm⟩

variable (p F) [Algebra (ZMod p) F]

/-- The trace-alternating product of eq. (8.41): the trace from `F = GF(q)` to `GF(p)` of the
Frobenius product, read as an element of `F` (Gottesman, eq. (8.41), p. 130). Off the
encodings of symplectic vectors the element of `F` is chosen arbitrarily; when `L` has dimension
two over `F` every vector is such an encoding (`frobStar_mem_range`). -/
noncomputable def traceStar (α : L) (a b : ι → L) : ZMod p :=
  Algebra.trace (ZMod p) F
    (Function.invFun (algebraMap F L) (frobStar (Fintype.card F) α a b))

variable {p F}

/-- The trace-alternating product of two encoded vectors is the trace of their symplectic form
(Gottesman, eqs. (8.39), (8.41), p. 130). -/
theorem traceStar_toExt {α : L} (hα : α ^ Fintype.card F ≠ α) (v w : Symp ι F) :
    traceStar p F α (toExt α v) (toExt α w) = Algebra.trace (ZMod p) F (form v w) := by
  rw [traceStar, frobStar_toExt hα,
    Function.leftInverse_invFun (algebraMap F L).injective]

end Frobenius

end Symp

/-! ### Theorems 8.2 and 8.3: the products are the commutation phases -/

namespace QuditPauli

variable {p : ℕ} [Fact p.Prime] {ι L : Type*} [Fintype ι] [Field L] [Algebra (ZMod p) L]

/-- The commutation phase of two qudit Pauli operators is unique: `P Q = ω^c Q P` holds for at
most one `c`, namely the symplectic form (Gottesman, Proposition 8.1, p. 127). -/
theorem mul_eq_scalar_mul_mul_iff {P Q : QuditPauli p ι} {c : ZMod p} :
    P * Q = GenPauli.scalar c * (Q * P) ↔ c = Symp.form P.toSymp Q.toSymp := by
  constructor
  · intro h
    rw [mul_eq_scalar_mul_mul P Q] at h
    exact (GenPauli.scalar_injective (mul_right_cancel h)).symm
  · rintro rfl
    exact mul_eq_scalar_mul_mul P Q

/-- **Gottesman Theorem 8.2** (p. 128): let `α ∈ GF(p²)` with `α ^ p ≠ α`, and encode qudit Pauli
operators as vectors over `GF(p²)` by `X^x Z^z ↦ x + α z`. Then the commutation phase `c(P, Q)`,
defined by `P Q = ω^c(P,Q) Q P`, is the product
`a * b = (a · b^p - b · a^p) / (α - α^p)` of the encodings. -/
theorem mul_eq_scalar_mul_mul_iff_frobStar {α : L} (hα : α ^ p ≠ α) {P Q : QuditPauli p ι}
    {c : ZMod p} :
    P * Q = GenPauli.scalar c * (Q * P) ↔
      algebraMap (ZMod p) L c = Symp.frobStar p α (Symp.toExt α P.toSymp)
        (Symp.toExt α Q.toSymp) := by
  have hα' : α ^ Fintype.card (ZMod p) ≠ α := by rwa [ZMod.card]
  have h := Symp.frobStar_toExt hα' P.toSymp Q.toSymp
  rw [ZMod.card] at h
  rw [mul_eq_scalar_mul_mul_iff, h, (algebraMap (ZMod p) L).injective.eq_iff]

/-- Theorem 8.2, value form: the product of the encodings is the image in `GF(p²)` of the
symplectic form, the exponent in `P Q = ω^(form P Q) Q P`. -/
theorem frobStar_toExt_toSymp {α : L} (hα : α ^ p ≠ α) (P Q : QuditPauli p ι) :
    Symp.frobStar p α (Symp.toExt α P.toSymp) (Symp.toExt α Q.toSymp) =
      algebraMap (ZMod p) L (Symp.form P.toSymp Q.toSymp) :=
  ((mul_eq_scalar_mul_mul_iff_frobStar hα).1 (mul_eq_scalar_mul_mul P Q)).symm

/-- Two qudit Pauli operators commute exactly when the product of their `GF(p²)` encodings
vanishes (Gottesman, Theorem 8.2 with Proposition 8.1, p. 128). -/
theorem commute_iff_frobStar_eq_zero {α : L} (hα : α ^ p ≠ α) {P Q : QuditPauli p ι} :
    Commute P Q ↔
      Symp.frobStar p α (Symp.toExt α P.toSymp) (Symp.toExt α Q.toSymp) = 0 := by
  rw [commute_iff, frobStar_toExt_toSymp hα]
  exact (map_eq_zero_iff _ (algebraMap (ZMod p) L).injective).symm

end QuditPauli

namespace FieldPauli

variable {p : ℕ} [Fact p.Prime] {ι F L : Type*} [Fintype ι] [Field F] [Fintype F]
  [Algebra (ZMod p) F] [Field L] [Algebra F L]

omit [Fintype F] in
/-- The commutation phase of two Pauli operators over a field is unique: `P Q = ω^c Q P` holds
exactly for `c = tr (form P Q)` (Gottesman, eqs. (8.33), (8.39), p. 129). -/
theorem mul_eq_scalar_mul_mul_iff {P Q : FieldPauli p F ι} {c : ZMod p} :
    P * Q = GenPauli.scalar c * (Q * P) ↔
      c = Algebra.trace (ZMod p) F (Symp.form P.toSymp Q.toSymp) := by
  constructor
  · intro h
    rw [GenPauli.mul_eq_scalar_mul_mul P Q] at h
    exact (GenPauli.scalar_injective (mul_right_cancel h)).symm
  · rintro rfl
    exact GenPauli.mul_eq_scalar_mul_mul P Q

/-- **Gottesman Theorem 8.3** (p. 130): let `q = |F|`, `α` an element of an extension `L` of `F`
with `α ^ q ≠ α`, and encode Pauli operators over `F` as vectors over `L` by
`(x | z) ↦ x + α z`. Then the commutation phase `c(P, Q)`, defined by `P Q = ω^c(P,Q) Q P`, is
the trace-alternating product `tr_{q/p} ((a · b^q - b · a^q) / (α - α^q))` of the encodings. -/
theorem mul_eq_scalar_mul_mul_iff_traceStar {α : L} (hα : α ^ Fintype.card F ≠ α)
    {P Q : FieldPauli p F ι} {c : ZMod p} :
    P * Q = GenPauli.scalar c * (Q * P) ↔
      c = Symp.traceStar p F α (Symp.toExt α P.toSymp) (Symp.toExt α Q.toSymp) := by
  rw [mul_eq_scalar_mul_mul_iff, Symp.traceStar_toExt hα]

/-- Theorem 8.3, value form. -/
theorem traceStar_toExt_toSymp {α : L} (hα : α ^ Fintype.card F ≠ α) (P Q : FieldPauli p F ι) :
    Symp.traceStar p F α (Symp.toExt α P.toSymp) (Symp.toExt α Q.toSymp) =
      Algebra.trace (ZMod p) F (Symp.form P.toSymp Q.toSymp) :=
  Symp.traceStar_toExt hα _ _

/-- Two Pauli operators over `GF(q)` commute exactly when the trace-alternating product of their
`GF(q²)` encodings vanishes (Gottesman, Theorem 8.3, p. 130). -/
theorem commute_iff_traceStar_eq_zero {α : L} (hα : α ^ Fintype.card F ≠ α)
    {P Q : FieldPauli p F ι} :
    Commute P Q ↔ Symp.traceStar p F α (Symp.toExt α P.toSymp) (Symp.toExt α Q.toSymp) = 0 := by
  rw [commute_iff, traceStar_toExt_toSymp hα]

end FieldPauli

/-! ### Nice error bases (Section 8.1.4) -/

/-- A nice error basis on a register with basis states `D`, indexed by `G`: a family of unitary
matrices `E g` with `E idx = I`, orthogonal for the trace inner product,
`tr (E gᴴ E h) = |D| δ_{g h}`, with `|G| = |D|²`, and closed under multiplication up to phases,
`E g * E h = coeff g h • E (mulIdx g h)` (Gottesman, Definition 8.4, p. 131). -/
structure NiceErrorBasis (G D : Type*) [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]
    where
  /-- The error operators. -/
  E : G → Matrix D D ℂ
  /-- The index of the identity. -/
  idx : G
  /-- The operator at `idx` is the identity. -/
  E_idx : E idx = 1
  /-- Every error operator is unitary. -/
  mem_unitaryGroup : ∀ g, E g ∈ Matrix.unitaryGroup D ℂ
  /-- Orthogonality for the trace inner product. -/
  trace_conjTranspose_mul : ∀ g h, ((E g)ᴴ * E h).trace = if g = h then (Fintype.card D : ℂ) else 0
  /-- There are `|D|²` operators. -/
  card_eq : Fintype.card G = Fintype.card D ^ 2
  /-- The index of the product, `f (g, h)`. -/
  mulIdx : G → G → G
  /-- The phase of the product, `ω_{g h}`. -/
  coeff : G → G → ℂ
  /-- Products are phases times error operators. -/
  mul_eq : ∀ g h, E g * E h = coeff g h • E (mulIdx g h)

namespace NiceErrorBasis

variable {G D : Type*} [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]
  (B : NiceErrorBasis G D)

include B in
/-- The register of a nice error basis is not empty. -/
theorem card_pos : 0 < Fintype.card D := by
  have h := B.card_eq
  have hG : 0 < Fintype.card G := Fintype.card_pos_iff.2 ⟨B.idx⟩
  by_contra h0
  rw [Nat.eq_zero_of_not_pos h0] at h
  simp [h] at hG

include B in
theorem card_ne_zero : (Fintype.card D : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 B.card_pos.ne'

/-- Distinct error operators are not proportional: if `c • E g = c' • E h` with `c ≠ 0`, then
`g = h` (Gottesman, proof of Proposition 8.4, p. 131). -/
theorem eq_of_smul_eq_smul {g h : G} {c c' : ℂ} (hc : c ≠ 0) (he : c • B.E g = c' • B.E h) :
    g = h := by
  by_contra hne
  have h1 := congrArg (fun M => ((B.E g)ᴴ * M).trace) he
  simp only [Matrix.mul_smul, Matrix.trace_smul, B.trace_conjTranspose_mul, hne,
    ↓reduceIte, smul_eq_mul, mul_zero] at h1
  exact hc ((mul_eq_zero.1 h1).resolve_right B.card_ne_zero)

/-- The error operators are pairwise distinct. -/
theorem E_injective : Function.Injective B.E := fun g h he =>
  B.eq_of_smul_eq_smul one_ne_zero (by rw [one_smul, one_smul, he])

/-- A unitary matrix on a nonempty register is not zero. -/
theorem ne_zero_of_mem_unitaryGroup {M : Matrix D D ℂ} (hM : M ∈ Matrix.unitaryGroup D ℂ)
    (hD : 0 < Fintype.card D) : M ≠ 0 := by
  intro h0
  have h1 : star M * M = 1 := Unitary.star_mul_self_of_mem hM
  rw [h0, mul_zero] at h1
  obtain ⟨d⟩ := Fintype.card_pos_iff.1 hD
  have := congrFun (congrFun h1 d) d
  simp at this

/-- The phases `ω_{g h}` of a nice error basis are nonzero. -/
theorem coeff_ne_zero (g h : G) : B.coeff g h ≠ 0 := by
  intro h0
  have hmul := B.mul_eq g h
  rw [h0, zero_smul] at hmul
  exact ne_zero_of_mem_unitaryGroup (Submonoid.mul_mem _ (B.mem_unitaryGroup g)
    (B.mem_unitaryGroup h)) B.card_pos hmul

/-- **Associativity** of the index multiplication (Gottesman, proof of Proposition 8.4,
eqs. (8.46), (8.47), p. 131). -/
theorem mulIdx_assoc (g h k : G) :
    B.mulIdx (B.mulIdx g h) k = B.mulIdx g (B.mulIdx h k) := by
  have h1 : B.E g * B.E h * B.E k =
      (B.coeff g h * B.coeff (B.mulIdx g h) k) • B.E (B.mulIdx (B.mulIdx g h) k) := by
    rw [B.mul_eq g h, Matrix.smul_mul, B.mul_eq, smul_smul]
  have h2 : B.E g * B.E h * B.E k =
      (B.coeff h k * B.coeff g (B.mulIdx h k)) • B.E (B.mulIdx g (B.mulIdx h k)) := by
    rw [Matrix.mul_assoc, B.mul_eq h k, Matrix.mul_smul, B.mul_eq, smul_smul]
  exact B.eq_of_smul_eq_smul (mul_ne_zero (B.coeff_ne_zero _ _) (B.coeff_ne_zero _ _))
    (h1.symm.trans h2)

/-- The identity index is a left identity (Gottesman, eq. (8.48), p. 131). -/
theorem mulIdx_idx_left (g : G) : B.mulIdx B.idx g = g := by
  have h := B.mul_eq B.idx g
  rw [B.E_idx, Matrix.one_mul] at h
  exact (B.eq_of_smul_eq_smul one_ne_zero (by rw [one_smul]; exact h)).symm

/-- The identity index is a right identity. -/
theorem mulIdx_idx_right (g : G) : B.mulIdx g B.idx = g := by
  have h := B.mul_eq g B.idx
  rw [B.E_idx, Matrix.mul_one] at h
  exact (B.eq_of_smul_eq_smul one_ne_zero (by rw [one_smul]; exact h)).symm

/-- Left multiplication of indices is injective (Gottesman, eq. (8.49), p. 131). -/
theorem mulIdx_left_injective (g : G) : Function.Injective (B.mulIdx g) := by
  intro h h' he
  have hu : (B.E g)ᴴ * B.E g = 1 := Unitary.star_mul_self_of_mem (B.mem_unitaryGroup g)
  have e1 : B.E h = B.coeff g h • ((B.E g)ᴴ * B.E (B.mulIdx g h)) := by
    rw [← Matrix.mul_smul, ← B.mul_eq, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have e2 : B.E h' = B.coeff g h' • ((B.E g)ᴴ * B.E (B.mulIdx g h)) := by
    rw [he, ← Matrix.mul_smul, ← B.mul_eq, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  refine B.eq_of_smul_eq_smul (B.coeff_ne_zero g h') (c' := B.coeff g h) ?_
  rw [e1, e2, smul_smul, smul_smul, mul_comm]

/-- Right multiplication of indices is injective. -/
theorem mulIdx_right_injective (g : G) : Function.Injective fun h => B.mulIdx h g := by
  intro h h' he
  have hu : B.E g * (B.E g)ᴴ = 1 := Unitary.mul_star_self_of_mem (B.mem_unitaryGroup g)
  have e1 : B.E h = B.coeff h g • (B.E (B.mulIdx h g) * (B.E g)ᴴ) := by
    rw [← Matrix.smul_mul, ← B.mul_eq, Matrix.mul_assoc, hu, Matrix.mul_one]
  have e2 : B.E h' = B.coeff h' g • (B.E (B.mulIdx h g) * (B.E g)ᴴ) := by
    simp only at he
    rw [he, ← Matrix.smul_mul, ← B.mul_eq, Matrix.mul_assoc, hu, Matrix.mul_one]
  refine B.eq_of_smul_eq_smul (B.coeff_ne_zero h' g) (c' := B.coeff h g) ?_
  rw [e1, e2, smul_smul, smul_smul, mul_comm]

/-- **Existence of inverses** (Gottesman, proof of Proposition 8.4, p. 131): every index has a
right inverse... -/
theorem exists_mulIdx_eq_idx (g : G) : ∃ h, B.mulIdx g h = B.idx :=
  (Finite.injective_iff_surjective.1 (B.mulIdx_left_injective g)) B.idx

/-- ... and a left inverse. -/
theorem exists_mulIdx_eq_idx' (g : G) : ∃ h, B.mulIdx h g = B.idx :=
  (Finite.injective_iff_surjective.1 (B.mulIdx_right_injective g)) B.idx

/-- The index group of a nice error basis: the indices under `mulIdx` (Gottesman,
Definition 8.5, p. 131). -/
@[nolint unusedArguments]
def IndexGroup (_B : NiceErrorBasis G D) : Type _ := G

/-- An index, as an element of the index group. -/
def toIndex : G ≃ B.IndexGroup := Equiv.refl G

instance : Mul B.IndexGroup := ⟨fun g h => B.toIndex (B.mulIdx (B.toIndex.symm g)
  (B.toIndex.symm h))⟩

instance : One B.IndexGroup := ⟨B.toIndex B.idx⟩

noncomputable instance : Inv B.IndexGroup :=
  ⟨fun g => B.toIndex (B.exists_mulIdx_eq_idx' (B.toIndex.symm g)).choose⟩

theorem toIndex_mul (g h : G) : B.toIndex (B.mulIdx g h) = B.toIndex g * B.toIndex h := rfl

theorem toIndex_idx : B.toIndex B.idx = 1 := rfl

/-- **Gottesman Proposition 8.4** (p. 131): the indices of a nice error basis form a group under
`f`, with identity the index of `I`. -/
noncomputable instance instGroupIndexGroup : Group B.IndexGroup :=
  Group.ofLeftAxioms (fun g h k => B.mulIdx_assoc g h k) (fun g => B.mulIdx_idx_left g)
    (fun g => (B.exists_mulIdx_eq_idx' (B.toIndex.symm g)).choose_spec)

/-- In the index group, `E (g h)` is `E g * E h` up to the phase `ω_{g h}`. -/
theorem E_mul (g h : B.IndexGroup) :
    B.coeff (B.toIndex.symm g) (B.toIndex.symm h) • B.E (B.toIndex.symm (g * h)) =
      B.E (B.toIndex.symm g) * B.E (B.toIndex.symm h) :=
  (B.mul_eq _ _).symm

/-- The index group has `|D|²` elements. -/
theorem card_indexGroup : Nat.card B.IndexGroup = Fintype.card D ^ 2 := by
  rw [← B.card_eq, ← Nat.card_eq_fintype_card]
  rfl

/-- The error operators of a nice error basis are linearly independent. -/
theorem linearIndependent : LinearIndependent ℂ B.E := by
  refine Fintype.linearIndependent_iff.2 fun c hc g => ?_
  have h := congrArg (fun M => ((B.E g)ᴴ * M).trace) hc
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    B.trace_conjTranspose_mul, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Matrix.trace_zero] at h
  exact (mul_eq_zero.1 h).resolve_right B.card_ne_zero

/-- The error operators of a nice error basis span all matrices on the register: every error can
be expanded in the basis (Gottesman, text after Definition 8.4, p. 131). -/
theorem span_range_E : Submodule.span ℂ (Set.range B.E) = ⊤ :=
  B.linearIndependent.span_eq_top_of_card_eq_finrank' (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, B.card_eq, sq])

/-- A nice error basis, as a basis of the matrices on the register. -/
noncomputable def basis : Module.Basis G ℂ (Matrix D D ℂ) :=
  Module.Basis.mk B.linearIndependent B.span_range_E.ge

@[simp] theorem basis_apply (g : G) : B.basis g = B.E g := by
  simp [basis]

end NiceErrorBasis

/-! ### The Pauli bases as nice error bases -/

namespace GenPauli

/-- The product of two Pauli operators without phase is a phase times the Pauli operator
without phase of the sum. -/
theorem ofSymp_mul_ofSymp {ι K A : Type*} [Fintype ι] [CommRing K] [AddCommGroup A]
    {φ : K →+ A} (v w : Symp ι K) :
    (ofSymp v * ofSymp w : GenPauli ι φ) = scalar (φ (Symp.z v ⬝ᵥ Symp.x w)) * ofSymp (v + w) := by
  rw [ofSymp_add, ← mul_assoc, ← scalar_add, add_neg_cancel, scalar_zero, one_mul]

variable (ι : Type*) {K A : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] [Fintype K]
  [DecidableEq K] [AddCommGroup A] [Finite A] (φ : K →+ A) (χ : AddChar A ℂ)
  (hψ : (χ.compAddMonoidHom φ).IsPrimitive)

/-- The matrices of the Pauli operators without phase of a Pauli group, indexed by the
symplectic space, form a nice error basis: products are phases times basis elements by the
Weyl relation, and the trace orthogonality is `GenPauli.trace_conjTranspose_mul_toMatrix_ofSymp`
(Gottesman, text after Definition 8.5, p. 131). -/
noncomputable def niceErrorBasis : NiceErrorBasis (Symp ι K) (ι → K) where
  E v := toMatrix χ (ofSymp v : GenPauli ι φ)
  idx := 0
  E_idx := by
    rw [show (ofSymp 0 : GenPauli ι φ) = 1 from GenPauli.ext rfl rfl rfl, map_one]
  mem_unitaryGroup v := toMatrix_mem_unitaryGroup χ _
  trace_conjTranspose_mul v w := by
    rw [trace_conjTranspose_mul_toMatrix_ofSymp χ hψ, Fintype.card_fun, Nat.cast_pow]
  card_eq := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_sum, ← pow_mul, mul_comm, two_mul]
  mulIdx v w := v + w
  coeff v w := χ (φ (Symp.z v ⬝ᵥ Symp.x w))
  mul_eq v w := by
    rw [← map_mul, ofSymp_mul_ofSymp, map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]

@[simp] theorem niceErrorBasis_E (v : Symp ι K) :
    (niceErrorBasis ι φ χ hψ).E v = toMatrix χ (ofSymp v : GenPauli ι φ) :=
  rfl

@[simp] theorem niceErrorBasis_mulIdx (v w : Symp ι K) :
    (niceErrorBasis ι φ χ hψ).mulIdx v w = v + w :=
  rfl

/-- The index group of the Pauli nice error basis is the symplectic space under addition
(Gottesman, text after Definition 8.5, p. 131). -/
noncomputable def indexGroupEquiv :
    (niceErrorBasis ι φ χ hψ).IndexGroup ≃* Multiplicative (Symp ι K) where
  toFun g := Multiplicative.ofAdd ((niceErrorBasis ι φ χ hψ).toIndex.symm g)
  invFun v := (niceErrorBasis ι φ χ hψ).toIndex (Multiplicative.toAdd v)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The index group of a Pauli nice error basis is abelian. -/
theorem indexGroup_mul_comm (g h : (niceErrorBasis ι φ χ hψ).IndexGroup) : g * h = h * g :=
  (indexGroupEquiv ι φ χ hψ).injective (by rw [map_mul, map_mul, mul_comm])

end GenPauli

namespace FieldPauli

variable (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The Pauli basis of `n` Galois qudits over `F = GF(q)`: the matrices of `X^β Z^γ`,
`β γ : ι → GF(q)` (Gottesman, Definition 8.3 and text after Definition 8.5, pp. 128-131). -/
noncomputable def niceErrorBasis : NiceErrorBasis (Symp ι F) (ι → F) :=
  GenPauli.niceErrorBasis ι (Algebra.trace (ZMod p) F).toAddMonoidHom (QuditPauli.phaseChar p)
    (isPrimitive_phaseChar_trace p F)

/-- The index group of the Galois-qudit Pauli basis is `GF(q)^n × GF(q)^n` under addition
(Gottesman, text after Definition 8.5, p. 131). -/
noncomputable def indexGroupEquiv :
    (niceErrorBasis p F ι).IndexGroup ≃* Multiplicative (Symp ι F) :=
  GenPauli.indexGroupEquiv _ _ _ _

end FieldPauli

namespace QuditPauli

variable (d : ℕ) [NeZero d] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The Heisenberg-Weyl basis of `n` qudits of dimension `d`: the matrices of `X^x Z^z`,
`x z : ι → ZMod d` (Gottesman, Section 8.1.3 and text after Definition 8.5, pp. 130-131). The
dimension need not be prime. -/
noncomputable def niceErrorBasis : NiceErrorBasis (Symp ι (ZMod d)) (ι → ZMod d) :=
  GenPauli.niceErrorBasis ι (AddMonoidHom.id (ZMod d)) (phaseChar d) (isPrimitive_phaseChar_id d)

/-- The index group of the Heisenberg-Weyl basis is `ZMod d ^ n × ZMod d ^ n` under addition
(Gottesman, text after Definition 8.5, p. 131). -/
noncomputable def indexGroupEquiv :
    (niceErrorBasis d ι).IndexGroup ≃* Multiplicative (Symp ι (ZMod d)) :=
  GenPauli.indexGroupEquiv _ _ _ _

end QuditPauli

namespace Pauli

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The qubit Pauli basis `I, X, Z, XZ` on each qubit (Gottesman, text after Definition 8.4,
p. 131, with `Y` replaced by `XZ`, which differs by a phase). -/
noncomputable def niceErrorBasis : NiceErrorBasis (Symp ι F2) (ι → F2) :=
  GenPauli.niceErrorBasis ι F2.toPhase phaseChar isPrimitive_phaseChar_toPhase

/-- The index group of the qubit Pauli basis is `Z₂ ^ n × Z₂ ^ n` (Gottesman, text after
Definition 8.5, p. 131). -/
noncomputable def indexGroupEquiv : (niceErrorBasis ι).IndexGroup ≃* Multiplicative (Symp ι F2) :=
  GenPauli.indexGroupEquiv _ _ _ _

end Pauli
