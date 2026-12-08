/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Matrix.Qudit
import FTQCLean.Pauli.Weight
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Trace.Basic

/-!
# Splitting a Galois qudit into prime qudits: the dual-basis isomorphism

A register of dimension `q = p ^ m` carrying the Pauli group of `GF(q)` is the same as `m`
registers of dimension `p` (Gottesman, Section 8.1.2, eqs. (8.34)-(8.37)). Choose a basis
`α_0, ..., α_{m-1}` of `GF(q)` over `GF(p)` and its trace-dual basis `β_0, ..., β_{m-1}`,
`tr (α_i β_j) = δ_ij` (eq. (8.36)). Then

* the basis state `|γ⟩`, `γ = ∑ a_i α_i`, is `|a_0⟩ ⊗ ... ⊗ |a_{m-1}⟩` (eq. (8.34));
* `X^β` shifts the coordinates of `γ` in the basis `α` by those of `β` (eq. (8.35));
* `Z^δ` multiplies `|γ⟩` by `ω^(tr (δ γ)) = ω^(∑ c_i a_i)` where the `c_i` are the coordinates
  of `δ` in the dual basis `β` (eq. (8.37)).

So the Pauli group of `n` registers of dimension `q` is isomorphic to the Pauli group of `m n`
registers of dimension `p`, with the matrices corresponding under the relabelling of the basis
states. This file does this once for a general phase map, so that it applies both to odd `q`
(`FieldPauli p F ι ≃* QuditPauli p (ι × κ)`) and to even `q` (`EvenFieldPauli F ι ≃* Pauli
(ι × κ)`, the qubit Pauli group with its phase `i`).

The weight of a Pauli operator depends on the decomposition: under the isomorphism,
`wt_q P ≤ wt_p P ≤ m · wt_q P`, and both bounds are attained (text before Definition 8.7).

The file also checks the order claims of Section 8.1.3: in the Heisenberg-Weyl group of
dimension `9`, `X` has order `9`, while every element of the Pauli group of `GF(9)` has order
dividing `3`; more generally every element of the Pauli group of `GF(p ^ m)`, `p` odd, has
order dividing `p`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 8.1.2 (Definition 8.3, eqs. (8.32)-(8.39)), Section 8.1.3 (the order claims),
Section 8.2.1 (the remarks before and after Definition 8.7 on `GF(p)` versus `GF(q)` weights).

## Main definitions

* `TraceDualBasis K L κ`: a basis `prim` of `L` over `K` with a basis `dual` such that
  `tr (prim i * dual j) = δ_ij` (eq. (8.36)); `TraceDualBasis.ofBasis` builds the dual of any
  basis of a finite separable extension.
* `TraceDualBasis.coord`: the coordinates `(ι → L) ≃ₗ[K] (ι × κ → K)` of a configuration.
* `TraceDualBasis.sympEquiv`: the corresponding map of symplectic spaces, `x` in the basis `prim`
  and `z` in the basis `dual`.
* `TraceDualBasis.pauliEquiv`: the isomorphism of Pauli groups.
* `TraceDualBasis.toQudit`, `TraceDualBasis.toQubit`: its instances for `FieldPauli` and
  `EvenFieldPauli`.

## Main statements

* `TraceDualBasis.nonempty_of_finite`: every finite field has a trace-dual pair of bases.
* `TraceDualBasis.trace_mul_eq_sum`, `TraceDualBasis.trace_dotProduct`: the trace of a product is
  the dot product of the coordinates (the computation in eq. (8.37)).
* `TraceDualBasis.form_sympEquiv`: the symplectic form of the images is the trace of the
  `GF(q)` symplectic form (eq. (8.39)).
* `TraceDualBasis.pauliEquiv_ofX_single`, `TraceDualBasis.pauliEquiv_ofZ_single`: `X^(α_i)` and
  `Z^(β_i)` on register `j` are `X` and `Z` on the factor `(j, i)` (eqs. (8.35), (8.37)).
* `TraceDualBasis.toMatrix_pauliEquiv`, `TraceDualBasis.toMatrix_toQudit`,
  `TraceDualBasis.toMatrix_toQubit`: the matrices agree after relabelling the basis states.
* `TraceDualBasis.weight_le_weight_sympEquiv`, `TraceDualBasis.weight_sympEquiv_le`:
  `wt_q ≤ wt_p ≤ m · wt_q`; `weight_sympEquiv_mk_single_prim`, `weight_sympEquiv_mk_single_sum`
  show both bounds are attained.
* `FieldPauli.pow_char_eq_one`: for odd `p` every Pauli operator over `GF(p ^ m)` has order
  dividing `p`; `FieldPauli.orderOf_X`, `QuditPauli.orderOf_X`; `orderOf_X_heisenbergWeyl_nine`,
  `pow_three_eq_one_galoisField_nine`: the example `q = 9` of Section 8.1.3.
-/

open Matrix Module

/-! ### Trace-dual bases -/

/-- A pair of bases `α = prim` and `β = dual` of `L` over `K` that are dual for the trace form:
`tr (α_i β_j) = δ_ij` (Gottesman, eq. (8.36), p. 129). -/
structure TraceDualBasis (K L κ : Type*) [Field K] [CommRing L] [Algebra K L] [DecidableEq κ]
    where
  /-- The basis in which the basis states and the `X` exponents are expanded (eq. (8.34)). -/
  prim : Basis κ K L
  /-- The dual basis, in which the `Z` exponents are expanded (eq. (8.37)). -/
  dual : Basis κ K L
  /-- The duality relation (eq. (8.36)). -/
  trace_mul : ∀ i j, Algebra.trace K L (prim i * dual j) = if i = j then 1 else 0

namespace TraceDualBasis

variable {K L κ : Type*} [Field K] [CommRing L] [Algebra K L] [DecidableEq κ]

/-- The trace-dual of a basis of a finite separable extension (Gottesman, p. 129: "for any basis,
there exists a dual basis"). -/
noncomputable def ofBasis {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [Finite κ] (b : Basis κ K L) : TraceDualBasis K L κ where
  prim := b
  dual := (Algebra.traceForm K L).dualBasis (traceForm_nondegenerate K L) b
  trace_mul i j := by
    rw [mul_comm, ← Algebra.traceForm_apply, LinearMap.BilinForm.apply_dualBasis_left]

@[simp] theorem ofBasis_prim {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [Finite κ] (b : Basis κ K L) : (ofBasis b).prim = b :=
  rfl

variable [Fintype κ] (D : TraceDualBasis K L κ)

/-- **The trace of a product in coordinates** (Gottesman, eq. (8.37), p. 129): writing `z` in
the dual basis and `x` in the primal basis, `tr (z x) = ∑ i, z_i x_i`. -/
theorem trace_mul_eq_sum (z x : L) :
    Algebra.trace K L (z * x) = ∑ i, D.dual.repr z i * D.prim.repr x i := by
  conv_lhs => rw [← D.dual.sum_repr z, ← D.prim.sum_repr x]
  rw [Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_eq_single i]
  · rw [smul_mul_smul_comm, LinearMap.map_smul, mul_comm (D.dual i), D.trace_mul]
    simp
  · intro j _ hji
    rw [smul_mul_smul_comm, LinearMap.map_smul, mul_comm (D.dual i), D.trace_mul]
    simp [hji]
  · intro h
    exact absurd (Finset.mem_univ i) h

variable {ι : Type*}

omit [DecidableEq κ] in
/-- The coordinates of a configuration of `ι` registers over `L` in a basis `b`: the register
`j` becomes the `|κ|` registers `(j, i)` over `K` (Gottesman, eq. (8.34), p. 129). -/
noncomputable def coord (b : Basis κ K L) : (ι → L) ≃ₗ[K] (ι × κ → K) :=
  (LinearEquiv.piCongrRight fun _ => b.equivFun).trans (LinearEquiv.curry K K ι κ).symm

omit [DecidableEq κ] in
@[simp] theorem coord_apply (b : Basis κ K L) (x : ι → L) (j : ι) (i : κ) :
    coord b x (j, i) = b.repr (x j) i :=
  rfl

omit [DecidableEq κ] in
theorem coord_symm_apply (b : Basis κ K L) (y : ι × κ → K) (j : ι) :
    (coord b).symm y j = ∑ i, y (j, i) • b i := by
  simp [coord, Basis.equivFun_symm_apply]

/-- The trace of a dot product is the dot product of the coordinates, the `Z` exponents taken in
the dual basis and the `X` exponents in the primal basis. -/
theorem trace_dotProduct [Fintype ι] (z x : ι → L) :
    Algebra.trace K L (z ⬝ᵥ x) = coord D.dual z ⬝ᵥ coord D.prim x := by
  rw [dotProduct, map_sum, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => D.trace_mul_eq_sum (z j) (x j)

/-! ### The symplectic spaces -/

/-- The map of symplectic spaces induced by a trace-dual pair: the `x` part in coordinates for
`prim`, the `z` part in coordinates for `dual`. -/
noncomputable def sympEquiv : Symp ι L ≃ₗ[K] Symp (ι × κ) K where
  toFun v := Symp.mk (coord D.prim fun j => v (Sum.inl j)) (coord D.dual fun j => v (Sum.inr j))
  invFun w := Symp.mk ((coord D.prim).symm fun a => w (Sum.inl a))
    ((coord D.dual).symm fun a => w (Sum.inr a))
  map_add' v w := by
    rw [Symp.mk_add, ← map_add, ← map_add]
    rfl
  map_smul' c v := by
    rw [RingHom.id_apply, Symp.smul_mk, ← map_smul, ← map_smul]
    rfl
  left_inv v := by
    funext a
    rcases a with j | j
    · change (coord D.prim).symm (coord D.prim fun j => v (Sum.inl j)) j = v (Sum.inl j)
      rw [LinearEquiv.symm_apply_apply]
    · change (coord D.dual).symm (coord D.dual fun j => v (Sum.inr j)) j = v (Sum.inr j)
      rw [LinearEquiv.symm_apply_apply]
  right_inv w := by
    funext a
    rcases a with a | a
    · change coord D.prim ((coord D.prim).symm fun a => w (Sum.inl a)) a = w (Sum.inl a)
      rw [LinearEquiv.apply_symm_apply]
    · change coord D.dual ((coord D.dual).symm fun a => w (Sum.inr a)) a = w (Sum.inr a)
      rw [LinearEquiv.apply_symm_apply]

@[simp] theorem sympEquiv_inl (v : Symp ι L) (j : ι) (i : κ) :
    D.sympEquiv v (Sum.inl (j, i)) = D.prim.repr (v (Sum.inl j)) i :=
  rfl

@[simp] theorem sympEquiv_inr (v : Symp ι L) (j : ι) (i : κ) :
    D.sympEquiv v (Sum.inr (j, i)) = D.dual.repr (v (Sum.inr j)) i :=
  rfl

theorem sympEquiv_mk (a b : ι → L) :
    D.sympEquiv (Symp.mk a b) = Symp.mk (coord D.prim a) (coord D.dual b) :=
  rfl

/-- **The symplectic form after splitting** (Gottesman, eqs. (8.37), (8.39), p. 129): the
`GF(p)` symplectic form of the images is the trace of the `GF(q)` symplectic form. -/
theorem form_sympEquiv [Fintype ι] (v w : Symp ι L) :
    Symp.form (D.sympEquiv v) (D.sympEquiv w) = Algebra.trace K L (Symp.form v w) := by
  have h1 := D.trace_dotProduct (Symp.z v) (Symp.x w)
  have h2 := D.trace_dotProduct (Symp.z w) (Symp.x v)
  rw [Symp.form_apply, Symp.form_apply, map_sub, h1, dotProduct_comm (Symp.x v), h2,
    dotProduct_comm (coord D.dual (Symp.z w))]
  rfl

/-! ### Weights -/

section Weight

variable [Fintype ι] [DecidableEq ι] [DecidableEq K] [DecidableEq L]

omit [DecidableEq κ] [Fintype κ] [Fintype ι] [DecidableEq ι] [DecidableEq K] [DecidableEq L] in
private theorem coord_ne_zero_iff (b : Basis κ K L) (y : L) :
    y ≠ 0 ↔ ∃ i, b.repr y i ≠ 0 := by
  constructor
  · intro hy
    by_contra! h
    exact hy (b.repr.injective (Finsupp.ext fun i => by simp [h i]))
  · rintro ⟨i, hi⟩ rfl
    exact hi (by simp)

/-- The support of the image of `v` projects onto the support of `v`. -/
theorem support_sympEquiv_image_fst (v : Symp ι L) :
    (Symp.support (D.sympEquiv v)).image Prod.fst = Symp.support v := by
  ext j
  simp only [Finset.mem_image, Symp.mem_support, Prod.exists, exists_and_right, exists_eq_right,
    sympEquiv_inl, sympEquiv_inr]
  constructor
  · rintro ⟨i, hi⟩
    rcases hi with hi | hi
    · exact Or.inl ((coord_ne_zero_iff D.prim _).2 ⟨i, hi⟩)
    · exact Or.inr ((coord_ne_zero_iff D.dual _).2 ⟨i, hi⟩)
  · rintro (h | h)
    · obtain ⟨i, hi⟩ := (coord_ne_zero_iff D.prim _).1 h
      exact ⟨i, Or.inl hi⟩
    · obtain ⟨i, hi⟩ := (coord_ne_zero_iff D.dual _).1 h
      exact ⟨i, Or.inr hi⟩

omit [DecidableEq ι] in
/-- **`wt_q ≤ wt_p`** (Gottesman, p. 132): splitting each register into `|κ|` registers does not
decrease the weight. -/
theorem weight_le_weight_sympEquiv (v : Symp ι L) :
    Symp.weight v ≤ Symp.weight (D.sympEquiv v) := by
  classical
  rw [Symp.weight, ← D.support_sympEquiv_image_fst]
  exact Finset.card_image_le

omit [DecidableEq ι] in
/-- **`wt_p ≤ m · wt_q`** (Gottesman, p. 132: "a Pauli which has weight `t` for `GF(q)` might
have weight up to `m t` for `GF(p)`"). -/
theorem weight_sympEquiv_le (v : Symp ι L) :
    Symp.weight (D.sympEquiv v) ≤ Fintype.card κ * Symp.weight v := by
  classical
  rw [Symp.weight, Symp.weight, mul_comm, ← Finset.card_univ (α := κ), ← Finset.card_product]
  refine Finset.card_le_card fun a ha => ?_
  rw [Finset.mem_product]
  refine ⟨?_, Finset.mem_univ _⟩
  rw [← D.support_sympEquiv_image_fst]
  exact Finset.mem_image_of_mem _ ha

omit [DecidableEq L] in
/-- The lower bound is attained: `X^(α_i)` on one register has weight one both as a `GF(q)` and
as a `GF(p)` operator. -/
theorem weight_sympEquiv_mk_single_prim (j : ι) (i : κ) :
    Symp.weight (D.sympEquiv (Symp.mk (Pi.single j (D.prim i)) 0)) = 1 := by
  rw [sympEquiv_mk, map_zero, Symp.weight, Finset.card_eq_one]
  refine ⟨(j, i), Finset.ext fun a => ?_⟩
  obtain ⟨j', i'⟩ := a
  simp only [Symp.mem_support, Symp.mk_inl, Symp.mk_inr, coord_apply, Pi.zero_apply, ne_eq,
    not_true_eq_false, or_false, Finset.mem_singleton, Prod.mk.injEq]
  by_cases hj : j' = j
  · subst hj
    simp only [Pi.single_eq_same, Basis.repr_self, Finsupp.single_apply, true_and]
    by_cases hi : i = i'
    · simp [hi]
    · simp [hi, Ne.symm hi]
  · simp [hj]

omit [DecidableEq L] in
/-- The upper bound is attained: `X^(∑ i α_i)` on one register has `GF(q)` weight one and
`GF(p)` weight `|κ|`. -/
theorem weight_sympEquiv_mk_single_sum (j : ι) :
    Symp.weight (D.sympEquiv (Symp.mk (Pi.single j (∑ i, D.prim i)) 0)) = Fintype.card κ := by
  rw [sympEquiv_mk, map_zero, Symp.weight, ← Finset.card_univ (α := κ)]
  refine Finset.card_bij (fun a _ => a.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
  · rintro ⟨j₁, i₁⟩ h₁ ⟨j₂, i₂⟩ h₂ h
    simp only [Symp.mem_support, Symp.mk_inl, Symp.mk_inr, coord_apply, Pi.zero_apply, ne_eq,
      not_true_eq_false, or_false] at h₁ h₂
    have hj₁ : j₁ = j := by
      by_contra hj
      exact h₁ (by simp [hj])
    have hj₂ : j₂ = j := by
      by_contra hj
      exact h₂ (by simp [hj])
    simp only at h
    rw [hj₁, hj₂, h]
  · intro i _
    refine ⟨(j, i), ?_, rfl⟩
    simp only [Symp.mem_support, Symp.mk_inl, Symp.mk_inr, coord_apply, Pi.single_eq_same,
      Pi.zero_apply, ne_eq, not_true_eq_false, or_false]
    rw [map_sum, Finset.sum_apply' i]
    simp only [Basis.repr_self, Finsupp.single_apply]
    simp

end Weight

/-! ### The Pauli groups -/

section Pauli

variable [Fintype ι] {A : Type*} [AddCommGroup A] {ψ : L →+ A} {φ : K →+ A}

/-- **The dual-basis isomorphism of Pauli groups** (Gottesman, p. 129: "the choice of the dual
bases `{α_i}` and `{β_j}` thus specifies an isomorphism `P_n(q) ≅ P_mn(p)`"). The commutation
map `ψ` of the `GF(q)` group must be the commutation map `φ` of the `GF(p)` group after the
trace; the `X` part is expanded in the basis `prim`, the `Z` part in the basis `dual`, and the
phase is kept. -/
noncomputable def pauliEquiv (h : ∀ a, ψ a = φ (Algebra.trace K L a)) :
    GenPauli ι ψ ≃* GenPauli (ι × κ) φ where
  toFun P := ⟨coord D.prim P.x, coord D.dual P.z, P.phase⟩
  invFun Q := ⟨(coord D.prim).symm Q.x, (coord D.dual).symm Q.z, Q.phase⟩
  left_inv P := by ext1 <;> simp
  right_inv Q := by ext1 <;> simp
  map_mul' P Q := by
    ext1
    · exact map_add _ _ _
    · exact map_add _ _ _
    · simp only [GenPauli.mul_phase, h, D.trace_dotProduct]

variable (h : ∀ a, ψ a = φ (Algebra.trace K L a))

@[simp] theorem pauliEquiv_x (P : GenPauli ι ψ) : (D.pauliEquiv h P).x = coord D.prim P.x :=
  rfl

@[simp] theorem pauliEquiv_z (P : GenPauli ι ψ) : (D.pauliEquiv h P).z = coord D.dual P.z :=
  rfl

@[simp] theorem pauliEquiv_phase (P : GenPauli ι ψ) : (D.pauliEquiv h P).phase = P.phase :=
  rfl

/-- The symplectic vector of the image is the image of the symplectic vector. -/
theorem toSymp_pauliEquiv (P : GenPauli ι ψ) :
    (D.pauliEquiv h P).toSymp = D.sympEquiv P.toSymp :=
  rfl

/-- Phases are kept. -/
@[simp] theorem pauliEquiv_scalar (a : A) :
    D.pauliEquiv h (GenPauli.scalar a : GenPauli ι ψ) = GenPauli.scalar a := by
  ext1 <;> simp

@[simp] theorem pauliEquiv_symm_scalar (a : A) :
    (D.pauliEquiv h).symm (GenPauli.scalar a) = (GenPauli.scalar a : GenPauli ι ψ) := by
  rw [MulEquiv.symm_apply_eq, pauliEquiv_scalar]

variable [DecidableEq ι]

/-- **`X^(α_i)` is `X` on one factor** (Gottesman, eq. (8.35), p. 129): on register `j`, the
`GF(q)` operator `X^(α_i)` is the `GF(p)` operator `X` on the factor `(j, i)`. -/
theorem pauliEquiv_ofX_single (j : ι) (i : κ) :
    D.pauliEquiv h (GenPauli.ofX (Pi.single j (D.prim i))) = GenPauli.X (j, i) := by
  rw [GenPauli.X_def]
  ext1
  · funext a
    obtain ⟨j', i'⟩ := a
    by_cases hj : j' = j
    · subst hj
      by_cases hi : i' = i
      · subst hi; simp
      · simp [hi]
    · simp [hj]
  · funext a; simp
  · rfl

/-- **`Z^(β_i)` is `Z` on one factor** (Gottesman, eq. (8.37), p. 129): on register `j`, the
`GF(q)` operator `Z^(β_i)` is the `GF(p)` operator `Z` on the factor `(j, i)`. -/
theorem pauliEquiv_ofZ_single (j : ι) (i : κ) :
    D.pauliEquiv h (GenPauli.ofZ (Pi.single j (D.dual i))) = GenPauli.Z (j, i) := by
  rw [GenPauli.Z_def]
  ext1
  · funext a; simp
  · funext a
    obtain ⟨j', i'⟩ := a
    by_cases hj : j' = j
    · subst hj
      by_cases hi : i' = i
      · subst hi; simp
      · simp [hi]
    · simp [hj]
  · rfl

variable [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

/-- **The matrices agree** (Gottesman, eqs. (8.34)-(8.37), p. 129): relabelling the basis state
`|γ⟩` of a configuration over `L` by the coordinates of `γ` in the basis `prim`, the matrix of a
Pauli operator over `L` is the matrix of its image over `K`. -/
theorem toMatrix_pauliEquiv (χ : AddChar A ℂ) (P : GenPauli ι ψ) :
    GenPauli.toMatrix χ (D.pauliEquiv h P) =
      (GenPauli.toMatrix χ P).submatrix (coord D.prim).symm (coord D.prim).symm := by
  ext t s
  rw [GenPauli.toMatrix_apply, submatrix_apply, GenPauli.toMatrix_apply, pauliEquiv_x,
    pauliEquiv_phase, pauliEquiv_z, h, D.trace_dotProduct, LinearEquiv.apply_symm_apply]
  congr 1
  apply propext
  rw [← (coord D.prim).symm.injective.eq_iff, map_add, LinearEquiv.symm_apply_apply]

/-- The basis-state form of the agreement: the matrix of the image, applied to the relabelled
state `ψ ∘ coord⁻¹`, is the relabelled image of `ψ`. -/
theorem toMatrix_pauliEquiv_mulVec (χ : AddChar A ℂ) (P : GenPauli ι ψ) (v : (ι → L) → ℂ) :
    GenPauli.toMatrix χ (D.pauliEquiv h P) *ᵥ (v ∘ (coord D.prim).symm) =
      (GenPauli.toMatrix χ P *ᵥ v) ∘ (coord D.prim).symm := by
  rw [toMatrix_pauliEquiv, show ((coord D.prim).symm : (ι × κ → K) → ι → L) =
    ((coord D.prim).symm.toEquiv : (ι × κ → K) → ι → L) from rfl, submatrix_mulVec_equiv]
  congr 2
  funext s
  simp

end Pauli

/-! ### Odd and even characteristic -/

section Instances

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {ι : Type*}
  [Fintype ι]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- Every finite field `GF(p ^ m)` has a trace-dual pair of bases indexed by `Fin m` (Gottesman,
p. 129: "for any basis, there exists a dual basis"), so the isomorphisms below always exist. -/
theorem nonempty_of_finite [Finite F] :
    Nonempty (TraceDualBasis (ZMod p) F (Fin (Module.finrank (ZMod p) F))) :=
  ⟨ofBasis (Module.finBasis _ _)⟩

/-- **`P_n(q) ≅ P_mn(p)`** (Gottesman, p. 129): the Pauli group over `GF(q)` on `ι` registers is
the Pauli group of prime dimension `p` on the `ι × κ` registers. For odd `q` this is the book's
isomorphism; for even `q` see `toQubit`. -/
noncomputable def toQudit (D : TraceDualBasis (ZMod p) F κ) :
    FieldPauli p F ι ≃* QuditPauli p (ι × κ) :=
  D.pauliEquiv fun _ => rfl

theorem toSymp_toQudit (D : TraceDualBasis (ZMod p) F κ) (P : FieldPauli p F ι) :
    (D.toQudit P).toSymp = D.sympEquiv P.toSymp :=
  rfl

@[simp] theorem toQudit_scalar (D : TraceDualBasis (ZMod p) F κ) (a : ZMod p) :
    D.toQudit (GenPauli.scalar a : FieldPauli p F ι) = GenPauli.scalar a :=
  D.pauliEquiv_scalar _ a

@[simp] theorem toQudit_symm_scalar (D : TraceDualBasis (ZMod p) F κ) (a : ZMod p) :
    D.toQudit.symm (GenPauli.scalar a) = (GenPauli.scalar a : FieldPauli p F ι) :=
  D.pauliEquiv_symm_scalar _ a

/-- The basis-state form of `toMatrix_toQudit`. -/
theorem toMatrix_toQudit_mulVec [DecidableEq ι] [Fintype F] [DecidableEq F]
    (D : TraceDualBasis (ZMod p) F κ) (P : FieldPauli p F ι) (v : (ι → F) → ℂ) :
    QuditPauli.toMatrix (D.toQudit P) *ᵥ (v ∘ (coord D.prim).symm) =
      (FieldPauli.toMatrix P *ᵥ v) ∘ (coord D.prim).symm :=
  D.toMatrix_pauliEquiv_mulVec _ _ P v

/-- The matrices of `FieldPauli` and of `QuditPauli` agree under the dual-basis isomorphism. -/
theorem toMatrix_toQudit [DecidableEq ι] [Fintype F] [DecidableEq F]
    (D : TraceDualBasis (ZMod p) F κ) (P : FieldPauli p F ι) :
    QuditPauli.toMatrix (D.toQudit P) =
      (FieldPauli.toMatrix P).submatrix (coord D.prim).symm (coord D.prim).symm :=
  D.toMatrix_pauliEquiv _ _ P

variable {E : Type*} [Field E] [Algebra (ZMod 2) E]

/-- **`P_n(2^m) ≅ P_mn(2)`** for even `q` (Gottesman, p. 129 and the phase `η = i` of
eq. (8.32)): the Pauli group over `GF(2^m)` with phases `i^k` on `ι` registers is the qubit Pauli
group on the `ι × κ` registers. -/
noncomputable def toQubit (D : TraceDualBasis (ZMod 2) E κ) :
    EvenFieldPauli E ι ≃* Pauli (ι × κ) :=
  D.pauliEquiv fun _ => rfl

theorem toSymp_toQubit (D : TraceDualBasis (ZMod 2) E κ) (P : EvenFieldPauli E ι) :
    (D.toQubit P).toSymp = D.sympEquiv P.toSymp :=
  rfl

@[simp] theorem toQubit_symm_scalar (D : TraceDualBasis (ZMod 2) E κ) (a : ZMod 4) :
    D.toQubit.symm (GenPauli.scalar a) = (GenPauli.scalar a : EvenFieldPauli E ι) :=
  D.pauliEquiv_symm_scalar _ a

/-- The matrices of `EvenFieldPauli` and of the qubit Pauli group agree under the dual-basis
isomorphism. -/
theorem toMatrix_toQubit [DecidableEq ι] [Fintype E] [DecidableEq E]
    (D : TraceDualBasis (ZMod 2) E κ) (P : EvenFieldPauli E ι) :
    Pauli.toMatrix (D.toQubit P) =
      (EvenFieldPauli.toMatrix P).submatrix (coord D.prim).symm (coord D.prim).symm :=
  D.toMatrix_pauliEquiv _ _ P

end Instances

end TraceDualBasis

/-! ### Orders of Pauli operators (Section 8.1.3) -/

namespace FieldPauli

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem natCast_smul_eq_zero [Algebra (ZMod p) F] (v : ι → F) : p • v = 0 := by
  have : p • v = ((p : ZMod p) • v) := (Nat.cast_smul_eq_nsmul (ZMod p) p v).symm
  rw [this, ZMod.natCast_self, zero_smul]

/-- **Every Pauli operator over `GF(p ^ m)` has order dividing `p`**, for odd `p` (Gottesman,
Section 8.1.3, p. 130: "all elements of the usual `q = 9` Pauli group have order `3`"; and the
discussion after Theorem 8.6). -/
theorem pow_char_eq_one [Algebra (ZMod p) F] (hp : Odd p) (P : FieldPauli p F ι) : P ^ p = 1 := by
  obtain ⟨c, hc⟩ := Nat.dvd_choose_two_of_odd hp
  ext1
  · rw [GenPauli.pow_x, natCast_smul_eq_zero]; rfl
  · rw [GenPauli.pow_z, natCast_smul_eq_zero]; rfl
  · rw [GenPauli.pow_phase, hc]
    simp [nsmul_eq_mul]

variable [DecidableEq ι] [Algebra (ZMod p) F]

/-- `X` on one register of `GF(p ^ m)` has order exactly `p`. -/
theorem orderOf_X (j : ι) : orderOf (GenPauli.X j : FieldPauli p F ι) = p := by
  have key : ∀ n : ℕ, (GenPauli.X j : FieldPauli p F ι) ^ n = 1 ↔ p ∣ n := by
    intro n
    have hX : (GenPauli.X j : FieldPauli p F ι) ^ n = GenPauli.ofX (n • Pi.single j 1) := by
      ext1
      · simp [GenPauli.X_def]
      · simp [GenPauli.X_def]
      · simp [GenPauli.pow_phase, GenPauli.X_def]
    rw [hX, ← GenPauli.ofX_zero, GenPauli.ofX, GenPauli.ofX, GenPauli.mk.injEq]
    simp only [and_true]
    constructor
    · intro h
      have h1 := congrFun h j
      simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, Pi.zero_apply] at h1
      rw [← map_natCast (algebraMap (ZMod p) F),
        map_eq_zero_iff (algebraMap (ZMod p) F) (algebraMap (ZMod p) F).injective,
        CharP.cast_eq_zero_iff (ZMod p) p] at h1
      exact h1
    · rintro ⟨c, rfl⟩
      rw [mul_nsmul', natCast_smul_eq_zero]
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((key p).2 dvd_rfl))
    ((key _).1 (pow_orderOf_eq_one _))

end FieldPauli

namespace QuditPauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`X` has order `d` in the Heisenberg-Weyl group of dimension `d`** (Gottesman, eqs.
(8.43)-(8.45), p. 130). -/
theorem orderOf_X (d : ℕ) (j : ι) : orderOf (GenPauli.X j : QuditPauli d ι) = d := by
  have key : ∀ n : ℕ, (GenPauli.X j : QuditPauli d ι) ^ n = 1 ↔ d ∣ n := by
    intro n
    have hX : (GenPauli.X j : QuditPauli d ι) ^ n = GenPauli.ofX (n • Pi.single j 1) := by
      ext1
      · simp [GenPauli.X_def]
      · simp [GenPauli.X_def]
      · simp [GenPauli.pow_phase, GenPauli.X_def]
    rw [hX, ← GenPauli.ofX_zero, GenPauli.ofX, GenPauli.ofX, GenPauli.mk.injEq]
    simp only [and_true]
    constructor
    · intro h
      have h1 := congrFun h j
      simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, Pi.zero_apply] at h1
      exact (ZMod.natCast_eq_zero_iff n d).1 h1
    · rintro ⟨c, rfl⟩
      funext i
      simp [Pi.single_apply, nsmul_eq_mul]
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((key d).2 dvd_rfl))
    ((key _).1 (pow_orderOf_eq_one _))

end QuditPauli

/-- **The `q = 9` Heisenberg-Weyl group** (Gottesman, Section 8.1.3, p. 130): "in the `q = 9`
Heisenberg-Weyl group, `X` has order `9`". -/
theorem orderOf_X_heisenbergWeyl_nine {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    orderOf (GenPauli.X j : QuditPauli 9 ι) = 9 :=
  QuditPauli.orderOf_X 9 j

/-- **The `q = 9` Galois Pauli group** (Gottesman, Section 8.1.3, p. 130): "all elements of the
usual `q = 9` Pauli group have order `3`" (that is, order dividing `3`); here `GF(9)` is
`GaloisField 3 2`, which has `9` elements (`GaloisField.card`). -/
theorem pow_three_eq_one_galoisField_nine {ι : Type*} [Fintype ι]
    (P : FieldPauli 3 (GaloisField 3 2) ι) : P ^ 3 = 1 :=
  FieldPauli.pow_char_eq_one (by decide) P
