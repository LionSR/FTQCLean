/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.TensorCodes.ProductCode
import FTQCLean.Stabilizer.ProductCodes.Homological

/-!
# CSS codes as chain complexes over `F2`, and the product complex

A two-dimensional chain complex over `F2` is a pair of binary matrices
`∂₂ : F2^{ι₂} → F2^{ι₁}` and `∂₁ : F2^{ι₁} → F2^{ι₀}` with `∂₁ ∂₂ = 0`. Its first homology is
`H₁ = ker ∂₁ / im ∂₂`, and its first cohomology `H¹ = ker ∂₂ᵀ / im ∂₁ᵀ` is the first homology of
the dual complex with boundary maps `∂₁ᵀ`, `∂₂ᵀ`. The CSS code of the complex has `X`-checks
`HX = ∂₁` and `Z`-checks `HZ = ∂₂ᵀ`; conversely every CSS code comes from a complex. The first
homology is the space of logical `Z` operators modulo `Z`-stabilizers, the first cohomology is
the space of logical `X` operators modulo `X`-stabilizers, and both have dimension the number
of logical qubits.

The product of two one-dimensional complexes `∂_A : A₁ → A₀` and `∂_B : B₁ → B₀` is the complex
`A₁ ⊗ B₁ → (A₁ ⊗ B₀) ⊕ (A₀ ⊗ B₁) → A₀ ⊗ B₀` with `∂₂ = [I ⊗ ∂_B; ∂_A ⊗ I]` and
`∂₁ = [∂_A ⊗ I, I ⊗ ∂_B]`. Its CSS code is the hypergraph product code, and its first homology
and cohomology are computed by the Künneth formula of Theorem 6.6, as linear isomorphisms.

A one-dimensional complex `0 → A₁ → A₀ → 0` is just a matrix `H`; its homology is
`H₁ = ker H`, the classical code, and `H₀ = A₀ / im H ≅ ker Hᵀ`, the transpose code
(`cokerEquivOfCheckTranspose`). The notes define complexes of every geometric dimension `d`
(Definition 6.1); only the dimensions `d = 1` and `d = 2` used for codes are formalized.

Source: R. Trivedi, NAT3045 (Summer 2026), Part 2, §6.1 (Definitions 6.1–6.4 and the remarks
between them) and §6.2 (Definition 6.5, the remarks after it, and Theorem 6.6).

## Main definitions

* `F2Complex`: a two-dimensional chain complex over `F2` (Definition 6.1, `d = 2`).
* `F2Complex.cycles`, `F2Complex.boundaries`, `F2Complex.Homology`: `ker ∂₁`, `im ∂₂`, and
  `H₁ = ker ∂₁ / im ∂₂` (Definition 6.2).
* `F2Complex.dual`, `F2Complex.Cohomology`: the co-chain complex and `H¹ = ker ∂₂ᵀ / im ∂₁ᵀ`
  (Definitions 6.3 and 6.4).
* `F2Complex.toCSS`, `F2Complex.ofCheck`, `F2Complex.ofCSS`: the CSS code of a complex and the
  complex of a CSS code.
* `CSSCode.LogicalZ`, `CSSCode.LogicalX`: logical `Z` (resp. `X`) operators modulo stabilizers.
* `F2Complex.product`: the total product complex of two one-dimensional complexes
  (Definition 6.5).

## Main statements

* `F2Complex.homologyEquivLogicalZ`, `F2Complex.cohomologyEquivLogicalX`: `H₁ ≅` logical `Z`
  and `H¹ ≅` logical `X`.
* `F2Complex.finrank_homology`, `F2Complex.finrank_cohomology`: `dim H₁ = dim H¹ = k`.
* `F2Complex.toCSS_product`: the CSS code of the product complex is the hypergraph product.
* `F2Complex.homologyProductEquiv`, `F2Complex.cohomologyProductEquiv`: Theorem 6.6,
  `H₁(C) ≅ (ker ∂_A ⊗ H₀^B) ⊕ (H₀^A ⊗ ker ∂_B)` and
  `H¹(C) ≅ (H₁^A ⊗ ker ∂_Bᵀ) ⊕ (ker ∂_Aᵀ ⊗ H₁^B)` for complements `H₀^X` of `im ∂_X` and `H₁^X`
  of `im ∂_Xᵀ`.
* `BasedComplex.toF2Complex`, `BasedComplex.homologyEquivLogicalZ`,
  `BasedComplex.betti_succ_eq_finrank_homology`: the bridge to the based complexes of
  `FTQCLean.Stabilizer.ProductCodes.Homological`. Three consecutive degrees of a
  `BasedComplex` form an `F2Complex` with the same CSS code, and its Betti numbers are the
  dimensions of the homology quotients of this file.

`BasedComplex` is the library's chain complex of any length (Betti numbers, tensor products,
the Künneth formula for Betti numbers). This file keeps the homology as a quotient space and the
Künneth formula as a linear isomorphism, which
`FTQCLean.Stabilizer.ProductCodes.Homological` does not have, for the two-step complexes
of Trivedi's notes; the bridge section connects the two.
-/

open Matrix Module TensorProduct
open scoped Kronecker

/-- A two-dimensional chain complex `0 → F2^{ι₂} → F2^{ι₁} → F2^{ι₀} → 0` over `F2`: boundary
matrices `∂₂` and `∂₁` with `∂₁ ∂₂ = 0` (Trivedi, NAT3045 (2026), Part 2, Definition 6.1, geometric
dimension `d = 2`). -/
structure F2Complex (ι₂ ι₁ ι₀ : Type*) [Fintype ι₁] where
  /-- The boundary map `∂₂ : F2^{ι₂} → F2^{ι₁}`. -/
  d₂ : Matrix ι₁ ι₂ F2
  /-- The boundary map `∂₁ : F2^{ι₁} → F2^{ι₀}`. -/
  d₁ : Matrix ι₀ ι₁ F2
  /-- The boundary of a boundary vanishes: `∂₁ ∂₂ = 0`. -/
  d₁_mul_d₂ : d₁ * d₂ = 0

/-! ### Logical operators of a CSS code -/

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- The logical `Z` operators modulo `Z`-stabilizers: the vectors `z ∈ C_Xᗮ` (the `Z`-type
operators commuting with every `X`-stabilizer) modulo `C_Z` (Trivedi, NAT3045 (2026), Part 2,
remark after Definition 6.2). -/
abbrev LogicalZ (C : CSSCode ι) : Type _ :=
  C.C_X.dual ⧸ C.C_Z.comap C.C_X.dual.subtype

/-- The logical `X` operators modulo `X`-stabilizers: the vectors `x ∈ C_Zᗮ` modulo `C_X`
(Trivedi, NAT3045 (2026), Part 2, remark after Definition 6.4). -/
abbrev LogicalX (C : CSSCode ι) : Type _ :=
  C.C_Z.dual ⧸ C.C_X.comap C.C_Z.dual.subtype

/-- The space of logical `Z` operators modulo stabilizers has dimension the number of logical
qubits (Trivedi, NAT3045 (2026), Part 2, remark after Definition 6.2). -/
theorem finrank_logicalZ (C : CSSCode ι) :
    finrank F2 C.LogicalZ = C.toStabCode.numLogical := by
  have h1 := Submodule.finrank_quotient_add_finrank (C.C_Z.comap C.C_X.dual.subtype)
  rw [(Submodule.comapSubtypeEquivOfLe C.C_Z_le_C_X_dual).finrank_eq] at h1
  have h2 := LinearCode.finrank_dual_add_finrank C.C_X
  have h3 := C.numLogical_toStabCode_add
  unfold LogicalZ
  omega

/-- The space of logical `X` operators modulo stabilizers has dimension the number of logical
qubits (Trivedi, NAT3045 (2026), Part 2, remark after Definition 6.4). -/
theorem finrank_logicalX (C : CSSCode ι) :
    finrank F2 C.LogicalX = C.toStabCode.numLogical := by
  rw [← C.numLogical_dual]
  exact C.dual.finrank_logicalZ

end CSSCode

/-- Two subquotients `P / N` and `P' / N'` with `N = N'` and `P = P'` are isomorphic. -/
private def subquotEquivOfEq {M : Type*} [AddCommGroup M] [Module F2 M]
    {N N' P P' : Submodule F2 M} (hN : N = N') (hP : P = P') :
    (P ⧸ N.comap P.subtype) ≃ₗ[F2] (P' ⧸ N'.comap P'.subtype) := by
  subst hN; subst hP; exact LinearEquiv.refl _ _

/-! ### One-dimensional complexes -/

/-- For a one-dimensional complex `0 → F2^ι → F2^κ → 0` with boundary map `H`, the zeroth homology
`F2^κ / im H` is isomorphic to the transpose code `ker Hᵀ` (Trivedi, NAT3045 (2026), Part 2,
remark after Definition 6.2). -/
noncomputable def cokerEquivOfCheckTranspose {κ ι : Type*} [Fintype κ] [Fintype ι]
    (H : Matrix κ ι F2) :
    ((κ → F2) ⧸ LinearMap.range H.mulVecLin) ≃ₗ[F2] LinearCode.ofCheck Hᵀ :=
  LinearEquiv.ofFinrankEq _ _ (by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range H.mulVecLin)
    have h2 := LinearCode.finrank_ofCheck_add_rank Hᵀ
    rw [Matrix.rank_transpose] at h2
    rw [Module.finrank_fintype_fun_eq_card] at h1
    rw [Matrix.finrank_range_mulVecLin] at h1
    omega)

namespace F2Complex

variable {ι₂ ι₁ ι₀ : Type*} [Fintype ι₂] [Fintype ι₁] [Fintype ι₀] (C : F2Complex ι₂ ι₁ ι₀)

/-! ### Homology and cohomology -/

/-- The cycles `ker ∂₁` of a complex (Trivedi, NAT3045 (2026), Part 2, Definition 6.2). -/
def cycles : Submodule F2 (ι₁ → F2) :=
  LinearMap.ker C.d₁.mulVecLin

/-- The boundaries `im ∂₂` of a complex (Trivedi, NAT3045 (2026), Part 2, Definition 6.2). -/
def boundaries : Submodule F2 (ι₁ → F2) :=
  LinearMap.range C.d₂.mulVecLin

omit [Fintype ι₂] [Fintype ι₀] in
theorem mem_cycles {x : ι₁ → F2} : x ∈ C.cycles ↔ C.d₁ *ᵥ x = 0 :=
  LinearMap.mem_ker

omit [Fintype ι₀] in
theorem mem_boundaries {x : ι₁ → F2} : x ∈ C.boundaries ↔ ∃ w, C.d₂ *ᵥ w = x :=
  LinearMap.mem_range

omit [Fintype ι₀] in
/-- Every boundary is a cycle, `im ∂₂ ⊆ ker ∂₁` (Trivedi, NAT3045 (2026), Part 2, remark before
Definition 6.2). -/
theorem boundaries_le_cycles : C.boundaries ≤ C.cycles := by
  rintro _ ⟨w, rfl⟩
  rw [mem_cycles, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, C.d₁_mul_d₂, Matrix.zero_mulVec]

/-- The first homology `H₁ = ker ∂₁ / im ∂₂` (Trivedi, NAT3045 (2026), Part 2, Definition 6.2). -/
abbrev Homology : Type _ :=
  C.cycles ⧸ C.boundaries.comap C.cycles.subtype

/-- The co-chain complex `F2^{ι₀} → F2^{ι₁} → F2^{ι₂}` with coboundary maps `∂¹ = ∂₁ᵀ` and
`∂² = ∂₂ᵀ`, written as a chain complex (Trivedi, NAT3045 (2026), Part 2, Definition 6.3). -/
def dual : F2Complex ι₀ ι₁ ι₂ where
  d₂ := C.d₁ᵀ
  d₁ := C.d₂ᵀ
  d₁_mul_d₂ := by rw [← Matrix.transpose_mul, C.d₁_mul_d₂, Matrix.transpose_zero]

omit [Fintype ι₂] [Fintype ι₀] in
@[simp] theorem dual_d₂ : C.dual.d₂ = C.d₁ᵀ := rfl

omit [Fintype ι₂] [Fintype ι₀] in
@[simp] theorem dual_d₁ : C.dual.d₁ = C.d₂ᵀ := rfl

omit [Fintype ι₂] [Fintype ι₀] in
@[simp] theorem dual_dual : C.dual.dual = C := rfl

/-- The first cohomology `H¹ = ker ∂² / im ∂¹ = ker ∂₂ᵀ / im ∂₁ᵀ`, the first homology of the
co-chain complex (Trivedi, NAT3045 (2026), Part 2, Definition 6.4). -/
abbrev Cohomology : Type _ :=
  C.dual.Homology

omit [Fintype ι₀] in
/-- `dim H₁ = dim ker ∂₁ − dim im ∂₂`. -/
theorem finrank_homology_add : finrank F2 C.Homology + finrank F2 C.boundaries =
    finrank F2 C.cycles := by
  have h := Submodule.finrank_quotient_add_finrank (C.boundaries.comap C.cycles.subtype)
  rwa [(Submodule.comapSubtypeEquivOfLe C.boundaries_le_cycles).finrank_eq] at h

/-! ### The CSS code of a complex -/

/-- The CSS code of a complex: `X`-checks `HX = ∂₁` and `Z`-checks `HZ = ∂₂ᵀ`; the condition
`∂₁ ∂₂ = 0` is the CSS condition `HX HZᵀ = 0` (Trivedi, NAT3045 (2026), Part 2, remark after
Definition 6.1). -/
def toCSS : CSSCode ι₁ :=
  CSSCode.ofCheck C.d₁ C.d₂ᵀ (by rw [Matrix.transpose_transpose]; exact C.d₁_mul_d₂)

@[simp] theorem toCSS_C_X : C.toCSS.C_X = LinearCode.ofGenerator C.d₁ := rfl

@[simp] theorem toCSS_C_Z : C.toCSS.C_Z = LinearCode.ofGenerator C.d₂ᵀ := rfl

/-- The CSS code of the co-chain complex is the CSS code with the roles of `X` and `Z`
exchanged. -/
theorem toCSS_dual : C.dual.toCSS = C.toCSS.dual := rfl

/-- The complex `0 → F2^{ρZ} → F2^ι → F2^{ρX} → 0` of a CSS code with check matrices `HX`, `HZ`:
`∂₁ = HX` and `∂₂ = HZᵀ` (Trivedi, NAT3045 (2026), Part 2, remark after Definition 6.1). -/
def ofCheck {ρX ρZ ι : Type*} [Fintype ι] (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (h : HX * HZᵀ = 0) : F2Complex ρZ ι ρX where
  d₂ := HZᵀ
  d₁ := HX
  d₁_mul_d₂ := h

/-- The CSS code of the complex of check matrices `HX`, `HZ` is the CSS code they define. -/
theorem toCSS_ofCheck {ρX ρZ ι : Type*} [Fintype ρX] [Fintype ρZ] [Fintype ι]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (h : HX * HZᵀ = 0) :
    (ofCheck HX HZ h).toCSS = CSSCode.ofCheck HX HZ h :=
  rfl

/-- The complex of a CSS code `D`, with the vectors of `D.C_X` as the rows of `∂₁` and the vectors
of `D.C_Z` as the columns of `∂₂` (Trivedi, NAT3045 (2026), Part 2, remark after
Definition 6.1). -/
def ofCSS {ι : Type*} [Fintype ι] (D : CSSCode ι) : F2Complex D.C_Z ι D.C_X :=
  ofCheck (Matrix.of fun x : D.C_X ↦ (x : ι → F2)) (Matrix.of fun z : D.C_Z ↦ (z : ι → F2))
    (by
      ext x z
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
      exact D.dotProduct_eq_zero x.property z.property)

/-- Every CSS code is the CSS code of a complex (Trivedi, NAT3045 (2026), Part 2, remark after
Definition 6.1). -/
theorem toCSS_ofCSS {ι : Type*} [Fintype ι] (D : CSSCode ι) [Fintype D.C_X] [Fintype D.C_Z] :
    (ofCSS D).toCSS = D := by
  have key : ∀ P : Submodule F2 (ι → F2),
      LinearCode.ofGenerator (Matrix.of fun x : P ↦ (x : ι → F2)) = P := fun P ↦ by
    rw [LinearCode.ofGenerator]
    change Submodule.span F2 (Set.range ((↑) : P → ι → F2)) = P
    rw [Subtype.range_coe]
    exact Submodule.span_eq P
  exact CSSCode.ext (key D.C_X) (key D.C_Z)

/-- The cycles of a complex are the `Z`-type vectors commuting with the `X`-stabilizers. -/
theorem cycles_eq : C.cycles = C.toCSS.C_X.dual :=
  (LinearCode.dual_ofGenerator C.d₁).symm

/-- The boundaries of a complex are the `Z`-stabilizer vectors. -/
theorem boundaries_eq : C.boundaries = C.toCSS.C_Z := by
  rw [boundaries, Matrix.range_mulVecLin, toCSS_C_Z, LinearCode.ofGenerator,
    Matrix.row_transpose]

/-- A `Z`-type Pauli operator is a logical operator (lies in the normalizer) exactly when its
vector is a cycle (Trivedi, NAT3045 (2026), Part 2, remark after Definition 6.2). -/
theorem ofZ_mem_normalizer_iff {z : ι₁ → F2} :
    (Pauli.ofZ z : Pauli ι₁) ∈ C.toCSS.toStabCode.normalizer ↔ z ∈ C.cycles := by
  rw [CSSCode.ofZ_mem_normalizer_toStabCode_iff, cycles_eq]

/-- A `Z`-type Pauli operator is a stabilizer exactly when its vector is a boundary
(Trivedi, NAT3045 (2026), Part 2, remark after Definition 6.2). -/
theorem ofZ_mem_toStabCode_iff {z : ι₁ → F2} :
    (Pauli.ofZ z : Pauli ι₁) ∈ C.toCSS.toStabCode ↔ z ∈ C.boundaries := by
  rw [CSSCode.ofZ_mem_toStabCode_iff, boundaries_eq]

/-- An `X`-type Pauli operator is a logical operator exactly when its vector is a cocycle,
`x ∈ ker ∂₂ᵀ` (Trivedi, NAT3045 (2026), Part 2, remark after Definition 6.4). -/
theorem ofX_mem_normalizer_iff {x : ι₁ → F2} :
    (Pauli.ofX x : Pauli ι₁) ∈ C.toCSS.toStabCode.normalizer ↔ x ∈ C.dual.cycles := by
  rw [CSSCode.ofX_mem_normalizer_toStabCode_iff, C.dual.cycles_eq, toCSS_dual]
  rfl

/-- An `X`-type Pauli operator is a stabilizer exactly when its vector is a coboundary,
`x ∈ im ∂₁ᵀ` (Trivedi, NAT3045 (2026), Part 2, remark after Definition 6.4). -/
theorem ofX_mem_toStabCode_iff {x : ι₁ → F2} :
    (Pauli.ofX x : Pauli ι₁) ∈ C.toCSS.toStabCode ↔ x ∈ C.dual.boundaries := by
  rw [CSSCode.ofX_mem_toStabCode_iff, C.dual.boundaries_eq, toCSS_dual]
  rfl

/-- The first homology is the space of logical `Z` operators modulo `Z`-stabilizers,
`H₁ = ker ∂₁ / im ∂₂ ≅ Logical Z` (Trivedi, NAT3045 (2026), Part 2, remark after
Definition 6.2). -/
def homologyEquivLogicalZ : C.Homology ≃ₗ[F2] C.toCSS.LogicalZ :=
  subquotEquivOfEq C.boundaries_eq C.cycles_eq

/-- The first cohomology is the space of logical `X` operators modulo `X`-stabilizers
(Trivedi, NAT3045 (2026), Part 2, remark after Definition 6.4). -/
def cohomologyEquivLogicalX : C.Cohomology ≃ₗ[F2] C.toCSS.LogicalX :=
  C.dual.homologyEquivLogicalZ

/-- `dim H₁` is the number of logical qubits of the CSS code of the complex
(Trivedi, NAT3045 (2026), Part 2, remark after Definition 6.2). -/
theorem finrank_homology : finrank F2 C.Homology = C.toCSS.toStabCode.numLogical := by
  rw [C.homologyEquivLogicalZ.finrank_eq, CSSCode.finrank_logicalZ]

/-- `dim H¹` is the number of logical qubits of the CSS code of the complex
(Trivedi, NAT3045 (2026), Part 2, remark after Definition 6.4). -/
theorem finrank_cohomology : finrank F2 C.Cohomology = C.toCSS.toStabCode.numLogical := by
  rw [C.cohomologyEquivLogicalX.finrank_eq, CSSCode.finrank_logicalX]

/-- A linear map into the cycles that meets the boundaries only in `0`, from a space of the
dimension of `H₁`, induces an isomorphism onto `H₁`. -/
noncomputable def homologyEquivOfMap {M : Type*} [AddCommGroup M] [Module F2 M]
    [FiniteDimensional F2 M] (Φ : M →ₗ[F2] ι₁ → F2) (hcyc : ∀ m, Φ m ∈ C.cycles)
    (hbd : ∀ m, Φ m ∈ C.boundaries → m = 0) (hdim : finrank F2 M = finrank F2 C.Homology) :
    M ≃ₗ[F2] C.Homology :=
  LinearMap.linearEquivOfInjective
    ((C.boundaries.comap C.cycles.subtype).mkQ ∘ₗ Φ.codRestrict C.cycles hcyc)
    (by
      refine (injective_iff_map_eq_zero _).2 fun m hm ↦ hbd m ?_
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap] at hm
      exact hm)
    hdim

omit [Fintype ι₀] in
@[simp] theorem homologyEquivOfMap_apply {M : Type*} [AddCommGroup M] [Module F2 M]
    [FiniteDimensional F2 M] (Φ : M →ₗ[F2] ι₁ → F2) (hcyc : ∀ m, Φ m ∈ C.cycles)
    (hbd : ∀ m, Φ m ∈ C.boundaries → m = 0) (hdim : finrank F2 M = finrank F2 C.Homology)
    (m : M) :
    C.homologyEquivOfMap Φ hcyc hbd hdim m = Submodule.Quotient.mk ⟨Φ m, hcyc m⟩ :=
  rfl

end F2Complex

/-! ### The product complex and the hypergraph product -/

namespace F2Complex

variable {a₀ a₁ b₀ b₁ : Type*} [Fintype a₀] [Fintype a₁] [Fintype b₀] [Fintype b₁]
  [DecidableEq a₀] [DecidableEq a₁] [DecidableEq b₀] [DecidableEq b₁]

/-- The total product of the one-dimensional complexes `∂_A = HA : F2^{a₁} → F2^{a₀}` and
`∂_B = HB : F2^{b₁} → F2^{b₀}`: the complex
`A₁ ⊗ B₁ → (A₁ ⊗ B₀) ⊕ (A₀ ⊗ B₁) → A₀ ⊗ B₀` with `∂₂ = [I ⊗ ∂_B; ∂_A ⊗ I]` and
`∂₁ = [∂_A ⊗ I, I ⊗ ∂_B]` (Trivedi, NAT3045 (2026), Part 2, Definition 6.5, equations (6.1) and
(6.2); `∂₁ ∂₂ = 0` is the remark after it). -/
def product (HA : Matrix a₀ a₁ F2) (HB : Matrix b₀ b₁ F2) :
    F2Complex (a₁ × b₁) ((a₁ × b₀) ⊕ (a₀ × b₁)) (a₀ × b₀) where
  d₂ := Matrix.fromRows ((1 : Matrix a₁ a₁ F2) ⊗ₖ HB) (HA ⊗ₖ (1 : Matrix b₁ b₁ F2))
  d₁ := Matrix.fromCols (HA ⊗ₖ (1 : Matrix b₀ b₀ F2)) ((1 : Matrix a₀ a₀ F2) ⊗ₖ HB)
  d₁_mul_d₂ := by
    rw [Matrix.fromCols_mul_fromRows, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    ext i j
    exact F2.add_self _

omit [DecidableEq a₀] [DecidableEq a₁] [DecidableEq b₀] [DecidableEq b₁] in
/-- The product complex has `|A₁| |B₀| + |A₀| |B₁|` qubits, `n = n_A l_B + l_A n_B`
(Trivedi, NAT3045 (2026), Part 2, remarks after Definition 6.5). -/
theorem card_qubits_product :
    Fintype.card ((a₁ × b₀) ⊕ (a₀ × b₁)) =
      Fintype.card a₁ * Fintype.card b₀ + Fintype.card a₀ * Fintype.card b₁ := by
  simp

/-- The `X`-check matrix of the product of `H₁` and `H₂ᵀ` is the hypergraph-product matrix
`hgpHX H₁ H₂`. -/
theorem product_d₁_eq {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    (product H₁ H₂ᵀ).d₁ = hgpHX H₁ H₂ := by
  ext ⟨i₁, j₂⟩ (⟨j₁, j₂'⟩ | ⟨i₁', i₂⟩) <;> simp [product, Matrix.one_apply]

/-- The `Z`-check matrix of the product of `H₁` and `H₂ᵀ` is the hypergraph-product matrix
`hgpHZ H₁ H₂`. -/
theorem product_d₂_transpose_eq {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂]
    [Fintype n₂] [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    (product H₁ H₂ᵀ).d₂ᵀ = hgpHZ H₁ H₂ := by
  ext ⟨j₁, i₂⟩ (⟨j₁', j₂⟩ | ⟨i₁, i₂'⟩) <;> simp [product, Matrix.one_apply, eq_comm]

/-- The CSS code of the product of the complexes `H₁` and `H₂ᵀ` is the hypergraph product code
`CSSCode.hgp H₁ H₂` (Trivedi, NAT3045 (2026), Part 2, remark after Definition 6.5). The notes
take the complexes `∂_A = H_A`, `∂_B = H_B` with `n_A l_B + l_A n_B` qubits; the library's
`CSSCode.hgp`, like NAT7038 Lemma 2.2, has `n₁ n₂ + r₁ r₂` qubits and is the product of `H₁` and
`H₂ᵀ`. -/
theorem toCSS_product {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    (product H₁ H₂ᵀ).toCSS = CSSCode.hgp H₁ H₂ := by
  refine CSSCode.ext ?_ ?_
  · rw [toCSS_C_X, product_d₁_eq]; rfl
  · rw [toCSS_C_Z, product_d₂_transpose_eq]; rfl

/-- The hypergraph product code of `H_A` and `H_B` in the convention of the notes encodes
`k_A k_Bᵀ + k_Aᵀ k_B` logical qubits, where `kᵀ` is the dimension of the transpose code
(Trivedi, NAT3045 (2026), Part 2, consequence of Theorem 6.6).

**Local fix (Part 2, Theorem 6.7):** the notes print `k_A k_B + k_Aᵀ k_Bᵀ`; recorded in
`docs/paper-gaps/trivedi_hgp_logical_count.tex`. -/
theorem numLogical_toCSS_product (HA : Matrix a₀ a₁ F2) (HB : Matrix b₀ b₁ F2) :
    (product HA HB).toCSS.toStabCode.numLogical =
      finrank F2 (LinearCode.ofCheck HA) * finrank F2 (LinearCode.ofCheck HBᵀ) +
        finrank F2 (LinearCode.ofCheck HAᵀ) * finrank F2 (LinearCode.ofCheck HB) := by
  rw [show product HA HB = product HA HBᵀᵀ from rfl, toCSS_product, CSSCode.numLogical_hgp]
  rfl

/-- A complement of `im H` in `F2^κ` has dimension `dim ker Hᵀ`. -/
private theorem finrank_compl_range {κ ι : Type*} [Fintype κ] [Fintype ι] (H : Matrix κ ι F2)
    {Q : Submodule F2 (κ → F2)} (hQ : IsCompl Q (LinearMap.range H.mulVecLin)) :
    finrank F2 Q = finrank F2 (LinearCode.ofCheck Hᵀ) := by
  have h1 := Submodule.finrank_add_eq_of_isCompl hQ
  have h2 := LinearCode.finrank_ofCheck_add_rank Hᵀ
  rw [Matrix.rank_transpose] at h2
  rw [Module.finrank_fintype_fun_eq_card] at h1
  rw [Matrix.finrank_range_mulVecLin] at h1
  omega

/-- The map `(ker ∂_A ⊗ H₀^B) × (H₀^A ⊗ ker ∂_B) → C₁` of Theorem 6.6. -/
noncomputable def kunnethMap (HA : Matrix a₀ a₁ F2) (HB : Matrix b₀ b₁ F2)
    (QA : Submodule F2 (a₀ → F2)) (QB : Submodule F2 (b₀ → F2)) :
    (LinearCode.ofCheck HA ⊗[F2] QB) × (QA ⊗[F2] LinearCode.ofCheck HB) →ₗ[F2]
      ((a₁ × b₀) ⊕ (a₀ × b₁) → F2) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ F2 F2).symm.toLinearMap ∘ₗ
    LinearMap.prodMap (tensorEmb ∘ₗ mapIncl (LinearCode.ofCheck HA) QB)
      (tensorEmb ∘ₗ mapIncl QA (LinearCode.ofCheck HB))

omit [Fintype a₀] [Fintype b₀] [DecidableEq a₀] [DecidableEq a₁] [DecidableEq b₀]
  [DecidableEq b₁] in
theorem kunnethMap_apply (HA : Matrix a₀ a₁ F2) (HB : Matrix b₀ b₁ F2)
    (QA : Submodule F2 (a₀ → F2)) (QB : Submodule F2 (b₀ → F2))
    (m : (LinearCode.ofCheck HA ⊗[F2] QB) × (QA ⊗[F2] LinearCode.ofCheck HB)) :
    kunnethMap HA HB QA QB m = Sum.elim (tensorEmb (mapIncl (LinearCode.ofCheck HA) QB m.1))
      (tensorEmb (mapIncl QA (LinearCode.ofCheck HB) m.2)) :=
  rfl

/-- The image of the Künneth map consists of cycles. -/
theorem kunnethMap_mem_cycles (HA : Matrix a₀ a₁ F2) (HB : Matrix b₀ b₁ F2)
    (QA : Submodule F2 (a₀ → F2)) (QB : Submodule F2 (b₀ → F2))
    (m : (LinearCode.ofCheck HA ⊗[F2] QB) × (QA ⊗[F2] LinearCode.ofCheck HB)) :
    kunnethMap HA HB QA QB m ∈ (product HA HB).cycles := by
  obtain ⟨s, t⟩ := m
  rw [mem_cycles, kunnethMap_apply]
  funext ⟨α, β⟩
  have hU := LinearCode.mem_ofCheck.1 (tensorEmb_mapIncl_col_mem (LinearCode.ofCheck HA) QB s β)
  have hV := LinearCode.mem_ofCheck.1 (tensorEmb_mapIncl_row_mem QA (LinearCode.ofCheck HB) t α)
  simp only [product, Matrix.fromCols_mulVec, Pi.add_apply, Pi.zero_apply, Sum.elim_comp_inl,
    Sum.elim_comp_inr, _root_.kronecker_one_mulVec_apply, one_kronecker_mulVec_apply]
  rw [hU, hV, Pi.zero_apply, Pi.zero_apply, add_zero]

/-- The image of the Künneth map meets the boundaries only in `0`. -/
theorem kunnethMap_eq_zero_of_mem_boundaries (HA : Matrix a₀ a₁ F2) (HB : Matrix b₀ b₁ F2)
    {QA : Submodule F2 (a₀ → F2)} {QB : Submodule F2 (b₀ → F2)}
    (hA : IsCompl QA (LinearMap.range HA.mulVecLin))
    (hB : IsCompl QB (LinearMap.range HB.mulVecLin))
    (m : (LinearCode.ofCheck HA ⊗[F2] QB) × (QA ⊗[F2] LinearCode.ofCheck HB))
    (hm : kunnethMap HA HB QA QB m ∈ (product HA HB).boundaries) : m = 0 := by
  obtain ⟨s, t⟩ := m
  obtain ⟨w, hw⟩ := (mem_boundaries _).1 hm
  rw [kunnethMap_apply] at hw
  simp only [product, Matrix.fromRows_mulVec] at hw
  have hU : tensorEmb (mapIncl (LinearCode.ofCheck HA) QB s) = 0 := by
    funext ⟨i, β⟩
    have hrow := tensorEmb_mapIncl_row_mem (LinearCode.ofCheck HA) QB s i
    have hrange : (fun j ↦ tensorEmb (mapIncl (LinearCode.ofCheck HA) QB s) (i, j)) ∈
        LinearMap.range HB.mulVecLin := by
      refine ⟨fun j ↦ w (i, j), funext fun j ↦ ?_⟩
      have := congrFun hw (Sum.inl (i, j))
      simp only [Sum.elim_inl] at this
      rw [Matrix.mulVecLin_apply, ← one_kronecker_mulVec_apply, this]
    exact congrFun (Submodule.disjoint_def.1 hB.disjoint _ hrow hrange) β
  have hV : tensorEmb (mapIncl QA (LinearCode.ofCheck HB) t) = 0 := by
    funext ⟨α, j⟩
    have hcol := tensorEmb_mapIncl_col_mem QA (LinearCode.ofCheck HB) t j
    have hrange : (fun i ↦ tensorEmb (mapIncl QA (LinearCode.ofCheck HB) t) (i, j)) ∈
        LinearMap.range HA.mulVecLin := by
      refine ⟨fun i ↦ w (i, j), funext fun i ↦ ?_⟩
      have := congrFun hw (Sum.inr (i, j))
      simp only [Sum.elim_inr] at this
      rw [Matrix.mulVecLin_apply, ← _root_.kronecker_one_mulVec_apply, this]
    exact congrFun (Submodule.disjoint_def.1 hA.disjoint _ hcol hrange) α
  refine Prod.ext ?_ ?_
  · exact tensorEmb_mapIncl_injective _ _
      (by simp only [Prod.fst_zero, map_zero, LinearMap.comp_apply, hU])
  · exact tensorEmb_mapIncl_injective _ _
      (by simp only [Prod.snd_zero, map_zero, LinearMap.comp_apply, hV])

/-- The domain of the Künneth map has the dimension of `H₁` of the product complex. -/
theorem finrank_kunneth_domain (HA : Matrix a₀ a₁ F2) (HB : Matrix b₀ b₁ F2)
    {QA : Submodule F2 (a₀ → F2)} {QB : Submodule F2 (b₀ → F2)}
    (hA : IsCompl QA (LinearMap.range HA.mulVecLin))
    (hB : IsCompl QB (LinearMap.range HB.mulVecLin)) :
    finrank F2 ((LinearCode.ofCheck HA ⊗[F2] QB) × (QA ⊗[F2] LinearCode.ofCheck HB)) =
      finrank F2 (product HA HB).Homology := by
  rw [finrank_homology, numLogical_toCSS_product, Module.finrank_prod,
    Module.finrank_tensorProduct, Module.finrank_tensorProduct, finrank_compl_range HA hA,
    finrank_compl_range HB hB]

/-- **Theorem 6.6 (Künneth formula, homology).** For complements `H₀^A` of `im ∂_A` in `A₀` and
`H₀^B` of `im ∂_B` in `B₀`, the first homology of the product complex is
`H₁(C) ≅ (ker ∂_A ⊗ H₀^B) ⊕ (H₀^A ⊗ ker ∂_B)`, through `(x ⊗ y, y' ⊗ x') ↦ [x ⊗ y + y' ⊗ x']`
(Trivedi, NAT3045 (2026), Part 2, Theorem 6.6). -/
noncomputable def homologyProductEquiv (HA : Matrix a₀ a₁ F2) (HB : Matrix b₀ b₁ F2)
    {QA : Submodule F2 (a₀ → F2)} {QB : Submodule F2 (b₀ → F2)}
    (hA : IsCompl QA (LinearMap.range HA.mulVecLin))
    (hB : IsCompl QB (LinearMap.range HB.mulVecLin)) :
    ((LinearCode.ofCheck HA ⊗[F2] QB) × (QA ⊗[F2] LinearCode.ofCheck HB)) ≃ₗ[F2]
      (product HA HB).Homology :=
  (product HA HB).homologyEquivOfMap
    (M := (LinearCode.ofCheck HA ⊗[F2] QB) × (QA ⊗[F2] LinearCode.ofCheck HB))
    (kunnethMap HA HB QA QB)
    (kunnethMap_mem_cycles HA HB QA QB) (kunnethMap_eq_zero_of_mem_boundaries HA HB hA hB)
    (finrank_kunneth_domain HA HB hA hB)

/-- The map `(H₁^A ⊗ ker ∂_Bᵀ) × (ker ∂_Aᵀ ⊗ H₁^B) → C₁` of Theorem 6.6. -/
noncomputable def kunnethCoMap (HA : Matrix a₀ a₁ F2) (HB : Matrix b₀ b₁ F2)
    (SA : Submodule F2 (a₁ → F2)) (SB : Submodule F2 (b₁ → F2)) :
    (SA ⊗[F2] LinearCode.ofCheck HBᵀ) × (LinearCode.ofCheck HAᵀ ⊗[F2] SB) →ₗ[F2]
      ((a₁ × b₀) ⊕ (a₀ × b₁) → F2) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ F2 F2).symm.toLinearMap ∘ₗ
    LinearMap.prodMap (tensorEmb ∘ₗ mapIncl SA (LinearCode.ofCheck HBᵀ))
      (tensorEmb ∘ₗ mapIncl (LinearCode.ofCheck HAᵀ) SB)

omit [Fintype a₁] [Fintype b₁] [DecidableEq a₀] [DecidableEq a₁] [DecidableEq b₀]
  [DecidableEq b₁] in
theorem kunnethCoMap_apply (HA : Matrix a₀ a₁ F2) (HB : Matrix b₀ b₁ F2)
    (SA : Submodule F2 (a₁ → F2)) (SB : Submodule F2 (b₁ → F2))
    (m : (SA ⊗[F2] LinearCode.ofCheck HBᵀ) × (LinearCode.ofCheck HAᵀ ⊗[F2] SB)) :
    kunnethCoMap HA HB SA SB m = Sum.elim (tensorEmb (mapIncl SA (LinearCode.ofCheck HBᵀ) m.1))
      (tensorEmb (mapIncl (LinearCode.ofCheck HAᵀ) SB m.2)) :=
  rfl

/-- The image of the cohomological Künneth map consists of cocycles. -/
theorem kunnethCoMap_mem_cycles (HA : Matrix a₀ a₁ F2) (HB : Matrix b₀ b₁ F2)
    (SA : Submodule F2 (a₁ → F2)) (SB : Submodule F2 (b₁ → F2))
    (m : (SA ⊗[F2] LinearCode.ofCheck HBᵀ) × (LinearCode.ofCheck HAᵀ ⊗[F2] SB)) :
    kunnethCoMap HA HB SA SB m ∈ (product HA HB).dual.cycles := by
  obtain ⟨s, t⟩ := m
  rw [mem_cycles, kunnethCoMap_apply]
  funext ⟨i, j⟩
  have hU := LinearCode.mem_ofCheck.1
    (tensorEmb_mapIncl_row_mem SA (LinearCode.ofCheck HBᵀ) s i)
  have hV := LinearCode.mem_ofCheck.1
    (tensorEmb_mapIncl_col_mem (LinearCode.ofCheck HAᵀ) SB t j)
  simp only [product, dual_d₁, Matrix.transpose_fromRows, Matrix.fromCols_mulVec, Pi.add_apply,
    Pi.zero_apply, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, Sum.elim_comp_inl,
    Sum.elim_comp_inr, _root_.kronecker_one_mulVec_apply, one_kronecker_mulVec_apply]
  rw [hU, hV, Pi.zero_apply, Pi.zero_apply, add_zero]

/-- The image of the cohomological Künneth map meets the coboundaries only in `0`. -/
theorem kunnethCoMap_eq_zero_of_mem_boundaries (HA : Matrix a₀ a₁ F2) (HB : Matrix b₀ b₁ F2)
    {SA : Submodule F2 (a₁ → F2)} {SB : Submodule F2 (b₁ → F2)}
    (hA : IsCompl SA (LinearMap.range HAᵀ.mulVecLin))
    (hB : IsCompl SB (LinearMap.range HBᵀ.mulVecLin))
    (m : (SA ⊗[F2] LinearCode.ofCheck HBᵀ) × (LinearCode.ofCheck HAᵀ ⊗[F2] SB))
    (hm : kunnethCoMap HA HB SA SB m ∈ (product HA HB).dual.boundaries) : m = 0 := by
  obtain ⟨s, t⟩ := m
  obtain ⟨w, hw⟩ := (mem_boundaries _).1 hm
  rw [kunnethCoMap_apply] at hw
  simp only [product, dual_d₂, Matrix.transpose_fromCols, Matrix.fromRows_mulVec,
    ← Matrix.kroneckerMap_transpose, Matrix.transpose_one] at hw
  have hU : tensorEmb (mapIncl SA (LinearCode.ofCheck HBᵀ) s) = 0 := by
    funext ⟨i, β⟩
    have hcol := tensorEmb_mapIncl_col_mem SA (LinearCode.ofCheck HBᵀ) s β
    have hrange : (fun i ↦ tensorEmb (mapIncl SA (LinearCode.ofCheck HBᵀ) s) (i, β)) ∈
        LinearMap.range HAᵀ.mulVecLin := by
      refine ⟨fun α ↦ w (α, β), funext fun i ↦ ?_⟩
      have := congrFun hw (Sum.inl (i, β))
      simp only [Sum.elim_inl] at this
      rw [Matrix.mulVecLin_apply, ← _root_.kronecker_one_mulVec_apply, this]
    exact congrFun (Submodule.disjoint_def.1 hA.disjoint _ hcol hrange) i
  have hV : tensorEmb (mapIncl (LinearCode.ofCheck HAᵀ) SB t) = 0 := by
    funext ⟨α, j⟩
    have hrow := tensorEmb_mapIncl_row_mem (LinearCode.ofCheck HAᵀ) SB t α
    have hrange : (fun j ↦ tensorEmb (mapIncl (LinearCode.ofCheck HAᵀ) SB t) (α, j)) ∈
        LinearMap.range HBᵀ.mulVecLin := by
      refine ⟨fun β ↦ w (α, β), funext fun j ↦ ?_⟩
      have := congrFun hw (Sum.inr (α, j))
      simp only [Sum.elim_inr] at this
      rw [Matrix.mulVecLin_apply, ← one_kronecker_mulVec_apply, this]
    exact congrFun (Submodule.disjoint_def.1 hB.disjoint _ hrow hrange) j
  refine Prod.ext ?_ ?_
  · exact tensorEmb_mapIncl_injective _ _
      (by simp only [Prod.fst_zero, map_zero, LinearMap.comp_apply, hU])
  · exact tensorEmb_mapIncl_injective _ _
      (by simp only [Prod.snd_zero, map_zero, LinearMap.comp_apply, hV])

/-- **Theorem 6.6 (Künneth formula, cohomology).** For complements `H₁^A` of `im ∂_Aᵀ` in `A₁` and
`H₁^B` of `im ∂_Bᵀ` in `B₁`, the first cohomology of the product complex is
`H¹(C) ≅ (H₁^A ⊗ ker ∂_Bᵀ) ⊕ (ker ∂_Aᵀ ⊗ H₁^B)` (Trivedi, NAT3045 (2026), Part 2,
Theorem 6.6). -/
noncomputable def cohomologyProductEquiv (HA : Matrix a₀ a₁ F2) (HB : Matrix b₀ b₁ F2)
    {SA : Submodule F2 (a₁ → F2)} {SB : Submodule F2 (b₁ → F2)}
    (hA : IsCompl SA (LinearMap.range HAᵀ.mulVecLin))
    (hB : IsCompl SB (LinearMap.range HBᵀ.mulVecLin)) :
    ((SA ⊗[F2] LinearCode.ofCheck HBᵀ) × (LinearCode.ofCheck HAᵀ ⊗[F2] SB)) ≃ₗ[F2]
      (product HA HB).Cohomology :=
  (product HA HB).dual.homologyEquivOfMap
    (M := (SA ⊗[F2] LinearCode.ofCheck HBᵀ) × (LinearCode.ofCheck HAᵀ ⊗[F2] SB))
    (kunnethCoMap HA HB SA SB)
    (kunnethCoMap_mem_cycles HA HB SA SB) (kunnethCoMap_eq_zero_of_mem_boundaries HA HB hA hB)
    (by
      rw [show finrank F2 (product HA HB).dual.Homology = _ from
        (product HA HB).finrank_cohomology, numLogical_toCSS_product, Module.finrank_prod,
        Module.finrank_tensorProduct, Module.finrank_tensorProduct, finrank_compl_range HAᵀ hA,
        finrank_compl_range HBᵀ hB]
      rfl)

end F2Complex

/-! ### Bridge to `BasedComplex`

The complexes of every length used for codes in the library are the based complexes
`BasedComplex` of `FTQCLean.Stabilizer.ProductCodes.Homological`, whose Betti numbers,
tensor products and Künneth formula (for Betti numbers) are proved there. Three consecutive degrees
of a based complex form a two-step complex `F2Complex`, whose CSS code is the CSS code
`BasedComplex.css` of the based complex at that degree. Through this bridge the results of this file
(homology as a quotient space, its identification with the logical operators) apply to every based
complex. -/

namespace BasedComplex

variable (C : BasedComplex)

/-- The two-step complex `C_{i+2} → C_{i+1} → C_i` of three consecutive degrees of a based
complex. -/
def toF2Complex (i : ℕ) : F2Complex (C.Cell (i + 2)) (C.Cell (i + 1)) (C.Cell i) where
  d₂ := C.d (i + 1)
  d₁ := C.d i
  d₁_mul_d₂ := C.sq i

/-- The CSS code of three consecutive degrees is the CSS code of the based complex at the middle
degree. -/
@[simp] theorem toCSS_toF2Complex (i : ℕ) : (C.toF2Complex i).toCSS = C.css i := rfl

@[simp] theorem cycles_toF2Complex (i : ℕ) : (C.toF2Complex i).cycles = C.cycles (i + 1) := rfl

@[simp] theorem boundaries_toF2Complex (i : ℕ) :
    (C.toF2Complex i).boundaries = C.boundaries (i + 1) := rfl

/-- The homology `H_{i+1}(C) = ker ∂_{i+1} / im ∂_{i+2}` of a based complex is the space of
logical `Z` operators of its CSS code at degree `i + 1`, modulo `Z`-stabilizers. -/
def homologyEquivLogicalZ (i : ℕ) : (C.toF2Complex i).Homology ≃ₗ[F2] (C.css i).LogicalZ :=
  (C.toF2Complex i).homologyEquivLogicalZ

/-- The Betti number `C.betti (i + 1)` of `FTQCLean.Stabilizer.ProductCodes.Homological`
is the dimension of the homology quotient `H_{i+1}(C)`. -/
theorem betti_succ_eq_finrank_homology (i : ℕ) :
    C.betti (i + 1) = finrank F2 (C.toF2Complex i).Homology := by
  rw [(C.toF2Complex i).finrank_homology, toCSS_toF2Complex, numLogical_css_eq_betti]

end BasedComplex
