/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.Homological.ChainComplex

/-!
# Chain complexes over `F2` of any geometric dimension

A chain complex of geometric dimension `d` is a family of spaces `A₀, …, A_d` with boundary
maps `∂ᵢ : Aᵢ → Aᵢ₋₁` such that `∂ᵢ₋₁ ∂ᵢ = 0`, with the convention `∂_{d+1} = ∂₀ = 0`. We take
`Aᵢ = F2^{obj i}` for finite index types `obj i`, `i : Fin (d + 1)`, and record the boundary maps
as matrices `bd i j : F2^{obj j} → F2^{obj i}` for all pairs of degrees, required to vanish unless
`j = i + 1`, in which case `bd i (i + 1) = ∂_{i+1}`. This removes every case distinction at the
two ends: `∂₀ = 0` and `∂_{d+1} = 0` are the absence of a nonzero map.

The `i`-th homology is `Hᵢ = ker ∂ᵢ / im ∂ᵢ₊₁`, the `i`-th cohomology is
`Hⁱ = ker ∂ᵢ₊₁ᵀ / im ∂ᵢᵀ`, and the dual complex is `A_{d-i}` with the transposed maps; its
homology in degree `i` is the cohomology of the original complex in degree `d - i`. Any three
consecutive spaces `A_{i+2} → A_{i+1} → A_i` form a two-step complex `F2Complex`, whose CSS code
`F2Complex.toCSS` has qubits on `A_{i+1}`, `X`-checks `∂_{i+1}` and `Z`-checks `∂_{i+2}ᵀ`; its
number of logical qubits is `dim H_{i+1} = dim H^{i+1}`. A two-step complex `F2Complex` is the
instance `d = 2`.

Source: R. Trivedi, NAT3045 (Summer 2026), Part 2, §6.1: Definition 6.1 (chain complexes of
geometric dimension `d`), Definitions 6.2–6.4 (homology, co-chain complex, cohomology), and the
remarks between them (CSS code of a complex).

## Main definitions

* `F2ChainComplex d`: a chain complex over `F2` of geometric dimension `d` (Definition 6.1).
* `F2ChainComplex.cycles`, `F2ChainComplex.boundaries`, `F2ChainComplex.Homology`: `ker ∂ᵢ`,
  `im ∂ᵢ₊₁` and `Hᵢ` (Definition 6.2).
* `F2ChainComplex.cocycles`, `F2ChainComplex.coboundaries`, `F2ChainComplex.Cohomology`:
  `ker ∂ᵢ₊₁ᵀ`, `im ∂ᵢᵀ` and `Hⁱ` (Definition 6.4).
* `F2ChainComplex.dual`: the co-chain complex, reindexed as a chain complex (Definition 6.3).
* `F2ChainComplex.Iso`, `F2ChainComplex.Iso.homologyEquiv`, `F2ChainComplex.Iso.cohomologyEquiv`:
  isomorphisms of complexes (bijections of the bases in each degree matching the boundary
  matrices) and the isomorphisms they induce on homology and cohomology.
* `F2ChainComplex.dualDualIso`: the isomorphism `A** ≅ A`; the space of `A**` in degree `i` is
  `A_{d-(d-i)}`, equal to `A_i` only along `Fin.rev_rev`, so `A** = A` is not a definitional
  equation and the comparison is an isomorphism of complexes.
* `F2ChainComplex.three`, `F2ChainComplex.toCSS`: the two-step complex and the CSS code of three
  consecutive spaces.
* `F2Complex.toChainComplex`: a two-step complex as a complex of geometric dimension `2`.

## Main statements

* `F2ChainComplex.cycles_eq_ker`, `F2ChainComplex.cycles_zero`,
  `F2ChainComplex.boundaries_eq_range`, `F2ChainComplex.boundaries_last`: the cycles and
  boundaries in terms of the single boundary maps, with `∂₀ = ∂_{d+1} = 0`.
* `F2ChainComplex.dual_cycles`, `F2ChainComplex.dual_boundaries`,
  `F2ChainComplex.dualHomologyEquiv`: `Hᵢ(A*) ≅ H^{d-i}(A)`; `F2ChainComplex.dual_cocycles`,
  `F2ChainComplex.dual_coboundaries`, `F2ChainComplex.dualCohomologyEquiv`: `Hⁱ(A*) ≅ H_{d-i}(A)`.
* `F2ChainComplex.Iso.dualHomologyEquiv_trans`: `Hᵢ(A*) ≅ H^{d-i}(A)` is natural in isomorphisms
  of complexes; `F2ChainComplex.dualDualIso_homologyEquiv_trans`: the isomorphism
  `Hᵢ(A) ≅ Hᵢ(A**)` induced by `A** ≅ A`, followed by `dualHomologyEquiv` of `A*`,
  `dualCohomologyEquiv` and `d - (d - i) = i`, is the identity.
* `F2ChainComplex.homologyEquivLogicalZ`, `F2ChainComplex.cohomologyEquivLogicalX`,
  `F2ChainComplex.finrank_homology`, `F2ChainComplex.finrank_cohomology`: for the CSS code of
  `A_{i+2} → A_{i+1} → A_i`, `H_{i+1}` and `H^{i+1}` are its logical `Z` and `X` operators and
  have dimension its number of logical qubits.
* `F2Complex.toChainComplex_three`, `F2Complex.toChainComplex_toCSS`,
  `F2Complex.toChainComplex_cycles_one`, `F2Complex.toChainComplex_boundaries_one`: the two-step
  complex is the instance `d = 2`.
* `F2ChainComplex.toBasedComplex`, `F2ChainComplex.cellEquiv`,
  `F2ChainComplex.toBasedComplex_d_submatrix`, `F2ChainComplex.isEmpty_cell_toBasedComplex`:
  a complex of geometric dimension `d` is a `BasedComplex` of
  `FTQCLean.Stabilizer.ProductCodes.Homological` with no cells above degree `d` and the
  same boundary matrices.

The library's chain complex of any length is `BasedComplex`; this file keeps the indexing by
`Fin (d + 1)` of Trivedi's Definition 6.1 because the co-chain complex (Definition 6.3) reverses
the degrees, `i ↦ d - i`, which needs the bound `d`.
-/

open Matrix Module

universe u v

/-- A chain complex over `F2` of geometric dimension `d`: spaces `Aᵢ = F2^{obj i}` for
`i = 0, …, d` and boundary matrices `bd i j : F2^{obj j} → F2^{obj i}`, zero unless `j = i + 1`,
with `bd i j * bd j k = 0`; the map `bd i (i + 1)` is `∂ᵢ₊₁ : Aᵢ₊₁ → Aᵢ`, and `∂₀ = ∂_{d+1} = 0`
(Trivedi, NAT3045 (2026), Part 2, Definition 6.1). -/
structure F2ChainComplex (d : ℕ) where
  /-- The index type of the basis of `Aᵢ`. -/
  obj : Fin (d + 1) → Type u
  /-- Each space is finite-dimensional. -/
  [fintype : ∀ i, Fintype (obj i)]
  /-- The boundary matrices; `bd i (i + 1)` is `∂ᵢ₊₁`. -/
  bd : ∀ i j, Matrix (obj i) (obj j) F2
  /-- There is a boundary map only from degree `i + 1` to degree `i`. -/
  shape : ∀ i j : Fin (d + 1), (j : ℕ) ≠ (i : ℕ) + 1 → bd i j = 0
  /-- The boundary of a boundary vanishes, `∂ᵢ ∂ᵢ₊₁ = 0`. -/
  bd_mul_bd : ∀ i j k, bd i j * bd j k = 0

namespace F2ChainComplex

attribute [instance] fintype

variable {d : ℕ} (A : F2ChainComplex.{u} d)

/-! ### Homology -/

/-- The cycles `ker ∂ᵢ ⊆ Aᵢ`; for `i = 0` all of `A₀` (Trivedi, NAT3045 (2026), Part 2,
Definition 6.2). -/
def cycles (i : Fin (d + 1)) : Submodule F2 (A.obj i → F2) :=
  ⨅ j, LinearMap.ker (A.bd j i).mulVecLin

/-- The boundaries `im ∂ᵢ₊₁ ⊆ Aᵢ`; for `i = d` zero (Trivedi, NAT3045 (2026), Part 2,
Definition 6.2). -/
def boundaries (i : Fin (d + 1)) : Submodule F2 (A.obj i → F2) :=
  ⨆ k, LinearMap.range (A.bd i k).mulVecLin

/-- Every boundary is a cycle (Trivedi, NAT3045 (2026), Part 2, remark before Definition 6.2). -/
theorem boundaries_le_cycles (i : Fin (d + 1)) : A.boundaries i ≤ A.cycles i :=
  iSup_le fun k ↦ le_iInf fun j ↦ by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      A.bd_mul_bd, Matrix.zero_mulVec]

/-- The `i`-th homology `Hᵢ = ker ∂ᵢ / im ∂ᵢ₊₁` (Trivedi, NAT3045 (2026), Part 2,
Definition 6.2). -/
abbrev Homology (i : Fin (d + 1)) : Type _ :=
  A.cycles i ⧸ (A.boundaries i).comap (A.cycles i).subtype

/-- For `i = j + 1`, the cycles are `ker ∂ᵢ` (Trivedi, NAT3045 (2026), Part 2,
Definition 6.2). -/
theorem cycles_eq_ker {i j : Fin (d + 1)} (h : (i : ℕ) = j + 1) :
    A.cycles i = LinearMap.ker (A.bd j i).mulVecLin := by
  refine le_antisymm (iInf_le _ j) (le_iInf fun j' ↦ ?_)
  by_cases hj : j' = j
  · subst hj; exact le_rfl
  · rw [A.shape j' i fun h' ↦ hj (Fin.ext (by omega))]
    intro x _
    simp

/-- In degree `0` every vector is a cycle: `∂₀ = 0` (Trivedi, NAT3045 (2026), Part 2,
Definition 6.1). -/
theorem cycles_zero : A.cycles 0 = ⊤ :=
  eq_top_iff.2 <| le_iInf fun j ↦ by
    rw [A.shape j 0 (by simp)]
    intro x _
    simp

/-- For `k = i + 1`, the boundaries are `im ∂ₖ` (Trivedi, NAT3045 (2026), Part 2,
Definition 6.2). -/
theorem boundaries_eq_range {i k : Fin (d + 1)} (h : (k : ℕ) = i + 1) :
    A.boundaries i = LinearMap.range (A.bd i k).mulVecLin := by
  refine le_antisymm (iSup_le fun k' ↦ ?_) (le_iSup (fun k' ↦ LinearMap.range
    (A.bd i k').mulVecLin) k)
  by_cases hk : k' = k
  · subst hk; exact le_rfl
  · rw [A.shape i k' fun h' ↦ hk (Fin.ext (by omega))]
    rintro _ ⟨w, rfl⟩
    simp

/-- In the top degree there are no boundaries: `∂_{d+1} = 0` (Trivedi, NAT3045 (2026), Part 2,
Definition 6.1). -/
theorem boundaries_last : A.boundaries (Fin.last d) = ⊥ :=
  eq_bot_iff.2 <| iSup_le fun k ↦ by
    rw [A.shape _ k (by have := k.isLt; simp; omega)]
    rintro _ ⟨w, rfl⟩
    simp

/-! ### Cohomology -/

/-- The cocycles `ker ∂ᵢ₊₁ᵀ ⊆ Aᵢ` (Trivedi, NAT3045 (2026), Part 2, Definition 6.4). -/
def cocycles (i : Fin (d + 1)) : Submodule F2 (A.obj i → F2) :=
  ⨅ k, LinearMap.ker (A.bd i k)ᵀ.mulVecLin

/-- The coboundaries `im ∂ᵢᵀ ⊆ Aᵢ` (Trivedi, NAT3045 (2026), Part 2, Definition 6.4). -/
def coboundaries (i : Fin (d + 1)) : Submodule F2 (A.obj i → F2) :=
  ⨆ j, LinearMap.range (A.bd j i)ᵀ.mulVecLin

/-- Every coboundary is a cocycle (Trivedi, NAT3045 (2026), Part 2, Definition 6.3). -/
theorem coboundaries_le_cocycles (i : Fin (d + 1)) : A.coboundaries i ≤ A.cocycles i :=
  iSup_le fun j ↦ le_iInf fun k ↦ by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, A.bd_mul_bd, Matrix.transpose_zero, Matrix.zero_mulVec]

/-- The `i`-th cohomology `Hⁱ = ker ∂ᵢ₊₁ᵀ / im ∂ᵢᵀ` (Trivedi, NAT3045 (2026), Part 2,
Definition 6.4). -/
abbrev Cohomology (i : Fin (d + 1)) : Type _ :=
  A.cocycles i ⧸ (A.coboundaries i).comap (A.cocycles i).subtype

/-- For `k = i + 1`, the cocycles are `ker ∂ₖᵀ` (Trivedi, NAT3045 (2026), Part 2,
Definition 6.4). -/
theorem cocycles_eq_ker {i k : Fin (d + 1)} (h : (k : ℕ) = i + 1) :
    A.cocycles i = LinearMap.ker (A.bd i k)ᵀ.mulVecLin := by
  refine le_antisymm (iInf_le _ k) (le_iInf fun k' ↦ ?_)
  by_cases hk : k' = k
  · subst hk; exact le_rfl
  · rw [A.shape i k' fun h' ↦ hk (Fin.ext (by omega))]
    intro x _
    simp

/-- For `i = j + 1`, the coboundaries are `im ∂ᵢᵀ` (Trivedi, NAT3045 (2026), Part 2,
Definition 6.4). -/
theorem coboundaries_eq_range {i j : Fin (d + 1)} (h : (i : ℕ) = j + 1) :
    A.coboundaries i = LinearMap.range (A.bd j i)ᵀ.mulVecLin := by
  refine le_antisymm (iSup_le fun j' ↦ ?_) (le_iSup (fun j' ↦ LinearMap.range
    (A.bd j' i)ᵀ.mulVecLin) j)
  by_cases hj : j' = j
  · subst hj; exact le_rfl
  · rw [A.shape j' i fun h' ↦ hj (Fin.ext (by omega))]
    rintro _ ⟨w, rfl⟩
    simp

/-! ### The dual complex -/

/-- The co-chain complex `A₀ → A₁ → ⋯ → A_d` with coboundary maps `∂ᵢ₊₁ᵀ`, written as the chain
complex `A_d → ⋯ → A₀` of the same geometric dimension: its space in degree `i` is `A_{d-i}`
(Trivedi, NAT3045 (2026), Part 2, Definition 6.3). -/
def dual : F2ChainComplex.{u} d where
  obj i := A.obj i.rev
  bd i j := (A.bd j.rev i.rev)ᵀ
  shape i j h := by
    rw [A.shape _ _ (by simp only [Fin.val_rev]; have := i.isLt; have := j.isLt; omega),
      Matrix.transpose_zero]
  bd_mul_bd i j k := by
    rw [← Matrix.transpose_mul, A.bd_mul_bd, Matrix.transpose_zero]

@[simp] theorem dual_obj (i : Fin (d + 1)) : A.dual.obj i = A.obj i.rev := rfl

@[simp] theorem dual_bd (i j : Fin (d + 1)) : A.dual.bd i j = (A.bd j.rev i.rev)ᵀ := rfl

/-- The cycles of the dual complex in degree `i` are the cocycles of the complex in degree
`d - i` (Trivedi, NAT3045 (2026), Part 2, Definitions 6.3 and 6.4). -/
theorem dual_cycles (i : Fin (d + 1)) : A.dual.cycles i = A.cocycles i.rev :=
  Fin.rev_surjective.iInf_comp fun k ↦ LinearMap.ker (A.bd i.rev k)ᵀ.mulVecLin

/-- The boundaries of the dual complex in degree `i` are the coboundaries of the complex in
degree `d - i` (Trivedi, NAT3045 (2026), Part 2, Definitions 6.3 and 6.4). -/
theorem dual_boundaries (i : Fin (d + 1)) : A.dual.boundaries i = A.coboundaries i.rev :=
  Fin.rev_surjective.iSup_comp fun j ↦ LinearMap.range (A.bd j i.rev)ᵀ.mulVecLin

/-- The subquotients `P' / N'` and `P / N` are isomorphic along a linear equivalence `ψ` with
`x ∈ P' ↔ ψ x ∈ P` and `x ∈ N' ↔ ψ x ∈ N`. Used for Trivedi, NAT3045 (2026), Part 2,
Definition 6.2. -/
def subquotEquivOfIff {M M' : Type*} [AddCommGroup M] [Module F2 M] [AddCommGroup M']
    [Module F2 M'] (ψ : M' ≃ₗ[F2] M) {N P : Submodule F2 M} {N' P' : Submodule F2 M'}
    (hP : ∀ x, x ∈ P' ↔ ψ x ∈ P) (hN : ∀ x, x ∈ N' ↔ ψ x ∈ N) :
    (P' ⧸ N'.comap P'.subtype) ≃ₗ[F2] (P ⧸ N.comap P.subtype) :=
  Submodule.Quotient.equiv _ _ (ψ.ofSubmodules P' P (by
      ext x
      rw [Submodule.mem_map_equiv, hP, LinearEquiv.apply_symm_apply])) (by
    ext ⟨x, hx⟩
    rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.subtype_apply, hN]
    simp)

/-- `subquotEquivOfIff` sends the class of `x` to the class of `ψ x`. Used for Trivedi, NAT3045
(2026), Part 2, Definition 6.2. -/
theorem subquotEquivOfIff_mk {M M' : Type*} [AddCommGroup M] [Module F2 M] [AddCommGroup M']
    [Module F2 M'] (ψ : M' ≃ₗ[F2] M) {N P : Submodule F2 M} {N' P' : Submodule F2 M'}
    (hP : ∀ x, x ∈ P' ↔ ψ x ∈ P) (hN : ∀ x, x ∈ N' ↔ ψ x ∈ N) (x : P') :
    subquotEquivOfIff ψ hP hN (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨ψ x, (hP x).1 x.property⟩ := rfl

/-- Two subquotients `P / N` and `P' / N'` with `N = N'` and `P = P'` are isomorphic.
Used for Trivedi, NAT3045 (2026), Part 2, Definition 6.1. -/
private def subquotEquivOfEq' {M : Type*} [AddCommGroup M] [Module F2 M]
    {N N' P P' : Submodule F2 M} (hN : N = N') (hP : P = P') :
    (P ⧸ N.comap P.subtype) ≃ₗ[F2] (P' ⧸ N'.comap P'.subtype) :=
  subquotEquivOfIff (LinearEquiv.refl F2 M) (fun _ ↦ by rw [hP]; rfl) (fun _ ↦ by rw [hN]; rfl)

/-- **Homology of the dual complex is cohomology:** `Hᵢ(A*) ≅ H^{d-i}(A)` (Trivedi, NAT3045
(2026), Part 2, Definitions 6.3 and 6.4). -/
def dualHomologyEquiv (i : Fin (d + 1)) : A.dual.Homology i ≃ₗ[F2] A.Cohomology i.rev :=
  subquotEquivOfEq' (A.dual_boundaries i) (A.dual_cycles i)

/-! ### Isomorphisms of complexes and the double dual

The double dual `A**` has the space `A_{d-(d-i)}` in degree `i`, which is `A_i` only up to the
equation `d - (d - i) = i` (`Fin.rev_rev`), not by definition. It is therefore compared with `A` by
an isomorphism of complexes, `dualDualIso`, compatible with `dualHomologyEquiv`. -/

/-- An **isomorphism of chain complexes** `A ≅ B`: bijections `e i` of the bases in every degree
carrying the boundary matrices of `B` to those of `A`. Used for Trivedi, NAT3045 (2026), Part 2,
Definitions 6.1 and 6.3. -/
structure Iso (A : F2ChainComplex.{u} d) (B : F2ChainComplex.{v} d) where
  /-- The bijection of the bases in degree `i`. -/
  e : ∀ i, A.obj i ≃ B.obj i
  /-- The boundary matrices correspond. -/
  submatrix_bd : ∀ i j, (B.bd i j).submatrix (e i) (e j) = A.bd i j

namespace Iso

variable {A} {B : F2ChainComplex.{v} d} (f : Iso A B)

/-- The identity isomorphism. Used for Trivedi, NAT3045 (2026), Part 2, Definition 6.1. -/
def refl : Iso A A := ⟨fun _ ↦ Equiv.refl _, fun _ _ ↦ rfl⟩

/-- The inverse isomorphism. Used for Trivedi, NAT3045 (2026), Part 2, Definition 6.1. -/
def symm : Iso B A where
  e i := (f.e i).symm
  submatrix_bd i j := by
    rw [← f.submatrix_bd, submatrix_submatrix]
    ext x y
    simp

/-- An isomorphism of complexes is an isomorphism of the dual complexes (Trivedi, NAT3045 (2026),
Part 2, Definition 6.3). -/
def dual : Iso A.dual B.dual where
  e i := f.e i.rev
  submatrix_bd i j := by
    change ((B.bd j.rev i.rev)ᵀ).submatrix (f.e i.rev) (f.e j.rev) = (A.bd j.rev i.rev)ᵀ
    rw [← transpose_submatrix, f.submatrix_bd]

/-- The pullback `w ↦ w ∘ e i` of vectors along the bijection in degree `i`.
Used for Trivedi, NAT3045 (2026), Part 2, Definition 6.2. -/
def pull (i : Fin (d + 1)) : (B.obj i → F2) ≃ₗ[F2] (A.obj i → F2) :=
  LinearEquiv.funCongrLeft F2 F2 (f.e i)

/-- The pullback is precomposition with `e i`. Used for Trivedi, NAT3045 (2026), Part 2,
Definition 6.2. -/
theorem pull_apply (i : Fin (d + 1)) (w : B.obj i → F2) : f.pull i w = w ∘ f.e i := rfl

/-- `∂ (w ∘ e) = (∂ w) ∘ e` for matrices corresponding under bijections.
Used for Trivedi, NAT3045 (2026), Part 2, Definition 6.2. -/
private theorem mulVec_comp {α β α' β' : Type*} [Fintype β] [Fintype β'] (ea : α ≃ α')
    (eb : β ≃ β') (M : Matrix α' β' F2) (w : β' → F2) :
    M.submatrix ea eb *ᵥ (w ∘ eb) = (M *ᵥ w) ∘ ea := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext x
  simp

private theorem mem_ker_iff {α β α' β' : Type*} [Fintype β] [Fintype β'] (ea : α ≃ α')
    (eb : β ≃ β') (M : Matrix α' β' F2) (w : β' → F2) :
    w ∈ LinearMap.ker M.mulVecLin ↔
      w ∘ eb ∈ LinearMap.ker (M.submatrix ea eb).mulVecLin := by
  simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_comp]
  constructor
  · intro h; rw [h]; rfl
  · intro h
    funext y
    simpa using congrFun h (ea.symm y)

private theorem map_range {α β α' β' : Type*} [Fintype β] [Fintype β'] (ea : α ≃ α')
    (eb : β ≃ β') (M : Matrix α' β' F2) :
    (LinearMap.range (M.submatrix ea eb).mulVecLin).map
        ((LinearEquiv.funCongrLeft F2 F2 ea).symm : (α → F2) →ₗ[F2] α' → F2) =
      LinearMap.range M.mulVecLin := by
  ext w
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm]
  simp only [LinearMap.mem_range, mulVecLin_apply, LinearEquiv.funCongrLeft_apply]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u ∘ eb.symm, funext fun y ↦ ?_⟩
    have h := congrFun hu (ea.symm y)
    rw [submatrix_mulVec_equiv] at h
    simpa using h
  · rintro ⟨u, rfl⟩
    exact ⟨u ∘ eb, mulVec_comp ea eb M u⟩

/-- An isomorphism carries cycles to cycles. Used for Trivedi, NAT3045 (2026), Part 2,
Definition 6.2. -/
theorem mem_cycles_iff (i : Fin (d + 1)) (w : B.obj i → F2) :
    w ∈ B.cycles i ↔ f.pull i w ∈ A.cycles i := by
  simp only [cycles, Submodule.mem_iInf, pull_apply, ← f.submatrix_bd]
  exact forall_congr' fun j ↦ mem_ker_iff (f.e j) (f.e i) _ w

/-- An isomorphism carries cocycles to cocycles. Used for Trivedi, NAT3045 (2026), Part 2,
Definition 6.4. -/
theorem mem_cocycles_iff (i : Fin (d + 1)) (w : B.obj i → F2) :
    w ∈ B.cocycles i ↔ f.pull i w ∈ A.cocycles i := by
  simp only [cocycles, Submodule.mem_iInf, pull_apply, ← f.submatrix_bd, transpose_submatrix]
  exact forall_congr' fun k ↦ mem_ker_iff (f.e k) (f.e i) _ w

/-- An isomorphism carries boundaries to boundaries. Used for Trivedi, NAT3045 (2026), Part 2,
Definition 6.2. -/
theorem mem_boundaries_iff (i : Fin (d + 1)) (w : B.obj i → F2) :
    w ∈ B.boundaries i ↔ f.pull i w ∈ A.boundaries i := by
  have h : B.boundaries i = (A.boundaries i).map ((f.pull i).symm : _ →ₗ[F2] _) := by
    rw [boundaries, boundaries, Submodule.map_iSup]
    simp only [pull, ← f.submatrix_bd, map_range]
  rw [h, Submodule.mem_map_equiv, LinearEquiv.symm_symm]

/-- An isomorphism carries coboundaries to coboundaries. Used for Trivedi, NAT3045 (2026),
Part 2, Definition 6.4. -/
theorem mem_coboundaries_iff (i : Fin (d + 1)) (w : B.obj i → F2) :
    w ∈ B.coboundaries i ↔ f.pull i w ∈ A.coboundaries i := by
  have h : B.coboundaries i = (A.coboundaries i).map ((f.pull i).symm : _ →ₗ[F2] _) := by
    rw [coboundaries, coboundaries, Submodule.map_iSup]
    simp only [pull, ← f.submatrix_bd, transpose_submatrix, map_range]
  rw [h, Submodule.mem_map_equiv, LinearEquiv.symm_symm]

end Iso

namespace Iso

variable {A} {B : F2ChainComplex.{v} d} (f : Iso A B)

/-- **An isomorphism of complexes induces isomorphisms of homology**, `Hᵢ(B) ≅ Hᵢ(A)`, by
`[w] ↦ [w ∘ e i]` (Trivedi, NAT3045 (2026), Part 2, Definition 6.2). -/
def homologyEquiv (i : Fin (d + 1)) : B.Homology i ≃ₗ[F2] A.Homology i :=
  subquotEquivOfIff (f.pull i) (f.mem_cycles_iff i) (f.mem_boundaries_iff i)

/-- **An isomorphism of complexes induces isomorphisms of cohomology**, `Hⁱ(B) ≅ Hⁱ(A)`
(Trivedi, NAT3045 (2026), Part 2, Definition 6.4). -/
def cohomologyEquiv (i : Fin (d + 1)) : B.Cohomology i ≃ₗ[F2] A.Cohomology i :=
  subquotEquivOfIff (f.pull i) (f.mem_cocycles_iff i) (f.mem_coboundaries_iff i)

end Iso

/-- **`Hᵢ(A*) ≅ H^{d-i}(A)` is natural** with respect to isomorphisms of complexes (Trivedi,
NAT3045 (2026), Part 2, Definitions 6.3 and 6.4). -/
theorem Iso.dualHomologyEquiv_trans {B : F2ChainComplex.{v} d} (f : Iso A B)
    (i : Fin (d + 1)) :
    (B.dualHomologyEquiv i).trans (f.cohomologyEquiv i.rev) =
      (f.dual.homologyEquiv i).trans (A.dualHomologyEquiv i) := by
  refine LinearEquiv.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- The cocycles of the dual complex in degree `i` are the cycles of the complex in degree
`d - i` (Trivedi, NAT3045 (2026), Part 2, Definitions 6.3 and 6.4). -/
theorem dual_cocycles (i : Fin (d + 1)) : A.dual.cocycles i = A.cycles i.rev := by
  simp only [cocycles, cycles, dual_bd]
  exact Fin.rev_surjective.iInf_comp fun j ↦ LinearMap.ker (A.bd j i.rev).mulVecLin

/-- The coboundaries of the dual complex in degree `i` are the boundaries of the complex in degree
`d - i` (Trivedi, NAT3045 (2026), Part 2, Definitions 6.3 and 6.4). -/
theorem dual_coboundaries (i : Fin (d + 1)) : A.dual.coboundaries i = A.boundaries i.rev := by
  simp only [coboundaries, boundaries, dual_bd]
  exact Fin.rev_surjective.iSup_comp fun k ↦ LinearMap.range (A.bd i.rev k).mulVecLin

/-- **Cohomology of the dual complex is homology:** `Hⁱ(A*) ≅ H_{d-i}(A)` (Trivedi, NAT3045
(2026), Part 2, Definitions 6.3 and 6.4). -/
def dualCohomologyEquiv (i : Fin (d + 1)) : A.dual.Cohomology i ≃ₗ[F2] A.Homology i.rev :=
  subquotEquivOfEq' (A.dual_coboundaries i) (A.dual_cocycles i)

private theorem submatrix_bd_cast {i' j' i j : Fin (d + 1)} (hi : i' = i) (hj : j' = j) :
    (A.bd i j).submatrix (Equiv.cast (congrArg A.obj hi)) (Equiv.cast (congrArg A.obj hj)) =
      A.bd i' j' := by
  subst hi; subst hj; rfl

/-- **The double dual is isomorphic to the complex**, `A** ≅ A`: in degree `i` the space of
`A**` is `A_{d-(d-i)}`, identified with `A_i` along `d - (d - i) = i` (Trivedi, NAT3045 (2026),
Part 2, Definition 6.3). -/
def dualDualIso : Iso A.dual.dual A where
  e i := Equiv.cast (congrArg A.obj (Fin.rev_rev i))
  submatrix_bd i j := A.submatrix_bd_cast (Fin.rev_rev i) (Fin.rev_rev j)

/-- Homology in equal degrees. Used for Trivedi, NAT3045 (2026), Part 2, Definition 6.2. -/
def homologyCongr {i j : Fin (d + 1)} (h : i = j) : A.Homology i ≃ₗ[F2] A.Homology j := by
  subst h; exact LinearEquiv.refl _ _

private theorem homologyCongr_mk_comp_cast {i j : Fin (d + 1)} (h : j = i) (w : A.obj i → F2)
    (hw : w ∈ A.cycles i) (hw' : w ∘ Equiv.cast (congrArg A.obj h) ∈ A.cycles j) :
    A.homologyCongr h (Submodule.Quotient.mk ⟨w ∘ Equiv.cast (congrArg A.obj h), hw'⟩) =
      Submodule.Quotient.mk ⟨w, hw⟩ := by
  subst h; rfl

/-- **`A** ≅ A` is compatible with `dualHomologyEquiv`:** the isomorphism `Hᵢ(A) ≅ Hᵢ(A**)`
induced by `dualDualIso`, followed by `Hᵢ(A**) ≅ H^{d-i}(A*)` (`dualHomologyEquiv` of `A*`),
`H^{d-i}(A*) ≅ H_{d-(d-i)}(A)` (`dualCohomologyEquiv`) and `d - (d - i) = i`, is the identity
of `Hᵢ(A)` (Trivedi, NAT3045 (2026), Part 2, Definitions 6.3 and 6.4). -/
theorem dualDualIso_homologyEquiv_trans (i : Fin (d + 1)) :
    ((A.dualDualIso.homologyEquiv i).trans (A.dual.dualHomologyEquiv i)).trans
        ((A.dualCohomologyEquiv i.rev).trans (A.homologyCongr (Fin.rev_rev i))) =
      LinearEquiv.refl F2 _ := by
  refine LinearEquiv.ext fun x ↦ ?_
  obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact A.homologyCongr_mk_comp_cast (Fin.rev_rev i) w hw _

/-! ### The CSS code of three consecutive spaces -/

/-- The two-step complex `A_{i+2} → A_{i+1} → A_i` of three consecutive spaces (Trivedi, NAT3045
(2026), Part 2, remark after Definition 6.1). -/
def three (i : ℕ) (h : i + 2 ≤ d) :
    F2Complex (A.obj ⟨i + 2, by omega⟩) (A.obj ⟨i + 1, by omega⟩) (A.obj ⟨i, by omega⟩) where
  d₂ := A.bd ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩
  d₁ := A.bd ⟨i, by omega⟩ ⟨i + 1, by omega⟩
  d₁_mul_d₂ := A.bd_mul_bd _ _ _

/-- The CSS code of three consecutive spaces `A_{i+2} → A_{i+1} → A_i`: qubits on `A_{i+1}`,
`X`-checks `HX = ∂ᵢ₊₁` and `Z`-checks `HZ = ∂ᵢ₊₂ᵀ` (Trivedi, NAT3045 (2026), Part 2, remark
after Definition 6.1). -/
def toCSS (i : ℕ) (h : i + 2 ≤ d) : CSSCode (A.obj ⟨i + 1, by omega⟩) :=
  (A.three i h).toCSS

/-- The cycles of the two-step complex are the cycles of the complex in degree `i + 1`.
Used for Trivedi, NAT3045 (2026), Part 2, Definition 6.1. -/
theorem three_cycles (i : ℕ) (h : i + 2 ≤ d) :
    (A.three i h).cycles = A.cycles ⟨i + 1, by omega⟩ :=
  (A.cycles_eq_ker (j := ⟨i, by omega⟩) rfl).symm

/-- The boundaries of the two-step complex are the boundaries of the complex in degree
`i + 1`. Used for Trivedi, NAT3045 (2026), Part 2, Definition 6.1. -/
theorem three_boundaries (i : ℕ) (h : i + 2 ≤ d) :
    (A.three i h).boundaries = A.boundaries ⟨i + 1, by omega⟩ :=
  (A.boundaries_eq_range (k := ⟨i + 2, by omega⟩) rfl).symm

/-- The cocycles of the two-step complex are the cocycles of the complex in degree `i + 1`.
Used for Trivedi, NAT3045 (2026), Part 2, Definition 6.1. -/
theorem three_dual_cycles (i : ℕ) (h : i + 2 ≤ d) :
    (A.three i h).dual.cycles = A.cocycles ⟨i + 1, by omega⟩ :=
  (A.cocycles_eq_ker (k := ⟨i + 2, by omega⟩) rfl).symm

/-- The coboundaries of the two-step complex are the coboundaries of the complex in degree
`i + 1`. Used for Trivedi, NAT3045 (2026), Part 2, Definition 6.1. -/
theorem three_dual_boundaries (i : ℕ) (h : i + 2 ≤ d) :
    (A.three i h).dual.boundaries = A.coboundaries ⟨i + 1, by omega⟩ :=
  (A.coboundaries_eq_range (j := ⟨i, by omega⟩) rfl).symm

/-- `H_{i+1}` is the space of logical `Z` operators modulo `Z`-stabilizers of the CSS code of
`A_{i+2} → A_{i+1} → A_i` (Trivedi, NAT3045 (2026), Part 2, remark after Definition 6.2). -/
def homologyEquivLogicalZ (i : ℕ) (h : i + 2 ≤ d) :
    A.Homology ⟨i + 1, by omega⟩ ≃ₗ[F2] (A.toCSS i h).LogicalZ :=
  (subquotEquivOfEq' (A.three_boundaries i h).symm (A.three_cycles i h).symm).trans
    (A.three i h).homologyEquivLogicalZ

/-- `H^{i+1}` is the space of logical `X` operators modulo `X`-stabilizers of the CSS code of
`A_{i+2} → A_{i+1} → A_i` (Trivedi, NAT3045 (2026), Part 2, remark after Definition 6.4). -/
def cohomologyEquivLogicalX (i : ℕ) (h : i + 2 ≤ d) :
    A.Cohomology ⟨i + 1, by omega⟩ ≃ₗ[F2] (A.toCSS i h).LogicalX :=
  (subquotEquivOfEq' (A.three_dual_boundaries i h).symm (A.three_dual_cycles i h).symm).trans
    (A.three i h).cohomologyEquivLogicalX

/-- `dim H_{i+1}` is the number of logical qubits of the CSS code of `A_{i+2} → A_{i+1} → A_i`
(Trivedi, NAT3045 (2026), Part 2, remark after Definition 6.2). -/
theorem finrank_homology (i : ℕ) (h : i + 2 ≤ d) :
    finrank F2 (A.Homology ⟨i + 1, by omega⟩) = (A.toCSS i h).toStabCode.numLogical := by
  rw [(A.homologyEquivLogicalZ i h).finrank_eq, CSSCode.finrank_logicalZ]

/-- `dim H^{i+1}` is the number of logical qubits of the CSS code of `A_{i+2} → A_{i+1} → A_i`
(Trivedi, NAT3045 (2026), Part 2, remark after Definition 6.4). -/
theorem finrank_cohomology (i : ℕ) (h : i + 2 ≤ d) :
    finrank F2 (A.Cohomology ⟨i + 1, by omega⟩) = (A.toCSS i h).toStabCode.numLogical := by
  rw [(A.cohomologyEquivLogicalX i h).finrank_eq, CSSCode.finrank_logicalX]

end F2ChainComplex

/-! ### Two-step complexes are complexes of geometric dimension two -/

namespace F2Complex

variable {ι₂ ι₁ ι₀ : Type u} [Fintype ι₂] [Fintype ι₁] [Fintype ι₀] (C : F2Complex ι₂ ι₁ ι₀)

/-- The spaces `A₀ = F2^{ι₀}`, `A₁ = F2^{ι₁}`, `A₂ = F2^{ι₂}` of a two-step complex.
Used for Trivedi, NAT3045 (2026), Part 2, Definition 6.1. -/
private def obj3 (ι₂ ι₁ ι₀ : Type u) : Fin 3 → Type u
  | ⟨0, _⟩ => ι₀
  | ⟨1, _⟩ => ι₁
  | ⟨_ + 2, _⟩ => ι₂

private instance fintypeObj3 : ∀ i, Fintype (obj3 ι₂ ι₁ ι₀ i)
  | ⟨0, _⟩ => ‹Fintype ι₀›
  | ⟨1, _⟩ => ‹Fintype ι₁›
  | ⟨_ + 2, _⟩ => ‹Fintype ι₂›

/-- The boundary matrices of a two-step complex, indexed by pairs of degrees.
Used for Trivedi, NAT3045 (2026), Part 2, Definition 6.1. -/
private def bd3 : ∀ i j : Fin 3, Matrix (obj3 ι₂ ι₁ ι₀ i) (obj3 ι₂ ι₁ ι₀ j) F2
  | ⟨0, _⟩, ⟨1, _⟩ => C.d₁
  | ⟨1, _⟩, ⟨2, _⟩ => C.d₂
  | _, _ => 0

/-- A two-step complex `F2^{ι₂} → F2^{ι₁} → F2^{ι₀}` is a chain complex of geometric dimension
`2` (Trivedi, NAT3045 (2026), Part 2, Definition 6.1 with `d = 2`). -/
def toChainComplex : F2ChainComplex.{u} 2 where
  obj := obj3 ι₂ ι₁ ι₀
  bd := bd3 C
  shape i j h := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl h
  bd_mul_bd i j k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact C.d₁_mul_d₂ | exact Matrix.zero_mul _ | exact Matrix.mul_zero _

/-- The three consecutive spaces of the complex of geometric dimension `2` form the original
two-step complex. Used for Trivedi, NAT3045 (2026), Part 2, Definition 6.1. -/
theorem toChainComplex_three : C.toChainComplex.three 0 le_rfl = C := rfl

/-- The CSS code of the complex of geometric dimension `2` is the CSS code of the two-step
complex (Trivedi, NAT3045 (2026), Part 2, remark after Definition 6.1). -/
theorem toChainComplex_toCSS : C.toChainComplex.toCSS 0 le_rfl = C.toCSS := rfl

/-- The cycles in degree `1` are those of the two-step complex.
Used for Trivedi, NAT3045 (2026), Part 2, Definition 6.1. -/
theorem toChainComplex_cycles_one : C.toChainComplex.cycles 1 = C.cycles :=
  (C.toChainComplex.three_cycles 0 le_rfl).symm

/-- The boundaries in degree `1` are those of the two-step complex.
Used for Trivedi, NAT3045 (2026), Part 2, Definition 6.1. -/
theorem toChainComplex_boundaries_one : C.toChainComplex.boundaries 1 = C.boundaries :=
  (C.toChainComplex.three_boundaries 0 le_rfl).symm

end F2Complex

/-! ### Bridge to `BasedComplex`

A complex of geometric dimension `d` is a based complex of
`FTQCLean.Stabilizer.ProductCodes.Homological` whose cells vanish above degree `d`: the
cells in degree `n` are those of `A_n` for `n ≤ d` and there are none for `n > d`, and the boundary
matrices are those of `A`. -/

namespace F2ChainComplex

variable {d : ℕ} (A : F2ChainComplex.{0} d) [∀ i, DecidableEq (A.obj i)]

/-- The based complex of a complex of geometric dimension `d`: the cells in degree `n` are the
pairs of a degree `j = n` of `A` and a cell of `A_j`, so that there are none above `d`. -/
def toBasedComplex : BasedComplex where
  Cell n := Σ j : {j : Fin (d + 1) // (j : ℕ) = n}, A.obj j
  d _ := Matrix.of fun x y ↦ A.bd x.1.val y.1.val x.2 y.2
  sq n := by
    ext x z
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rcases x with ⟨⟨i, hi⟩, x⟩
    rcases z with ⟨⟨k, hk⟩, z⟩
    by_cases hn : n + 1 ≤ d
    · rw [Fintype.sum_sigma]
      have hsub : Unique {j : Fin (d + 1) // (j : ℕ) = n + 1} :=
        ⟨⟨⟨⟨n + 1, by omega⟩, rfl⟩⟩, fun j ↦ Subtype.ext (Fin.ext j.property)⟩
      rw [Fintype.sum_unique]
      have h := congrFun (congrFun
        (A.bd_mul_bd i (default : {j : Fin (d + 1) // (j : ℕ) = n + 1}).val k) x) z
      simpa [Matrix.mul_apply] using h
    · rw [Fintype.sum_eq_zero]
      rintro ⟨⟨j, hj⟩, y⟩
      exact absurd (hj ▸ j.isLt) (by omega)

/-- The cells of the based complex in a degree `i ≤ d` are those of `A_i`. -/
def cellEquiv (i : Fin (d + 1)) : A.toBasedComplex.Cell i ≃ A.obj i where
  toFun x := (Fin.ext x.1.property : x.1.val = i) ▸ x.2
  invFun x := ⟨⟨i, rfl⟩, x⟩
  left_inv := by
    rintro ⟨⟨j, hj⟩, x⟩
    obtain rfl : j = i := Fin.ext hj
    rfl
  right_inv _ := rfl

/-- The boundary matrices of the based complex are those of `A`, along `cellEquiv`. -/
theorem toBasedComplex_d_submatrix (i : ℕ) (h : i + 1 ≤ d) :
    (A.toBasedComplex.d i).submatrix (A.cellEquiv ⟨i, by omega⟩).symm
      (A.cellEquiv ⟨i + 1, by omega⟩).symm = A.bd ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := rfl

/-- The based complex has no cells above degree `d`. -/
theorem isEmpty_cell_toBasedComplex {n : ℕ} (hn : d < n) : IsEmpty (A.toBasedComplex.Cell n) :=
  ⟨fun x ↦ absurd (x.1.property ▸ x.1.val.isLt) (by omega)⟩

end F2ChainComplex
