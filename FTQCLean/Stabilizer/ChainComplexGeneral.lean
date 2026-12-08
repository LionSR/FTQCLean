/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ChainComplex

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
* `F2ChainComplex.three`, `F2ChainComplex.toCSS`: the two-step complex and the CSS code of three
  consecutive spaces.
* `F2Complex.toChainComplex`: a two-step complex as a complex of geometric dimension `2`.

## Main statements

* `F2ChainComplex.cycles_eq_ker`, `F2ChainComplex.cycles_zero`,
  `F2ChainComplex.boundaries_eq_range`, `F2ChainComplex.boundaries_last`: the cycles and
  boundaries in terms of the single boundary maps, with `∂₀ = ∂_{d+1} = 0`.
* `F2ChainComplex.dual_cycles`, `F2ChainComplex.dual_boundaries`,
  `F2ChainComplex.dualHomologyEquiv`: `Hᵢ(A*) ≅ H^{d-i}(A)`.
* `F2ChainComplex.homologyEquivLogicalZ`, `F2ChainComplex.cohomologyEquivLogicalX`,
  `F2ChainComplex.finrank_homology`, `F2ChainComplex.finrank_cohomology`: for the CSS code of
  `A_{i+2} → A_{i+1} → A_i`, `H_{i+1}` and `H^{i+1}` are its logical `Z` and `X` operators and
  have dimension its number of logical qubits.
* `F2Complex.toChainComplex_three`, `F2Complex.toChainComplex_toCSS`,
  `F2Complex.toChainComplex_cycles_one`, `F2Complex.toChainComplex_boundaries_one`: the two-step
  complex is the instance `d = 2`.
* `F2ChainComplex.toBasedComplex`, `F2ChainComplex.cellEquiv`,
  `F2ChainComplex.toBasedComplex_d_submatrix`, `F2ChainComplex.isEmpty_cell_toBasedComplex`:
  a complex of geometric dimension `d` is a `BasedComplex` of `FTQCLean.Stabilizer.Homological`
  with no cells above degree `d` and the same boundary matrices.

The library's chain complex of any length is `BasedComplex`; this file keeps the indexing by
`Fin (d + 1)` of Trivedi's Definition 6.1 because the co-chain complex (Definition 6.3) reverses
the degrees, `i ↦ d - i`, which needs the bound `d`.
-/

open Matrix Module

universe u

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
    rw [A.shape _ k (by have := k.2; simp; omega)]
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
    rw [A.shape _ _ (by simp only [Fin.val_rev]; have := i.2; have := j.2; omega),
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

/-- Two subquotients `P / N` and `P' / N'` with `N = N'` and `P = P'` are isomorphic.
Used for Trivedi, NAT3045 (2026), Part 2, Definition 6.1. -/
private def subquotEquivOfEq' {M : Type*} [AddCommGroup M] [Module F2 M]
    {N N' P P' : Submodule F2 M} (hN : N = N') (hP : P = P') :
    (P ⧸ N.comap P.subtype) ≃ₗ[F2] (P' ⧸ N'.comap P'.subtype) := by
  subst hN; subst hP; exact LinearEquiv.refl _ _

/-- **Homology of the dual complex is cohomology:** `Hᵢ(A*) ≅ H^{d-i}(A)` (Trivedi, NAT3045
(2026), Part 2, Definitions 6.3 and 6.4). -/
def dualHomologyEquiv (i : Fin (d + 1)) : A.dual.Homology i ≃ₗ[F2] A.Cohomology i.rev :=
  subquotEquivOfEq' (A.dual_boundaries i) (A.dual_cycles i)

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

A complex of geometric dimension `d` is a based complex of `FTQCLean.Stabilizer.Homological`
whose cells vanish above degree `d`: the cells in degree `n` are those of `A_n` for `n ≤ d` and
there are none for `n > d`, and the boundary matrices are those of `A`. -/

namespace F2ChainComplex

variable {d : ℕ} (A : F2ChainComplex.{0} d) [∀ i, DecidableEq (A.obj i)]

/-- The based complex of a complex of geometric dimension `d`: the cells in degree `n` are the
pairs of a degree `j = n` of `A` and a cell of `A_j`, so that there are none above `d`. -/
def toBasedComplex : BasedComplex where
  Cell n := Σ j : {j : Fin (d + 1) // (j : ℕ) = n}, A.obj j
  d _ := Matrix.of fun x y ↦ A.bd x.1.1 y.1.1 x.2 y.2
  sq n := by
    ext x z
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rcases x with ⟨⟨i, hi⟩, x⟩
    rcases z with ⟨⟨k, hk⟩, z⟩
    by_cases hn : n + 1 ≤ d
    · rw [Fintype.sum_sigma]
      have hsub : Unique {j : Fin (d + 1) // (j : ℕ) = n + 1} :=
        ⟨⟨⟨⟨n + 1, by omega⟩, rfl⟩⟩, fun j ↦ Subtype.ext (Fin.ext j.2)⟩
      rw [Fintype.sum_unique]
      have h := congrFun (congrFun (A.bd_mul_bd i (default : {j : Fin (d + 1) // (j : ℕ) = n + 1}).1
        k) x) z
      simpa [Matrix.mul_apply] using h
    · rw [Fintype.sum_eq_zero]
      rintro ⟨⟨j, hj⟩, y⟩
      exact absurd (hj ▸ j.isLt) (by omega)

/-- The cells of the based complex in a degree `i ≤ d` are those of `A_i`. -/
def cellEquiv (i : Fin (d + 1)) : A.toBasedComplex.Cell i ≃ A.obj i where
  toFun x := (Fin.ext x.1.2 : x.1.1 = i) ▸ x.2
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
  ⟨fun x ↦ absurd (x.1.2 ▸ x.1.1.isLt) (by omega)⟩

end F2ChainComplex
