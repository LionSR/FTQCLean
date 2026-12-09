/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BalancedProductCodes
import FTQCLean.Stabilizer.LiftedExpanderLowerBound

/-!
# The distance of Breuckmann–Eberhardt codes from expansion of the Cayley Tanner matrix

The Breuckmann–Eberhardt code `beCode H t h s` (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4,
L584–585; arXiv:2012.09271, §§IV–VI) is the Panteleev–Kalachev lifted product `LP(T, 1 + s)` of
the Tanner matrix `T` of the quotient voltage graph of the Cayley graph, over the cyclic subgroup
`H = ⟨s⟩`. The binary block matrix of `T` is the Tanner matrix of the Cayley graph itself, read
in the coordinates `x = rep(xH) · h` (`BalancedProductCodes.liftA_tannerLift_quot`). Row and
column weights and small-set expansion are invariant under relabelling rows and columns by
bijections, so Panteleev–Kalachev's Proposition 2
(`CSSCode.le_distance_groupLiftedProduct_onePlus`) applies directly to the Cayley Tanner matrix:
if it is `w`-limited and it and its transpose are `(α, β)`-expanding, then
`d ≥ ⌈γ |H|⌉` with `γ = min(α/2, αβ/4, α min(β, 1)/(4w))`.

**Scope restriction (BE-16, conditional distance):** the expansion of the Cayley Tanner matrix
and its transpose are hypotheses here; `Stabilizer/BalancedProductExpansion.lean` derives them
from a spectral bound on the Cayley multigraph (`le_distance_beCode_of_isSpectralBound`), but the
spectral gap of the Lubotzky–Phillips–Sarnak graphs (Ramanujan, quoted) stays a hypothesis, and
the sharper `Ω(n^{3/5})` bound (arXiv:2012.09271, §VI) is not derived. Recorded in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`, section BE-16.

## Main statements

* `Matrix.RowWeightLe.submatrix_equiv`, `Matrix.ColWeightLe.submatrix_equiv`,
  `LiftedExpanderBound.IsExpanding.submatrix_equiv`: invariance under relabelling.
* `BalancedProductCodes.blockMatrix_tannerLift_quot`: the block matrix of the quotient Tanner
  matrix is the Cayley Tanner matrix, relabelled.
* `BalancedProductCodes.le_distance_beCode`: the conditional distance bound.
-/

open Finset Matrix LiftedExpander LiftedExpanderBound

namespace Matrix

variable {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']

omit [Fintype m] [Fintype m'] in
/-- Row weights are invariant under relabelling rows and columns by bijections (used for the
Breuckmann–Eberhardt codes, arXiv:2103.06309v2, §4.4, L584–585). -/
theorem RowWeightLe.submatrix_equiv {M : Matrix m n F2} {w : ℕ} (h : M.RowWeightLe w)
    (e : m' ≃ m) (f : n' ≃ n) : (M.submatrix e f).RowWeightLe w := fun i ↦ by
  have : (M.submatrix e f).row i = M.row (e i) ∘ f := rfl
  rw [this, hammingNorm_comp_equiv]
  exact h (e i)

omit [Fintype n] [Fintype n'] in
/-- Column weights are invariant under relabelling rows and columns by bijections (used for the
Breuckmann–Eberhardt codes, arXiv:2103.06309v2, §4.4, L584–585). -/
theorem ColWeightLe.submatrix_equiv {M : Matrix m n F2} {w : ℕ} (h : M.ColWeightLe w)
    (e : m' ≃ m) (f : n' ≃ n) : (M.submatrix e f).ColWeightLe w := fun j ↦ by
  have : (M.submatrix e f).col j = M.col (f j) ∘ e := rfl
  rw [this, hammingNorm_comp_equiv]
  exact h (f j)

end Matrix

namespace LiftedExpanderBound

variable {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']

/-- **Small-set expansion is invariant under relabelling** rows and columns by bijections
(Panteleev–Kalachev, arXiv:2012.04068v2, §IV.B; used for the Breuckmann–Eberhardt codes,
arXiv:2103.06309v2, §4.4, L584–585). -/
theorem IsExpanding.submatrix_equiv {M : Matrix m n F2} {α β : ℝ} (h : IsExpanding M α β)
    (e : m' ≃ m) (f : n' ≃ n) : IsExpanding (M.submatrix e f) α β := by
  intro x hx
  have hcard : Fintype.card n' = Fintype.card n := Fintype.card_congr f
  have hxn : hammingNorm (x ∘ f.symm) = hammingNorm x := hammingNorm_comp_equiv f.symm x
  rw [submatrix_mulVec_equiv, hammingNorm_comp_equiv]
  have := h (x ∘ f.symm) (by rw [hxn, ← hcard]; exact hx)
  rwa [hxn] at this

end LiftedExpanderBound

namespace BalancedProductCodes

variable {G : Type} [Group G] {J : Type} [Fintype J] [DecidableEq J] (H : Subgroup G)

/-- The relabelling `((xH, i), h) ↦ (rep(xH) · h, i)` of the rows or columns of the lifted
quotient Tanner matrix (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1076–1085). -/
noncomputable def cosetProdEquiv (K : Type*) : ((G ⧸ H) × K) × H ≃ G × K where
  toFun p := (cosetCoord H (p.1.1, p.2), p.1.2)
  invFun x := ((((cosetCoord H).symm x.1).1, x.2), ((cosetCoord H).symm x.1).2)
  left_inv p := by
    obtain ⟨⟨v, k⟩, g⟩ := p
    simp only [Equiv.symm_apply_apply]
  right_inv x := by
    obtain ⟨y, k⟩ := x
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

variable [Fintype G] [DecidableEq G] [DecidablePred (· ∈ H)]

omit [Fintype G] in
/-- **The block matrix of the quotient Tanner matrix is the Cayley Tanner matrix** (Gross–Tucker;
Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1076–1085), relabelled by
`cosetProdEquiv`. -/
theorem blockMatrix_tannerLift_quot {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) :
    blockMatrix (tannerLift (quotEdge H t) (quotVoltage H t) h) =
      (tannerMatrix (cayleyEdge t) h).submatrix (cosetProdEquiv H (Fin r))
        (cosetProdEquiv H J) :=
  liftA_tannerLift_quot H t h

/-- **Distance of the Breuckmann–Eberhardt codes from expansion** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.4, L584–585, conditional form; Panteleev–Kalachev, arXiv:2012.04068v2,
Proposition 2). Let `s` generate `H`, and let the Tanner matrix `T` of the Cayley graph of
`(G, t)` with local code `h` have rows and columns of weight at most `w`, and `T`, `Tᵀ` be
`(α, β)`-expanding with `α, β > 0`. Then the code has distance at least `⌈γ |H|⌉`,
`γ = min(α/2, αβ/4, α min(β, 1)/(4w))`.

**Scope restriction (BE-16):** expansion is a hypothesis, not derived from a spectral gap; see
the module docstring and `docs/paper-gaps/breuckmann_eberhardt_errata.tex`. -/
theorem le_distance_beCode {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) {s : H}
    (hs : ∀ g, g ∈ Subgroup.zpowers s) {α β : ℝ} {w : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hrow : (tannerMatrix (cayleyEdge t) h).RowWeightLe w)
    (hcol : (tannerMatrix (cayleyEdge t) h).ColWeightLe w)
    (hexp : IsExpanding (tannerMatrix (cayleyEdge t) h) α β)
    (hexpT : IsExpanding (tannerMatrix (cayleyEdge t) h)ᵀ α β) :
    (⌈min (min (α / 2) (α * β / 4)) (α * min β 1 / (4 * w)) * Fintype.card H⌉₊ : ℕ∞) ≤
      (beCode H t h s).toStabCode.distance := by
  have hB := blockMatrix_tannerLift_quot H t h
  refine CSSCode.le_distance_groupLiftedProduct_onePlus _ hs hα hβ ?_ ?_ ?_ ?_
  · rw [hB]
    exact hrow.submatrix_equiv _ _
  · rw [hB]
    exact hcol.submatrix_equiv _ _
  · rw [hB]
    exact hexp.submatrix_equiv _ _
  · rw [hB, transpose_submatrix]
    exact hexpT.submatrix_equiv _ _

end BalancedProductCodes
