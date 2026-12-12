/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Determinantal point processes (L-ensembles)

* `det_one_add` (**principal-minor expansion**): `det (1 + L) = ∑_{S ⊆ [n]} det L_S`, from
  the multilinearity of `det` in the rows (`AlternatingMap.map_add_univ`).
* `minor_diagonal`: minors of a diagonal matrix are products.
* For a positive semidefinite kernel `L` the **L-ensemble** `P(Y = S) = det L_S / det (1 + L)`
  (`prob`) is a probability distribution on subsets: `prob_nonneg` (principal submatrices of
  a PSD matrix are PSD) and `sum_prob`.
* `prob_empty`: `P(Y = ∅) = 1 / det (1 + L)`.
* `prob_diagonal`: a diagonal kernel gives independent inclusions with odds `λᵢ`.

DPPs model diverse subsets (repulsion through `det`) in recommendation, summarisation and
coresets, and the free-fermion statistics of quantum many-body physics.

## References

* O. Macchi, *The coincidence approach to stochastic point processes*, Adv. Appl. Probab. 7
  (1975).
* A. Kulesza, B. Taskar, *Determinantal point processes for machine learning*, Found. Trends
  Mach. Learn. 5 (2012), §2.2.
-/

open Matrix Finset

namespace DPP

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The principal minor `det L_S`. -/
def minor (L : Matrix n n R) (s : Finset n) : R := (L.submatrix (↑) (↑) : Matrix s s R).det

/-- **Principal-minor expansion**: `det (1 + L) = ∑_{S ⊆ [n]} det L_S`. -/
theorem det_one_add (L : Matrix n n R) : (1 + L).det = ∑ s : Finset n, minor L s := by
  rw [add_comm]
  change detRowAlternating (fun i => L i + (1 : Matrix n n R) i) = _
  rw [show (fun i => L i + (1 : Matrix n n R) i) = (fun i => L i) + (fun i => (1 : Matrix n n R) i)
    from rfl, (detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).map_add_univ]
  refine sum_congr rfl fun s _ => ?_
  rw [minor, ← det_piecewise_one_eq_submatrix_det]
  rfl

omit [Fintype n] in
/-- Minors of a diagonal matrix are products: `det (diag d)_S = ∏_{i ∈ S} d_i`. -/
theorem minor_diagonal (d : n → R) (s : Finset n) : minor (diagonal d) s = ∏ i ∈ s, d i := by
  rw [minor, submatrix_diagonal _ _ Subtype.val_injective, det_diagonal]
  exact prod_coe_sort s d

section Ensemble

variable {L : Matrix n n ℝ}

/-- The **L-ensemble**: `P(Y = S) = det L_S / det (1 + L)`. -/
noncomputable def prob (L : Matrix n n ℝ) (s : Finset n) : ℝ := minor L s / (1 + L).det

theorem det_one_add_pos (hL : L.PosSemidef) : 0 < (1 + L).det :=
  (PosDef.one.add_posSemidef hL).det_pos

theorem prob_nonneg (hL : L.PosSemidef) (s : Finset n) : 0 ≤ prob L s :=
  div_nonneg ((hL.submatrix _).det_nonneg) (det_one_add_pos hL).le

/-- **An L-ensemble is a probability distribution on subsets.** -/
theorem sum_prob (hL : L.PosSemidef) : ∑ s : Finset n, prob L s = 1 := by
  simp only [prob]
  rw [← sum_div, ← det_one_add, div_self (det_one_add_pos hL).ne']

theorem prob_empty (L : Matrix n n ℝ) : prob L ∅ = 1 / (1 + L).det := by
  rw [prob, minor, det_isEmpty]

/-- For a diagonal kernel the points are independent: `P(Y = S) = ∏_{i ∈ S} λᵢ / ∏ᵢ (1 + λᵢ)`. -/
theorem prob_diagonal (d : n → ℝ) (s : Finset n) :
    prob (diagonal d) s = (∏ i ∈ s, d i) / ∏ i, (1 + d i) := by
  rw [prob, minor_diagonal, ← diagonal_one, diagonal_add, det_diagonal]

end Ensemble

end DPP
