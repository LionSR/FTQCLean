/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Algebra.Polynomial.Div

/-!
# The companion matrix

For coefficients `a : Fin (n + 1) → K` let `p = X^{n+1} + ∑ᵢ aᵢ Xⁱ`. The **companion matrix**
`Companion.mat a` has ones on the subdiagonal and last column `-a`, so that
`C eⱼ = eⱼ₊₁` for `j < n` and `C eₙ = -a`.

* `Companion.pow_mulVec_e0` : `Cᵏ e₀ = eₖ` for `k ≤ n`, so `e₀` is a cyclic vector.
* `Companion.aeval_eq_zero` : `p(C) = 0`: `p(C) e₀ = C eₙ + a = 0`, and `p(C)` commutes with
  `Cʲ`, so it kills every `eⱼ = Cʲ e₀`.
* `Companion.aeval_ne_zero` : `q(C) ≠ 0` for `q ≠ 0` of degree `≤ n`, since
  `q(C) e₀ = ∑ qₖ eₖ`.
* `Companion.minpoly_eq` and `Companion.charpoly_eq` : the minimal and characteristic
  polynomials of `C` are both `p`. In particular every monic polynomial is a characteristic
  polynomial, and the eigenvalues of `C` are the roots of `p` (`Companion.mem_spectrum_iff`):
  this is how polynomial roots are computed as matrix eigenvalues.
-/

open Polynomial Matrix

namespace Companion

variable {K : Type*} [Field K] {n : ℕ} (a : Fin (n + 1) → K)

/-- The monic polynomial `X^{n+1} + ∑ᵢ aᵢ Xⁱ`. -/
noncomputable def poly : K[X] := X ^ (n + 1) + ∑ i : Fin (n + 1), C (a i) * X ^ (i : ℕ)

/-- The companion matrix of `poly a`. -/
def mat : Matrix (Fin (n + 1)) (Fin (n + 1)) K := fun i j =>
  if j = Fin.last n then -a i else if (i : ℕ) = j + 1 then 1 else 0

lemma poly_monic : (poly a).Monic := monic_X_pow_add (degree_sum_fin_lt a)

lemma natDegree_poly : (poly a).natDegree = n + 1 := by
  rw [poly, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt a

/-- The `k`-th standard basis vector, as a function of the index value. -/
def e (k : ℕ) : Fin (n + 1) → K := fun r => if (r : ℕ) = k then 1 else 0

lemma e_eq {k : ℕ} (hk : k < n + 1) : (e k : Fin (n + 1) → K) = Pi.single ⟨k, hk⟩ 1 := by
  funext r
  simp only [e, Pi.single_apply, Fin.ext_iff]

lemma mulVec_e {k : ℕ} (hk : k < n) : mat a *ᵥ e k = e (k + 1) := by
  rw [e_eq (by omega), mulVec_single_one]
  funext r
  have : (⟨k, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := fun h => by
    have := congrArg Fin.val h; simp only [Fin.val_last] at this; omega
  simp only [col_apply, mat, this, ↓reduceIte, e]

lemma mulVec_e_last : mat a *ᵥ e n = -a := by
  rw [e_eq (by omega), mulVec_single_one]
  funext r
  simp only [col_apply, mat, Pi.neg_apply]
  simp only [show (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n from rfl, ↓reduceIte]

/-- `e₀` is a cyclic vector: `Cᵏ e₀ = eₖ` for `k ≤ n`. -/
lemma pow_mulVec_e0 {k : ℕ} (hk : k ≤ n) : mat a ^ k *ᵥ e 0 = e k := by
  induction k with
  | zero => rw [pow_zero, one_mulVec]
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih (by omega), mulVec_e a (by omega)]

lemma sum_e : ∑ i : Fin (n + 1), a i • (e i : Fin (n + 1) → K) = a := by
  funext r
  simp only [Finset.sum_apply, Pi.smul_apply, e, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma aeval_mulVec_e0 (q : K[X]) :
    aeval (mat a) q *ᵥ e 0 =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • mat a ^ i *ᵥ e 0 := by
  rw [aeval_eq_sum_range, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun i _ => smul_mulVec _ _ _

lemma aeval_poly_mulVec_e0 : aeval (mat a) (poly a) *ᵥ e 0 = 0 := by
  rw [poly, map_add, map_sum, add_mulVec, Matrix.sum_mulVec, aeval_X_pow, pow_succ',
    ← mulVec_mulVec, pow_mulVec_e0 a le_rfl, mulVec_e_last]
  have : ∀ i : Fin (n + 1), aeval (mat a) (C (a i) * X ^ (i : ℕ)) *ᵥ e 0 = a i • e i := by
    intro i
    rw [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, smul_mulVec, pow_mulVec_e0 a (Nat.lt_succ_iff.mp i.isLt)]
  rw [Finset.sum_congr rfl fun i _ => this i, sum_e, neg_add_cancel]

/-- **Cayley–Hamilton for the companion matrix:** `p(C) = 0`. -/
theorem aeval_eq_zero : aeval (mat a) (poly a) = 0 := by
  have hcol : ∀ k ≤ n, aeval (mat a) (poly a) *ᵥ e k = 0 := by
    intro k hk
    rw [← pow_mulVec_e0 a hk, mulVec_mulVec, ← aeval_X_pow (R := K), ← map_mul, mul_comm,
      map_mul, aeval_X_pow, ← mulVec_mulVec, aeval_poly_mulVec_e0, mulVec_zero]
  ext i j
  have := congrFun (hcol j (Nat.lt_succ_iff.mp j.isLt)) i
  rwa [e_eq j.isLt, mulVec_single_one, col_apply] at this

/-- `q(C) ≠ 0` for every nonzero `q` of degree `≤ n`. -/
theorem aeval_ne_zero {q : K[X]} (hq : q ≠ 0) (hdeg : q.natDegree ≤ n) : aeval (mat a) q ≠ 0 := by
  intro h0
  have h1 := aeval_mulVec_e0 a q
  rw [h0, zero_mulVec] at h1
  have h2 := congrFun h1 ⟨q.natDegree, by omega⟩
  rw [Pi.zero_apply, Finset.sum_apply] at h2
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [Finset.sum_congr rfl fun i hi => by
    rw [pow_mulVec_e0 a (by have := Finset.mem_range.mp hi; omega)]] at h2
  simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range,
    Nat.lt_succ_self, ↓reduceIte] at h2
  exact hq (leadingCoeff_eq_zero.mp h2.symm)

theorem minpoly_eq : minpoly K (mat a) = poly a := by
  have hint : IsIntegral K (mat a) := IsIntegral.of_finite K _
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (poly_monic a)
    (minpoly.dvd K _ (aeval_eq_zero a)) ?_).symm
  rw [natDegree_poly]
  by_contra hlt
  exact aeval_ne_zero a (minpoly.ne_zero hint) (by omega) (minpoly.aeval K _)

theorem charpoly_eq : (mat a).charpoly = poly a := by
  rw [← minpoly_eq a]
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite K _))
    (charpoly_monic _) (minpoly_dvd_charpoly _) ?_
  rw [charpoly_natDegree_eq_dim, Fintype.card_fin, minpoly_eq, natDegree_poly]

/-- Every monic polynomial of positive degree is a characteristic polynomial. -/
theorem exists_charpoly_eq {p : K[X]} (hp : p.Monic) (hdeg : 0 < p.natDegree) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) K), A.charpoly = p := by
  obtain ⟨n, hn⟩ : ∃ n, p.natDegree = n + 1 := ⟨p.natDegree - 1, by omega⟩
  refine ⟨n + 1, mat fun i => p.coeff i, ?_⟩
  rw [charpoly_eq, poly, Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i), ← hn]
  exact hp.as_sum.symm

/-- The eigenvalues of the companion matrix are the roots of `p`. -/
theorem mem_spectrum_iff {μ : K} : μ ∈ spectrum K (mat a) ↔ (poly a).IsRoot μ := by
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_eq]

end Companion
