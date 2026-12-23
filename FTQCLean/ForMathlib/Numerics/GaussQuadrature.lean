/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Lagrange

/-!
# Exactness of Gauss quadrature

Let `L : F[X] → F` be a linear functional (for instance `p ↦ ∫ p w` for a weight `w`, or a
finite weighted sum). Let `q` be a monic polynomial of degree `n` that is **orthogonal** to all
polynomials of lower degree (`L (q r) = 0` whenever `deg r < n`), with `n` distinct roots
`x₁, …, xₙ`. Put `wᵢ = L(ℓᵢ)` for the Lagrange basis `ℓᵢ` on the roots.

* `gauss_exact`: `L p = ∑ wᵢ p(xᵢ)` for every `p` with `deg p < 2n`.
  Divide `p = q s + r`; then `L (q s) = 0` by orthogonality and `r` is interpolated exactly.
* `weight_eq`: `wᵢ = L(ℓᵢ²)`, since `ℓᵢ²` has degree `2n - 2`;
* `weight_pos`: if `L` is positive (`0 < L (p p)` for `p ≠ 0`, over an ordered field) then
  every weight is positive;
* `sum_weights`: `∑ wᵢ = L 1`.

With `L p = ∫_{-1}^{1} p` and `q` the Legendre polynomial this is Gauss–Legendre quadrature:
`n` nodes integrate polynomials of degree `2n - 1` exactly, with positive weights.

## References

* C. F. Gauss, *Methodus nova integralium valores per approximationem inveniendi*, Comment. Soc.
  Reg. Sci. Gotting. 3 (1816).
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford (2004), §1.4.
-/

open Polynomial Finset

namespace GaussQuadrature

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → F)
  (L : F[X] →ₗ[F] F)

/-- The quadrature weights `wᵢ = L(ℓᵢ)`. -/
noncomputable def weight (i : ι) : F := L (Lagrange.basis s v i)

/-- Interpolation is exact below degree `n`. -/
lemma apply_of_degree_lt (hv : Set.InjOn v s) {r : F[X]} (hr : r.degree < #s) :
    L r = ∑ i ∈ s, weight s v L i * r.eval (v i) := by
  conv_lhs => rw [Lagrange.eq_interpolate hv hr]
  rw [Lagrange.interpolate_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul, weight, mul_comm]

variable {q : F[X]}

/-- **Gauss quadrature is exact to degree `2n - 1`.** -/
theorem gauss_exact (hv : Set.InjOn v s) (hq : q.Monic) (hdeg : q.natDegree = #s)
    (hroot : ∀ i ∈ s, q.eval (v i) = 0) (horth : ∀ r : F[X], r.degree < #s → L (q * r) = 0)
    {p : F[X]} (hp : p.degree < 2 * #s) :
    L p = ∑ i ∈ s, weight s v L i * p.eval (v i) := by
  have hdiv := modByMonic_add_div p q
  have hrdeg : (p %ₘ q).degree < #s := by
    have := degree_modByMonic_lt p hq
    rwa [degree_eq_natDegree hq.ne_zero, hdeg] at this
  have hsdeg : (p /ₘ q).degree < #s := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hpn : p.natDegree < 2 * #s := (natDegree_lt_iff_degree_lt hp0).2 (by exact_mod_cast hp)
      have := natDegree_divByMonic p hq
      refine degree_le_natDegree.trans_lt ?_
      rw [this, hdeg]
      exact_mod_cast (by omega : p.natDegree - #s < #s)
  conv_lhs => rw [← hdiv]
  rw [map_add, horth _ hsdeg, add_zero, apply_of_degree_lt s v L hv hrdeg]
  refine sum_congr rfl fun i hi => ?_
  congr 1
  conv_rhs => rw [← hdiv]
  rw [eval_add, eval_mul, hroot i hi, zero_mul, add_zero]

/-- The weights are `wᵢ = L(ℓᵢ²)`. -/
theorem weight_eq (hv : Set.InjOn v s) (hq : q.Monic) (hdeg : q.natDegree = #s)
    (hroot : ∀ i ∈ s, q.eval (v i) = 0) (horth : ∀ r : F[X], r.degree < #s → L (q * r) = 0)
    {i : ι} (hi : i ∈ s) :
    weight s v L i = L (Lagrange.basis s v i * Lagrange.basis s v i) := by
  have hb : (Lagrange.basis s v i).natDegree = #s - 1 := Lagrange.natDegree_basis hv hi
  have hn : 0 < #s := card_pos.2 ⟨i, hi⟩
  have hdeg2 : (Lagrange.basis s v i * Lagrange.basis s v i).degree < 2 * #s := by
    refine degree_le_natDegree.trans_lt ?_
    have := natDegree_mul_le (p := Lagrange.basis s v i) (q := Lagrange.basis s v i)
    rw [hb] at this
    exact_mod_cast (by omega : (Lagrange.basis s v i * Lagrange.basis s v i).natDegree < 2 * #s)
  rw [gauss_exact s v L hv hq hdeg hroot horth hdeg2, ← add_sum_erase _ _ hi]
  rw [sum_eq_zero fun j hj => ?_]
  · rw [eval_mul, Lagrange.eval_basis_self hv hi, mul_one, mul_one, add_zero]
  · rw [eval_mul, Lagrange.eval_basis_of_ne (ne_of_mem_erase hj).symm (mem_of_mem_erase hj),
      zero_mul, mul_zero]

/-- The weights sum to `L 1`. -/
theorem sum_weights (hv : Set.InjOn v s) (hs : s.Nonempty) :
    ∑ i ∈ s, weight s v L i = L 1 := by
  have h1 : (1 : F[X]).degree < #s := by
    rw [degree_one]; exact_mod_cast card_pos.2 hs
  rw [apply_of_degree_lt s v L hv h1]
  simp

/-- **Positivity of Gauss weights** for a positive functional. -/
theorem weight_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (s : Finset ι)
    (v : ι → K) (L : K[X] →ₗ[K] K) {q : K[X]} (hv : Set.InjOn v s) (hq : q.Monic)
    (hdeg : q.natDegree = #s) (hroot : ∀ i ∈ s, q.eval (v i) = 0)
    (horth : ∀ r : K[X], r.degree < #s → L (q * r) = 0) (hpos : ∀ p : K[X], p ≠ 0 → 0 < L (p * p))
    {i : ι} (hi : i ∈ s) : 0 < weight s v L i := by
  rw [weight_eq s v L hv hq hdeg hroot horth hi]
  refine hpos _ fun h => ?_
  have := Lagrange.eval_basis_self (s := s) (v := v) hv hi
  rw [h, eval_zero] at this
  exact zero_ne_one this

end GaussQuadrature
