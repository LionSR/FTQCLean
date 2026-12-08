/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Interpolation at zero in the Aharonov–Ben-Or polynomial code

The logical label of a polynomial word is its evaluation at zero.
Here the same Lagrange weights reconstruct products and underpin the
row-wise degree reduction in preprint §§5.2–5.3. Physical fault spread
is not implied by the algebraic identities.
-/

open Finset Polynomial
open scoped BigOperators Polynomial

namespace FTQCLean.AharonovBenOr

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

/-- Linear reconstruction weights for the zero evaluation, using all
the given nodes. -/
noncomputable def zeroWeight (α : I → K) (j : I) : K :=
  (Lagrange.basis Finset.univ α j).eval 0

/-- Equation (5.11) of the preprint, with the strict degree condition
and the actual interpolation nodes explicit. -/
theorem sum_zeroWeight_eval (α : I → K) (hα : Function.Injective α)
    (f : K[X]) (hf : f.degree < Fintype.card I) :
    (∑ j, zeroWeight α j * f.eval (α j)) = f.eval 0 := by
  have he := Lagrange.eq_interpolate (s := (univ : Finset I)) (v := α)
    hα.injOn (by simpa only [Finset.card_univ] using hf)
  nth_rw 2 [he]
  simp [zeroWeight, Lagrange.interpolate, eval_finsetSum, mul_comm]

/-- Logical label reconstructed from a pointwise product. The
condition on the sum of degrees must be enforced before using the
transversal multiplication identity. -/
theorem sum_zeroWeight_eval_mul (α : I → K) (hα : Function.Injective α)
    (f g : K[X]) (hfg : (f * g).degree < Fintype.card I) :
    (∑ j, zeroWeight α j * (f.eval (α j) * g.eval (α j))) = f.eval 0 * g.eval 0 := by
  simpa only [eval_mul] using sum_zeroWeight_eval α hα (f * g) hfg

/-- The weighted cubic phase is constant on each triple of polynomial
code cosets when their product stays in the reconstruction range. -/
theorem sum_zeroWeight_eval_triple (α : I → K) (hα : Function.Injective α)
    (f g h : K[X]) (hdeg : (f * g * h).degree < Fintype.card I) :
    (∑ j, zeroWeight α j * (f.eval (α j) * g.eval (α j) * h.eval (α j))) =
      f.eval 0 * g.eval 0 * h.eval 0 := by
  simpa only [eval_mul] using sum_zeroWeight_eval α hα (f * g * h) hdeg

omit [DecidableEq I] in
theorem poly_mul_in_range {d e : Nat} {f g : K[X]}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ e) (hde : d + e < Fintype.card I) :
    (f * g).degree < Fintype.card I := by
  exact (degree_le_of_natDegree_le (natDegree_mul_le.trans (Nat.add_le_add hf hg))).trans_lt
    (by exact_mod_cast hde)

end FTQCLean.AharonovBenOr
