/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Sumcheck
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Sumcheck for multivariate polynomials

We instantiate the abstract sumcheck protocol of `Sumcheck` with a multivariate polynomial
`g ∈ F[x₀, …, x_{n-1}]` whose individual degrees are at most `d`.  The verifier checks the
claim `∑_{x ∈ {0,1}^n} g(x)`.

* `S m g` is the Boolean-cube sum, defined recursively by fixing the first variable to
  `0` and to `1` (`S_eq_sum` identifies it with `∑_{x : Fin m → Bool} g(x)`).
* `V m g rs` is the partial sum once the first variables are fixed to the challenges
  `rs`, oldest first.
* `R m g rs` is the honest round polynomial.  Its degree is at most the individual degree of
  the next variable.

## Main results

* `honest`: these data satisfy `Sumcheck.Honest`.
* `sound`: a false claim about `∑_{x ∈ {0,1}^n} g(x)` is accepted on at most
  `n · d · |F|^{n-1}` of the `|F|^n` challenge sequences, whatever the prover does.
-/

open Finset Polynomial

namespace Sumcheck

variable {F : Type*} [Field F]

/-- Fix the first variable of a polynomial in `m + 1` variables to `r`. -/
noncomputable def fixA (m : ℕ) (r : F) :
    MvPolynomial (Fin (m + 1)) F →ₐ[F] MvPolynomial (Fin m) F :=
  ((Polynomial.aeval (MvPolynomial.C r)).restrictScalars F).comp
    (MvPolynomial.finSuccEquiv F m).toAlgHom

theorem fixA_apply (m : ℕ) (r : F) (p : MvPolynomial (Fin (m + 1)) F) :
    fixA m r p = (MvPolynomial.finSuccEquiv F m p).eval (MvPolynomial.C r) := by
  simp [fixA, Polynomial.coe_aeval_eq_eval]

/-- Fixing a variable is evaluation in the first coordinate. -/
theorem eval_fixA (m : ℕ) (r : F) (x : Fin m → F) (p : MvPolynomial (Fin (m + 1)) F) :
    MvPolynomial.eval x (fixA m r p) = MvPolynomial.eval (Fin.cons r x) p := by
  rw [MvPolynomial.eval_eq_eval_mv_eval', fixA_apply, Polynomial.eval_map,
    ← MvPolynomial.eval_C (f := x) r, Polynomial.eval₂_hom, MvPolynomial.eval_C]

/-- Fixing a variable does not raise the individual degrees of the others. -/
theorem degreeOf_fixA_le (m : ℕ) (r : F) (p : MvPolynomial (Fin (m + 1)) F) (i : Fin m) :
    (fixA m r p).degreeOf i ≤ p.degreeOf i.succ := by
  rw [fixA_apply, eval_eq_sum_range]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [← MvPolynomial.C_pow, MvPolynomial.degreeOf_C, add_zero]
  exact MvPolynomial.degreeOf_coeff_finSuccEquiv p i j

/-- The Boolean-cube sum, as a linear functional. -/
noncomputable def S : ∀ m : ℕ, MvPolynomial (Fin m) F →ₗ[F] F
  | 0 => (MvPolynomial.aeval (Fin.elim0 : Fin 0 → F)).toLinearMap
  | m + 1 => (S m).comp (fixA m 0).toLinearMap + (S m).comp (fixA m 1).toLinearMap

theorem S_succ (m : ℕ) (g : MvPolynomial (Fin (m + 1)) F) :
    S (m + 1) g = S m (fixA m 0 g) + S m (fixA m 1 g) := rfl

/-- `S m g` is the sum of `g` over the Boolean cube. -/
theorem S_eq_sum : ∀ (m : ℕ) (g : MvPolynomial (Fin m) F),
    S m g = ∑ x : Fin m → Bool, MvPolynomial.eval (fun i => if x i then 1 else 0) g
  | 0, g => by
    simp only [S, AlgHom.toLinearMap_apply, univ_unique, sum_singleton]
    exact congrArg (fun f : Fin 0 → F => MvPolynomial.eval f g) (funext fun i => i.elim0)
  | m + 1, g => by
    rw [S_succ, S_eq_sum m, S_eq_sum m, ← (Fin.consEquiv fun _ => Bool).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, eval_fixA]
    congr 1 <;> refine sum_congr rfl fun x _ => ?_ <;> congr 2 <;> funext i <;>
      refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Partial sums once the leading variables are fixed to the challenges `rs` (oldest first). -/
noncomputable def V : ∀ m : ℕ, MvPolynomial (Fin m) F → List F → F
  | 0, g, _ => S 0 g
  | _ + 1, g, [] => S _ g
  | m + 1, g, r :: rs => V m (fixA m r g) rs

/-- The honest round polynomial after the challenges `rs`. -/
noncomputable def R : ∀ m : ℕ, MvPolynomial (Fin m) F → List F → F[X]
  | 0, _, _ => 0
  | m + 1, g, [] => ∑ j ∈ range ((MvPolynomial.finSuccEquiv F m g).natDegree + 1),
      C (S m ((MvPolynomial.finSuccEquiv F m g).coeff j)) * X ^ j
  | m + 1, g, r :: rs => R m (fixA m r g) rs

theorem V_nil : ∀ (m : ℕ) (g : MvPolynomial (Fin m) F), V m g [] = S m g
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem R_eval : ∀ (m : ℕ) (g : MvPolynomial (Fin m) F) (rs : List F) (r : F),
    rs.length < m → (R m g rs).eval r = V m g (rs ++ [r])
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, g, [], r, _ => by
    simp only [R, List.nil_append, V, V_nil, eval_finsetSum, eval_mul, eval_C, eval_pow,
      eval_X]
    rw [fixA_apply, eval_eq_sum_range, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← MvPolynomial.C_pow, mul_comm _ (MvPolynomial.C _), MvPolynomial.C_mul', map_smul,
      smul_eq_mul, mul_comm]
  | m + 1, g, r₀ :: rs, r, h => by
    simp only [R, List.cons_append, V]
    exact R_eval m _ rs r (by simp only [List.length_cons] at h; omega)

theorem R_sum01 : ∀ (m : ℕ) (g : MvPolynomial (Fin m) F) (rs : List F),
    rs.length < m → sum01 (R m g rs) = V m g rs
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, g, [], h => by
    rw [sum01, R_eval _ _ _ _ h, R_eval _ _ _ _ h]
    simp only [List.nil_append, V, V_nil, S_succ]
  | m + 1, g, r₀ :: rs, h => by
    simp only [R, V]
    exact R_sum01 m _ rs (by simp only [List.length_cons] at h; omega)

theorem R_natDegree_le {d : ℕ} : ∀ (m : ℕ) (g : MvPolynomial (Fin m) F),
    (∀ i, g.degreeOf i ≤ d) → ∀ rs : List F, (R m g rs).natDegree ≤ d
  | 0, _, _, _ => by simp [R]
  | m + 1, g, hg, [] => by
    simp only [R]
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    refine natDegree_C_mul_X_pow_le _ _ |>.trans ?_
    rw [mem_range, Nat.lt_succ_iff] at hj
    refine hj.trans ?_
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact hg 0
  | m + 1, g, hg, r :: rs => by
    simp only [R]
    exact R_natDegree_le m _ (fun i => (degreeOf_fixA_le m r g i).trans (hg i.succ)) rs

variable {n d : ℕ} (g : MvPolynomial (Fin n) F)

/-- The honest data of sumcheck for `g`, indexed by prefixes listed most recent first. -/
theorem honest (hg : ∀ i, g.degreeOf i ≤ d) :
    Honest n d (fun l => V n g l.reverse) (fun l => R n g l.reverse) where
  deg l _ := R_natDegree_le n g hg _
  eval l hl r := by
    rw [List.reverse_cons]
    exact R_eval n g _ r (by rwa [List.length_reverse])
  sum l hl := R_sum01 n g _ (by rwa [List.length_reverse])

/-- **Soundness of sumcheck for polynomials.**  If `c ≠ ∑_{x ∈ {0,1}^n} g(x)` and every
individual degree of `g` is at most `d`, then for every prover strategy `P` at most
`n · d · |F|^{n-1}` of the `|F|^n` challenge sequences make the verifier accept. -/
theorem sound_poly [Fintype F] (hg : ∀ i, g.degreeOf i ≤ d) (P : List F → F[X]) {c : F}
    (hc : c ≠ ∑ x : Fin n → Bool, MvPolynomial.eval (fun i => if x i then 1 else 0) g) :
    count P (fun l => V n g l.reverse) d n [] c * Fintype.card F ≤
      n * d * Fintype.card F ^ n := by
  refine sound (honest g hg) P n [] c (by simp) ?_
  simpa [V_nil, S_eq_sum] using hc

/-- The honest prover convinces the verifier of the true sum on every challenge sequence. -/
theorem complete_poly (hg : ∀ i, g.degreeOf i ≤ d) (rs : List F) (hrs : rs.length = n) :
    Acc (fun l => R n g l.reverse) (fun l => V n g l.reverse) d []
      (∑ x : Fin n → Bool, MvPolynomial.eval (fun i => if x i then 1 else 0) g) rs := by
  have := complete (honest g hg) rs [] (by simpa using hrs)
  simpa [V_nil, S_eq_sum] using this

end Sumcheck
