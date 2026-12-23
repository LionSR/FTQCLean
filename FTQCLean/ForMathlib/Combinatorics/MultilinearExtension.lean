/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.SharpSATSumcheck

/-!
# Multilinear extensions

Every function `f : {0,1}^n → F` has a unique *multilinear* polynomial extension
`f̃(x) = ∑_b f(b) ∏_i (b_i x_i + (1 - b_i)(1 - x_i))`, i.e. one with every individual degree at
most `1` that agrees with `f` on the Boolean cube.  Multilinear extensions are the basic
encoding in sumcheck-based proof systems (GKR, Spartan, …).

## Main results

* `eval_eqPoly`: the Lagrange basis polynomial `eq_b` is the indicator of `b` on the cube.
* `eval_mle`: `f̃ = f` on the cube; `degreeOf_mle_le`: `f̃` is multilinear.
* `eq_zero_of_cube`: a multilinear polynomial vanishing on the cube is zero.
* `mle_unique`: hence the multilinear extension is unique.
* `mle_sound`: sumcheck on `f̃` checks `∑_b f(b)` with soundness error `n / |F|`.
-/

open Finset

namespace Sumcheck

variable {n : ℕ} {F : Type*} [Field F]

/-- The multilinear Lagrange basis polynomial of the Boolean point `b`. -/
noncomputable def eqPoly (b : Fin n → Bool) : MvPolynomial (Fin n) F :=
  ∏ i, if b i then MvPolynomial.X i else 1 - MvPolynomial.X i

/-- The multilinear extension of `f : {0,1}^n → F`. -/
noncomputable def mle (f : (Fin n → Bool) → F) : MvPolynomial (Fin n) F :=
  ∑ b, MvPolynomial.C (f b) * eqPoly b

theorem eval_eqPoly (x b : Fin n → Bool) :
    MvPolynomial.eval (pt x) (eqPoly (F := F) b) = if x = b then 1 else 0 := by
  classical
  have h : ∀ i, MvPolynomial.eval (pt x)
      (if b i then MvPolynomial.X i else 1 - MvPolynomial.X i : MvPolynomial (Fin n) F) =
      if x i = b i then 1 else 0 := by
    intro i
    cases hb : b i <;> cases hx : x i <;> simp [pt, hx]
  rw [eqPoly, map_prod]
  simp only [h]
  rw [Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h => funext h, fun h i => congrFun h i⟩

/-- **Exactness on the cube.** -/
theorem eval_mle (f : (Fin n → Bool) → F) (x : Fin n → Bool) :
    MvPolynomial.eval (pt x) (mle f) = f x := by
  classical
  simp only [mle, map_sum, map_mul, MvPolynomial.eval_C, eval_eqPoly, mul_ite, mul_one,
    mul_zero]
  rw [sum_ite_eq]
  simp

theorem degreeOf_eqPoly_le (b : Fin n → Bool) (i : Fin n) :
    (eqPoly (F := F) b).degreeOf i ≤ 1 := by
  classical
  refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
  have hX : ∀ j, (MvPolynomial.X (R := F) j).degreeOf i ≤ if j = i then 1 else 0 := by
    intro j
    rw [MvPolynomial.degreeOf_X]
    split_ifs <;> simp_all
  have hj : ∀ j, (if b j then MvPolynomial.X j else 1 - MvPolynomial.X j :
      MvPolynomial (Fin n) F).degreeOf i ≤ if j = i then 1 else 0 := by
    intro j
    by_cases h1 : b j = true
    · simp only [h1, ↓reduceIte]; exact hX j
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ (hX j))
      rw [MvPolynomial.degreeOf_one]; exact Nat.zero_le _
  refine (sum_le_sum fun j _ => hj j).trans ?_
  rw [sum_ite_eq']
  simp

/-- **The multilinear extension is multilinear.** -/
theorem degreeOf_mle_le (f : (Fin n → Bool) → F) (i : Fin n) : (mle f).degreeOf i ≤ 1 := by
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun b _ => ?_)
  exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (degreeOf_eqPoly_le b i)

theorem pt_cons (c : Bool) (x : Fin n → Bool) :
    (pt (F := F) (Fin.cons c x : Fin (n + 1) → Bool)) =
      Fin.cons (if c then 1 else 0) (pt x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [pt]

/-- **Uniqueness.**  A multilinear polynomial vanishing on the Boolean cube is zero. -/
theorem eq_zero_of_cube : ∀ {n : ℕ} (p : MvPolynomial (Fin n) F), (∀ i, p.degreeOf i ≤ 1) →
    (∀ x : Fin n → Bool, MvPolynomial.eval (pt x) p = 0) → p = 0
  | 0, p, _, h0 => by
    rw [MvPolynomial.eq_C_of_isEmpty p] at h0 ⊢
    have := h0 Fin.elim0
    rw [MvPolynomial.eval_C] at this
    rw [this, map_zero]
  | n + 1, p, hp, h0 => by
    set q := MvPolynomial.finSuccEquiv F n p with hq
    have hdeg : q.natDegree ≤ 1 := by
      rw [hq, MvPolynomial.natDegree_finSuccEquiv]; exact hp 0
    have hform := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
    have heval : ∀ (y : F) (s : Fin n → F), MvPolynomial.eval (Fin.cons y s) p =
        MvPolynomial.eval s (q.coeff 0) + y * MvPolynomial.eval s (q.coeff 1) := by
      intro y s
      rw [MvPolynomial.eval_eq_eval_mv_eval', ← hq, hform]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp; ring
    have hd : ∀ k i, (q.coeff k).degreeOf i ≤ 1 := fun k i =>
      (MvPolynomial.degreeOf_coeff_finSuccEquiv p i k).trans (hp i.succ)
    have ha : q.coeff 0 = 0 := eq_zero_of_cube _ (hd 0) fun x => by
      have := h0 (Fin.cons false x)
      rw [pt_cons, heval] at this
      simpa using this
    have hb : q.coeff 1 = 0 := eq_zero_of_cube _ (hd 1) fun x => by
      have := h0 (Fin.cons true x)
      rw [pt_cons, heval, ha] at this
      simpa using this
    have : q = 0 := by rw [hform, ha, hb]; simp
    exact (MvPolynomial.finSuccEquiv F n).injective (by rw [← hq, this, map_zero])

/-- **Uniqueness of the multilinear extension.** -/
theorem mle_unique (f : (Fin n → Bool) → F) (p : MvPolynomial (Fin n) F)
    (hp : ∀ i, p.degreeOf i ≤ 1) (hf : ∀ x, MvPolynomial.eval (pt x) p = f x) : p = mle f := by
  rw [← sub_eq_zero]
  refine eq_zero_of_cube _ (fun i => (MvPolynomial.degreeOf_sub_le _ _ _).trans
    (max_le (hp i) (degreeOf_mle_le f i))) fun x => ?_
  rw [map_sub, hf, eval_mle, sub_self]

/-- **Sumcheck on a multilinear extension.**  A wrong claim about `∑_b f(b)` is accepted on at
most `n · |F|^{n-1}` of the `|F|^n` challenge sequences. -/
theorem mle_sound [Fintype F] (f : (Fin n → Bool) → F) (P : List F → Polynomial F) {c : F}
    (hc : c ≠ ∑ b, f b) :
    count P (fun l => V n (mle f) l.reverse) 1 n [] c * Fintype.card F ≤
      n * 1 * Fintype.card F ^ n := by
  refine sound_poly (mle f) (degreeOf_mle_le f) P ?_
  have : ∑ x : Fin n → Bool, MvPolynomial.eval (fun i => if x i then 1 else 0) (mle f) =
      ∑ b, f b := sum_congr rfl fun x _ => eval_mle f x
  rwa [this]

end Sumcheck
