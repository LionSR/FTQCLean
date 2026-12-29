/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Register.Support
import FTQCLean.ForMathlib.Coding.Hamming
import FTQCLean.Binary.F2
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Dicke states and low-weight observables

A Dicke state is the normalized sum over a binary Hamming sphere. Any
observable supported on `S` has expectation polynomial in the sphere
weight with degree at most `#S`. Matrix elements vanish between spheres
more than `#S` apart.

This is the binary version of the mechanism in Ouyang
(arXiv:1604.07925, Lemma 4.1 and Theorem 5.1). The proof peels off one
coordinate at a time by averaging over the unused sites. It works on
the full grid, including spheres meeting the ends of the weight range.
-/

open Finset Matrix Polynomial

namespace Dicke

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- All words of a given Hamming weight. -/
def shell (ι : Type*) [Fintype ι] [DecidableEq ι] (w : ℕ) : Finset (ι → F2) :=
  univ.filter fun y => hammingNorm y = w

@[simp] theorem mem_shell {w : ℕ} {y : ι → F2} :
    y ∈ shell ι w ↔ hammingNorm y = w := by simp [shell]

@[simp] theorem card_shell (ι : Type*) [Fintype ι] [DecidableEq ι] (w : ℕ) :
    (shell ι w).card = (Fintype.card ι).choose w := by
  simpa [shell, F2, ZMod.card] using card_hammingDist_eq (0 : ι → F2) w

private def bit (y : ι → F2) (i : ι) : ℂ := if y i ≠ 0 then 1 else 0

omit [DecidableEq ι] in
private theorem total_bit (y : ι → F2) :
    ∑ i, bit y i = (hammingNorm y : ℂ) := by
  simp only [bit, sum_boole, hammingNorm]

private theorem unused (S : Finset ι) (f : (ι → F2) → ℂ)
    (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y)
    {i : ι} (hi : i ∉ S) (w : ℕ) :
    (Sᶜ.card : ℂ) * ∑ x ∈ shell ι w, bit x i * f x =
      (w : ℂ) * (∑ x ∈ shell ι w, f x) -
        ∑ x ∈ shell ι w, (∑ j ∈ S, bit x j) * f x := by
  have hav (j : ι) (hj : j ∈ Sᶜ) :
      ∑ x ∈ shell ι w, bit x i * f x = ∑ x ∈ shell ι w, bit x j * f x := by
    let e := Equiv.swap i j
    let p : Equiv.Perm (ι → F2) := e.arrowCongr (Equiv.refl _)
    have he (x : ι → F2) : p x = x ∘ e := by
      simp [p, e, Equiv.arrowCongr, Equiv.symm_swap]
    refine Finset.sum_equiv p (fun x => by
      rw [he, mem_shell, mem_shell, hammingNorm_comp_equiv]) fun x _ => ?_
    have hf' : f x = f (p x) := hf _ _ fun k hk => by
      rw [he, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
        (show k ≠ i by rintro rfl; exact hi hk)
        (show k ≠ j by rintro rfl; exact mem_compl.mp hj hk)]
    rw [hf', he]
    simp [bit, e]
  rw [← nsmul_eq_mul, ← sum_const, sum_congr (s₁ := Sᶜ) rfl hav, sum_comm,
    Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_mul, ← sub_mul, ← mem_shell.mp hx, ← total_bit,
    ← sum_add_sum_compl S, add_sub_cancel_left]

/-- The average of any local function over the weight-`w` sphere is
a polynomial of degree at most the number of sites it reads. -/
theorem exists_polynomial_of_local (S : Finset ι) (f : (ι → F2) → ℂ)
    (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ S.card ∧ ∀ w : ℕ,
      ∑ x ∈ shell ι w, f x = ((shell ι w).card : ℂ) * p.eval (w : ℂ) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨C (f 0), by simp, fun w => ?_⟩
    rw [sum_congr rfl (fun x _ => hf x 0 (by simp)), sum_const, nsmul_eq_mul, eval_C]
  | @insert i S hi ih =>
    let g (a : F2) (x : ι → F2) := f (Function.update x i a)
    let h (x : ι → F2) := g 1 x - g 0 x
    let k (x : ι → F2) := (∑ j ∈ S, bit x j) * h x
    have hg (a : F2) (x y : ι → F2) (he : ∀ j ∈ S, x j = y j) : g a x = g a y := by
      refine hf _ _ fun j hj => ?_
      by_cases hj' : j = i
      · simp [hj']
      · simp [hj', he j ((mem_insert.mp hj).resolve_left hj')]
    have hh (x y : ι → F2) (he : ∀ j ∈ S, x j = y j) : h x = h y := by
      unfold h
      rw [hg 1 x y he, hg 0 x y he]
    have hk (x y : ι → F2) (he : ∀ j ∈ S, x j = y j) : k x = k y := by
      unfold k
      rw [hh x y he]
      exact congrArg (· * h y) (sum_congr rfl fun j hj => by simp [bit, he j hj])
    obtain ⟨p, hp, ep⟩ := ih _ (hg 0)
    obtain ⟨q, hq, eq⟩ := ih _ hh
    obtain ⟨r, hr, er⟩ := ih _ hk
    let a := (Sᶜ.card : ℂ)
    have ha : a ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ⟨i, mem_compl.mpr hi⟩).ne'
    refine ⟨p + C a⁻¹ * (X * q - r), ?_, fun w => ?_⟩
    · rw [card_insert_of_notMem hi]
      refine natDegree_add_le _ _ |>.trans (max_le (by omega)
        ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ (by omega)))))
      exact (natDegree_mul_le.trans (by rw [natDegree_X]; omega))
    · have ef (x : ι → F2) : f x = g 0 x + bit x i * h x := by
        have hid : g (x i) x = f x := by simp [g]
        by_cases hx : x i = 0
        · simpa [hx, bit] using hid.symm
        · have hx' := F2.eq_one_of_ne_zero hx
          simpa [hx', bit, h] using hid.symm
      have hu := unused S h hh hi w
      change a * _ = _ - ∑ x ∈ shell ι w, k x at hu
      rw [eq, er] at hu
      rw [sum_congr rfl (fun x _ => ef x), sum_add_distrib, ep, eval_add, eval_mul,
        eval_C, eval_sub, eval_mul, eval_X]
      field_simp
      linear_combination hu

private def row (g : ℕ) (E : Matrix (ι → F2) (ι → F2) ℂ) (x : ι → F2) : ℂ :=
  ∑ y ∈ shell ι (hammingNorm x + g), E x y

private theorem row_local (g : ℕ) {S : Finset ι} {E : Matrix (ι → F2) (ι → F2) ℂ}
    (he : E.IsSupportedOn S) (x z : ι → F2) (h : ∀ i ∈ S, x i = z i) :
    row g E x = row g E z := by
  unfold row shell
  rw [sum_filter, sum_filter]
  let e := Equiv.addRight (z - x)
  refine Fintype.sum_equiv e _ _ fun y => ?_
  have hin (i : ι) (hi : i ∈ S) : y i = e y i := by
    simp [e, h i hi]
  have hout (i : ι) : x i = y i ↔ z i = e y i := by
    change x i = y i ↔ z i = y i + (z i - x i)
    rw [← add_sub_assoc, eq_sub_iff_add_eq, add_comm (y i), add_right_inj]
  rw [he.apply_eq h hin (fun i _ => hout i)]
  by_cases ha : ∀ i ∉ S, x i = y i
  · have hw : hammingNorm x + hammingNorm (e y) = hammingNorm z + hammingNorm y := by
      have hu (u : ι → F2) :
          hammingNorm u = ∑ i, if u i ≠ 0 then 1 else 0 := by
        simp only [hammingNorm, sum_boole, Nat.cast_id]
      simp only [hu, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · rw [h i hi, hin i hi]
      · rw [ha i hi, ← (hout i).mp (ha i hi), add_comm]
    have hh : hammingNorm y = hammingNorm x + g ↔
        hammingNorm (e y) = hammingNorm z + g := by omega
    simp only [hh]
  · push Not at ha
    obtain ⟨i, hi, hi'⟩ := ha
    simp [he.apply_eq_zero hi (mt (hout i).mpr hi')]

/-- Matrix whose columns are normalized Dicke states of the given
weights. A column of weight above the length is zero. -/
noncomputable def table (ι : Type*) [Fintype ι] [DecidableEq ι] (w : α → ℕ) :
    Matrix (ι → F2) α ℂ :=
  Matrix.of fun x a => if x ∈ shell ι (w a) then
    (Real.sqrt ((shell ι (w a)).card : ℝ) : ℂ)⁻¹ else 0

private theorem entry (w : α → ℕ) (E : Matrix (ι → F2) (ι → F2) ℂ) (a b : α) :
    ((table ι w)ᴴ * E * table ι w) a b =
      (Real.sqrt ((shell ι (w a)).card : ℝ) : ℂ)⁻¹ *
      (Real.sqrt ((shell ι (w b)).card : ℝ) : ℂ)⁻¹ *
      ∑ x ∈ shell ι (w a), ∑ y ∈ shell ι (w b), E x y := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, sum_mul]
  rw [sum_comm]
  simp only [table, Matrix.of_apply, shell, mem_filter, mem_univ, true_and, sum_filter,
    Finset.mul_sum, Complex.star_def, apply_ite, map_inv₀, Complex.conj_ofReal, map_zero,
    ite_mul, zero_mul, mul_zero]
  refine sum_congr rfl fun x _ => ?_
  split
  · refine sum_congr rfl fun y _ => ?_
    split <;> ring
  · simp

/-- Different weights cannot mix if the gap exceeds the operator's
support. -/
theorem entry_zero {S : Finset ι} {E : Matrix (ι → F2) (ι → F2) ℂ}
    (he : E.IsSupportedOn S) {w : α → ℕ} {a b : α}
    (h : w a + S.card < w b ∨ w b + S.card < w a) :
    ((table ι w)ᴴ * E * table ι w) a b = 0 := by
  rw [entry]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_)
  apply he.1
  by_contra! hd
  have hxy : hammingDist x y ≤ S.card := card_le_card fun i hi => by
    by_contra hi'
    exact (mem_filter.mp hi).2 (hd i hi')
  have hx' := mem_shell.mp hx
  have hy' := mem_shell.mp hy
  have ha := hammingDist_triangle x y 0
  have hb := hammingDist_triangle y x 0
  rw [hammingDist_comm y x] at hb
  simp only [hammingDist_zero_right] at ha hb
  omega

/-- Square root of the size ratio of shells at a fixed offset.
This normalization gives a polynomial matrix element even for
transitions between distinct weights. -/
noncomputable def ratio (n g a : ℕ) : ℝ :=
  Real.sqrt (n.choose (a + g) : ℝ) / Real.sqrt (n.choose a : ℝ)

/-- Polynomial representing the total transition out of each input
shell divided by the size of that input shell. This convention also
specifies the polynomial at the upper edge where the target is empty. -/
def Transition (g : ℕ) (E : Matrix (ι → F2) (ι → F2) ℂ) (p : Polynomial ℂ) : Prop :=
  ∀ k : ℕ, (∑ x ∈ shell ι k, ∑ y ∈ shell ι (k + g), E x y) =
    ((shell ι k).card : ℂ) * p.eval (k : ℂ)

/-- A fixed-offset transition polynomial has degree at most the support size. -/
theorem exists_transition_polynomial (g : ℕ) {S : Finset ι}
    {E : Matrix (ι → F2) (ι → F2) ℂ} (he : E.IsSupportedOn S) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ S.card ∧ Transition g E p := by
  obtain ⟨p, hp, ep⟩ := exists_polynomial_of_local S (row g E) (row_local g he)
  refine ⟨p, hp, fun k => ?_⟩
  rw [← ep]
  exact sum_congr rfl fun x hx => by rw [row, mem_shell.mp hx]

/-- On physical shells the polynomial gives the matrix element
multiplied by the square root of the shell size ratio. -/
theorem Transition.entry_eq {g : ℕ} {E : Matrix (ι → F2) (ι → F2) ℂ} {p : Polynomial ℂ}
    (ep : Transition g E p) (w : α → ℕ) (a b : α)
    (h : w b = w a + g) (hw : w b ≤ Fintype.card ι) :
    (ratio (Fintype.card ι) g (w a) : ℂ) * ((table ι w)ᴴ * E * table ι w) a b =
      p.eval (w a : ℂ) := by
  have he := ep (w a)
  rw [← h] at he
  have hc : 0 < ((shell ι (w a)).card : ℝ) := by
    rw [card_shell]
    exact_mod_cast Nat.choose_pos (by omega)
  have hc' : 0 < ((shell ι (w b)).card : ℝ) := by
    rw [card_shell]
    exact_mod_cast Nat.choose_pos hw
  have hr : ratio (Fintype.card ι) g (w a) =
      Real.sqrt ((shell ι (w b)).card : ℝ) / Real.sqrt ((shell ι (w a)).card : ℝ) := by
    rw [card_shell, card_shell, h, ratio]
  rw [entry, he, hr, Complex.ofReal_div]
  have hs : ((Real.sqrt ((shell ι (w a)).card : ℝ) : ℂ)) ^ 2 =
      ((shell ι (w a)).card : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hc.le, Complex.ofReal_natCast]
  rw [← hs]
  field_simp

/-- The expectation of a local observable in a normalized Dicke state
is polynomial in its weight. -/
theorem exists_polynomial {S : Finset ι} {E : Matrix (ι → F2) (ι → F2) ℂ}
    (he : E.IsSupportedOn S) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ S.card ∧
      ∀ (w : α → ℕ) (a : α), w a ≤ Fintype.card ι →
        ((table ι w)ᴴ * E * table ι w) a a = p.eval (w a : ℂ) := by
  obtain ⟨p, hp, ep⟩ := exists_transition_polynomial 0 he
  refine ⟨p, hp, fun w a hw => ?_⟩
  have hc : 0 < ((Fintype.card ι).choose (w a) : ℝ) := by exact_mod_cast Nat.choose_pos hw
  simpa [ratio, (Real.sqrt_pos.2 hc).ne'] using ep.entry_eq w a a rfl hw

/-- Each column on the physical weight grid is normalized. -/
theorem entry_self {w : α → ℕ} {a : α} (ha : w a ≤ Fintype.card ι) :
    ((table ι w)ᴴ * table ι w) a a = 1 := by
  have hc : (shell ι (w a)).card ≠ 0 := by
    rw [card_shell]
    exact (Nat.choose_pos ha).ne'
  rw [← Matrix.mul_one (table ι w)ᴴ, entry]
  have hs (x : ι → F2) (hx : x ∈ shell ι (w a)) :
      ∑ y ∈ shell ι (w a), (1 : Matrix (ι → F2) _ ℂ) x y = 1 := by
    simp [Matrix.one_apply, hx]
  rw [sum_congr rfl hs, sum_const, nsmul_eq_mul, mul_one, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hc)]

/-- Only the vacuum Dicke state has a nonzero vacuum amplitude. -/
theorem table_zero (w : α → ℕ) (a : α) :
    table ι w 0 a = if w a = 0 then 1 else 0 := by
  by_cases ha : w a = 0
  · simp [table, ha]
  · simp [table, ha, Ne.symm ha]

end Dicke
