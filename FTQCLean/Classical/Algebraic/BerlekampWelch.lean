/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Algebraic.ReedSolomon

/-!
# The Berlekamp–Welch decoder for Reed–Solomon codes

Let `y` be a received word that differs from the evaluations of a polynomial `f` of degree less
than `k` at the distinct points `α i` in at most `e` positions, where `2 e + k ≤ n`. Berlekamp
and Welch decode `y` by solving the *key equations*

`Q(α i) = y i ⋅ E(α i)` for all `i`, with `E ≠ 0`, `deg E ≤ e`, `deg Q < e + k`,

which are linear in the coefficients of `E` and `Q`, and returning `Q / E`.

* A solution exists: the error locator `E = ∏_{i wrong} (X - α i)` with `Q = f E`
  (`BerlekampWelch.exists_keySolution`).
* Every solution has `Q = f E` (`BerlekampWelch.eq_mul_of_keySolution`): `Q - f E` has degree
  less than `e + k` and vanishes at the at least `n - e ≥ e + k` correct positions.

Hence the decoder, which picks any solution of the linear system, returns `f`
(`BerlekampWelch.decode_eq`), and re-evaluating corrects every error pattern of weight at most
`(n - k) / 2` in a Reed–Solomon codeword (`BerlekampWelch.decodeWord_eq`), half the distance
`n - k + 1`.

## References

* L. R. Welch and E. R. Berlekamp, *Error correction for algebraic block codes*, US Patent
  4,633,470 (1986).
* P. Gemmell and M. Sudan, *Highly resilient correctors for polynomials*, Inf. Process. Lett. 43,
  169 (1992).
-/

open Finset Function Polynomial

namespace BerlekampWelch

variable {K ι : Type*} [Field K] [Fintype ι]

/-- `(E, Q)` solves the Berlekamp–Welch key equations for the received word `y`. -/
def IsKeySolution (α : ι → K) (y : ι → K) (e k : ℕ) (E Q : K[X]) : Prop :=
  E ≠ 0 ∧ E.natDegree ≤ e ∧ Q.degree < (e + k : ℕ) ∧ ∀ i, Q.eval (α i) = y i * E.eval (α i)

theorem degree_mul_lt {f E : K[X]} {e k : ℕ} (hf : f.degree < k) (hE : E.natDegree ≤ e) :
    (f * E).degree < (e + k : ℕ) := by
  by_cases hf0 : f = 0
  · simp [hf0]
  by_cases hE0 : E = 0
  · simp [hE0]
  have hfk : f.natDegree < k := (natDegree_lt_iff_degree_lt hf0).2 hf
  rw [degree_eq_natDegree (mul_ne_zero hf0 hE0), natDegree_mul hf0 hE0]
  exact_mod_cast (by omega : f.natDegree + E.natDegree < e + k)

variable [DecidableEq K] {α : ι → K}

/-- **The error locator solves the key equations.** -/
theorem exists_keySolution {f : K[X]} {k e : ℕ} (hf : f.degree < k) {y : ι → K}
    (herr : #{i | y i ≠ f.eval (α i)} ≤ e) :
    ∃ E Q, IsKeySolution α y e k E Q := by
  classical
  set S : Finset ι := {i | y i ≠ f.eval (α i)}
  set E : K[X] := ∏ i ∈ S, (X - C (α i))
  have hEm : E.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i)
  have hEdeg : E.natDegree = #S := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i)]
    simp
  refine ⟨E, f * E, hEm.ne_zero, by omega, degree_mul_lt hf (by omega), fun i => ?_⟩
  rw [eval_mul]
  by_cases hi : i ∈ S
  · have : E.eval (α i) = 0 := by
      rw [eval_prod]
      exact prod_eq_zero hi (by simp)
    rw [this, mul_zero, mul_zero]
  · have : y i = f.eval (α i) := by simpa [S] using hi
    rw [this]

/-- **Every solution of the key equations divides out to `f`**: `Q = f E`. -/
theorem eq_mul_of_keySolution (hα : Injective α) {f : K[X]} {k e : ℕ} (hf : f.degree < k)
    {y : ι → K} (herr : #{i | y i ≠ f.eval (α i)} ≤ e) (hn : 2 * e + k ≤ Fintype.card ι)
    {E Q : K[X]} (hEQ : IsKeySolution α y e k E Q) : Q = f * E := by
  classical
  obtain ⟨-, hE, hQ, heq⟩ := hEQ
  set R := Q - f * E
  have hR : R.degree < (e + k : ℕ) :=
    lt_of_le_of_lt (degree_sub_le _ _) (max_lt hQ (degree_mul_lt hf hE))
  by_contra hne
  have hR0 : R ≠ 0 := sub_ne_zero.2 hne
  have hRdeg : R.natDegree < e + k := (natDegree_lt_iff_degree_lt hR0).2 hR
  have hzero : ({i | y i = f.eval (α i)} : Finset ι) ⊆ ({i | R.eval (α i) = 0} : Finset ι) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    simp only [R, eval_sub, eval_mul, heq i, hi, sub_self]
  have h1 := card_le_card hzero
  have h2 := card_filter_eval_eq_zero_le_natDegree hα hR0
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset ι))
    (fun i => y i = f.eval (α i))
  rw [card_univ] at h3
  have h4 : #{i | ¬ y i = f.eval (α i)} ≤ e := herr
  omega

open scoped Classical in
/-- **The Berlekamp–Welch decoder**: `Q / E` for any solution `(E, Q)` of the key equations
(a linear system in the coefficients of `E` and `Q`), and `0` if there is none. -/
noncomputable def decode (α : ι → K) (y : ι → K) (e k : ℕ) : K[X] :=
  if h : ∃ E Q, IsKeySolution α y e k E Q then h.choose_spec.choose / h.choose else 0

/-- **The Berlekamp–Welch decoder is correct**: it recovers `f` from any received word with at
most `e` errors, when `2 e + k ≤ n`. -/
theorem decode_eq (hα : Injective α) {f : K[X]} {k e : ℕ} (hf : f.degree < k) {y : ι → K}
    (herr : #{i | y i ≠ f.eval (α i)} ≤ e) (hn : 2 * e + k ≤ Fintype.card ι) :
    decode α y e k = f := by
  classical
  have hex := exists_keySolution (α := α) hf herr
  rw [decode]
  split_ifs
  have hsol := hex.choose_spec.choose_spec
  rw [eq_mul_of_keySolution hα hf herr hn hsol]
  exact mul_div_cancel_right₀ f hsol.1

/-- The decoded word: the evaluations of the decoded polynomial. -/
noncomputable def decodeWord (α : ι → K) (y : ι → K) (e k : ℕ) : ι → K :=
  fun i => (decode α y e k).eval (α i)

/-- **Reed–Solomon codes are decoded up to half their distance.** If `x` is a codeword of the
Reed–Solomon code of dimension `k` and `y` differs from `x` in at most `e` positions, with
`2 e + k ≤ n`, the Berlekamp–Welch decoder returns `x`. -/
theorem decodeWord_eq (hα : Injective α) {k e : ℕ} {x y : ι → K} (hx : x ∈ reedSolomon α k)
    (hxy : hammingDist y x ≤ e) (hn : 2 * e + k ≤ Fintype.card ι) :
    decodeWord α y e k = x := by
  classical
  obtain ⟨f, hf, hfx⟩ := mem_reedSolomon.1 hx
  have herr : #{i | y i ≠ f.eval (α i)} ≤ e := by
    refine le_trans (le_of_eq ?_) hxy
    simp only [hfx, hammingDist]
  funext i
  rw [decodeWord, decode_eq hα hf herr hn, hfx]

end BerlekampWelch
