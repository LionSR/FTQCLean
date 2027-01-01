/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Algebraic.ReedSolomon

/-!
# Sudan's list decoding of Reed–Solomon codes

Unique decoding of a Reed–Solomon code of dimension `k = κ + 1` stops at `(n - k) / 2` errors
(`FTQCLean.Classical.Algebraic.BerlekampWelch`). Sudan's algorithm goes further by returning a short
*list* of candidates. Fix a weighted degree `D` and a list size `ℓ`, and consider the bivariate
polynomials

`Q(X, Y) = ∑_{(a, j) ∈ M} c_{a j} X^a Y^j`, `M = {(a, j) : j ≤ ℓ, a + j κ ≤ D}`.

* **Interpolation.** If `n < |M|`, some nonzero `Q` vanishes at all `n` points `(α i, y i)`: this
  is a homogeneous linear system with more unknowns than equations
  (`Sudan.exists_interpolant`).
* **Root finding.** If a polynomial `f` of degree at most `κ` agrees with `y` in more than `D`
  positions, then `Q(X, f(X))` has degree at most `D` and more than `D` roots, so it vanishes and
  `Y - f(X)` divides `Q` (`Sudan.eval_interpolant_eq_zero`).

So at most `ℓ` polynomials of degree at most `κ` agree with `y` in more than `D` positions, and
they are the roots of `Q` in `K[X]` (`Sudan.card_list_le`): Reed–Solomon codes are list-decodable
up to `n - D - 1` errors with lists of size `ℓ` (`Sudan.card_codeword_list_le`). The count
`2 |M| = (ℓ + 1)(2 D + 2 - ℓ κ)` (`Sudan.two_mul_card_monomials`) allows `D ≈ √(2 n κ)`,
beyond half the distance when the rate is small.

## References

* M. Sudan, *Decoding of Reed Solomon codes beyond the error-correction bound*, J. Complexity 13,
  180 (1997).
* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, §17.2.
-/

open Finset Function Polynomial Module

namespace Sudan

/-- The monomials `X^a Y^j` of `(1, κ)`-weighted degree at most `D` and `Y`-degree at most `ℓ`. -/
def monomials (D ℓ κ : ℕ) : Finset (ℕ × ℕ) :=
  {p ∈ range (D + 1) ×ˢ range (ℓ + 1) | p.1 + p.2 * κ ≤ D}

theorem mem_monomials {D ℓ κ : ℕ} {p : ℕ × ℕ} :
    p ∈ monomials D ℓ κ ↔ p.2 ≤ ℓ ∧ p.1 + p.2 * κ ≤ D := by
  simp only [monomials, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨by omega, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨by omega, by omega⟩, h'⟩

/-- **The number of monomials**: `2 |M| = (ℓ + 1)(2 D + 2 - ℓ κ)` when `ℓ κ ≤ D`. -/
theorem two_mul_card_monomials {D ℓ κ : ℕ} (h : ℓ * κ ≤ D) :
    2 * #(monomials D ℓ κ) + ℓ * (ℓ + 1) * κ = (ℓ + 1) * (2 * D + 2) := by
  have hfib : #(monomials D ℓ κ) = ∑ j ∈ range (ℓ + 1), (D + 1 - j * κ) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := range (ℓ + 1)) fun p hp => by
      simp only [mem_coe, mem_monomials, mem_range] at hp ⊢; omega]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show ({p ∈ monomials D ℓ κ | p.2 = j} : Finset (ℕ × ℕ)) =
        range (D + 1 - j * κ) ×ˢ {j} by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_monomials, mem_product, mem_range, mem_singleton]
      constructor
      · rintro ⟨⟨-, h2⟩, rfl⟩; exact ⟨by omega, rfl⟩
      · rintro ⟨h1, rfl⟩; exact ⟨⟨by omega, by omega⟩, rfl⟩,
      card_product, card_range, card_singleton, mul_one]
  have hsum : ∑ j ∈ range (ℓ + 1), (D + 1 - j * κ) + ∑ j ∈ range (ℓ + 1), j * κ =
      (ℓ + 1) * (D + 1) := by
    rw [← sum_add_distrib, sum_congr rfl fun j hj => by
      have : j * κ ≤ ℓ * κ := Nat.mul_le_mul_right _ (by rw [mem_range] at hj; omega)
      exact Nat.sub_add_cancel (by omega : j * κ ≤ D + 1), sum_const, card_range, smul_eq_mul]
  have hgauss : ∑ j ∈ range (ℓ + 1), j * κ * 2 = (ℓ + 1) * ℓ * κ := by
    rw [← sum_mul, ← sum_mul, mul_right_comm, sum_range_id_mul_two, Nat.add_sub_cancel]
  rw [hfib]
  have : 2 * ∑ j ∈ range (ℓ + 1), j * κ = ℓ * (ℓ + 1) * κ := by
    rw [mul_comm, sum_mul, hgauss]; ring
  have : (ℓ + 1) * (2 * D + 2) = 2 * ((ℓ + 1) * (D + 1)) := by ring
  omega

variable {K ι : Type*} [Field K] [Fintype ι]

/-- The interpolation map: the coefficients `c` of `Q` to the values `Q(α i, y i)`. -/
def interp (α y : ι → K) (M : Finset (ℕ × ℕ)) : (M → K) →ₗ[K] (ι → K) where
  toFun c i := ∑ p : M, c p * (α i ^ p.val.1 * y i ^ p.val.2)
  map_add' c c' := by ext i; simp [add_mul, sum_add_distrib]
  map_smul' a c := by ext i; simp [mul_sum, mul_assoc]

/-- The bivariate polynomial with coefficients `c`, as a polynomial in `Y` over `K[X]`. -/
noncomputable def poly {M : Finset (ℕ × ℕ)} (c : M → K) : K[X][X] :=
  ∑ p : M, monomial p.val.2 (monomial p.val.1 (c p))

theorem coeff_coeff_poly {M : Finset (ℕ × ℕ)} (c : M → K) (q : M) :
    ((poly c).coeff q.val.2).coeff q.val.1 = c q := by
  classical
  simp only [poly, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  rw [sum_eq_single q]
  · simp
  · intro p _ hpq
    split_ifs with h
    · rw [coeff_monomial, Finsupp.single_apply]
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h' => hpq (Subtype.ext (Prod.ext h' h)))
    · rfl
  · simp

theorem poly_ne_zero {M : Finset (ℕ × ℕ)} {c : M → K} (hc : c ≠ 0) : poly c ≠ 0 := by
  intro h
  apply hc
  funext q
  rw [← coeff_coeff_poly c q, h]
  simp

theorem natDegree_poly_le {D ℓ κ : ℕ} (c : monomials D ℓ κ → K) :
    (poly c).natDegree ≤ ℓ := by
  refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
  exact (natDegree_monomial_le _).trans (mem_monomials.1 p.property).1

/-- **Interpolation.** If there are more monomials than points, a nonzero `Q` vanishes at every
point `(α i, y i)`. -/
theorem exists_interpolant (α y : ι → K) {M : Finset (ℕ × ℕ)} (hM : Fintype.card ι < #M) :
    ∃ c : M → K, c ≠ 0 ∧ interp α y M c = 0 := by
  have hker : LinearMap.ker (interp α y M) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe]; exact hM)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨c, hc0, hc⟩

theorem eval_poly {M : Finset (ℕ × ℕ)} (c : M → K) (f : K[X]) :
    (poly c).eval f = ∑ p : M, C (c p) * X ^ p.val.1 * f ^ p.val.2 := by
  simp [poly, eval_finsetSum, eval_monomial, C_mul_X_pow_eq_monomial]

variable [DecidableEq K] {α : ι → K}

/-- **Root finding.** A polynomial `f` of degree at most `κ` agreeing with `y` in more than `D`
positions is a root of every interpolant. -/
theorem eval_interpolant_eq_zero (hα : Injective α) {D ℓ κ : ℕ} {y : ι → K}
    {c : monomials D ℓ κ → K} (hc : interp α y _ c = 0) {f : K[X]} (hf : f.natDegree ≤ κ)
    (hagree : D < #{i | f.eval (α i) = y i}) : (poly c).eval f = 0 := by
  classical
  set g := (poly c).eval f
  have hg : g.natDegree ≤ D := by
    rw [show g = _ from eval_poly c f]
    refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
    refine (natDegree_mul_le).trans ?_
    have h1 := natDegree_C_mul_le (c p) (X ^ p.val.1 : K[X])
    rw [natDegree_X_pow] at h1
    have h2 : (f ^ p.val.2).natDegree ≤ p.val.2 * κ :=
      (natDegree_pow_le).trans (Nat.mul_le_mul_left _ hf)
    have := (mem_monomials.1 p.property).2
    omega
  by_contra hg0
  have hroots := card_filter_eval_eq_zero_le_natDegree hα hg0
  have hsub : ({i | f.eval (α i) = y i} : Finset ι) ⊆ ({i | g.eval (α i) = 0} : Finset ι) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    have := congrFun hc i
    simp only [interp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    rw [show g = _ from eval_poly c f, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X, hi]
    rw [← this]
    exact sum_congr rfl fun p _ => by ring
  have := card_le_card hsub
  omega

/-- **Sudan's list-size bound.** If `n < |M|`, at most `ℓ` polynomials of degree at most `κ`
agree with any received word in more than `D` positions. -/
theorem card_list_le (hα : Injective α) {D ℓ κ : ℕ}
    (hM : Fintype.card ι < #(monomials D ℓ κ)) (y : ι → K) (L : Finset K[X])
    (hL : ∀ f ∈ L, f.natDegree ≤ κ ∧ D < #{i | f.eval (α i) = y i}) : #L ≤ ℓ := by
  obtain ⟨c, hc0, hc⟩ := exists_interpolant α y hM
  have hQ := poly_ne_zero hc0
  refine (card_le_degree_of_subset_roots fun f hf => ?_).trans (natDegree_poly_le c)
  rw [mem_roots hQ, IsRoot.def]
  exact eval_interpolant_eq_zero hα hc (hL f hf).1 (hL f hf).2

/-- A bound on lists of polynomials gives the same bound on lists `L` of Reed–Solomon codewords: `L`
corresponds to a list of polynomials of degree at most `κ`, each agreeing with the received word in
the places where its codeword does. -/
theorem card_list_le_of_polynomials {κ ℓ : ℕ} (y : ι → K) (L : Finset (ι → K))
    (hL : ∀ x ∈ L, x ∈ reedSolomon α (κ + 1))
    (h : ∀ P : Finset K[X], (∀ f ∈ P, f.natDegree ≤ κ ∧ ∃ x ∈ L,
      #{i | f.eval (α i) = y i} + hammingDist x y = Fintype.card ι) → #P ≤ ℓ) : #L ≤ ℓ := by
  classical
  choose! F hFdeg hFx using fun x (hx : x ∈ L) => mem_reedSolomon.1 (hL x hx)
  have hinj : Set.InjOn F L := by
    intro x hx x' hx' h
    funext i
    rw [← hFx x hx i, ← hFx x' hx' i, h]
  rw [← card_image_of_injOn hinj]
  refine h _ fun f hf => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hf
  refine ⟨?_, x, hx, ?_⟩
  · by_cases h0 : F x = 0
    · simp [h0]
    · have := (natDegree_lt_iff_degree_lt h0).2 (hFdeg x hx)
      omega
  · have hsplit := card_filter_add_card_filter_not (s := (univ : Finset ι))
      (fun i => (F x).eval (α i) = y i)
    rw [card_univ] at hsplit
    rw [← hsplit]
    simp only [hammingDist, hFx x hx]

/-- **Reed–Solomon codes are list-decodable** (Sudan). If `n < |M(D, ℓ, κ)|`, every Hamming ball
of radius less than `n - D` contains at most `ℓ` codewords of the Reed–Solomon code of dimension
`κ + 1`. -/
theorem card_codeword_list_le (hα : Injective α) {D ℓ κ : ℕ}
    (hM : Fintype.card ι < #(monomials D ℓ κ)) (y : ι → K) (L : Finset (ι → K))
    (hL : ∀ x ∈ L, x ∈ reedSolomon α (κ + 1) ∧ hammingDist x y + D < Fintype.card ι) :
    #L ≤ ℓ :=
  card_list_le_of_polynomials y L (fun x hx => (hL x hx).1) fun P hP =>
    card_list_le hα hM y P fun f hf => ⟨(hP f hf).1, by
      obtain ⟨x, hx, hf⟩ := (hP f hf).2
      have := (hL x hx).2
      omega⟩

/-- **Lists of size two beyond half the distance.** Every Hamming ball of radius less than
`n - n / 3 - 2 κ` contains at most two codewords of the Reed–Solomon code of dimension `κ + 1`.
For `κ < n / 9` this radius exceeds half the distance `(n - κ) / 2`. -/
theorem card_codeword_list_le_two (hα : Injective α) {κ : ℕ} (y : ι → K) (L : Finset (ι → K))
    (hL : ∀ x ∈ L, x ∈ reedSolomon α (κ + 1) ∧
      hammingDist x y + (Fintype.card ι / 3 + 2 * κ) < Fintype.card ι) :
    #L ≤ 2 := by
  refine card_codeword_list_le hα (D := Fintype.card ι / 3 + 2 * κ) ?_ y L hL
  have h := two_mul_card_monomials (D := Fintype.card ι / 3 + 2 * κ) (ℓ := 2) (κ := κ)
    (by omega)
  omega

end Sudan
