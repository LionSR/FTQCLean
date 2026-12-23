/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.SudanListDecoding

/-!
# Guruswami–Sudan list decoding of Reed–Solomon codes

Sudan's algorithm (`FTQCLean.Classical.SudanListDecoding`) asks the interpolating polynomial
`Q(X, Y) = ∑_{(a, j) ∈ M} c_{a j} X^a Y^j` to vanish at the `n` points `(α_i, y_i)`. Guruswami and
Sudan ask it to vanish there **with multiplicity `r`**: every coefficient of the shifted
polynomial

  `Q(X + α_i, Y + y_i) = ∑_{u, v} H_{u v}(α_i, y_i) X^u Y^v`

with `u + v < r` must vanish (`GuruswamiSudan.hasse`). This is `r (r + 1) / 2` linear conditions
per point (`GuruswamiSudan.two_mul_card_low`), so a nonzero `Q` exists once
`n · r (r + 1) / 2 < |M|` (`GuruswamiSudan.exists_interpolant`).

**Root finding with multiplicities** (`GuruswamiSudan.pow_dvd_eval`). If `f(α_i) = y_i`, write
`X = Z + α_i` and `f = Z g + y_i` with `Z = X - α_i`; then

  `Q(X, f(X)) = ∑_{u, v} H_{u v}(α_i, y_i) Z^{u + v} g^v`

is divisible by `(X - α_i)^r`. A polynomial `f` of degree at most `κ` agreeing with `y` in `t`
positions with `t r > D` therefore makes `Q(X, f(X))`, of degree at most `D`, divisible by a
polynomial of degree `t r`, so `Q(X, f(X)) = 0` and `Y - f` divides `Q`
(`GuruswamiSudan.eval_interpolant_eq_zero`). Hence at most `ℓ` codewords of the Reed–Solomon code
of dimension `κ + 1` agree with any word in `t` positions (`GuruswamiSudan.card_codeword_list_le`).
Taking `D = t r - 1` this works as soon as `t² > n κ (1 + 1/r)` roughly, so for large `r` up to
the Johnson radius `n - √(n κ)`.

## References

* V. Guruswami and M. Sudan, *Improved decoding of Reed–Solomon and algebraic-geometry codes*,
  IEEE Trans. Inf. Theory 45 (1999).
* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, §17.3.
-/

open Finset Function Polynomial Module

namespace GuruswamiSudan

open Sudan (monomials mem_monomials poly eval_poly)

/-! ### The multiplicity conditions -/

/-- The pairs `(u, v)` with `u + v < r`. -/
def low (r : ℕ) : Finset (ℕ × ℕ) := {uv ∈ range r ×ˢ range r | uv.1 + uv.2 < r}

theorem mem_low {r : ℕ} {uv : ℕ × ℕ} : uv ∈ low r ↔ uv.1 + uv.2 < r := by
  rw [low, mem_filter, mem_product, mem_range, mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨by omega, by omega⟩, h⟩

/-- There are `r (r + 1) / 2` multiplicity conditions per point. -/
theorem two_mul_card_low (r : ℕ) : 2 * #(low r) = r * (r + 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : low 0 = ∅ := by
      ext uv
      simp [mem_low]
    simp [this]
  · have h := Sudan.two_mul_card_monomials (D := r - 1) (ℓ := r - 1) (κ := 1) (by omega)
    have hlow : low r = monomials (r - 1) (r - 1) 1 := by
      ext uv
      rw [mem_low, mem_monomials]
      constructor
      · intro h
        exact ⟨by omega, by omega⟩
      · intro h
        omega
    rw [hlow]
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel, mul_one] at h ⊢
    nlinarith

variable {K ι : Type*} [Field K] [Fintype ι]

/-- The coefficient of `X^u Y^v` in `Q(X + a, Y + b)`, the Hasse derivative `H_{u v} Q (a, b)`. -/
def hasse {M : Finset (ℕ × ℕ)} (c : M → K) (a b : K) (u v : ℕ) : K :=
  ∑ p : M, c p * ((p.val.1.choose u * p.val.2.choose v : ℕ) : K) * a ^ (p.val.1 - u) *
    b ^ (p.val.2 - v)

/-- The interpolation map with multiplicities. -/
def interp (α y : ι → K) (M : Finset (ℕ × ℕ)) (r : ℕ) : (M → K) →ₗ[K] (ι × low r → K) where
  toFun c iuv := hasse c (α iuv.1) (y iuv.1) iuv.2.val.1 iuv.2.val.2
  map_add' c c' := by
    ext iuv
    simp [hasse, add_mul, sum_add_distrib]
  map_smul' t c := by
    ext iuv
    simp [hasse, mul_sum, mul_assoc]

/-- **Interpolation with multiplicities.** If `n · r (r + 1) / 2 < |M|`, some nonzero `Q`
vanishes with multiplicity `r` at every point `(α i, y i)`. -/
theorem exists_interpolant (α y : ι → K) {M : Finset (ℕ × ℕ)} {r : ℕ}
    (hM : Fintype.card ι * #(low r) < #M) :
    ∃ c : M → K, c ≠ 0 ∧ interp α y M r c = 0 := by
  have hker : LinearMap.ker (interp α y M r) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_prod, Fintype.card_coe]
    exact hM)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨c, hc0, hc⟩

omit [Fintype ι] in
theorem hasse_eq_zero {α y : ι → K} {M : Finset (ℕ × ℕ)} {r : ℕ} {c : M → K}
    (hc : interp α y M r c = 0) (i : ι) {u v : ℕ} (huv : u + v < r) :
    hasse c (α i) (y i) u v = 0 := by
  have := congrFun hc (i, ⟨(u, v), mem_low.2 huv⟩)
  exact this

/-! ### Root finding with multiplicities -/

/-- The binomial expansion of `(Z + A)^a (W + B)^j` over fixed ranges. -/
theorem expand {R : Type*} [CommRing R] (Z A W B : R) {a j N N' : ℕ} (ha : a < N)
    (hj : j < N') :
    (Z + A) ^ a * (W + B) ^ j = ∑ u ∈ range N, ∑ v ∈ range N',
      ((a.choose u * j.choose v : ℕ) : R) * A ^ (a - u) * B ^ (j - v) * Z ^ u * W ^ v := by
  have h1 : (Z + A) ^ a = ∑ u ∈ range N, Z ^ u * A ^ (a - u) * ((a.choose u : ℕ) : R) := by
    rw [add_pow]
    refine sum_subset (range_subset_range.2 (show a + 1 ≤ N by omega)) fun u _ hu => ?_
    rw [mem_range, not_lt] at hu
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have h2 : (W + B) ^ j = ∑ v ∈ range N', W ^ v * B ^ (j - v) * ((j.choose v : ℕ) : R) := by
    rw [add_pow]
    refine sum_subset (range_subset_range.2 (show j + 1 ≤ N' by omega)) fun v _ hv => ?_
    rw [mem_range, not_lt] at hv
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [h1, h2, sum_mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  push_cast
  ring

/-- **Root finding with multiplicities.** If `Q` vanishes with multiplicity `r` at `(a, b)`
and `f(a) = b`, then `(X - a)^r` divides `Q(X, f(X))`. -/
theorem pow_dvd_eval {D ℓ κ r : ℕ} {c : monomials D ℓ κ → K} {a b : K}
    (hc : ∀ u v, u + v < r → hasse c a b u v = 0) {f : K[X]} (hf : f.eval a = b) :
    (X - C a) ^ r ∣ (poly c).eval f := by
  classical
  set Z := X - C a
  obtain ⟨g, hg⟩ : Z ∣ f - C b := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, hf, sub_self]
  have hX : (X : K[X]) = Z + C a := by simp [Z]
  have hfZ : f = Z * g + C b := by rw [← hg]; ring
  have key : (poly c).eval f = ∑ u ∈ range (D + 1), ∑ v ∈ range (ℓ + 1),
      C (hasse c a b u v) * Z ^ u * (Z * g) ^ v := by
    rw [eval_poly]
    have hterm : ∀ p : monomials D ℓ κ, C (c p) * X ^ p.val.1 * f ^ p.val.2 =
        ∑ u ∈ range (D + 1), ∑ v ∈ range (ℓ + 1),
          C (c p * ((p.val.1.choose u * p.val.2.choose v : ℕ) : K) * a ^ (p.val.1 - u) *
            b ^ (p.val.2 - v)) * Z ^ u * (Z * g) ^ v := by
      intro p
      have hp := mem_monomials.1 p.property
      rw [mul_assoc, hX, hfZ, expand Z (C a) (Z * g) (C b) (N := D + 1) (N' := ℓ + 1)
        (by omega) (by omega), mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      simp only [map_mul, map_pow, map_natCast]
      ring
    rw [sum_congr rfl fun p _ => hterm p, sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_mul, ← sum_mul, ← map_sum]
    rfl
  rw [key]
  refine dvd_sum fun u _ => dvd_sum fun v _ => ?_
  by_cases huv : u + v < r
  · rw [hc u v huv, map_zero, zero_mul, zero_mul]
    exact dvd_zero _
  · push Not at huv
    have : Z ^ r ∣ Z ^ u * (Z * g) ^ v := by
      rw [mul_pow, ← mul_assoc, ← pow_add]
      exact Dvd.dvd.mul_right (pow_dvd_pow _ huv) _
    rw [mul_assoc]
    exact Dvd.dvd.mul_left this _

theorem natDegree_eval_poly_le {D ℓ κ : ℕ} (c : monomials D ℓ κ → K) {f : K[X]}
    (hf : f.natDegree ≤ κ) : ((poly c).eval f).natDegree ≤ D := by
  rw [eval_poly]
  refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
  refine (natDegree_mul_le).trans ?_
  have h1 := natDegree_C_mul_le (c p) (X ^ p.val.1 : K[X])
  rw [natDegree_X_pow] at h1
  have h2 : (f ^ p.val.2).natDegree ≤ p.val.2 * κ :=
    (natDegree_pow_le).trans (Nat.mul_le_mul_left _ hf)
  have := (mem_monomials.1 p.property).2
  omega

variable [DecidableEq K] {α : ι → K}

/-- **Root finding.** A polynomial `f` of degree at most `κ` agreeing with `y` in `t` positions,
`t r > D`, is a root of every interpolant with multiplicity `r`. -/
theorem eval_interpolant_eq_zero (hα : Injective α) {D ℓ κ r : ℕ} {y : ι → K}
    {c : monomials D ℓ κ → K} (hc : interp α y _ r c = 0) {f : K[X]} (hf : f.natDegree ≤ κ)
    (hagree : D < #{i | f.eval (α i) = y i} * r) : (poly c).eval f = 0 := by
  classical
  set A : Finset ι := {i | f.eval (α i) = y i}
  set g := (poly c).eval f
  have hdvd : ∏ i ∈ A, (X - C (α i)) ^ r ∣ g := by
    refine Finset.prod_dvd_of_coprime ?_ fun i hi => ?_
    · intro i _ j _ hij
      exact (isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.2 (hα.ne hij)).isUnit).pow
    · exact pow_dvd_eval (fun u v huv => hasse_eq_zero hc i huv)
        (by simpa [A] using (mem_filter.1 hi).2)
  by_contra hg0
  have h1 := natDegree_le_of_dvd hdvd hg0
  have h2 : (∏ i ∈ A, (X - C (α i)) ^ r).natDegree = #A * r := by
    rw [natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow r]
    simp
  have h3 : g.natDegree ≤ D := natDegree_eval_poly_le c hf
  have h4 : D < #A * r := hagree
  omega

/-- **The Guruswami–Sudan list-size bound.** If `n · r (r + 1) / 2 < |M(D, ℓ, κ)|`, at most `ℓ`
polynomials of degree at most `κ` agree with any received word in `t` positions with
`t r > D`. -/
theorem card_list_le (hα : Injective α) {D ℓ κ r : ℕ}
    (hM : Fintype.card ι * #(low r) < #(monomials D ℓ κ)) (y : ι → K) (L : Finset K[X])
    (hL : ∀ f ∈ L, f.natDegree ≤ κ ∧ D < #{i | f.eval (α i) = y i} * r) : #L ≤ ℓ := by
  obtain ⟨c, hc0, hc⟩ := exists_interpolant α y hM
  have hQ := Sudan.poly_ne_zero hc0
  refine (card_le_degree_of_subset_roots fun f hf => ?_).trans (Sudan.natDegree_poly_le c)
  rw [mem_roots hQ, IsRoot.def]
  exact eval_interpolant_eq_zero hα hc (hL f hf).1 (hL f hf).2

/-- **Reed–Solomon codes are list-decodable up to the Guruswami–Sudan radius.** If
`n · r (r + 1) / 2 < |M(D, ℓ, κ)|`, every Hamming ball of radius `e` with `(n - e) r > D`
contains at most `ℓ` codewords of the Reed–Solomon code of dimension `κ + 1`. -/
theorem card_codeword_list_le (hα : Injective α) {D ℓ κ r : ℕ}
    (hM : Fintype.card ι * #(low r) < #(monomials D ℓ κ)) (y : ι → K) (L : Finset (ι → K))
    (hL : ∀ x ∈ L, x ∈ reedSolomon α (κ + 1) ∧ D < (Fintype.card ι - hammingDist x y) * r) :
    #L ≤ ℓ := by
  classical
  choose! F hFdeg hFx using fun x (hx : x ∈ L) => mem_reedSolomon.1 (hL x hx).1
  have hinj : Set.InjOn F L := by
    intro x hx x' hx' h
    funext i
    rw [← hFx x hx i, ← hFx x' hx' i, h]
  rw [← card_image_of_injOn hinj]
  refine card_list_le hα hM y _ fun f hf => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hf
  refine ⟨?_, ?_⟩
  · by_cases h0 : F x = 0
    · simp [h0]
    · have := (natDegree_lt_iff_degree_lt h0).2 (hFdeg x hx)
      omega
  · have hd := (hL x hx).2
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset ι))
      (fun i => (F x).eval (α i) = y i)
    rw [card_univ] at hsplit
    have hdist : #{i | ¬ (F x).eval (α i) = y i} = hammingDist x y := by
      simp only [hammingDist, hFx x hx]
    have : Fintype.card ι - hammingDist x y = #{i | (F x).eval (α i) = y i} := by omega
    rw [this] at hd
    exact hd

/-- **The Guruswami–Sudan bound with explicit parameters.** If `ℓ κ ≤ D` and
`n r (r + 1) + ℓ (ℓ + 1) κ < (ℓ + 1)(2 D + 2)`, every Hamming ball of radius `e` with
`(n - e) r > D` contains at most `ℓ` codewords of the Reed–Solomon code of dimension `κ + 1`. -/
theorem card_codeword_list_le_of (hα : Injective α) {D ℓ κ r : ℕ} (hℓ : ℓ * κ ≤ D)
    (h : Fintype.card ι * (r * (r + 1)) + ℓ * (ℓ + 1) * κ < (ℓ + 1) * (2 * D + 2))
    (y : ι → K) (L : Finset (ι → K))
    (hL : ∀ x ∈ L, x ∈ reedSolomon α (κ + 1) ∧ D < (Fintype.card ι - hammingDist x y) * r) :
    #L ≤ ℓ := by
  refine card_codeword_list_le hα ?_ y L hL
  have h1 := Sudan.two_mul_card_monomials hℓ
  have h2 := two_mul_card_low r
  have : Fintype.card ι * (2 * #(low r)) < 2 * #(monomials D ℓ κ) := by
    rw [h2]
    omega
  nlinarith

end GuruswamiSudan
