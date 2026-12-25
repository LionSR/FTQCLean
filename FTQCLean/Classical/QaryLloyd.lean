/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.AssmusMattson
import FTQCLean.Classical.CoveringRadius
import FTQCLean.ForMathlib.Combinatorics.Krawtchouk
import FTQCLean.Classical.QaryMacWilliams

/-!
# Lloyd's theorem over `𝔽_p`

**Theorem** (`LinearCode.QaryLloyd.lloyd`). If a perfect `e`-error-correcting code of length
`n ≥ e` over `𝔽_p` exists (linear or not, `p` prime), then the Lloyd polynomial
`L_e(w) = ∑_{j ≤ e} K_j(w)`, with the `p`-ary Krawtchouk polynomials `K_j`, has `e` distinct
zeros among `1, …, n`.

**Proof.** Let `ψ(a) = ζ^a` with `ζ` a primitive `p`-th root of unity, and write
`Ĉ(u) = ∑_{c ∈ C} ψ(c · u)`.

* Every word is uniquely `c + y` with `c ∈ C` and `wt y ≤ e`, so for `u ≠ 0`,
  `0 = ∑_x ψ(x · u) = Ĉ(u) ∑_{wt y ≤ e} ψ(y · u) = Ĉ(u) L_e(wt u)`
  (`QaryLloyd.fourier_mul_eq_zero`, `QaryLloyd.sum_ball_ψ`).
* There are at least `e` weights `wt u` with `u ≠ 0` and `Ĉ(u) ≠ 0`
  (`QaryLloyd.le_card_weights`). The key identity is
  `p^{|S|} [S ⊆ supp u] = ∏_{i ∈ S} (p - ∑_a ψ(a u_i))`, which expands into a combination of the
  characters `ψ(r · u)` with `supp r ⊆ S` (`QaryLloyd.sum_indic_mul_ψ`). So if `z` is at distance
  `> j` from `C`, the twisted moment `∑_u Ĉ(u) C(wt u, j) ψ(-z · u)` vanishes
  (`QaryLloyd.sum_fourier_choose`). Take `z` at distance `e` from one codeword, hence `≥ e` from
  all. If there were fewer than `e` such weights, the function
  `w ↦ ∑_{wt u = w} Ĉ(u) ψ(-z · u)` would have vanishing binomial moments of all orders up to its
  support size, so it would vanish, while its value at `0` is `|C|`. This is Delsarte's covering
  argument for nonlinear codes.

**Corollary** (`QaryLloyd.ternary_perfect_two`). A ternary perfect `2`-error-correcting code of
length `n ≥ 2` has `n = 2` (the zero code) or `n = 11` (the ternary Golay code). Here
`2 L_2(w) = 9 w² - (12 n + 3) w + 4 n² + 2`, and the sphere condition is `2 n² + 1 = 3^r`. The two
zeros `x, y` satisfy `3 (x + y) = 4 n + 1` and `9 x y = 2 · 3^r`, so they are `3^a` and `2 · 3^b`.
With `A = 3^{a+1}`, `B = 3^{b+1}` one gets `A + 2B = 4n + 1`, `AB = 2n² + 1`, hence
`(A - 2B)² = 2A + 4B - 9`, which forces `(A, B) = (3, 3)` or `(27, 9)`
(`QaryLloyd.eq_of_pow_three`).

## References

* S. P. Lloyd, *Binary block coding*, Bell System Tech. J. 36 (1957).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 6, §10,
  Theorem 25 and Problem (27).
* A. Tietäväinen, *On the nonexistence of perfect codes over finite fields*, SIAM J. Appl. Math.
  24 (1973).
-/

open Finset Module

namespace LinearCode.QaryLloyd

open Qary

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι] {ζ : ℂ}

omit [DecidableEq ι] in
/-- `ψ(x · u)` as a product over coordinates. -/
theorem ψ_dotProduct (hζ : IsPrimitiveRoot ζ p) (x u : ι → ZMod p) :
    ψ ζ (x ⬝ᵥ u) = ∏ i, ψ ζ (u i * x i) := by
  rw [dotProduct, ψ_sum hζ]
  simp_rw [mul_comm (x _)]

/-- **Orthogonality of characters.** `∑_x ψ(x · u)` is `p^n` if `u = 0` and `0` otherwise. -/
theorem sum_ψ_univ (hζ : IsPrimitiveRoot ζ p) (u : ι → ZMod p) :
    ∑ x : ι → ZMod p, ψ ζ (x ⬝ᵥ u) = if u = 0 then (p : ℂ) ^ Fintype.card ι else 0 := by
  classical
  simp_rw [ψ_dotProduct hζ]
  rw [← Fintype.prod_sum (fun i a => ψ ζ (u i * a))]
  split_ifs with hu
  · simp [hu, ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (funext h)
    exact prod_eq_zero (mem_univ i) (sum_ψ_mul hζ hi)

/-- The Fourier transform `Ĉ(u) = ∑_{c ∈ C} ψ(c · u)` of a set of words. -/
noncomputable def fourier (ζ : ℂ) (C : Finset (ι → ZMod p)) (u : ι → ZMod p) : ℂ :=
  ∑ c ∈ C, ψ ζ (c ⬝ᵥ u)

/-- The Hamming ball of radius `e` about `0`. -/
noncomputable def ball (e : ℕ) : Finset (ι → ZMod p) :=
  univ.filter fun y => hammingNorm y ≤ e

variable {C : Finset (ι → ZMod p)} {e : ℕ}

/-- **The Fourier transform of a perfect code.** For `u ≠ 0`,
`Ĉ(u) ∑_{wt y ≤ e} ψ(y · u) = 0`. -/
theorem fourier_mul_eq_zero (hζ : IsPrimitiveRoot ζ p)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * e + 1 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ e) {u : ι → ZMod p} (hu : u ≠ 0) :
    fourier ζ C u * ∑ y ∈ ball e, ψ ζ (y ⬝ᵥ u) = 0 := by
  have h0 := sum_ψ_univ hζ u
  simp only [hu, ite_false] at h0
  rw [← h0, fourier, sum_mul_sum, ← sum_product']
  refine sum_bij (fun q _ => q.1 + q.2) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · rintro ⟨c, y⟩ hq ⟨c', y'⟩ hq' h
    simp only [mem_product, ball, mem_filter, mem_univ, true_and] at hq hq'
    simp only at h
    have hcc : c = c' := by
      by_contra hne
      have h1 := hd c hq.1 c' hq'.1 hne
      have h2 := hammingDist_triangle c (c + y) c'
      have e1 : hammingDist c (c + y) = hammingNorm y := by
        rw [hammingDist_eq_hammingNorm, neg_add_cancel_left]
      have e2 : hammingDist (c + y) c' = hammingNorm y' := by
        rw [h, hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_cancel_left]
      omega
    subst hcc
    simp only [Prod.mk.injEq, true_and]
    exact add_left_cancel h
  · intro x _
    obtain ⟨c, hc, hxc⟩ := hcov x
    refine ⟨(c, -c + x), ?_, by simp⟩
    simp only [mem_product, ball, mem_filter, mem_univ, true_and]
    refine ⟨hc, ?_⟩
    rw [← hammingDist_eq_hammingNorm, hammingDist_comm]
    exact hxc
  · rintro ⟨c, y⟩ _
    simp only
    rw [add_dotProduct, ψ_add hζ]

/-- The `p`-ary Lloyd polynomial `L_e(w) = ∑_{j ≤ e} K_j(w)`, with `c + 1 = p` letters. -/
def lloydPoly (c n e w : ℕ) : ℤ := ∑ j ∈ range (e + 1), krawtchouk c n j w

/-- **The ball sum is the Lloyd polynomial.** -/
theorem sum_ball_ψ (hζ : IsPrimitiveRoot ζ p) (u : ι → ZMod p) :
    ∑ y ∈ ball e, ψ ζ (y ⬝ᵥ u) =
      (lloydPoly (p - 1) (Fintype.card ι) e (hammingNorm u) : ℂ) := by
  classical
  rw [lloydPoly, Int.cast_sum]
  rw [← sum_fiberwise_of_maps_to (s := ball e) (g := hammingNorm) (t := range (e + 1))
    fun y hy => by
      simp only [ball, mem_filter] at hy
      exact mem_range.2 (Nat.lt_succ_of_le hy.2)]
  refine sum_congr rfl fun j hj => ?_
  have hfil : ((ball e).filter fun y => hammingNorm y = j) =
      univ.filter fun y : ι → ZMod p => hammingNorm y = j := by
    ext y
    simp only [ball, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro h
    have := mem_range.1 hj
    omega
  rw [hfil]
  have key := sum_prod_eq_krawtchouk (R := ℂ) (fun a b : ZMod p => ψ ζ (a * b))
    (fun b => by simp) (fun a => by simp) (fun a ha => sum_ψ_mul hζ ha) u j
  rw [ZMod.card] at key
  rw [← key]
  exact sum_congr rfl fun y _ => ψ_dotProduct hζ y u

/-! ### Twisted binomial moments -/

/-- The coefficient of `ψ(a u_i)` in the expansion of the `i`-th factor. -/
noncomputable def coeff (S : Finset ι) (i : ι) (a : ZMod p) : ℂ :=
  if i ∈ S then (if a = 0 then (p : ℂ) - 1 else -1) else (if a = 0 then 1 else 0)

omit [Fintype ι] in
/-- The `i`-th factor: `p [u_i ≠ 0]` for `i ∈ S`, and `1` otherwise. -/
theorem sum_coeff_mul_ψ (hζ : IsPrimitiveRoot ζ p) (S : Finset ι) (i : ι) (b : ZMod p) :
    ∑ a : ZMod p, coeff S i a * ψ ζ (b * a) =
      if i ∈ S then (if b = 0 then 0 else (p : ℂ)) else 1 := by
  classical
  by_cases hi : i ∈ S
  · simp only [coeff, hi, ite_true]
    have : ∀ a : ZMod p, (if a = 0 then (p : ℂ) - 1 else -1) * ψ ζ (b * a) =
        -ψ ζ (b * a) + (if a = 0 then (p : ℂ) else 0) := by
      intro a
      split_ifs with ha
      · rw [ha, mul_zero, ψ_zero]
        ring
      · ring
    rw [sum_congr rfl fun a _ => this a, sum_add_distrib, sum_neg_distrib,
      sum_ite_eq' univ (0 : ZMod p), ite_eq_left_of_eq_true _ _ (eq_true (mem_univ _))]
    split_ifs with hb
    · simp [hb, ZMod.card]
    · rw [sum_ψ_mul hζ hb]
      ring
  · simp only [coeff, hi, ite_false, ite_mul, one_mul, zero_mul]
    simp

/-- The coefficient of `ψ(r · u)` in the expansion of `p^{|S|} [S ⊆ supp u]`. -/
noncomputable def indic (S : Finset ι) (r : ι → ZMod p) : ℂ := ∏ i, coeff S i (r i)

/-- **Expansion of the indicator.** `∑_r indic_S(r) ψ(r · u) = p^{|S|} [S ⊆ supp u]`. -/
theorem sum_indic_mul_ψ (hζ : IsPrimitiveRoot ζ p) (S : Finset ι) (u : ι → ZMod p) :
    ∑ r, indic S r * ψ ζ (r ⬝ᵥ u) =
      (p : ℂ) ^ #S * if S ⊆ univ.filter (fun i => u i ≠ 0) then 1 else 0 := by
  classical
  simp_rw [indic, ψ_dotProduct hζ, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => coeff S i a * ψ ζ (u i * a))]
  simp_rw [sum_coeff_mul_ψ hζ]
  rw [prod_ite, prod_const_one, mul_one]
  by_cases h : S ⊆ univ.filter (fun i => u i ≠ 0)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), mul_one, ← prod_const]
    have hfS : univ.filter (fun i => i ∈ S) = S := by
      ext i
      simp
    rw [hfS]
    refine prod_congr rfl fun i hi => ?_
    have := h hi
    simp only [mem_filter, mem_univ, true_and] at this
    simp [this]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]
    obtain ⟨i, hiS, hi⟩ := not_subset.1 h
    simp only [mem_filter, mem_univ, true_and, not_not] at hi
    exact prod_eq_zero (by simpa using hiS) (by simp [hi])

/-- A nonzero coefficient comes from a word supported in `S`. -/
theorem hammingNorm_le_of_indic_ne_zero {S : Finset ι} {r : ι → ZMod p} (h : indic S r ≠ 0) :
    hammingNorm r ≤ #S := by
  classical
  refine card_le_card fun i hi => ?_
  simp only [mem_filter, mem_univ, true_and] at hi
  by_contra hiS
  exact h (prod_eq_zero (mem_univ i) (by simp [coeff, hiS, hi]))

/-- The character sum against a translate of the code that avoids `0`. -/
theorem sum_fourier_mul_ψ (hζ : IsPrimitiveRoot ζ p) {v : ι → ZMod p}
    (hv : ∀ c ∈ C, c + v ≠ 0) : ∑ u, fourier ζ C u * ψ ζ (v ⬝ᵥ u) = 0 := by
  simp_rw [fourier, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun c hc => ?_
  simp_rw [← ψ_add hζ, ← add_dotProduct]
  rw [sum_congr rfl fun x _ => by rw [dotProduct_comm], sum_ψ_univ hζ,
    ite_eq_right_of_eq_false _ _ (eq_false (hv c hc))]

/-- **Twisted binomial moments of a code vanish far from it.** If `z` is at distance `> j` from
every codeword, `∑_u Ĉ(u) C(wt u, j) ψ(-z · u) = 0`. -/
theorem sum_fourier_choose (hζ : IsPrimitiveRoot ζ p) {z : ι → ZMod p} {j : ℕ}
    (hz : ∀ c ∈ C, j < hammingDist z c) :
    ∑ u : ι → ZMod p, fourier ζ C u * ((hammingNorm u).choose j : ℂ) * ψ ζ (-z ⬝ᵥ u) = 0 := by
  classical
  have hcount : ∀ u : ι → ZMod p, (p : ℂ) ^ j * ((hammingNorm u).choose j : ℂ) =
      ∑ S ∈ (univ : Finset ι).powersetCard j, ∑ r, indic S r * ψ ζ (r ⬝ᵥ u) := by
    intro u
    have hS : ∀ S ∈ (univ : Finset ι).powersetCard j, ∑ r, indic S r * ψ ζ (r ⬝ᵥ u) =
        (p : ℂ) ^ j * if S ⊆ univ.filter (fun i => u i ≠ 0) then 1 else 0 := by
      intro S hS
      rw [sum_indic_mul_ψ hζ, (mem_powersetCard.1 hS).2]
    rw [sum_congr rfl hS, ← mul_sum, sum_boole]
    congr 2
    have : hammingNorm u = #(univ.filter fun i => u i ≠ 0) := rfl
    rw [this, ← card_powersetCard]
    congr 1
    ext S
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    tauto
  have hp : (p : ℂ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine (mul_eq_zero.1 (?_ : (p : ℂ) ^ j * _ = 0)).resolve_left hp
  rw [mul_sum]
  have : ∀ u : ι → ZMod p, (p : ℂ) ^ j *
      (fourier ζ C u * ((hammingNorm u).choose j : ℂ) * ψ ζ (-z ⬝ᵥ u)) =
        ∑ S ∈ (univ : Finset ι).powersetCard j, ∑ r,
          indic S r * (fourier ζ C u * ψ ζ ((-z + r) ⬝ᵥ u)) := by
    intro u
    rw [show (p : ℂ) ^ j * (fourier ζ C u * ((hammingNorm u).choose j : ℂ) * ψ ζ (-z ⬝ᵥ u)) =
        ((p : ℂ) ^ j * ((hammingNorm u).choose j : ℂ)) * (fourier ζ C u * ψ ζ (-z ⬝ᵥ u)) by
      ring, hcount, sum_mul]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [add_dotProduct, ψ_add hζ]
    ring
  rw [sum_congr rfl fun u _ => this u, sum_comm]
  refine sum_eq_zero fun S hS => ?_
  rw [sum_comm]
  refine sum_eq_zero fun r _ => ?_
  rw [← mul_sum]
  by_cases hr : indic S r = 0
  · rw [hr, zero_mul]
  · refine mul_eq_zero_of_right _ (sum_fourier_mul_ψ hζ fun c hc h0 => ?_)
    have hle := hammingNorm_le_of_indic_ne_zero hr
    rw [(mem_powersetCard.1 hS).2] at hle
    have hzc := hz c hc
    have : hammingDist z c = hammingNorm r := by
      have hr' : r = z - c := by
        rw [← add_assoc] at h0
        have := congrArg (· + (z - c)) h0
        simp only [zero_add] at this
        rw [← this]
        abel
      rw [hr', hammingDist_eq_hammingNorm_sub]
    omega

/-! ### Delsarte's covering argument -/

/-- The weights of the nonzero words `u` with `Ĉ(u) ≠ 0`. -/
noncomputable def weights (ζ : ℂ) (C : Finset (ι → ZMod p)) : Finset ℕ := by
  classical
  exact (univ.filter fun u : ι → ZMod p => u ≠ 0 ∧ fourier ζ C u ≠ 0).image hammingNorm

theorem mem_weights {w : ℕ} :
    w ∈ weights ζ C ↔ ∃ u : ι → ZMod p, u ≠ 0 ∧ fourier ζ C u ≠ 0 ∧ hammingNorm u = w := by
  classical
  simp [weights, and_assoc]

/-- The indicator word of a set of coordinates. -/
def ind (S : Finset ι) : ι → ZMod p := fun i => if i ∈ S then 1 else 0

theorem hammingNorm_ind (S : Finset ι) : hammingNorm (ind (p := p) S) = #S := by
  classical
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  unfold hammingNorm ind
  congr 1
  ext i
  by_cases hi : i ∈ S <;> simp [hi, h1]

/-- **Delsarte's covering argument:** a perfect code has at least `e` such weights. -/
theorem le_card_weights (hζ : IsPrimitiveRoot ζ p)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * e + 1 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ e) (hn : e ≤ Fintype.card ι) :
    e ≤ #(weights ζ C) := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨c₀, hc₀, -⟩ := hcov 0
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (n := e) (s := (univ : Finset ι))
    (by rwa [card_univ])
  set z := c₀ + ind (p := p) S
  have hz : ∀ c ∈ C, e ≤ hammingDist z c := by
    intro c hc
    have hzc₀ : hammingDist c₀ z = e := by
      rw [hammingDist_eq_hammingNorm, neg_add_cancel_left, hammingNorm_ind, hS]
    by_cases hcc : c = c₀
    · rw [hcc, hammingDist_comm, hzc₀]
    · have h1 := hd c hc c₀ hc₀ hcc
      have h2 := hammingDist_triangle c z c₀
      rw [hammingDist_comm c z, hammingDist_comm z c₀, hzc₀] at h2
      omega
  set W := weights ζ C
  have h0W : 0 ∉ W := by
    rw [mem_weights]
    rintro ⟨u, hu, -, h⟩
    exact hu (hammingNorm_eq_zero.1 h)
  set M : ℕ → ℂ := fun w =>
    ∑ u ∈ univ.filter (hammingNorm · = w), fourier ζ C u * ψ ζ (-z ⬝ᵥ u) with hM
  have hMout : ∀ w ∉ insert 0 W, M w = 0 := by
    intro w hw
    refine sum_eq_zero fun u hu => ?_
    have huw := (mem_filter.1 hu).2
    by_cases hu0 : u = 0
    · exfalso
      rw [hu0, hammingNorm_zero] at huw
      exact hw (huw ▸ mem_insert_self _ _)
    · have : fourier ζ C u = 0 := by
        by_contra hf
        exact hw (mem_insert_of_mem (mem_weights.2 ⟨u, hu0, hf, huw⟩))
      rw [this, zero_mul]
  have hmom : ∀ i < #(insert 0 W), ∑ w ∈ insert 0 W, M w * (w.choose i : ℂ) = 0 := by
    intro i hi
    rw [card_insert_of_notMem h0W] at hi
    have hzi : ∀ c ∈ C, i < hammingDist z c := fun c hc => by
      have := hz c hc
      omega
    have key := sum_fourier_choose hζ hzi
    have hsub : insert 0 W ⊆ range (Fintype.card ι + 1) := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · simp
      · obtain ⟨u, -, -, rfl⟩ := mem_weights.1 hw
        exact mem_range.2 (Nat.lt_succ_of_le hammingNorm_le_card_fintype)
    rw [sum_subset hsub fun w _ hw => by rw [hMout w hw, zero_mul]]
    rw [← sum_fiberwise_of_maps_to (s := univ) (g := hammingNorm)
      (t := range (Fintype.card ι + 1))
      fun u _ => mem_range.2 (Nat.lt_succ_of_le hammingNorm_le_card_fintype)] at key
    rw [← key]
    refine sum_congr rfl fun w _ => ?_
    rw [hM, sum_mul]
    refine sum_congr rfl fun u hu => ?_
    rw [(mem_filter.1 hu).2]
    ring
  have := AssmusMattson.eq_zero_of_sum_choose (insert 0 W) M hmom 0 (mem_insert_self _ _)
  have h1 : M 0 = (#C : ℂ) := by
    rw [hM]
    have : (univ.filter fun u : ι → ZMod p => hammingNorm u = 0) = {0} := by
      ext u
      simp
    simp only
    rw [this, sum_singleton, dotProduct_zero, ψ_zero, mul_one, fourier]
    simp
  rw [h1] at this
  have hC : (#C : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact card_ne_zero_of_mem hc₀
  exact hC this

omit [DecidableEq ι] in
/-- **Lloyd's theorem over `𝔽_p`.** A perfect `e`-error-correcting code of length `n ≥ e` over
`𝔽_p` forces the Lloyd polynomial `L_e` to have `e` distinct zeros in `{1, …, n}`. -/
theorem lloyd (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * e + 1 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ e) (hn : e ≤ Fintype.card ι) :
    ∃ W : Finset ℕ, #W = e ∧ ∀ w ∈ W, 1 ≤ w ∧ w ≤ Fintype.card ι ∧
      lloydPoly (p - 1) (Fintype.card ι) e w = 0 := by
  classical
  have hζ := Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero
  obtain ⟨W, hWsub, hW⟩ := exists_subset_card_eq (le_card_weights hζ hd hcov hn)
  refine ⟨W, hW, fun w hw => ?_⟩
  obtain ⟨u, hu, hf, rfl⟩ := mem_weights.1 (hWsub hw)
  refine ⟨Nat.one_le_iff_ne_zero.2 fun h => hu (hammingNorm_eq_zero.1 h),
    hammingNorm_le_card_fintype, ?_⟩
  have := fourier_mul_eq_zero hζ hd hcov hu
  rw [sum_ball_ψ hζ] at this
  exact_mod_cast (mul_eq_zero.1 this).resolve_left hf

/-! ### The sphere condition -/

omit [DecidableEq ι] in
/-- **The balls around a perfect code tile the space.** -/
theorem card_mul_ball (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * e + 1 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ e) :
    #C * hammingBallCard p (Fintype.card ι) e = p ^ Fintype.card ι := by
  classical
  apply le_antisymm
  · have := ClassicalCode.card_biUnion_hammingBall (α := ZMod p) hd
    rw [ZMod.card] at this
    rw [← this]
    exact (card_le_univ _).trans_eq (by simp)
  · have := ClassicalCode.sphere_covering_bound (C := C) (ρ := e) fun y => by
      obtain ⟨c, hc, h⟩ := hcov y
      exact ⟨c, by simpa using hc, h⟩
    simpa using this

/-! ### Ternary perfect `2`-error-correcting codes -/

/-- `2 k.choose 2 = k (k - 1)`. -/
theorem two_mul_choose_two (k : ℕ) : 2 * (k.choose 2 : ℤ) = k * ((k : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h := Nat.choose_succ_right_eq k 1
    rw [Nat.choose_one_right] at h
    have h' : ((k.choose 2 * 2 : ℕ) : ℤ) = ((k * (k - 1) : ℕ) : ℤ) := congrArg _ h
    push_cast [Nat.cast_sub hk] at h'
    linear_combination h'

/-- `2 L_2(w) = 9 w² - (12 n + 3) w + 4 n² + 2` for ternary codes. -/
theorem two_mul_lloydPoly_two {n w : ℕ} (hw : w ≤ n) :
    2 * lloydPoly 2 n 2 w = 9 * (w : ℤ) ^ 2 - (12 * n + 3) * w + 4 * n ^ 2 + 2 := by
  simp only [lloydPoly, krawtchouk, sum_range_succ, sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, pow_zero, pow_one, Nat.cast_one, one_mul, mul_one, zero_add,
    Nat.sub_zero, Nat.sub_self]
  have h1 := two_mul_choose_two (n - w)
  have h2 := two_mul_choose_two w
  have h3 : (((n - w).choose 1 : ℕ) : ℤ) = n - w := by
    rw [Nat.choose_one_right, Nat.cast_sub hw]
  push_cast [Nat.cast_sub hw] at h1 h2 ⊢
  linear_combination 4 * h1 + h2 - 4 * (w : ℤ) * h3

/-- The ball of radius `2` in `𝔽_3^n` has `2 n² + 1` words. -/
theorem ball_two (n : ℕ) : (hammingBallCard 3 n 2 : ℤ) = 2 * n ^ 2 + 1 := by
  have h := two_mul_choose_two n
  simp only [hammingBallCard, sum_range_succ, sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right]
  push_cast at h ⊢
  linear_combination 2 * h

/-- The number theory behind the ternary case. -/
theorem eq_of_pow_three {n a b : ℕ} (hsum : 3 ^ (a + 1) + 2 * 3 ^ (b + 1) = 4 * n + 1)
    (hprod : 3 ^ (a + 1) * 3 ^ (b + 1) = 2 * n ^ 2 + 1) : n = 2 ∨ n = 11 := by
  set A := 3 ^ (a + 1) with hA
  set B := 3 ^ (b + 1) with hB
  have hsq : ((A : ℤ) - 2 * B) ^ 2 = 2 * A + 4 * B - 9 := by
    have h1 : ((A : ℤ) + 2 * B) = 4 * n + 1 := by exact_mod_cast hsum
    have h2 : ((A : ℤ) * B) = 2 * n ^ 2 + 1 := by exact_mod_cast hprod
    linear_combination (A + 2 * B + 4 * n - 1 : ℤ) * h1 - 8 * h2
  have hA3 : 3 ≤ A := by
    rw [hA]
    exact le_self_pow₀ (by norm_num) (by omega) |>.trans_eq' (by norm_num)
  have hB3 : 3 ≤ B := by
    rw [hB]
    exact le_self_pow₀ (by norm_num) (by omega) |>.trans_eq' (by norm_num)
  rcases Nat.lt_or_ge a 2 with ha | ha
  · interval_cases a
    · -- `A = 3`: `(B - 1) (B - 3) = 0`
      have : (4 : ℤ) * (((B : ℤ) - 1) * (B - 3)) = 0 := by
        simp only [hA, zero_add, pow_one, Nat.cast_ofNat] at hsq
        linear_combination hsq
      rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by norm_num)) with h | h
      · omega
      · left
        simp only [hA, zero_add, pow_one] at hsum
        omega
    · -- `A = 9`: `B² - 10 B + 18 = 0` has no power of `3` as a root
      exfalso
      have h : (B : ℤ) ^ 2 - 10 * B + 18 = 0 := by
        simp only [hA, Nat.reduceAdd, Nat.reducePow, Nat.cast_ofNat] at hsq
        have h4 : (4 : ℤ) * ((B : ℤ) ^ 2 - 10 * B + 18) = 0 := by linear_combination hsq
        exact (mul_eq_zero.1 h4).resolve_left (by norm_num)
      have hb : (B : ℤ) < 10 := by nlinarith
      have hb' : b + 1 < 3 := by
        by_contra hc
        have : 3 ^ 3 ≤ B := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hb2 : b ≤ 1 := by omega
      interval_cases b <;> simp [hB] at h
  rcases Nat.lt_or_ge b 2 with hb | hb
  · interval_cases b
    · -- `B = 3`: `(A - 3) (A - 11) = 0`
      have : ((A : ℤ) - 3) * (A - 11) = 0 := by
        simp only [hB, zero_add, pow_one, Nat.cast_ofNat] at hsq
        linear_combination hsq
      rcases mul_eq_zero.1 this with h | h
      · left
        simp only [hB, zero_add, pow_one] at hsum
        omega
      · exfalso
        have : A = 11 := by omega
        have ha' : a + 1 < 3 := by
          by_contra hc
          have : 3 ^ 3 ≤ A := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        omega
    · -- `B = 9`: `(A - 11) (A - 27) = 0`
      have : ((A : ℤ) - 11) * (A - 27) = 0 := by
        simp only [hB, Nat.reduceAdd, Nat.reducePow, Nat.cast_ofNat] at hsq
        linear_combination hsq
      rcases mul_eq_zero.1 this with h | h
      · exfalso
        have : A = 11 := by omega
        have : 3 ^ 3 ≤ A := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · right
        simp only [hB, Nat.reduceAdd, Nat.reducePow] at hsum
        omega
  -- both exponents `≥ 2`: `27 ∣ A, B` contradicts `(A - 2B)² = 2A + 4B - 9`
  exfalso
  obtain ⟨A', hA'⟩ : 27 ∣ A := by
    rw [hA, show (27 : ℕ) = 3 ^ 3 by norm_num]
    exact pow_dvd_pow 3 (by omega)
  obtain ⟨B', hB'⟩ : 27 ∣ B := by
    rw [hB, show (27 : ℕ) = 3 ^ 3 by norm_num]
    exact pow_dvd_pow 3 (by omega)
  rw [hA', hB'] at hsq
  push_cast at hsq
  have : (9 : ℤ) = 27 * (2 * A' + 4 * B' - 27 * ((A' : ℤ) - 2 * B') ^ 2) := by
    linear_combination hsq
  omega

omit [DecidableEq ι] in
/-- **Ternary perfect `2`-error-correcting codes have length `2` or `11`.** The first is the zero
code, the second is the ternary Golay code. -/
theorem ternary_perfect_two {C : Finset (ι → ZMod 3)}
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 5 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ 2) (hn : 2 ≤ Fintype.card ι) :
    Fintype.card ι = 2 ∨ Fintype.card ι = 11 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨W, hW, hWr⟩ := lloyd (p := 3) (e := 2) hd hcov hn
  obtain ⟨x, y, hne, rfl⟩ := card_eq_two.1 hW
  obtain ⟨hx1, hxn, hLx⟩ := hWr x (by simp)
  obtain ⟨hy1, hyn, hLy⟩ := hWr y (by simp)
  have ex := two_mul_lloydPoly_two hxn
  have ey := two_mul_lloydPoly_two hyn
  rw [hLx, mul_zero] at ex
  rw [hLy, mul_zero] at ey
  set n := Fintype.card ι with hn_def
  have hne' : (x : ℤ) ≠ y := by exact_mod_cast hne
  -- Vieta
  have hsum : 3 * ((x : ℤ) + y) = 4 * n + 1 := by
    have : ((y : ℤ) - x) * (9 * (x + y) - (12 * n + 3)) = 0 := by
      linear_combination ex - ey
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (by linarith) hne'
    · linarith
  have hprod : 9 * ((x : ℤ) * y) = 4 * n ^ 2 + 2 := by
    linear_combination ex + (3 * x) * hsum
  -- the sphere condition
  have htile := card_mul_ball (p := 3) (e := 2) hd hcov
  rw [← hn_def] at htile
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (Dvd.intro_left _ htile)
  have hball := ball_two n
  rw [hr] at hball
  push_cast at hball
  have hprod' : 9 * (x * y) = 2 * 3 ^ r := by
    have : ((9 * (x * y) : ℕ) : ℤ) = ((2 * 3 ^ r : ℕ) : ℤ) := by
      push_cast
      linear_combination hprod - 2 * hball
    exact_mod_cast this
  have hsum' : 3 * (x + y) = 4 * n + 1 := by
    have : ((3 * (x + y) : ℕ) : ℤ) = ((4 * n + 1 : ℕ) : ℤ) := by
      push_cast
      exact hsum
    exact_mod_cast this
  have hball' : 3 ^ r = 2 * n ^ 2 + 1 := by
    have : ((3 ^ r : ℕ) : ℤ) = ((2 * n ^ 2 + 1 : ℕ) : ℤ) := by
      push_cast
      exact hball
    exact_mod_cast this
  -- one zero is `3^a`, the other `2 · 3^b`
  have key : ∀ x y : ℕ, 9 * (x * y) = 2 * 3 ^ r → 3 * (x + y) = 4 * n + 1 → ¬ 2 ∣ x →
      n = 2 ∨ n = 11 := by
    intro x y hxy hs hx
    have hx2 : Nat.Coprime x 2 := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd
      Nat.prime_two).2 hx))
    have hxd : x ∣ 3 ^ r := hx2.dvd_of_dvd_mul_left (Dvd.intro (9 * y) (by linarith))
    obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hxd
    obtain ⟨y', rfl⟩ : 2 ∣ y := by
      have h2 : 2 ∣ 9 * (3 ^ a * y) := hxy ▸ dvd_mul_right 2 _
      have hc : Nat.Coprime 2 (9 * 3 ^ a) := by
        rw [Nat.coprime_mul_iff_right]
        exact ⟨by norm_num, Nat.Coprime.pow_right _ (by norm_num)⟩
      exact hc.dvd_of_dvd_mul_left (by rw [← mul_assoc] at h2; exact h2)
    have hy'd : y' ∣ 3 ^ r := Dvd.intro (9 * 3 ^ a) (by linarith)
    obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hy'd
    refine eq_of_pow_three (a := a) (b := b) ?_ ?_
    · rw [pow_succ, pow_succ]
      linarith
    · rw [pow_succ, pow_succ, ← hball']
      linarith
  by_cases hx : 2 ∣ x
  · by_cases hy : 2 ∣ y
    · exfalso
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      have : 2 ∣ 3 ^ r := ⟨9 * (x' * y'), by linarith⟩
      exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two this) (by norm_num)
    · exact key y x (by linarith) (by linarith) hy
  · exact key x y hprod' hsum' hx

end LinearCode.QaryLloyd
