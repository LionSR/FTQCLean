/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.DelsarteCovering
import FTQCLean.Classical.Delsarte

/-!
# Lloyd's theorem

**Theorem** (`Lloyd.lloyd`). If a perfect `e`-error-correcting binary code of length `n` exists
(linear or not), with `e ≤ n`, then the Lloyd polynomial
`L_e(w) = ∑_{j ≤ e} K_j(w)` has `e` distinct zeros among `1, …, n`.

**Proof.** Write `Ĉ(u) = ∑_{c ∈ C} (-1)^{c · u}`.

* Every word is uniquely `c + y` with `c ∈ C` and `wt y ≤ e`, so for `u ≠ 0`,
  `0 = ∑_x (-1)^{x · u} = Ĉ(u) ∑_{wt y ≤ e} (-1)^{y · u} = Ĉ(u) L_e(wt u)`
  (`Lloyd.fourier_mul_eq_zero`, `Lloyd.sum_ball_sgn`). So `L_e` vanishes at the weight of every
  nonzero `u` with `Ĉ(u) ≠ 0`.
* There are at least `e` such weights (`Lloyd.le_card_weights`). This is Delsarte's covering
  argument for nonlinear codes: if `z` is at distance `> j` from `C`, the twisted binomial moment
  `∑_u Ĉ(u) C(wt u, j) (-1)^{z · u}` vanishes (`Lloyd.sum_fourier_choose`). Take `z` at distance
  `e` from one codeword, hence `≥ e` from all. If there were fewer than `e` such weights, the
  function `w ↦ ∑_{wt u = w} Ĉ(u) (-1)^{z · u}` would have vanishing binomial moments of all
  orders up to its support size, so it would vanish, while its value at `0` is `|C|`.

**Corollary** (`Lloyd.isSquare_of_perfect_two`). Since
`2 L_2(w) = (n - 2w + 1)² - (n - 1)`, a perfect `2`-error-correcting binary code of length `n ≥ 2`
forces `n - 1` to be a perfect square. This rules out `n = 90` again.

## References

* S. P. Lloyd, *Binary block coding*, Bell System Tech. J. 36 (1957).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 6, §10,
  Theorem 25.
-/

open Finset Module GolayDesign

namespace LinearCode.Lloyd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Characters of `𝔽₂ⁿ`.** `∑_x (-1)^{x · v}` is `2^n` if `v = 0` and `0` otherwise. -/
theorem sum_sgn_univ (v : ι → ZMod 2) :
    ∑ x : ι → ZMod 2, sgn (x ⬝ᵥ v) = if v = 0 then (2 ^ Fintype.card ι : ℂ) else 0 := by
  have h := sum_sgn_dotProduct (⊤ : LinearCode (ZMod 2) ι) v
  have hw : words (⊤ : LinearCode (ZMod 2) ι) = univ := by
    ext x
    simp [mem_words]
  have hd : v ∈ (⊤ : LinearCode (ZMod 2) ι).dual ↔ v = 0 := by
    rw [mem_dual]
    constructor
    · intro hv
      rw [← dotProduct_eq_zero_iff]
      intro w
      rw [dotProduct_comm]
      exact hv w Submodule.mem_top
    · rintro rfl x _
      exact dotProduct_zero x
  rw [hw] at h
  rw [h]
  by_cases hv : v = 0
  · subst hv
    simp [card_univ, ZMod.card]
  · have : v ∉ (⊤ : LinearCode (ZMod 2) ι).dual := fun h => hv (hd.1 h)
    simp [this, hv]

/-- The Fourier transform `Ĉ(u) = ∑_{c ∈ C} (-1)^{c · u}` of a code. -/
noncomputable def fourier (C : Finset (ι → ZMod 2)) (u : ι → ZMod 2) : ℂ :=
  ∑ c ∈ C, sgn (c ⬝ᵥ u)

/-- The Hamming ball of radius `e` around `0`. -/
noncomputable def ball (e : ℕ) : Finset (ι → ZMod 2) := univ.filter fun y => hammingNorm y ≤ e

variable {C : Finset (ι → ZMod 2)} {e : ℕ}

/-- **The Fourier transform of a perfect code.** For `u ≠ 0`,
`Ĉ(u) ∑_{wt y ≤ e} (-1)^{y · u} = 0`. -/
theorem fourier_mul_eq_zero (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * e + 1 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ e) {u : ι → ZMod 2} (hu : u ≠ 0) :
    fourier C u * ∑ y ∈ ball e, sgn (y ⬝ᵥ u) = 0 := by
  have h0 := sum_sgn_univ u
  simp only [hu, ite_false] at h0
  rw [← h0, fourier, sum_mul_sum, ← sum_product']
  refine sum_bij (fun p _ => p.1 + p.2) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · rintro ⟨c, y⟩ hp ⟨c', y'⟩ hp' h
    simp only [mem_product, ball, mem_filter, mem_univ, true_and] at hp hp'
    simp only at h
    have hcc : c = c' := by
      by_contra hne
      have h1 := hd c hp.1 c' hp'.1 hne
      have h2 := hammingDist_triangle c (c + y) c'
      have e1 : hammingDist c (c + y) = hammingNorm y := by
        rw [hammingDist_eq_hammingNorm, neg_add_cancel_left]
      have e2 : hammingDist (c + y) c' = hammingNorm y' := by
        rw [h, hammingDist_eq_hammingNorm, neg_add_rev, add_assoc, neg_add_cancel,
          add_zero, hammingNorm_neg]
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
    rw [add_dotProduct, sgn_add]

/-- The Lloyd polynomial `L_e(w) = ∑_{j ≤ e} K_j(w)`. -/
def lloydPoly (n e w : ℕ) : ℤ := ∑ j ∈ range (e + 1), krawtchouk 1 n j w

/-- `(-1)^{a b}` in two notations. -/
theorem sgn_mul_eq (a b : ZMod 2) : sgn (b * a) = (Delsarte.sgn a b : ℂ) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [Delsarte.sgn]

/-- **The ball sum is the Lloyd polynomial.** -/
theorem sum_ball_sgn (u : ι → ZMod 2) :
    ∑ y ∈ ball e, sgn (y ⬝ᵥ u) = (lloydPoly (Fintype.card ι) e (hammingNorm u) : ℂ) := by
  rw [lloydPoly, Int.cast_sum]
  rw [← sum_fiberwise_of_maps_to (s := ball e) (g := hammingNorm) (t := range (e + 1))
    fun y hy => by
      simp only [ball, mem_filter] at hy
      exact mem_range.2 (Nat.lt_succ_of_le hy.2)]
  refine sum_congr rfl fun j hj => ?_
  rw [Delsarte.krawtchouk_eq_sum u j, Int.cast_sum]
  have hfil : ((ball e).filter fun y => hammingNorm y = j) =
      univ.filter fun y : ι → ZMod 2 => hammingNorm y = j := by
    ext y
    simp only [ball, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro h
    have := mem_range.1 hj
    omega
  rw [hfil]
  refine sum_congr rfl fun y _ => ?_
  rw [Int.cast_prod, dotProduct, sgn_sum]
  exact prod_congr rfl fun i _ => sgn_mul_eq (u i) (y i)

/-- **Twisted binomial moments of a nonlinear code vanish far from it.** If `z` is at distance
`> j` from every codeword, `∑_u Ĉ(u) C(wt u, j) (-1)^{z · u} = 0`. -/
theorem sum_fourier_choose {z : ι → ZMod 2} {j : ℕ} (hz : ∀ c ∈ C, j < hammingDist z c) :
    ∑ u : ι → ZMod 2, fourier C u * ((hammingNorm u).choose j : ℂ) * sgn (z ⬝ᵥ u) = 0 := by
  have hcount : ∀ u : ι → ZMod 2, ((hammingNorm u).choose j : ℂ) =
      ∑ S ∈ (univ : Finset ι).powersetCard j, if S ⊆ supp u then 1 else 0 := by
    intro u
    rw [sum_boole, ← card_supp, ← card_powersetCard]
    congr 2
    ext S
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    tauto
  have h2 : (2 : ℂ) ^ j *
      ∑ u : ι → ZMod 2, fourier C u * ((hammingNorm u).choose j : ℂ) * sgn (z ⬝ᵥ u) = 0 := by
    simp_rw [hcount, mul_sum, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun S hS => ?_
    have hSj := (mem_powersetCard.1 hS).2
    have : ∀ u : ι → ZMod 2, (2 : ℂ) ^ j * (fourier C u * (if S ⊆ supp u then 1 else 0) *
        sgn (z ⬝ᵥ u)) = ∑ R ∈ S.powerset, (-1) ^ #R *
          ∑ c ∈ C, sgn ((c + z + PerfectCode.ind R) ⬝ᵥ u) := by
      intro u
      have hp := DelsarteCovering.prod_one_sub_sgn S u
      rw [DelsarteCovering.prod_one_sub_sgn_eq_sum, hSj] at hp
      rw [show (2 : ℂ) ^ j * (fourier C u * (if S ⊆ supp u then 1 else 0) * sgn (z ⬝ᵥ u)) =
          ((2 : ℂ) ^ j * (if S ⊆ supp u then 1 else 0)) * (fourier C u * sgn (z ⬝ᵥ u)) by ring,
        ← hp, sum_mul]
      refine sum_congr rfl fun R _ => ?_
      rw [fourier, mul_assoc, sum_mul, mul_sum]
      congr 1
      refine sum_congr rfl fun c _ => ?_
      rw [add_dotProduct, add_dotProduct, sgn_add, sgn_add, dotProduct_comm (PerfectCode.ind R)]
      ring
    rw [sum_congr rfl fun u _ => this u, sum_comm]
    refine sum_eq_zero fun R hR => ?_
    rw [← mul_sum, sum_comm]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun c hc => ?_)
    simp_rw [dotProduct_comm (c + z + PerfectCode.ind R)]
    rw [sum_sgn_univ]
    have hne : c + z + PerfectCode.ind R ≠ 0 := by
      intro h0
      have hcz : c = z + PerfectCode.ind R := by
        have := congrArg (· + (z + PerfectCode.ind R)) h0
        simp only [zero_add] at this
        rw [← this]
        funext i
        simp only [Pi.add_apply]
        generalize c i = a
        generalize z i = b
        generalize PerfectCode.ind R i = d
        revert a b d
        decide
      have h1 := hz c hc
      rw [hcz, hammingDist_eq_hammingNorm, neg_add_cancel_left, PerfectCode.hammingNorm_ind] at h1
      have := card_le_card (mem_powerset.1 hR)
      omega
    simp [hne]
  exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ two_ne_zero)

/-- The weights of the nonzero words `u` with `Ĉ(u) ≠ 0`. -/
noncomputable def weights (C : Finset (ι → ZMod 2)) : Finset ℕ := by
  classical
  exact (univ.filter fun u : ι → ZMod 2 => u ≠ 0 ∧ fourier C u ≠ 0).image hammingNorm

theorem mem_weights {w : ℕ} :
    w ∈ weights C ↔ ∃ u : ι → ZMod 2, u ≠ 0 ∧ fourier C u ≠ 0 ∧ hammingNorm u = w := by
  classical
  simp [weights, and_assoc]

/-- **Delsarte's covering argument:** a perfect code has at least `e` such weights. -/
theorem le_card_weights (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * e + 1 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ e) (hn : e ≤ Fintype.card ι) :
    e ≤ #(weights C) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c₀, hc₀, -⟩ := hcov 0
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (n := e) (s := (univ : Finset ι))
    (by rwa [card_univ])
  set z := c₀ + PerfectCode.ind S
  have hz : ∀ c ∈ C, e ≤ hammingDist z c := by
    intro c hc
    have hzc₀ : hammingDist c₀ z = e := by
      rw [hammingDist_eq_hammingNorm, neg_add_cancel_left, PerfectCode.hammingNorm_ind, hS]
    by_cases hcc : c = c₀
    · rw [hcc, hammingDist_comm, hzc₀]
    · have h1 := hd c hc c₀ hc₀ hcc
      have h2 := hammingDist_triangle c z c₀
      rw [hammingDist_comm c z, hammingDist_comm z c₀, hzc₀] at h2
      omega
  set W := weights C
  have h0W : 0 ∉ W := by
    rw [mem_weights]
    rintro ⟨u, hu, -, h⟩
    exact hu (hammingNorm_eq_zero.1 h)
  set M : ℕ → ℂ := fun w => ∑ u ∈ univ.filter (hammingNorm · = w), fourier C u * sgn (z ⬝ᵥ u)
    with hM
  have hMout : ∀ w ∉ insert 0 W, M w = 0 := by
    intro w hw
    refine sum_eq_zero fun u hu => ?_
    have huw := (mem_filter.1 hu).2
    by_cases hu0 : u = 0
    · exfalso
      rw [hu0, hammingNorm_zero] at huw
      exact hw (huw ▸ mem_insert_self _ _)
    · have : fourier C u = 0 := by
        by_contra hf
        exact hw (mem_insert_of_mem (mem_weights.2 ⟨u, hu0, hf, huw⟩))
      rw [this, zero_mul]
  have hmom : ∀ i < #(insert 0 W), ∑ w ∈ insert 0 W, M w * (w.choose i : ℂ) = 0 := by
    intro i hi
    rw [card_insert_of_notMem h0W] at hi
    have hzi : ∀ c ∈ C, i < hammingDist z c := fun c hc => by
      have := hz c hc
      omega
    have key := sum_fourier_choose hzi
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
    have : (univ.filter fun u : ι → ZMod 2 => hammingNorm u = 0) = {0} := by
      ext u
      simp
    simp only
    rw [this, sum_singleton, dotProduct_zero, sgn_zero, mul_one, fourier]
    simp
  rw [h1] at this
  have hC : (#C : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact card_ne_zero_of_mem hc₀
  exact hC this

omit [DecidableEq ι] in
/-- **Lloyd's theorem.** A perfect `e`-error-correcting binary code of length `n ≥ e` forces the
Lloyd polynomial `L_e` to have `e` distinct zeros in `{1, …, n}`. -/
theorem lloyd (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * e + 1 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ e) (hn : e ≤ Fintype.card ι) :
    ∃ W : Finset ℕ, #W = e ∧ ∀ w ∈ W, 1 ≤ w ∧ w ≤ Fintype.card ι ∧
      lloydPoly (Fintype.card ι) e w = 0 := by
  classical
  obtain ⟨W, hWsub, hW⟩ := exists_subset_card_eq (le_card_weights hd hcov hn)
  refine ⟨W, hW, fun w hw => ?_⟩
  obtain ⟨u, hu, hf, rfl⟩ := mem_weights.1 (hWsub hw)
  refine ⟨Nat.one_le_iff_ne_zero.2 fun h => hu (hammingNorm_eq_zero.1 h),
    hammingNorm_le_card_fintype, ?_⟩
  have h := fourier_mul_eq_zero hd hcov hu
  rw [sum_ball_sgn] at h
  exact_mod_cast (mul_eq_zero.1 h).resolve_left hf

/-! ### Perfect `2`-error-correcting codes -/

/-- `2 k.choose 2 = k (k - 1)`. -/
theorem two_mul_choose_two (k : ℕ) : 2 * (k.choose 2 : ℤ) = k * ((k : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h := Nat.choose_succ_right_eq k 1
    rw [Nat.choose_one_right] at h
    have h' : ((k.choose 2 * 2 : ℕ) : ℤ) = ((k * (k - 1) : ℕ) : ℤ) := congrArg _ h
    push_cast [Nat.cast_sub hk] at h'
    linear_combination h'

/-- `2 L_2(w) = (n - 2w + 1)² - (n - 1)`. -/
theorem two_mul_lloydPoly_two {n w : ℕ} (hw : w ≤ n) :
    2 * lloydPoly n 2 w = ((n : ℤ) - 2 * w + 1) ^ 2 - (n - 1) := by
  simp only [lloydPoly, krawtchouk, sum_range_succ, sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, pow_zero, pow_one, Nat.cast_one, one_pow, mul_one, one_mul, zero_add,
    Nat.sub_zero, Nat.sub_self]
  have h1 := two_mul_choose_two (n - w)
  have h2 := two_mul_choose_two w
  have h3 : (((n - w).choose 1 : ℕ) : ℤ) = n - w := by
    rw [Nat.choose_one_right, Nat.cast_sub hw]
  push_cast [Nat.cast_sub hw] at h1 h2 ⊢
  linear_combination h1 + h2 - 2 * (w : ℤ) * h3

omit [DecidableEq ι] in
/-- **A perfect `2`-error-correcting binary code of length `n ≥ 2` has `n - 1` a perfect
square.** -/
theorem isSquare_of_perfect_two (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 5 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ 2) (hn : 2 ≤ Fintype.card ι) :
    IsSquare ((Fintype.card ι : ℤ) - 1) := by
  classical
  obtain ⟨W, hW, hWr⟩ := lloyd (e := 2) hd hcov hn
  obtain ⟨w, hw⟩ : W.Nonempty := by
    rw [← card_pos, hW]
    omega
  obtain ⟨-, hwn, hL⟩ := hWr w hw
  have := two_mul_lloydPoly_two hwn
  rw [hL, mul_zero] at this
  exact ⟨(Fintype.card ι : ℤ) - 2 * w + 1, by linear_combination this⟩

/-- Lloyd's theorem rules out a perfect `2`-error-correcting binary code of length `90`. -/
theorem not_perfect_two_ninety (C : Finset (Fin 90 → ZMod 2))
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 5 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ 2) : False := by
  obtain ⟨r, hr⟩ := isSquare_of_perfect_two hd hcov (by simp)
  simp only [Fintype.card_fin] at hr
  push_cast at hr
  have hr' : r * r = 89 := by linarith
  have hb1 : r < 10 := by nlinarith
  have hb2 : -10 < r := by nlinarith
  interval_cases r <;> omega

end LinearCode.Lloyd
