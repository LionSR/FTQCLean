/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Geometric sums on the unit circle and sums over separated points

* `Complex.norm_geom_sum_le_of_norm_eq_one`: for `‖z‖ = 1` and `θ = arg z`,
  `‖∑_{t < M} zᵗ‖ ≤ 2M / (1 + M |θ| / π)`, which is `min(M, π / |θ|)` up to a factor `2`.
* `Finset.sum_prod_le_of_separated`: if `H ⊆ [-1/2, 1/2]ⁿ` is `δ`-separated in the maximum
  norm and avoids the open `δ`-cube about `0`, then
  `∑_{h ∈ H} ∏ᵢ 2M / (1 + 2M |hᵢ|) ≤ n T (4M + T)ⁿ⁻¹` with `T = (4/δ)(1 + log ⌈1/δ⌉)`.

Together they bound the sum of the absolute values of the exponential sums of a box of side `M`
over a separated family of frequencies, as in the large sieve.
-/

open Finset Real

namespace Complex

/-- The chord from a point of the unit circle to `1` is at least `2 |arg z| / π`. -/
theorem two_mul_abs_arg_div_pi_le_norm_sub_one {z : ℂ} (hz : ‖z‖ = 1) :
    2 * |arg z| / π ≤ ‖z - 1‖ := by
  have hz' : z = exp (I * (arg z : ℂ)) := by
    rw [mul_comm]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z, hz]
    simp
  have hnorm : ‖z - 1‖ = 2 * |Real.sin (arg z / 2)| := by
    conv_lhs => rw [hz']
    rw [norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  rw [hnorm]
  set θ := arg z
  have h1 : |θ| ≤ π := abs_le.2 ⟨(neg_pi_lt_arg z).le, arg_le_pi z⟩
  have hs : 2 / π * (|θ| / 2) ≤ Real.sin (|θ| / 2) :=
    mul_le_sin (by positivity) (by linarith)
  have hs' : Real.sin (|θ| / 2) ≤ |Real.sin (θ / 2)| := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]
      exact le_abs_self _
    · rw [abs_of_nonpos h, neg_div, Real.sin_neg]
      exact neg_le_abs _
  have hpi := pi_pos
  calc 2 * |θ| / π = 2 * (2 / π * (|θ| / 2)) := by field_simp
    _ ≤ 2 * |Real.sin (θ / 2)| := by linarith

/-- **Geometric sums on the unit circle.** For `‖z‖ = 1`,
`‖∑_{t < M} zᵗ‖ ≤ 2M / (1 + M |arg z| / π)`. -/
theorem norm_geom_sum_le_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (M : ℕ) :
    ‖∑ t ∈ range M, z ^ t‖ ≤ 2 * M / (1 + M * |arg z| / π) := by
  have hpi := pi_pos
  set A := (M : ℝ) * |arg z| / π with hA
  have hA0 : 0 ≤ A := by positivity
  have htriv : ‖∑ t ∈ range M, z ^ t‖ ≤ M := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, hz]
  by_cases hsmall : A ≤ 1
  · refine htriv.trans ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · push Not at hsmall
    have harg : arg z ≠ 0 := by
      intro h
      rw [hA, h, abs_zero, mul_zero, zero_div] at hsmall
      linarith
    have hz1 : z ≠ 1 := by
      intro h
      exact harg (by rw [h, arg_one])
    have hpos : 0 < 2 * |arg z| / π := by
      have := abs_pos.2 harg
      positivity
    have hnum : ‖z ^ M - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by simp [norm_pow, hz]; norm_num)
    rw [geom_sum_eq hz1, norm_div]
    calc ‖z ^ M - 1‖ / ‖z - 1‖ ≤ 2 / (2 * |arg z| / π) :=
          div_le_div₀ (by norm_num) hnum hpos (two_mul_abs_arg_div_pi_le_norm_sub_one hz)
      _ ≤ 2 * M / (1 + A) := by
        rw [div_le_div_iff₀ hpos (by positivity)]
        have : 2 * (M : ℝ) * (2 * |arg z| / π) = 4 * A := by rw [hA]; ring
        rw [this]
        linarith

end Complex

namespace Finset

/-- **Sums over separated points.** Let `H ⊆ [-1/2, 1/2]ⁿ` be a finite set whose distinct
points differ by at least `δ > 0` in some coordinate, and whose points each have a coordinate of
absolute value at least `δ`. Then, with `T = (4/δ)(1 + log ⌈1/δ⌉)`,
`∑_{h ∈ H} ∏ᵢ 2M / (1 + 2M |hᵢ|) ≤ n T (4M + T)ⁿ⁻¹`. The points are sorted into the cells
`(⌊2 |hᵢ| / δ⌋, sign hᵢ)`, which hold at most one point each, and one coordinate of each cell
is at least `2`. -/
theorem sum_prod_le_of_separated {n : ℕ} (H : Finset (Fin n → ℝ)) {δ M : ℝ} (hδ : 0 < δ)
    (hM : 0 ≤ M) (hbd : ∀ h ∈ H, ∀ i, |h i| ≤ 1 / 2)
    (hsep : ∀ h ∈ H, ∀ h' ∈ H, h ≠ h' → ∃ i, δ ≤ |h i - h' i|)
    (hne : ∀ h ∈ H, ∃ i, δ ≤ |h i|) :
    ∑ h ∈ H, ∏ i, 2 * M / (1 + 2 * M * |h i|) ≤
      n * (4 / δ * (1 + Real.log ⌈δ⁻¹⌉₊)) *
        (4 * M + 4 / δ * (1 + Real.log ⌈δ⁻¹⌉₊)) ^ (n - 1) := by
  classical
  set K := ⌈δ⁻¹⌉₊ with hK
  set T := 4 / δ * (1 + Real.log K) with hT
  set b : ℝ → ℝ := fun x => 2 * M / (1 + 2 * M * |x|) with hb
  have hb0 : ∀ x, 0 ≤ b x := fun x => by positivity
  have hb_anti : ∀ x y, |x| ≤ |y| → b y ≤ b x := fun x y h =>
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  set β : ℕ × Bool → ℝ := fun c => b (δ / 2 * c.1) with hβ
  have hβ0 : ∀ c, 0 ≤ β c := fun c => hb0 _
  set cell : (Fin n → ℝ) → Fin n → ℕ × Bool :=
    fun h i => (⌊2 * |h i| / δ⌋₊, decide (0 ≤ h i)) with hcell
  -- the cells are a lower bound for the coordinates
  have hpt : ∀ h, ∏ i, b (h i) ≤ ∏ i, β (cell h i) := fun h =>
    prod_le_prod₀ (fun i _ => hb0 _) fun i _ => by
      refine hb_anti _ _ ?_
      have h1 : (⌊2 * |h i| / δ⌋₊ : ℝ) ≤ 2 * |h i| / δ := Nat.floor_le (by positivity)
      rw [abs_of_nonneg (by positivity)]
      change δ / 2 * (⌊2 * |h i| / δ⌋₊ : ℝ) ≤ |h i|
      calc δ / 2 * (⌊2 * |h i| / δ⌋₊ : ℝ) ≤ δ / 2 * (2 * |h i| / δ) := by gcongr
        _ = |h i| := by field_simp
  -- each cell holds at most one point
  have hinj : Set.InjOn cell H := by
    intro h hh h' hh' heq
    by_contra hne'
    obtain ⟨i, hi⟩ := hsep h hh h' hh' hne'
    have h1 := congrFun heq i
    simp only [hcell, Prod.mk.injEq] at h1
    obtain ⟨hfl, hsg⟩ := h1
    have hfloor : ∀ x : ℝ, 0 ≤ x →
        (⌊x⌋₊ : ℝ) ≤ x ∧ x < ⌊x⌋₊ + 1 := fun x hx =>
      ⟨Nat.floor_le hx, Nat.lt_floor_add_one x⟩
    obtain ⟨a1, a2⟩ := hfloor (2 * |h i| / δ) (by positivity)
    obtain ⟨b1, b2⟩ := hfloor (2 * |h' i| / δ) (by positivity)
    rw [hfl] at a1 a2
    have hd : |2 * |h i| / δ - 2 * |h' i| / δ| < 1 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    have hd' : |(|h i| - |h' i|)| < δ / 2 := by
      rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_two, abs_of_pos hδ,
        div_lt_one hδ] at hd
      linarith
    have heq' : |h i - h' i| = |(|h i| - |h' i|)| := by
      by_cases h0 : 0 ≤ h i
      · have h0' : 0 ≤ h' i := by simpa [h0] using hsg
        rw [abs_of_nonneg h0, abs_of_nonneg h0']
      · have h0' : ¬ 0 ≤ h' i := by simpa [h0] using hsg
        push Not at h0 h0'
        rw [abs_of_neg h0, abs_of_neg h0', ← abs_neg]
        ring_nf
    linarith
  set S : Finset (ℕ × Bool) := range (K + 1) ×ˢ univ with hS
  have hrange : ∀ h ∈ H, cell h ∈ Fintype.piFinset fun _ => S := by
    intro h hh
    refine Fintype.mem_piFinset.2 fun i => mem_product.2 ⟨mem_range.2 ?_, mem_univ _⟩
    refine Nat.lt_succ_of_le ((Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil _))
    rw [div_le_iff₀ hδ, inv_mul_cancel₀ hδ.ne']
    linarith [hbd h hh i]
  have hbig : ∀ h ∈ H, ∃ i, 2 ≤ (cell h i).1 := by
    intro h hh
    obtain ⟨i, hi⟩ := hne h hh
    refine ⟨i, Nat.le_floor ?_⟩
    rw [le_div_iff₀ hδ]
    push_cast
    linarith
  -- the sums over one coordinate
  have hsum0 : ∑ c ∈ range (K + 1), b (δ / 2 * c) ≤ 2 * M + 2 / δ * (1 + Real.log K) := by
    rw [sum_range_succ']
    have hterm : ∀ c ∈ range K, b (δ / 2 * ((c + 1 : ℕ) : ℝ)) ≤ 2 / δ * (1 / ((c : ℝ) + 1)) := by
      intro c _
      have hc : (0 : ℝ) < (c : ℝ) + 1 := by positivity
      simp only [hb]
      push_cast
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    have hharm : ∑ c ∈ range K, 1 / ((c : ℝ) + 1) ≤ 1 + Real.log K := by
      have := harmonic_le_one_add_log K
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
      push_cast at this
      simpa only [one_div] using this
    have h0 : b (δ / 2 * ((0 : ℕ) : ℝ)) = 2 * M := by simp [hb]
    rw [h0]
    have := sum_le_sum hterm
    rw [← mul_sum] at this
    nlinarith [div_pos two_pos hδ]
  have hsum1 : ∑ c ∈ range (K + 1), (if 2 ≤ c then b (δ / 2 * c) else 0) ≤
      2 / δ * (1 + Real.log K) := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, show ¬ 2 ≤ 0 by omega, ite_false, add_zero]
    have hterm : ∀ c ∈ range K, (if 2 ≤ c + 1 then b (δ / 2 * ((c + 1 : ℕ) : ℝ)) else 0) ≤
        2 / δ * (1 / ((c : ℝ) + 1)) := by
      intro c _
      have hc : (0 : ℝ) < (c : ℝ) + 1 := by positivity
      split_ifs
      · simp only [hb]
        push_cast
        rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
        field_simp
        nlinarith
      · positivity
    have hharm : ∑ c ∈ range K, 1 / ((c : ℝ) + 1) ≤ 1 + Real.log K := by
      have := harmonic_le_one_add_log K
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
      push_cast at this
      simpa only [one_div] using this
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hharm (div_pos two_pos hδ).le
  have hS0 : ∑ c ∈ S, β c ≤ 4 * M + T := by
    rw [hS, sum_product]
    simp only [hβ, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    rw [← mul_sum, hT]
    have h4 : 4 / δ * (1 + Real.log K) = 2 * (2 / δ * (1 + Real.log K)) := by ring
    rw [h4]
    linarith
  have hS1 : ∑ c ∈ S, (if 2 ≤ c.1 then β c else 0) ≤ T := by
    rw [hS, sum_product]
    simp only [hβ, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    rw [← mul_sum, hT]
    have h4 : 4 / δ * (1 + Real.log K) = 2 * (2 / δ * (1 + Real.log K)) := by ring
    rw [h4]
    linarith
  have hT0 : 0 ≤ T := le_trans (sum_nonneg fun c _ => by split_ifs <;> simp [hβ0]) hS1
  -- the union bound over the large coordinate
  set γ : Fin n → Fin n → ℕ × Bool → ℝ :=
    fun i l c => if l = i then (if 2 ≤ c.1 then β c else 0) else β c with hγ
  have hγ0 : ∀ i l c, 0 ≤ γ i l c := fun i l c => by
    simp only [hγ]
    split_ifs <;> simp [hβ0]
  calc ∑ h ∈ H, ∏ i, 2 * M / (1 + 2 * M * |h i|) ≤ ∑ h ∈ H, ∏ i, β (cell h i) :=
        sum_le_sum fun h _ => hpt h
    _ = ∑ k ∈ H.image cell, ∏ i, β (k i) := by rw [sum_image hinj]
    _ ≤ ∑ k ∈ (Fintype.piFinset fun _ => S).filter (fun k => ∃ i, 2 ≤ (k i).1),
          ∏ i, β (k i) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => prod_nonneg fun i _ => hβ0 _
        intro k hk
        obtain ⟨h, hh, rfl⟩ := mem_image.1 hk
        exact mem_filter.2 ⟨hrange h hh, hbig h hh⟩
    _ ≤ ∑ k ∈ (Fintype.piFinset fun _ => S).filter (fun k => ∃ i, 2 ≤ (k i).1),
          ∑ i, ∏ l, γ i l (k l) := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨i, hi⟩ := (mem_filter.1 hk).2
        refine le_trans (le_of_eq ?_)
          (single_le_sum (fun j _ => prod_nonneg fun l _ => hγ0 j l _) (mem_univ i))
        refine prod_congr rfl fun l _ => ?_
        by_cases hl : l = i
        · subst hl
          simp [hγ, hi]
        · simp [hγ, hl]
    _ ≤ ∑ k ∈ Fintype.piFinset (fun _ => S), ∑ i, ∏ l, γ i l (k l) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ =>
          sum_nonneg fun i _ => prod_nonneg fun l _ => hγ0 i l _
    _ = ∑ i, ∏ l, ∑ c ∈ S, γ i l c := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => (prod_univ_sum (fun _ => S) (γ i)).symm
    _ ≤ ∑ _i : Fin n, T * (4 * M + T) ^ (n - 1) := by
        refine sum_le_sum fun i _ => ?_
        rw [← mul_prod_erase _ _ (mem_univ i)]
        have hfirst : ∑ c ∈ S, γ i i c ≤ T := by simpa [hγ] using hS1
        have hrest : ∏ l ∈ univ.erase i, ∑ c ∈ S, γ i l c ≤ (4 * M + T) ^ (n - 1) := by
          have : ∀ l ∈ univ.erase i, ∑ c ∈ S, γ i l c ≤ 4 * M + T := by
            intro l hl
            have hl' : l ≠ i := ne_of_mem_erase hl
            simpa [hγ, hl'] using hS0
          refine (prod_le_prod₀ (fun l _ => sum_nonneg fun c _ => hγ0 i l c) this).trans ?_
          rw [prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
        exact mul_le_mul hfirst hrest (prod_nonneg fun l _ => sum_nonneg fun c _ => hγ0 i l c)
          hT0
    _ = n * T * (4 * M + T) ^ (n - 1) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Finset
