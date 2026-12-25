/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Kloosterman.ConicFourier
import FTQCLean.ForMathlib.NumberTheory.SeparatedSum

/-!
# Exponential sums over boxes of `ℤ[ω]`

The circle method for the norm equation counts the points `u = κ (1 + 2 y)` with `y` in a box
`y₀ + [0, M)⁴` of `ℤ[ω] = ℤ⁴` whose residues lie on the conic modulo `𝔡`
(`abs_card_filter_conic_sub_le`). Its error term is a sum, over the nontrivial characters `φ`
of the plane modulo `𝔣 ∣ 𝔡`, of `|∑_{t ∈ [0, M)⁴} φ(g t mod 𝔣)|` (`boxCharSum`). This file
bounds that sum by `4 T (4M + T)³` with `T = 12 √N𝔣 (1 + log ⌈3 √N𝔣⌉)` (`boxCharSum_le`).

* An additive character `ψ` of `ℤ[ω]` with values on the unit circle is `x ↦ e^{i ⟨θ, x⟩}` for
  the angles `θᵢ = arg ψ(ωⁱ)` (`apply_eq_exp`), so its sum over a box is a product of four
  geometric sums (`norm_sum_boxVec_le`).
* If `ψ` is trivial on `f ℤ[ω]`, then `⟨θ, f ωʲ⟩ ∈ 2πℤ`. For a generator `f = r + s√2` of `𝔣`
  with `(|r| + 2|s|)² ≤ 9 N𝔣` (`exists_balanced_generator`) the frequencies `θ / 2π` of
  distinct such characters therefore differ by at least `1 / (3 √N𝔣)` in some coordinate
  (`eq_zero_of_forall_dot`).
* The sum over separated frequencies is `Finset.sum_prod_le_of_separated`.

This is the large-sieve input of the circle method for Gottesman, Theorem 15.2 (i); see
`docs/paper-gaps/thm15_2_clause_i.tex`.
-/

namespace CliffordTExact.NormSum

open Ideal Finset Zsqrtd ZOmega Real

variable {𝔣 : Ideal (ℤ√2)}

/-! ### Characters of `ℤ[ω]` -/

/-- The integer coordinates of `x = a + b ω + c ω² + d ω³`. -/
def zcoord (x : ZOmega) : Fin 4 → ℤ := ![x.a, x.b, x.c, x.d]

theorem zsmul_eq_mk (n : ℤ) (y : ZOmega) : n • y = ⟨n * y.a, n * y.b, n * y.c, n * y.d⟩ := rfl

theorem eq_sum_zcoord (x : ZOmega) : x = ∑ i, zcoord x i • omega8 ^ (i : ℕ) := by
  rw [Fin.sum_univ_four]
  change x = zcoord x 0 • omega8 ^ 0 + zcoord x 1 • omega8 ^ 1 + zcoord x 2 • omega8 ^ 2 +
    zcoord x 3 • omega8 ^ 3
  rw [omega8_pow_eq_zero, omega8_pow_eq_one, omega8_pow_eq_two, omega8_pow_eq_three,
    zsmul_eq_mk, zsmul_eq_mk, zsmul_eq_mk, zsmul_eq_mk]
  ext <;> simp [zcoord]

/-- The angle `arg ψ(ωⁱ)` of an additive character `ψ` of `ℤ[ω]`. -/
noncomputable def charAngle (ψ : AddChar ZOmega ℂ) (i : Fin 4) : ℝ :=
  Complex.arg (ψ (omega8 ^ (i : ℕ)))

theorem apply_omega8_pow (ψ : AddChar ZOmega ℂ) (hψ : ∀ y, ‖ψ y‖ = 1) (i : Fin 4) :
    ψ (omega8 ^ (i : ℕ)) = Complex.exp (charAngle ψ i * Complex.I) := by
  have := Complex.norm_mul_exp_arg_mul_I (ψ (omega8 ^ (i : ℕ)))
  rw [hψ, Complex.ofReal_one, one_mul] at this
  exact this.symm

/-- A character of `ℤ[ω]` with values on the unit circle is `x ↦ e^{i ⟨θ, x⟩}`. -/
theorem apply_eq_exp (ψ : AddChar ZOmega ℂ) (hψ : ∀ y, ‖ψ y‖ = 1) (x : ZOmega) :
    ψ x = Complex.exp ((∑ i, (zcoord x i : ℝ) * charAngle ψ i : ℝ) * Complex.I) := by
  conv_lhs => rw [eq_sum_zcoord x]
  rw [Fin.sum_univ_four, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul]
  simp only [AddChar.map_zsmul_eq_zpow, apply_omega8_pow ψ hψ, ← Complex.exp_intCast_mul,
    ← Complex.exp_add, Fin.sum_univ_four]
  congr 1
  push_cast
  ring

/-- If `ψ x = 1`, then `⟨θ, x⟩ / 2π` is an integer. -/
theorem exists_int_of_apply_eq_one (ψ : AddChar ZOmega ℂ) (hψ : ∀ y, ‖ψ y‖ = 1) {x : ZOmega}
    (hx : ψ x = 1) : ∃ n : ℤ, ∑ i, (zcoord x i : ℝ) * (charAngle ψ i / (2 * π)) = n := by
  rw [apply_eq_exp ψ hψ, Complex.exp_eq_one_iff] at hx
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, ?_⟩
  have h2 : (∑ i, (zcoord x i : ℝ) * charAngle ψ i : ℝ) = n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have hpi := pi_pos
  have h3 : ∑ i, (zcoord x i : ℝ) * (charAngle ψ i / (2 * π)) =
      (∑ i, (zcoord x i : ℝ) * charAngle ψ i) / (2 * π) := by
    rw [sum_div]
    simp_rw [mul_div_assoc]
  rw [h3, h2]
  field_simp

/-! ### Separation of frequencies -/

/-- **Separation of frequencies.** For `f = r + s√2 ≠ 0` and `δ (|r| + 2|s|) ≤ 1`, a real
vector `d` with `|dᵢ| < δ` and `⟨d, f ωʲ⟩ ∈ ℤ` for `j < 4` vanishes: the four integers are
smaller than `1` in absolute value, hence `0`, and the products `f ωʲ` are linearly
independent. -/
theorem eq_zero_of_forall_dot {f : ℤ√2} (hf : f ≠ 0) {δ : ℝ}
    (hδ : δ * (|(f.re : ℝ)| + 2 * |(f.im : ℝ)|) ≤ 1) {d : Fin 4 → ℝ} (hd : ∀ i, |d i| < δ)
    (hint : ∀ j : ℕ, j < 4 → ∃ n : ℤ,
      ∑ i, (zcoord (ofZsqrtd f * omega8 ^ j) i : ℝ) * d i = n) :
    d = 0 := by
  set r : ℝ := ((f.re : ℤ) : ℝ) with hr
  set s : ℝ := ((f.im : ℤ) : ℝ) with hs
  have hsum0 : ∑ i, (zcoord (ofZsqrtd f * omega8 ^ 0) i : ℝ) * d i =
      r * d 0 + s * d 1 - s * d 3 := by
    rw [omega8_pow_eq_zero, Fin.sum_univ_four]
    simp [zcoord, ofZsqrtd_apply, ofRI, hr, hs]
    ring
  have hsum1 : ∑ i, (zcoord (ofZsqrtd f * omega8 ^ 1) i : ℝ) * d i =
      s * d 0 + r * d 1 + s * d 2 := by
    rw [omega8_pow_eq_one, Fin.sum_univ_four]
    simp [zcoord, ofZsqrtd_apply, ofRI, hr, hs]
  have hsum2 : ∑ i, (zcoord (ofZsqrtd f * omega8 ^ 2) i : ℝ) * d i =
      s * d 1 + r * d 2 + s * d 3 := by
    rw [omega8_pow_eq_two, Fin.sum_univ_four]
    simp [zcoord, ofZsqrtd_apply, ofRI, hr, hs]
  have hsum3 : ∑ i, (zcoord (ofZsqrtd f * omega8 ^ 3) i : ℝ) * d i =
      -s * d 0 + s * d 2 + r * d 3 := by
    rw [omega8_pow_eq_three, Fin.sum_univ_four]
    simp [zcoord, ofZsqrtd_apply, ofRI, hr, hs]
  set D := max (max |d 0| |d 1|) (max |d 2| |d 3|) with hD
  have hD0 : |d 0| ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hD1 : |d 1| ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hD2 : |d 2| ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD3 : |d 3| ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hDδ : D < δ := max_lt (max_lt (hd 0) (hd 1)) (max_lt (hd 2) (hd 3))
  have hσ : 0 < |r| + 2 * |s| := by
    rcases eq_or_ne f.re 0 with h0 | h0
    · have h1 : f.im ≠ 0 := fun h1 => hf (Zsqrtd.ext h0 h1)
      have : 0 < |s| := abs_pos.2 (by rw [hs]; exact_mod_cast h1)
      positivity
    · have : 0 < |r| := abs_pos.2 (by rw [hr]; exact_mod_cast h0)
      positivity
  have hsmall : (|r| + 2 * |s|) * D < 1 := by
    calc (|r| + 2 * |s|) * D < (|r| + 2 * |s|) * δ := mul_lt_mul_of_pos_left hDδ hσ
      _ ≤ 1 := by linarith
  have habs3 : ∀ a b c x y z : ℝ, |x| ≤ D → |y| ≤ D → |z| ≤ D →
      |a| + |b| + |c| = |r| + 2 * |s| → |a * x + b * y + c * z| < 1 := by
    intro a b c x y z hx hy hz habc
    calc |a * x + b * y + c * z| ≤ |a * x| + |b * y| + |c * z| := abs_add_three _ _ _
      _ = |a| * |x| + |b| * |y| + |c| * |z| := by rw [abs_mul, abs_mul, abs_mul]
      _ ≤ |a| * D + |b| * D + |c| * D := by gcongr
      _ = (|r| + 2 * |s|) * D := by rw [← habc]; ring
      _ < 1 := hsmall
  have hzero : ∀ v : ℝ, (∃ n : ℤ, v = n) → |v| < 1 → v = 0 := by
    rintro v ⟨n, rfl⟩ hlt
    rw [← Int.cast_abs] at hlt
    have : |n| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at this
    have hn : n = 0 := by omega
    rw [hn, Int.cast_zero]
  have e0 : r * d 0 + s * d 1 - s * d 3 = 0 := by
    refine hzero _ (hsum0 ▸ hint 0 (by norm_num)) ?_
    have := habs3 r s (-s) (d 0) (d 1) (d 3) hD0 hD1 hD3 (by rw [abs_neg]; ring)
    rwa [neg_mul, ← sub_eq_add_neg] at this
  have e1 : s * d 0 + r * d 1 + s * d 2 = 0 :=
    hzero _ (hsum1 ▸ hint 1 (by norm_num)) (habs3 s r s (d 0) (d 1) (d 2) hD0 hD1 hD2 (by ring))
  have e2 : s * d 1 + r * d 2 + s * d 3 = 0 :=
    hzero _ (hsum2 ▸ hint 2 (by norm_num)) (habs3 s r s (d 1) (d 2) (d 3) hD1 hD2 hD3 (by ring))
  have e3 : -s * d 0 + s * d 2 + r * d 3 = 0 :=
    hzero _ (hsum3 ▸ hint 3 (by norm_num))
      (habs3 (-s) s r (d 0) (d 2) (d 3) hD0 hD2 hD3 (by rw [abs_neg]; ring))
  have hN : r ^ 2 - 2 * s ^ 2 ≠ 0 := by
    have h1 : f.norm ≠ 0 := fun h => hf (norm_eq_zero_iff_two.1 h)
    have h2 : ((f.norm : ℤ) : ℝ) = r ^ 2 - 2 * s ^ 2 := by
      rw [Zsqrtd.norm_def, hr, hs]
      push_cast
      ring
    rw [← h2]
    exact_mod_cast h1
  have h0 : d 0 = 0 := mul_left_cancel₀ hN (by linear_combination r * e0 - s * e1 + s * e3)
  have h1 : d 1 = 0 := mul_left_cancel₀ hN (by linear_combination r * e1 - s * e0 - s * e2)
  have h2 : d 2 = 0 := mul_left_cancel₀ hN (by linear_combination r * e2 - s * e1 - s * e3)
  have h3 : d 3 = 0 := mul_left_cancel₀ hN (by linear_combination r * e3 + s * e0 - s * e2)
  funext i
  fin_cases i <;> simp [h0, h1, h2, h3]

/-- **Balanced generators.** Every ideal of `ℤ[√2]` has a generator `f = r + s√2` with
`(|r| + 2|s|)² ≤ 9 N𝔣`: a generator minimizing `r² + 2s²` among `f λʲ` (`λ = 1 + √2`)
satisfies `r² + 2s² ≥ 4 |r s|`, hence `r² + 2s² ≤ 3 |r² - 2s²|`. -/
theorem exists_balanced_generator (𝔣 : Ideal (ℤ√2)) :
    ∃ f : ℤ√2, 𝔣 = span {f} ∧ ((|(f.re : ℝ)| + 2 * |(f.im : ℝ)|) ^ 2 ≤ 9 * absNorm 𝔣) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℤ√2, 𝔣 = span {g} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator 𝔣).symm⟩
  have hex : ∃ n : ℕ, ∃ f : ℤ√2, 𝔣 = span {f} ∧ (f.re ^ 2 + 2 * f.im ^ 2).toNat = n :=
    ⟨_, g, hg, rfl⟩
  obtain ⟨f, hf, hfn⟩ := Nat.find_spec hex
  have hmin : ∀ f' : ℤ√2, 𝔣 = span {f'} → f.re ^ 2 + 2 * f.im ^ 2 ≤ f'.re ^ 2 + 2 * f'.im ^ 2 := by
    intro f' hf'
    have h1 := Nat.find_min' hex ⟨f', hf', rfl⟩
    rw [← hfn] at h1
    have h2 : 0 ≤ f.re ^ 2 + 2 * f.im ^ 2 := by positivity
    have h3 : 0 ≤ f'.re ^ 2 + 2 * f'.im ^ 2 := by positivity
    omega
  have hlam : IsUnit (⟨1, 1⟩ : ℤ√2) := IsUnit.of_mul_eq_one (⟨-1, 1⟩ : ℤ√2) (by decide)
  have hlam' : IsUnit (⟨-1, 1⟩ : ℤ√2) := IsUnit.of_mul_eq_one (⟨1, 1⟩ : ℤ√2) (by decide)
  have hP1 := hmin (f * ⟨1, 1⟩) (by rw [span_singleton_mul_right_unit hlam, hf])
  have hP2 := hmin (f * ⟨-1, 1⟩) (by rw [span_singleton_mul_right_unit hlam', hf])
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at hP1 hP2
  set x := f.re
  set y := f.im
  have hQ : (x ^ 2 + 2 * y ^ 2) ^ 2 ≤ 9 * (x ^ 2 - 2 * y ^ 2) ^ 2 := by
    have q1 : 0 ≤ x ^ 2 + 4 * x * y + 2 * y ^ 2 := by nlinarith
    have q2 : 0 ≤ x ^ 2 - 4 * x * y + 2 * y ^ 2 := by nlinarith
    nlinarith [mul_nonneg q1 q2, sq_nonneg (x * y)]
  have hQ' : x ^ 2 + 2 * y ^ 2 ≤ 3 * |x ^ 2 - 2 * y ^ 2| := by
    have h0 : 0 ≤ x ^ 2 + 2 * y ^ 2 := by positivity
    rw [← pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero, mul_pow, sq_abs]
    linarith
  have hnorm : (absNorm 𝔣 : ℤ) = |x ^ 2 - 2 * y ^ 2| := by
    rw [hf, absNorm_span_singleton_two, Int.natCast_natAbs, Zsqrtd.norm_def]
    ring_nf
    rfl
  refine ⟨f, hf, ?_⟩
  have hR : ((|x| + 2 * |y|) ^ 2 : ℤ) ≤ 9 * absNorm 𝔣 := by
    rw [hnorm]
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have : (((|x| + 2 * |y|) ^ 2 : ℤ) : ℝ) ≤ ((9 * absNorm 𝔣 : ℤ) : ℝ) := by exact_mod_cast hR
  push_cast at this
  exact this

/-! ### Sums over boxes -/

/-- The point `t₀ + t₁ ω + t₂ ω² + t₃ ω³` of `ℤ[ω]`. -/
noncomputable def boxVec (t : Fin 4 → ℕ) : ZOmega := ∑ i, t i • omega8 ^ (i : ℕ)

/-- **Box sums of a character.** For a character `ψ` of `ℤ[ω]` with values on the unit circle,
`|∑_{t ∈ [0, M)⁴} ψ(t)| ≤ ∏ᵢ 2M / (1 + 2M |θᵢ / 2π|)`. -/
theorem norm_sum_boxVec_le (ψ : AddChar ZOmega ℂ) (hψ : ∀ y, ‖ψ y‖ = 1) (M : ℕ) :
    ‖∑ t ∈ Fintype.piFinset (fun _ : Fin 4 => range M), ψ (boxVec t)‖ ≤
      ∏ i, 2 * M / (1 + 2 * M * |charAngle ψ i / (2 * π)|) := by
  have hbox : ∀ t : Fin 4 → ℕ, ψ (boxVec t) = ∏ i : Fin 4, ψ (omega8 ^ (i : ℕ)) ^ t i := by
    intro t
    rw [boxVec, Fin.sum_univ_four, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul, Fin.prod_univ_four]
    simp only [AddChar.map_nsmul_eq_pow]
  simp_rw [hbox]
  rw [← prod_univ_sum (fun _ => range M) (fun (i : Fin 4) (s : ℕ) => ψ (omega8 ^ (i : ℕ)) ^ s),
    norm_prod]
  refine prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  refine (Complex.norm_geom_sum_le_of_norm_eq_one (hψ _) M).trans (le_of_eq ?_)
  have hpi := pi_pos
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), charAngle]
  congr 2
  field_simp

/-- **Sums over boxes of separated characters.** Let `f = r + s√2 ≠ 0` and
`δ (|r| + 2|s|) ≤ 1`. For a finite set `Ψ` of nontrivial characters of `ℤ[ω]` with values on
the unit circle that are trivial on `f ℤ[ω]`,
`∑_{ψ ∈ Ψ} |∑_{t ∈ [0, M)⁴} ψ(t)| ≤ 4 T (4M + T)³` with `T = (4/δ)(1 + log ⌈1/δ⌉)`. -/
theorem sum_norm_sum_boxVec_le (Ψ : Finset (AddChar ZOmega ℂ)) {f : ℤ√2} (hf : f ≠ 0) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ * (|(f.re : ℝ)| + 2 * |(f.im : ℝ)|) ≤ 1)
    (hnorm : ∀ ψ ∈ Ψ, ∀ y, ‖ψ y‖ = 1) (htriv : ∀ ψ ∈ Ψ, ∀ z, ψ (ofZsqrtd f * z) = 1)
    (hne : ∀ ψ ∈ Ψ, ψ ≠ 1) (M : ℕ) :
    ∑ ψ ∈ Ψ, ‖∑ t ∈ Fintype.piFinset (fun _ : Fin 4 => range M), ψ (boxVec t)‖ ≤
      4 * (4 / δ * (1 + Real.log ⌈δ⁻¹⌉₊)) *
        (4 * M + 4 / δ * (1 + Real.log ⌈δ⁻¹⌉₊)) ^ 3 := by
  classical
  have hpi := pi_pos
  set freq : AddChar ZOmega ℂ → Fin 4 → ℝ := fun ψ i => charAngle ψ i / (2 * π) with hfreq
  -- integrality of the frequencies against `f ωʲ`
  have hint : ∀ ψ ∈ Ψ, ∀ j : ℕ, j < 4 → ∃ n : ℤ,
      ∑ i, (zcoord (ofZsqrtd f * omega8 ^ j) i : ℝ) * freq ψ i = n :=
    fun ψ hψ j _ => exists_int_of_apply_eq_one ψ (hnorm ψ hψ) (htriv ψ hψ _)
  -- a character is determined by its frequencies
  have hdet : ∀ ψ ∈ Ψ, ∀ ψ' : AddChar ZOmega ℂ, (∀ y, ‖ψ' y‖ = 1) → freq ψ = freq ψ' →
      ψ = ψ' := by
    intro ψ hψ ψ' hψ' heq
    ext x
    rw [apply_eq_exp ψ (hnorm ψ hψ), apply_eq_exp ψ' hψ']
    have : charAngle ψ = charAngle ψ' := by
      funext i
      have := congrFun heq i
      simp only [hfreq] at this
      field_simp at this
      exact this
    rw [this]
  have hinj : Set.InjOn freq Ψ := fun ψ hψ ψ' hψ' heq =>
    hdet ψ hψ ψ' (hnorm ψ' hψ') heq
  have hpt : ∀ ψ ∈ Ψ, ‖∑ t ∈ Fintype.piFinset (fun _ : Fin 4 => range M), ψ (boxVec t)‖ ≤
      ∏ i, 2 * M / (1 + 2 * M * |freq ψ i|) :=
    fun ψ hψ => norm_sum_boxVec_le ψ (hnorm ψ hψ) M
  refine (sum_le_sum hpt).trans ?_
  rw [← sum_image (f := fun h : Fin 4 → ℝ => ∏ i, 2 * (M : ℝ) / (1 + 2 * M * |h i|)) hinj]
  have key := Finset.sum_prod_le_of_separated (Ψ.image freq) hδ0 (Nat.cast_nonneg M)
    ?_ ?_ ?_
  · simpa using key
  · intro h hh i
    obtain ⟨ψ, -, rfl⟩ := mem_image.1 hh
    simp only [hfreq, charAngle, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    rw [div_le_iff₀ (by positivity)]
    have := abs_le.2 ⟨(Complex.neg_pi_lt_arg (ψ (omega8 ^ (i : ℕ)))).le,
      Complex.arg_le_pi (ψ (omega8 ^ (i : ℕ)))⟩
    linarith
  · intro h hh h' hh' hne'
    obtain ⟨ψ, hψ, rfl⟩ := mem_image.1 hh
    obtain ⟨ψ', hψ', rfl⟩ := mem_image.1 hh'
    by_contra hcon
    push Not at hcon
    refine hne' (sub_eq_zero.1 (eq_zero_of_forall_dot hf hδ (d := freq ψ - freq ψ')
      (fun i => by simpa using hcon i) fun j hj => ?_))
    obtain ⟨n, hn⟩ := hint ψ hψ j hj
    obtain ⟨n', hn'⟩ := hint ψ' hψ' j hj
    refine ⟨n - n', ?_⟩
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, hn, hn', Int.cast_sub]
  · intro h hh
    obtain ⟨ψ, hψ, rfl⟩ := mem_image.1 hh
    by_contra hcon
    push Not at hcon
    have h0 : freq ψ = freq 1 := by
      rw [eq_zero_of_forall_dot hf hδ (d := freq ψ) hcon (hint ψ hψ)]
      funext i
      simp [hfreq, charAngle]
    exact hne ψ hψ (hdet ψ hψ 1 (fun y => by simp) h0)

/-! ### Box sums modulo an ideal -/

/-- The bound `4 T (4M + T)³` with `T = 12 √F (1 + log ⌈3 √F⌉)` for the box sums modulo an
ideal of norm `F`. -/
noncomputable def boxSumBound (F M : ℕ) : ℝ :=
  4 * (12 * √(F : ℝ) * (1 + Real.log ⌈3 * √(F : ℝ)⌉₊)) *
    (4 * M + 12 * √(F : ℝ) * (1 + Real.log ⌈3 * √(F : ℝ)⌉₊)) ^ 3

/-- The additive map `y ↦ (fst (g y), snd (g y))` from `ℤ[ω]` to the plane `ℤ[√2]²`. -/
noncomputable def boxLin (g : ℤ√2) : ZOmega →+ ℤ√2 × ℤ√2 where
  toFun y := (fst (ofZsqrtd g * y), snd (ofZsqrtd g * y))
  map_zero' := by
    rw [mul_zero]
    rfl
  map_add' x y := by
    rw [mul_add, fst_add, snd_add]
    rfl

theorem boxLin_apply (g : ℤ√2) (y : ZOmega) :
    boxLin g y = (fst (ofZsqrtd g * y), snd (ofZsqrtd g * y)) := rfl

/-- For `g` invertible modulo `𝔣`, every point of the plane modulo `𝔣` is `g y` for some
`y ∈ ℤ[ω]`. -/
theorem planeMk_comp_boxLin_surjective {g : ℤ√2} (hg : span {g} ⊔ 𝔣 = ⊤) :
    Function.Surjective ((planeMk 𝔣).comp (boxLin g)) := by
  obtain ⟨g', w, hw, hgw⟩ : ∃ g' w : ℤ√2, w ∈ 𝔣 ∧ g' * g + w = 1 := by
    have h1 : (1 : ℤ√2) ∈ span {g} ⊔ 𝔣 := hg ▸ Submodule.mem_top
    obtain ⟨a, ha, w, hw, haw⟩ := Submodule.mem_sup.1 h1
    obtain ⟨g', rfl⟩ := mem_span_singleton'.1 ha
    exact ⟨g', w, hw, haw⟩
  rintro ⟨p, q⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨ofZsqrtd g' * (ofZsqrtd a + ofZsqrtd b * omega8), ?_⟩
  have hgg : ofZsqrtd g * (ofZsqrtd g' * (ofZsqrtd a + ofZsqrtd b * omega8)) =
      ofZsqrtd (g * g') * (ofZsqrtd a + ofZsqrtd b * omega8) := by
    rw [map_mul, mul_assoc]
  have hmem : ∀ x : ℤ√2, Ideal.Quotient.mk 𝔣 (g * g' * x) = Ideal.Quotient.mk 𝔣 x := by
    intro x
    refine Ideal.Quotient.eq.2 ?_
    have : g * g' * x - x = -(w * x) := by linear_combination x * hgw
    rw [this]
    exact neg_mem (Ideal.mul_mem_right x 𝔣 hw)
  simp only [AddMonoidHom.comp_apply, boxLin_apply, planeMk_apply, hgg, fst_ofZsqrtd_mul,
    snd_ofZsqrtd_mul, fst_ofZsqrtd_add, snd_ofZsqrtd_add, hmem]

/-- **Box sums modulo an ideal.** For `𝔣 ≠ 0` and `g` invertible modulo `𝔣`, the nontrivial
exponential sums of the box `[0, M)⁴` mapped to the plane by `t ↦ Q + g t` satisfy
`∑_{φ ≠ 1} |∑_t φ(Q + g t mod 𝔣)| ≤ 4 T (4M + T)³` with `T = 12 √N𝔣 (1 + log ⌈3 √N𝔣⌉)`. -/
theorem boxCharSum_le (h𝔣 : 𝔣 ≠ ⊥) {g : ℤ√2} (hg : span {g} ⊔ 𝔣 = ⊤) (Q : ℤ√2 × ℤ√2)
    (M : ℕ) :
    boxCharSum 𝔣 (Fintype.piFinset fun _ : Fin 4 => range M)
      (fun t => Q + boxLin g (boxVec t)) ≤ boxSumBound (absNorm 𝔣) M := by
  classical
  have := finite_quotient h𝔣
  obtain ⟨f, hf, hbal⟩ := exists_balanced_generator 𝔣
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact h𝔣 (by rw [hf, span_singleton_eq_bot])
  have hF : (1 : ℝ) ≤ absNorm 𝔣 := by exact_mod_cast absNorm_pos h𝔣
  have hsq : 0 < √(absNorm 𝔣 : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hδ0 : 0 < (3 * √(absNorm 𝔣 : ℝ))⁻¹ := by positivity
  have hδ : (3 * √(absNorm 𝔣 : ℝ))⁻¹ * (|(f.re : ℝ)| + 2 * |(f.im : ℝ)|) ≤ 1 := by
    have h1 : |(f.re : ℝ)| + 2 * |(f.im : ℝ)| ≤ 3 * √(absNorm 𝔣 : ℝ) := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow,
        Real.sq_sqrt (by linarith)]
      linarith
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  set L := (planeMk 𝔣).comp (boxLin g) with hLdef
  have hL := planeMk_comp_boxLin_surjective hg
  set B := Fintype.piFinset fun _ : Fin 4 => range M with hB
  rw [boxCharSum_eq_sum]
  have hterm : ∀ φ : AddChar (Plane 𝔣) ℂ,
      ‖∑ t ∈ B, φ (planeMk 𝔣 (Q + boxLin g (boxVec t)))‖ =
        ‖∑ t ∈ B, (φ.compAddMonoidHom L) (boxVec t)‖ := by
    intro φ
    simp only [map_add, AddChar.map_add_eq_mul, ← mul_sum, _root_.norm_mul, AddChar.norm_apply,
      one_mul, AddChar.compAddMonoidHom_apply, hLdef, AddMonoidHom.comp_apply]
  simp_rw [hterm]
  rw [← sum_image (f := fun ψ : AddChar ZOmega ℂ => ‖∑ t ∈ B, ψ (boxVec t)‖)
    (fun φ₁ _ φ₂ _ h => AddChar.compAddMonoidHom_injective_left L hL h)]
  refine (sum_norm_sum_boxVec_le _ hf0 hδ0 hδ ?_ ?_ ?_ M).trans (le_of_eq ?_)
  · intro ψ hψ y
    obtain ⟨φ, -, rfl⟩ := mem_image.1 hψ
    exact AddChar.norm_apply φ (L y)
  · intro ψ hψ z
    obtain ⟨φ, -, rfl⟩ := mem_image.1 hψ
    rw [AddChar.compAddMonoidHom_apply]
    convert AddChar.map_zero_eq_one φ
    rw [hLdef, AddMonoidHom.comp_apply, boxLin_apply, planeMk_apply, mul_left_comm,
      fst_ofZsqrtd_mul, snd_ofZsqrtd_mul]
    have hm : ∀ x : ℤ√2, Ideal.Quotient.mk 𝔣 (f * x) = 0 := fun x =>
      Ideal.Quotient.eq_zero_iff_mem.2 (hf ▸ Ideal.mul_mem_right x _ (mem_span_singleton_self f))
    rw [hm, hm]
    rfl
  · intro ψ hψ h1
    obtain ⟨φ, hφ, rfl⟩ := mem_image.1 hψ
    refine (mem_filter.1 hφ).2 (AddChar.compAddMonoidHom_injective_left L hL ?_)
    refine h1.trans ?_
    ext x
    simp
  · rw [boxSumBound, inv_inv, div_inv_eq_mul]
    ring

end CliffordTExact.NormSum
