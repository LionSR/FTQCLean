/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Kloosterman.BoxSum

/-!
# Boxes of candidates for the norm equation

The circle method for the norm equation (Gottesman, Theorem 15.2 (i); see
`docs/paper-gaps/thm15_2_clause_i.tex`) runs over the points `u = w + 2 v` of `ℤ[ω]`, where
`w` is a fixed centre with `w ≡ 1` modulo `2` and `v = t₀ + t₁ ω + t₂ ω² + t₃ ω³` ranges over a
box `[0, M)⁴`. This file records what the counting argument needs about these points:

* the relative norm `u ū` is the binary form `N(α, β) = α² + √2 αβ + β²` of the coordinates
  `u = α + β ω` (`relNorm_eq_pnorm`);
* the real embeddings of `m = 2^k - u ū` are `2^k - |u|²` and `2^k - |u•|²`
  (`two_pow_sub_relNorm_re_add`, `two_pow_sub_relNorm_re_sub`), so `m` is totally positive and its
  norm `N(m)` lies in a short window when `u` is close to the centre of the candidate region
  (`window_of_norm_le`, `window_of_norm_sub_le`);
* `u ≡ 1` modulo `2` forces `m ≡ 1` modulo `2` with even `√2`-part, hence `χ(m) = 1`
  (`relNorm_odd`, `chi_span_eq_one`);
* every complex number lies within `8` of such a centre whose conjugate is within `8` of `0`
  (`exists_center`);
* the integers of a window `[D₋, D₊]` are bracketed by `Y² ≤ D ≤ Y Y₊` with `Y = ⌊√D₋⌋` and
  `Y₊ = ⌊D₊ / Y⌋ + 1` (`window_nat`).
-/

namespace CliffordTExact.NormSum

open Ideal Finset Zsqrtd ZOmega

/-! ### Real embeddings -/

/-- The relative norm `u ū` of `u = α + β ω` is `α² + √2 αβ + β²`. -/
theorem relNorm_eq_pnorm (u : ZOmega) : relNorm u = pnorm sqrtd (fst u, snd u) := by
  ext <;> simp [relNorm, normSq_eq, pnorm, fst, snd, sq] <;> ring

theorem toC_ofZsqrtd (x : ℤ√2) : toC (ofZsqrtd x) = ((x.re + x.im * Real.sqrt 2 : ℝ) : ℂ) := by
  rw [ofZsqrtd_apply, toC_ofRI]
  simp

theorem toC_bul_ofZsqrtd (x : ℤ√2) :
    toC (bul (ofZsqrtd x)) = ((x.re - x.im * Real.sqrt 2 : ℝ) : ℂ) := by
  rw [ofZsqrtd_apply, toC_bul_ofRI]
  simp

/-- The first real embedding of `u ū` is `|u|²`. -/
theorem relNorm_re_add (u : ZOmega) :
    ((relNorm u).re : ℝ) + (relNorm u).im * Real.sqrt 2 = ‖toC u‖ ^ 2 := by
  have h := toC_ofZsqrtd (relNorm u)
  rw [ofZsqrtd_relNorm, toC_normSq_eq, Complex.normSq_eq_norm_sq] at h
  exact (Complex.ofReal_injective h).symm

/-- The second real embedding of `u ū` is `|u•|²`. -/
theorem relNorm_re_sub (u : ZOmega) :
    ((relNorm u).re : ℝ) - (relNorm u).im * Real.sqrt 2 = ‖toC (bul u)‖ ^ 2 := by
  have h := toC_bul_ofZsqrtd (relNorm u)
  rw [ofZsqrtd_relNorm, bul_normSq, toC_normSq_eq, Complex.normSq_eq_norm_sq] at h
  exact (Complex.ofReal_injective h).symm

/-- The norm of `ℤ[√2]` is the product of the two real embeddings. -/
theorem norm_eq_mul (m : ℤ√2) :
    (m.norm : ℝ) = (m.re + m.im * Real.sqrt 2) * (m.re - m.im * Real.sqrt 2) := by
  rw [Zsqrtd.norm_def]
  push_cast
  linear_combination ((m.im : ℝ) * m.im) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

theorem re_two_pow (k : ℕ) : ((2 : ℤ√2) ^ k).re = 2 ^ k ∧ ((2 : ℤ√2) ^ k).im = 0 := by
  have : (2 : ℤ√2) ^ k = ((2 ^ k : ℤ) : ℤ√2) := by push_cast; rfl
  rw [this]
  exact ⟨Zsqrtd.re_intCast _, Zsqrtd.im_intCast _⟩

theorem two_pow_sub_relNorm_re_add (k : ℕ) (u : ZOmega) :
    (((2 : ℤ√2) ^ k - relNorm u).re : ℝ) + ((2 : ℤ√2) ^ k - relNorm u).im * Real.sqrt 2 =
      2 ^ k - ‖toC u‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := re_two_pow k
  rw [Zsqrtd.re_sub, Zsqrtd.im_sub, h1, h2]
  push_cast
  linarith [relNorm_re_add u]

theorem two_pow_sub_relNorm_re_sub (k : ℕ) (u : ZOmega) :
    (((2 : ℤ√2) ^ k - relNorm u).re : ℝ) - ((2 : ℤ√2) ^ k - relNorm u).im * Real.sqrt 2 =
      2 ^ k - ‖toC (bul u)‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := re_two_pow k
  rw [Zsqrtd.re_sub, Zsqrtd.im_sub, h1, h2]
  push_cast
  linarith [relNorm_re_sub u]

/-! ### Parity -/

/-- If `u ≡ 1` modulo `2`, then `u ū` is odd with even `√2`-part. -/
theorem relNorm_odd {u : ZOmega} (ha : Odd u.a) (hb : Even u.b) (hc : Even u.c)
    (hd : Even u.d) : Odd (relNorm u).re ∧ Even (relNorm u).im := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  obtain ⟨r, hr⟩ := hc
  obtain ⟨s, hs⟩ := hd
  simp only [relNorm, normSq_eq, hp, hq, hr, hs]
  exact ⟨⟨2 * p ^ 2 + 2 * p + 2 * q ^ 2 + 2 * r ^ 2 + 2 * s ^ 2, by ring⟩,
    ⟨(2 * p + 1) * q + 2 * q * r + 2 * r * s - s * (2 * p + 1), by ring⟩⟩

/-- A totally positive `m = a + b√2` with `a` odd and `b` even has `N(m) ≡ 1` modulo `4`, so
`χ(m) = 1`. -/
theorem chi_span_eq_one {m : ℤ√2} (hn : 0 < m.norm) (hre : Odd m.re) (him : Even m.im) :
    chi (span {m}) = 1 := by
  have h4 : m.norm % 4 = 1 := by
    obtain ⟨p, hp⟩ := hre
    obtain ⟨q, hq⟩ := him
    rw [Zsqrtd.norm_def, hp, hq]
    have : (2 * p + 1) * (2 * p + 1) - 2 * (q + q) * (q + q) =
        4 * (p * p + p - 2 * q * q) + 1 := by ring
    rw [this]
    omega
  have h : (m.norm.natAbs : ℤ) = m.norm := Int.natAbs_of_nonneg hn.le
  rw [chi_eq, absNorm_span_singleton_two, ite_eq_right (show ¬m.norm.natAbs % 2 = 0 by omega),
    ite_eq_left (show m.norm.natAbs % 4 = 1 by omega)]

/-! ### Points of the box -/

theorem boxVec_eq (t : Fin 4 → ℕ) : boxVec t = ⟨t 0, t 1, t 2, t 3⟩ := by
  rw [boxVec, Fin.sum_univ_four]
  change t 0 • omega8 ^ 0 + t 1 • omega8 ^ 1 + t 2 • omega8 ^ 2 + t 3 • omega8 ^ 3 = _
  rw [omega8_pow_eq_zero, omega8_pow_eq_one, omega8_pow_eq_two, omega8_pow_eq_three]
  ext <;> simp

theorem norm_zeta : ‖zeta‖ = 1 := by
  have h : ‖zeta‖ ^ 8 = 1 := by
    rw [← norm_pow, show zeta ^ 8 = (zeta ^ 4) ^ 2 by ring, zeta_pow_four]
    simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h

theorem norm_toC_le (x : ZOmega) :
    ‖toC x‖ ≤ |(x.a : ℝ)| + |(x.b : ℝ)| + |(x.c : ℝ)| + |(x.d : ℝ)| := by
  rw [toC]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;>
    simp [norm_zeta]

theorem toC_ofZsqrtd_two : toC (ofZsqrtd 2) = 2 := by
  rw [toC_ofZsqrtd]
  simp

/-- A point `w + 2 v` of a box `[0, M)⁴` around `w` stays within `8 (M - 1)` of `w`, and so do
its conjugates. -/
theorem norm_toC_box_le {w : ZOmega} {M : ℕ} {t : Fin 4 → ℕ}
    (ht : t ∈ Fintype.piFinset fun _ : Fin 4 => range M) :
    ‖toC (w + ofZsqrtd 2 * boxVec t) - toC w‖ ≤ 8 * (M - 1) ∧
      ‖toC (bul (w + ofZsqrtd 2 * boxVec t)) - toC (bul w)‖ ≤ 8 * (M - 1) := by
  have hle : ∀ i, (t i : ℝ) ≤ M - 1 := fun i => by
    have := mem_range.1 (Fintype.mem_piFinset.1 ht i)
    have : (t i : ℝ) + 1 ≤ M := by exact_mod_cast this
    linarith
  have hsum : (t 0 : ℝ) + t 1 + t 2 + t 3 ≤ 4 * (M - 1) := by
    linarith [hle 0, hle 1, hle 2, hle 3]
  have h2 : bul (ofZsqrtd 2) = ofZsqrtd 2 := by
    rw [bul_ofZsqrtd]
    rfl
  constructor
  · rw [toC_add, toC_mul, toC_ofZsqrtd_two, add_sub_cancel_left, _root_.norm_mul,
      Complex.norm_two]
    have := norm_toC_le (boxVec t)
    rw [boxVec_eq] at this ⊢
    simp only [Int.cast_natCast, Nat.abs_cast] at this
    linarith
  · rw [bul_add, bul_mul, h2, toC_add, toC_mul, toC_ofZsqrtd_two, add_sub_cancel_left,
      _root_.norm_mul, Complex.norm_two]
    have := norm_toC_le (bul (boxVec t))
    rw [boxVec_eq] at this ⊢
    simp only [bul_a, bul_b, bul_c, bul_d, Int.cast_neg, abs_neg, Int.cast_natCast,
      Nat.abs_cast] at this
    linarith

/-- The points `w + 2 v` of the box around a centre `w ≡ 1` modulo `2` are `≡ 1` modulo `2`. -/
theorem odd_box {w : ZOmega} (ha : Odd w.a) (hb : Even w.b) (hc : Even w.c) (hd : Even w.d)
    (t : Fin 4 → ℕ) :
    Odd (w + ofZsqrtd 2 * boxVec t).a ∧ Even (w + ofZsqrtd 2 * boxVec t).b ∧
      Even (w + ofZsqrtd 2 * boxVec t).c ∧ Even (w + ofZsqrtd 2 * boxVec t).d := by
  rw [boxVec_eq]
  simp only [add_a, add_b, add_c, add_d, mul_a, mul_b, mul_c, mul_d, ofZsqrtd_a, ofZsqrtd_b,
    ofZsqrtd_c, ofZsqrtd_d, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]
  refine ⟨ha.add_even ⟨t 0, by ring⟩, hb.add ⟨t 1, by ring⟩, hc.add ⟨t 2, by ring⟩,
    hd.add ⟨t 3, by ring⟩⟩

/-- The coordinates of `w + 2 v` are an affine function `Q + 2 v` of `v`. -/
theorem fst_snd_box (w : ZOmega) (t : Fin 4 → ℕ) :
    (fst (w + ofZsqrtd 2 * boxVec t), snd (w + ofZsqrtd 2 * boxVec t)) =
      (fst w, snd w) + boxLin 2 (boxVec t) := by
  rw [fst_add, snd_add, boxLin_apply]
  rfl

/-- Every complex number lies within `8` of a centre `w ≡ 1` modulo `2` whose conjugate lies
within `8` of `0`. -/
theorem exists_center (z : ℂ) : ∃ w : ZOmega, Odd w.a ∧ Even w.b ∧ Even w.c ∧ Even w.d ∧
    ‖toC w - z‖ ≤ 8 ∧ ‖toC (bul w)‖ ≤ 8 := by
  have hl : GridProblem.lam ^ 3 ≤ 4 * 2 * 2 := by
    have := GridProblem.lam_cube_le
    linarith
  obtain ⟨a, b, hab1, hab2⟩ := GridProblem.solvable_of_le_mul (x := (z.re - 1) / 2)
    (y := -1 / 2) two_pos two_pos hl
  obtain ⟨c, d, hcd1, hcd2⟩ := GridProblem.solvable_of_le_mul (x := z.im / 2) (y := 0)
    two_pos two_pos hl
  refine ⟨ofRI (1 + 2 * a) (2 * b) (2 * c) (2 * d), ⟨a, by simp [ofRI]; ring⟩,
    ⟨b + d, by simp [ofRI]; ring⟩, ⟨c, by simp [ofRI]; ring⟩, ⟨d - b, by simp [ofRI]; ring⟩,
    ?_, ?_⟩
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : (toC (ofRI (1 + 2 * a) (2 * b) (2 * c) (2 * d)) - z).re =
        2 * ((a : ℝ) + b * Real.sqrt 2 - (z.re - 1) / 2) := by
      rw [Complex.sub_re, toC_ofRI]
      simp
      ring
    have h2 : (toC (ofRI (1 + 2 * a) (2 * b) (2 * c) (2 * d)) - z).im =
        2 * ((c : ℝ) + d * Real.sqrt 2 - z.im / 2) := by
      rw [Complex.sub_im, toC_ofRI]
      simp
      ring
    rw [h1, h2, abs_mul, abs_mul, abs_two]
    linarith
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : (toC (bul (ofRI (1 + 2 * a) (2 * b) (2 * c) (2 * d)))).re =
        2 * ((a : ℝ) - b * Real.sqrt 2 - -1 / 2) := by
      rw [toC_bul_ofRI]
      simp
      ring
    have h2 : (toC (bul (ofRI (1 + 2 * a) (2 * b) (2 * c) (2 * d)))).im =
        2 * ((c : ℝ) - d * Real.sqrt 2 - 0) := by
      rw [toC_bul_ofRI]
      simp
      ring
    rw [h1, h2, abs_mul, abs_mul, abs_two]
    linarith

/-! ### Windows -/

/-- With `σ₁ = S² - |x|²` and `σ₂ = S² - |y|²`: if `x` lies within `ρ` of a point `z₀` of modulus
`S (1 - ε²/4)` and `|y| ≤ ρ` with `8 ρ ≤ η S ε²`, then `σ₁, σ₂ > 0` and `σ₁ σ₂` lies within the
factors `1 ± η` of `D₀ = S⁴ ε² (1/2 - ε²/16)`. -/
theorem window_of_norm_le {S ε η ρ : ℝ} {x y z₀ : ℂ} (hS : 0 < S) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (hη : η ≤ 1 / 2) (hρ : 0 ≤ ρ) (hρη : 8 * ρ ≤ η * S * ε ^ 2)
    (hz : ‖z₀‖ = S * (1 - ε ^ 2 / 4)) (hx : ‖x - z₀‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    0 < S ^ 2 - ‖x‖ ^ 2 ∧ 0 < S ^ 2 - ‖y‖ ^ 2 ∧
      S ^ 4 * ε ^ 2 * (1 / 2 - ε ^ 2 / 16) * (1 - η) ≤
        (S ^ 2 - ‖x‖ ^ 2) * (S ^ 2 - ‖y‖ ^ 2) ∧
      (S ^ 2 - ‖x‖ ^ 2) * (S ^ 2 - ‖y‖ ^ 2) ≤ S ^ 4 * ε ^ 2 * (1 / 2 - ε ^ 2 / 16) * (1 + η) := by
  set E := ε ^ 2 with hE
  have hE0 : 0 < E := by positivity
  have hE4 : E ≤ 1 / 4 := by
    have := pow_le_pow_left₀ hε.le hε2 2
    rw [hE]
    linarith
  have hSE : 0 < S * E := mul_pos hS hE0
  have hη0 : 0 ≤ η := by
    by_contra h
    push Not at h
    have := mul_neg_of_neg_of_pos h hSE
    linarith
  set A := 1 / 2 - E / 16 with hA
  have hA1 : 31 / 64 ≤ A := by rw [hA]; linarith
  set R := S * (1 - E / 4) with hR
  have hSE4 : S * E ≤ S * (1 / 4) := mul_le_mul_of_nonneg_left hE4 hS.le
  have hRS : R ≤ S := by rw [hR]; linarith
  have hR0 : 0 ≤ R := by rw [hR]; linarith
  have hρ8 : ρ ≤ η * S * E / 8 := by linarith
  have hρS : ρ ≤ S / 64 := by
    have h1 : η * (S * E) ≤ 1 / 2 * (S * (1 / 4)) := mul_le_mul hη hSE4 hSE.le (by norm_num)
    linarith
  have he : |‖x‖ - R| ≤ ρ := by rw [← hz]; exact (abs_norm_sub_norm_le x z₀).trans hx
  set e := ‖x‖ - R with he_def
  have hx2 : ‖x‖ ^ 2 = R ^ 2 + 2 * R * e + e ^ 2 := by rw [he_def]; ring
  have hσ1 : S ^ 2 - ‖x‖ ^ 2 = S ^ 2 * E * A - (2 * R * e + e ^ 2) := by
    rw [hx2, hR, hA]; ring
  obtain ⟨h1, h2⟩ := abs_le.1 he
  have e2 : e ^ 2 ≤ ρ ^ 2 := sq_le_sq' h1 h2
  have r1 : R * e ≤ R * ρ := mul_le_mul_of_nonneg_left h2 hR0
  have r2 : R * -ρ ≤ R * e := mul_le_mul_of_nonneg_left h1 hR0
  have r3 : R * ρ ≤ S * ρ := mul_le_mul_of_nonneg_right hRS hρ
  have r4 : ρ * ρ ≤ S * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ
  have r5 : 0 ≤ S * ρ := mul_nonneg hS.le hρ
  have d1 : -(3 * S * ρ) ≤ 2 * R * e + e ^ 2 := by linarith [sq_nonneg e]
  have d2 : 2 * R * e + e ^ 2 ≤ 3 * S * ρ := by linarith
  have hdev' : 3 * S * ρ ≤ 3 / 8 * η * S ^ 2 * E := by
    have := mul_le_mul_of_nonneg_left hρ8 (show 0 ≤ 3 * S by positivity)
    linarith
  have hy2 : ‖y‖ ^ 2 ≤ η * S ^ 2 / 2048 := by
    have g1 : ‖y‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    have g2 : ρ ^ 2 ≤ (η * S * E / 8) ^ 2 := pow_le_pow_left₀ hρ hρ8 2
    have g4 : η * E ^ 2 ≤ 1 / 2 * (1 / 4) ^ 2 := by
      have : E ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hE0.le hE4 2
      exact mul_le_mul hη this (by positivity) (by norm_num)
    have g5 : η * (η * E ^ 2) * S ^ 2 / 64 ≤ η * (1 / 2 * (1 / 4) ^ 2) * S ^ 2 / 64 := by
      gcongr
    calc ‖y‖ ^ 2 ≤ (η * S * E / 8) ^ 2 := g1.trans g2
      _ = η * (η * E ^ 2) * S ^ 2 / 64 := by ring
      _ ≤ η * (1 / 2 * (1 / 4) ^ 2) * S ^ 2 / 64 := g5
      _ = η * S ^ 2 / 2048 := by ring
  have hlo1 : S ^ 2 * E * (A - 3 / 8 * η) ≤ S ^ 2 - ‖x‖ ^ 2 := by rw [hσ1]; linarith
  have hhi1 : S ^ 2 - ‖x‖ ^ 2 ≤ S ^ 2 * E * (A + 3 / 8 * η) := by rw [hσ1]; linarith
  have hlo2 : S ^ 2 * (1 - η / 2048) ≤ S ^ 2 - ‖y‖ ^ 2 := by linarith
  have hhi2 : S ^ 2 - ‖y‖ ^ 2 ≤ S ^ 2 := by linarith [sq_nonneg ‖y‖]
  have hS2 : 0 < S ^ 2 := by positivity
  have ha : 0 < A - 3 / 8 * η := by linarith
  have hlo1' : 0 < S ^ 2 * E * (A - 3 / 8 * η) := by positivity
  have hb : 0 < 1 - η / 2048 := by linarith
  have hlo2' : 0 < S ^ 2 * (1 - η / 2048) := by positivity
  refine ⟨hlo1'.trans_le hlo1, hlo2'.trans_le hlo2, ?_, ?_⟩
  · calc S ^ 4 * E * A * (1 - η) ≤ S ^ 2 * E * (A - 3 / 8 * η) * (S ^ 2 * (1 - η / 2048)) := by
          have : 0 ≤ S ^ 4 * E * η * (A * (2047 / 2048) - 3 / 8 + 3 / 16384 * η) := by
            have : 0 ≤ A * (2047 / 2048) - 3 / 8 + 3 / 16384 * η := by linarith
            positivity
          linear_combination this
      _ ≤ (S ^ 2 - ‖x‖ ^ 2) * (S ^ 2 - ‖y‖ ^ 2) :=
          mul_le_mul hlo1 hlo2 hlo2'.le (hlo1'.le.trans hlo1)
  · calc (S ^ 2 - ‖x‖ ^ 2) * (S ^ 2 - ‖y‖ ^ 2) ≤ (S ^ 2 - ‖x‖ ^ 2) * S ^ 2 :=
          mul_le_mul_of_nonneg_left hhi2 (hlo1'.le.trans hlo1)
      _ ≤ S ^ 2 * E * (A + 3 / 8 * η) * S ^ 2 := mul_le_mul_of_nonneg_right hhi1 hS2.le
      _ ≤ S ^ 4 * E * A * (1 + η) := by
          have : 0 ≤ S ^ 4 * E * η * (A - 3 / 8) := by
            have : 0 ≤ A - 3 / 8 := by linarith
            positivity
          linear_combination this

/-- **Candidates with totally positive `2^k - u ū` in a short window.** If `u` lies within `ρ`
of `rzCenter c ε k` and `|u•| ≤ ρ`, with `8 ρ ≤ η √2^k ε²`, then `u` is a candidate,
`m = 2^k - u ū` is totally positive, and `N(m)` lies within the factors `1 ± η` of
`D₀ = 4^k ε² (1/2 - ε²/16)`. -/
theorem window_of_norm_sub_le {c : ℂ} (hc : ‖c‖ = 1) {ε η ρ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hη : η ≤ 1 / 2) (hρ : 0 ≤ ρ) {k : ℕ} (hρη : 8 * ρ ≤ η * Real.sqrt 2 ^ k * ε ^ 2)
    {u : ZOmega} (hx : ‖toC u - GridProblem.rzCenter c ε k‖ ≤ ρ) (hy : ‖toC (bul u)‖ ≤ ρ) :
    GridProblem.IsRzCandidate c ε k u ∧ 0 < ((2 : ℤ√2) ^ k - relNorm u).re ∧
      0 < ((2 : ℤ√2) ^ k - relNorm u).norm ∧
      (Real.sqrt 2 ^ k) ^ 4 * ε ^ 2 * (1 / 2 - ε ^ 2 / 16) * (1 - η) ≤
        (((2 : ℤ√2) ^ k - relNorm u).norm : ℝ) ∧
      (((2 : ℤ√2) ^ k - relNorm u).norm : ℝ) ≤
        (Real.sqrt 2 ^ k) ^ 4 * ε ^ 2 * (1 / 2 - ε ^ 2 / 16) * (1 + η) := by
  set S := Real.sqrt 2 ^ k with hS
  have hS0 : 0 < S := by positivity
  have hS2 : S ^ 2 = 2 ^ k := GridProblem.sqrt_two_pow_sq k
  have hε4 : ε ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ hε.le hε2 2
    linarith
  have hz := GridProblem.norm_rzCenter hc (show ε ^ 2 ≤ 4 by linarith) k
  obtain ⟨h1, h2, h3, h4⟩ := window_of_norm_le hS0 hε hε2 hη hρ hρη hz hx hy
  have hρ' : ρ ≤ S * ε ^ 2 / 16 := by
    have : η * S * ε ^ 2 ≤ 1 / 2 * S * ε ^ 2 := by gcongr
    linarith
  have hρS : ρ ≤ S := by
    have : S * ε ^ 2 ≤ S * (1 / 4) := mul_le_mul_of_nonneg_left hε4 hS0.le
    linarith
  have hcand : GridProblem.IsRzCandidate c ε k u :=
    GridProblem.isRzCandidate_of_norm_sub_le hc (by linarith) hε (hx.trans (by linarith))
      (hy.trans hρS)
  set m := (2 : ℤ√2) ^ k - relNorm u with hm
  have e1 : (m.re : ℝ) + m.im * Real.sqrt 2 = S ^ 2 - ‖toC u‖ ^ 2 := by
    rw [hS2]
    exact two_pow_sub_relNorm_re_add k u
  have e2 : (m.re : ℝ) - m.im * Real.sqrt 2 = S ^ 2 - ‖toC (bul u)‖ ^ 2 := by
    rw [hS2]
    exact two_pow_sub_relNorm_re_sub k u
  have hn : (m.norm : ℝ) = (S ^ 2 - ‖toC u‖ ^ 2) * (S ^ 2 - ‖toC (bul u)‖ ^ 2) := by
    rw [norm_eq_mul, e1, e2]
  refine ⟨hcand, ?_, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < m.re := by linarith
    exact_mod_cast this
  · have : (0 : ℝ) < m.norm := by
      rw [hn]
      exact mul_pos h1 h2
    exact_mod_cast this
  · rw [hn]
    exact h3
  · rw [hn]
    exact h4

/-- **Integer windows.** With `Y = ⌊√D₋⌋` and `Y₊ = ⌊D₊ / Y⌋ + 1`, every `D ∈ [D₋, D₊]` has
`Y² ≤ D < Y Y₊`, and `(Y₊ + 1 - Y)/Y ≤ 4 (D₊ - D₋)/D₋ + 16/√D₋`. -/
theorem window_nat {Dlo Dhi : ℝ} {Y Yhi : ℕ} (h2 : 2 ≤ √Dlo) (hle : Dlo ≤ Dhi)
    (hY : Y = ⌊√Dlo⌋₊) (hYhi : Yhi = ⌊Dhi / Y⌋₊ + 1) :
    1 ≤ Y ∧ Y ≤ Yhi ∧ √Dlo / 2 ≤ Y ∧ (Y : ℝ) ≤ √Dlo ∧ (Yhi : ℝ) ≤ Dhi / Y + 1 ∧
      (∀ D : ℝ, Dlo ≤ D → D ≤ Dhi → (Y * Y : ℝ) ≤ D ∧ D < Y * Yhi) ∧
      ((Yhi + 1 - Y : ℕ) : ℝ) / Y ≤ 4 * (Dhi - Dlo) / Dlo + 16 / √Dlo := by
  set s := √Dlo with hs
  have hs0 : 0 < s := by linarith
  have hDlo : Dlo = s ^ 2 := (Real.sq_sqrt (Real.sqrt_pos.1 hs0).le).symm
  have hYs : (Y : ℝ) ≤ s := by rw [hY]; exact Nat.floor_le hs0.le
  have hsY : s < Y + 1 := by rw [hY]; exact Nat.lt_floor_add_one s
  have hY2 : s / 2 ≤ Y := by linarith
  have hYpos : (0 : ℝ) < Y := by linarith
  have hY1 : 1 ≤ Y := by exact_mod_cast (show (1 : ℝ) ≤ Y by linarith)
  have hq0 : 0 ≤ Dhi / Y := div_nonneg (by nlinarith) hYpos.le
  have hYhi1 : Dhi / Y < Yhi := by rw [hYhi]; push_cast; exact Nat.lt_floor_add_one _
  have hYhi2 : (Yhi : ℝ) ≤ Dhi / Y + 1 := by
    rw [hYhi]; push_cast; linarith [Nat.floor_le hq0]
  have hYY : (Y : ℝ) * Y ≤ Dlo := by rw [hDlo]; nlinarith
  have hYle : (Y : ℝ) ≤ Dhi / Y := by rw [le_div_iff₀ hYpos]; linarith
  have hYYhi : Y ≤ Yhi := by exact_mod_cast hYle.trans hYhi1.le
  have hDY : Dhi < Y * Yhi := by
    have := mul_lt_mul_of_pos_left hYhi1 hYpos
    rwa [mul_div_cancel₀ _ hYpos.ne'] at this
  refine ⟨hY1, hYYhi, hY2, hYs, hYhi2, fun D h1 h2 => ⟨hYY.trans h1, h2.trans_lt hDY⟩, ?_⟩
  have hcast : ((Yhi + 1 - Y : ℕ) : ℝ) = Yhi + 1 - Y := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hY2' : s ^ 2 - 2 * s ≤ (Y : ℝ) ^ 2 := by nlinarith
  have hY4 : s ^ 2 / 4 ≤ (Y : ℝ) ^ 2 := by nlinarith
  have hnum : 0 ≤ Dhi - Dlo + 4 * s := by linarith
  rw [hcast]
  calc ((Yhi : ℝ) + 1 - Y) / Y ≤ (Dhi / Y + 2 - Y) / Y :=
        div_le_div_of_nonneg_right (by linarith) hYpos.le
    _ = (Dhi - Y ^ 2 + 2 * Y) / Y ^ 2 := by field_simp; ring
    _ ≤ (Dhi - Dlo + 4 * s) / Y ^ 2 :=
        div_le_div_of_nonneg_right (by rw [hDlo]; linarith) (by positivity)
    _ ≤ (Dhi - Dlo + 4 * s) / (s ^ 2 / 4) := by gcongr
    _ = 4 * (Dhi - Dlo) / Dlo + 16 / s := by rw [hDlo]; field_simp; ring

end CliffordTExact.NormSum
