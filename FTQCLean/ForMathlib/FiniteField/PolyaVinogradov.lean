/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Pólya–Vinogradov inequality

For a prime `p` and a nontrivial multiplicative character `χ : MulChar (ZMod p) ℂ`, every sum
of `χ` over an interval of `N` consecutive integers satisfies
`‖∑_{M ≤ n < M + N} χ n‖ ≤ √p (1 + log p)`.

The proof is the classical one:

* the finite Fourier expansion `χ n · g(χ⁻¹) = ∑ₓ χ⁻¹(x) ψ(x n)` (`fourier`), where `ψ` is the
  standard additive character and `g` the Gauss sum;
* `‖g(χ⁻¹)‖ = √p` (`norm_gaussSum_sq`), from `g(χ, ψ) · g(χ⁻¹, ψ⁻¹) = p` and
  `conj g(χ, ψ) = g(χ⁻¹, ψ⁻¹)`;
* the geometric-sum bound `‖∑ ζⁿ‖ ≤ 2 / ‖ζ - 1‖` (`geom_bound`);
* the lower bound `‖e^{2πi j/p} - 1‖ = 2 sin(π j/p) ≥ 4 min(j, p - j)/p` (Jordan's inequality);
* the harmonic-sum bound `H_{p-1} ≤ 1 + log p`.

## Main results

* `PolyaVinogradov.norm_gaussSum_sq`: `‖g(χ)‖² = p` for nontrivial `χ`.
* `PolyaVinogradov.fourier`: Fourier expansion of `χ` via Gauss sums.
* `PolyaVinogradov.norm_sum_Ico_le`: the Pólya–Vinogradov inequality.
-/

open Finset Complex
open scoped Real

namespace PolyaVinogradov

lemma norm_exp_sub_one_sq (θ : ℝ) :
    ‖exp (θ * I) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, one_re, one_im, sub_zero]
  have hB : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  linear_combination Real.sin_sq_add_cos_sq θ - 2 * hB - 4 * Real.sin_sq_add_cos_sq (θ / 2)

lemma two_sin_le_norm (θ : ℝ) (h : 0 ≤ Real.sin (θ / 2)) :
    2 * Real.sin (θ / 2) ≤ ‖exp (θ * I) - 1‖ := by
  have := norm_exp_sub_one_sq θ
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp this.ge

lemma sin_lower {p j : ℕ} (hp : 0 < p) (hj : 2 * j ≤ p) :
    2 * (j : ℝ) / p ≤ Real.sin (π * j / p) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : π * j / p ≤ π / 2 := by
    rw [div_le_div_iff₀ hp' two_pos]
    have : (2 * j : ℝ) ≤ p := by exact_mod_cast hj
    nlinarith [Real.pi_pos]
  have := Real.mul_le_sin (by positivity) h1
  calc 2 * (j : ℝ) / p = 2 / π * (π * j / p) := by field_simp
    _ ≤ _ := this

variable {p : ℕ} [hp : Fact p.Prime]

/-- The standard additive character `x ↦ e^{2πi x/p}`. -/
noncomputable abbrev ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar

lemma ψ_natCast (j : ℕ) :
    ψ (j : ZMod p) = exp (((2 * π * j / p : ℝ) : ℂ) * I) := by
  have := ZMod.stdAddChar_coe (N := p) (j : ℤ)
  simp only [Int.cast_natCast] at this
  rw [ψ, this]
  congr 1
  push_cast
  ring

lemma norm_ψ (x : ZMod p) : ‖ψ x‖ = 1 := by
  simp [ψ, ZMod.stdAddChar_apply]

lemma ψ_ne_one {x : ZMod p} (hx : x ≠ 0) : ψ x ≠ 1 := by
  intro h
  apply hx
  apply ZMod.injective_stdAddChar (N := p)
  rw [AddChar.map_zero_eq_one]
  exact h

lemma lower_of_le {j : ℕ} (hj : 2 * j ≤ p) :
    4 * (j : ℝ) / p ≤ ‖ψ (j : ZMod p) - 1‖ := by
  have hp0 : 0 < p := hp.out.pos
  rw [ψ_natCast]
  have hs := sin_lower hp0 hj
  have e : 2 * π * j / p / 2 = π * j / p := by ring
  have hpos : 0 ≤ Real.sin (2 * π * j / p / 2) := by
    rw [e]; refine le_trans ?_ hs; positivity
  have := two_sin_le_norm _ hpos
  rw [e] at this
  have e4 : 4 * (j : ℝ) / p = 2 * (2 * j / p) := by ring
  linarith

lemma lower_of_ge {j : ℕ} (hj : p ≤ 2 * j) (hjp : j ≤ p) :
    4 * ((p - j : ℕ) : ℝ) / p ≤ ‖ψ (j : ZMod p) - 1‖ := by
  have hp0 : 0 < p := hp.out.pos
  rw [ψ_natCast]
  have hs := sin_lower hp0 (j := p - j) (by omega)
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp0.ne'
  have e : 2 * π * j / p / 2 = π - π * ((p - j : ℕ) : ℝ) / p := by
    rw [Nat.cast_sub hjp]; field_simp; ring
  have hpos : 0 ≤ Real.sin (2 * π * j / p / 2) := by
    rw [e, Real.sin_pi_sub]; refine le_trans ?_ hs; positivity
  have := two_sin_le_norm _ hpos
  rw [e, Real.sin_pi_sub] at this
  have e4 : 4 * ((p - j : ℕ) : ℝ) / p = 2 * (2 * ((p - j : ℕ) : ℝ) / p) := by ring
  linarith

/-- The key per-frequency bound. -/
lemma two_div_le {j : ℕ} (h1 : 1 ≤ j) (hjp : j < p) :
    2 / ‖ψ (j : ZMod p) - 1‖ ≤ p / 2 * (1 / j + 1 / ((p - j : ℕ) : ℝ)) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast h1
  have hpj : (0 : ℝ) < ((p - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - j)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rcases le_total (2 * j) p with h | h
  · have hl := lower_of_le h
    have hpos : 0 < 4 * (j : ℝ) / p := by positivity
    calc 2 / ‖ψ (j : ZMod p) - 1‖ ≤ 2 / (4 * (j : ℝ) / p) :=
          div_le_div_of_nonneg_left (by norm_num) hpos hl
      _ = p / 2 * (1 / j) := by field_simp; ring
      _ ≤ _ := by
          have : 0 ≤ 1 / ((p - j : ℕ) : ℝ) := by positivity
          nlinarith
  · have hl := lower_of_ge h hjp.le
    have hpos : 0 < 4 * ((p - j : ℕ) : ℝ) / p := by positivity
    calc 2 / ‖ψ (j : ZMod p) - 1‖ ≤ 2 / (4 * ((p - j : ℕ) : ℝ) / p) :=
          div_le_div_of_nonneg_left (by norm_num) hpos hl
      _ = p / 2 * (1 / ((p - j : ℕ) : ℝ)) := by field_simp; ring
      _ ≤ _ := by
          have : 0 ≤ 1 / (j : ℝ) := by positivity
          nlinarith


lemma geom_bound {ζ : ℂ} (hζ : ζ ≠ 1) (h1 : ‖ζ‖ = 1) (M N : ℕ) :
    ‖∑ n ∈ Ico M (M + N), ζ ^ n‖ ≤ 2 / ‖ζ - 1‖ := by
  rw [geom_sum_Ico hζ (by omega), norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖ζ ^ (M + N) - ζ ^ M‖ ≤ ‖ζ ^ (M + N)‖ + ‖ζ ^ M‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, norm_pow, h1, one_pow, one_pow]; norm_num

variable (χ : MulChar (ZMod p) ℂ)

/-- Finite Fourier expansion of a nontrivial character. -/
lemma fourier (hχ : χ ≠ 1) (n : ZMod p) :
    χ n * gaussSum χ⁻¹ ψ = ∑ x, χ⁻¹ x * ψ (x * n) := by
  by_cases hn : n = 0
  · subst hn
    simp only [MulChar.map_zero, zero_mul, mul_zero, AddChar.map_zero_eq_one, mul_one]
    exact (MulChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr hχ)).symm
  · symm
    rw [gaussSum, mul_sum]
    refine Fintype.sum_bijective (· * n) (mulRight_bijective₀ n hn) _ _ (fun x => ?_)
    have h1 : χ n * χ n⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hn, map_one]
    rw [MulChar.inv_apply', MulChar.inv_apply', mul_inv, map_mul χ]
    linear_combination (-(χ x⁻¹ * ψ (x * n))) * h1

lemma star_gaussSum : star (gaussSum χ ψ) = gaussSum χ⁻¹ (ψ⁻¹ : AddChar (ZMod p) ℂ) := by
  simp only [gaussSum, star_sum, star_mul', MulChar.star_apply']
  refine sum_congr rfl fun x _ => ?_
  congr 1
  rw [AddChar.inv_apply', RCLike.inv_eq_conj (norm_ψ x)]
  rfl

lemma norm_gaussSum_sq (hχ : χ ≠ 1) : ‖gaussSum χ ψ‖ ^ 2 = p := by
  have h := gaussSum_mul_gaussSum_eq_card hχ (ZMod.isPrimitive_stdAddChar p)
  rw [← star_gaussSum, ZMod.card] at h
  have h2 := RCLike.mul_conj (gaussSum χ ψ)
  have h3 : ((‖gaussSum χ ψ‖ : ℂ)) ^ 2 = (p : ℂ) := h2.symm.trans h
  exact_mod_cast h3

lemma norm_apply_le_one (x : ZMod p) : ‖χ x‖ ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; rw [MulChar.map_zero, norm_zero]; exact zero_le_one
  · have := norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity (Units.mk0 x hx))
    rw [MulChar.coe_equivToUnitHom, Units.val_mk0] at this
    exact this.le

lemma sum_zmod_eq (f : ZMod p → ℝ) : ∑ x : ZMod p, f x = ∑ j ∈ range p, f (j : ZMod p) := by
  refine sum_nbij' ZMod.val (fun j => (j : ZMod p)) ?_ ?_ ?_ ?_ ?_
  · intro x _; simp [ZMod.val_lt]
  · intro j _; simp
  · intro x _; simp
  · intro j hj
    simp only [mem_range] at hj
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hj]
  · intro x _; simp

omit hp in
lemma sum_reflect : ∑ j ∈ Ico 1 p, 1 / ((p - j : ℕ) : ℝ) = ∑ j ∈ Ico 1 p, 1 / (j : ℝ) := by
  refine sum_nbij' (fun j => p - j) (fun j => p - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [mem_Ico] at hj ⊢; omega
  · intro j hj; simp only [mem_Ico] at hj ⊢; omega
  · intro j hj; simp only [mem_Ico] at hj; omega
  · intro j hj; simp only [mem_Ico] at hj; omega
  · intro j _; rfl

lemma harmonic_bound : ∑ j ∈ Ico 1 p, 1 / (j : ℝ) ≤ 1 + Real.log p := by
  have hp2 := hp.out.two_le
  have h := harmonic_le_one_add_log (p - 1)
  rw [harmonic_eq_sum_Icc] at h
  have e : Ico 1 p = Icc 1 (p - 1) := by ext j; simp only [mem_Ico, mem_Icc]; omega
  rw [e]
  push_cast at h
  simp only [one_div]
  refine h.trans ?_
  have : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  have h0 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  linarith [Real.log_le_log h0 this]

lemma sum_two_div_le : ∑ x : ZMod p, 2 / ‖ψ x - 1‖ ≤ p * (1 + Real.log p) := by
  have hp2 := hp.out.two_le
  rw [sum_zmod_eq, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [Nat.cast_zero, AddChar.map_zero_eq_one, sub_self, norm_zero, div_zero, zero_add,
    zero_add]
  calc ∑ j ∈ Ico 1 p, 2 / ‖ψ (j : ZMod p) - 1‖
      ≤ ∑ j ∈ Ico 1 p, (p / 2 : ℝ) * (1 / j + 1 / ((p - j : ℕ) : ℝ)) :=
        sum_le_sum fun j hj => by
          rw [mem_Ico] at hj; exact two_div_le hj.1 hj.2
    _ = p * ∑ j ∈ Ico 1 p, 1 / (j : ℝ) := by
        rw [← mul_sum, sum_add_distrib, sum_reflect]; ring
    _ ≤ p * (1 + Real.log p) := by gcongr; exact harmonic_bound

/-- **Pólya–Vinogradov inequality**: for a nontrivial multiplicative character `χ` modulo a
prime `p`, every sum of `χ` over an interval of consecutive integers has absolute value at most
`√p (1 + log p)`. -/
theorem norm_sum_Ico_le (hχ : χ ≠ 1) (M N : ℕ) :
    ‖∑ n ∈ Ico M (M + N), χ n‖ ≤ Real.sqrt p * (1 + Real.log p) := by
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hgn : ‖gaussSum χ⁻¹ ψ‖ = Real.sqrt p := by
    rw [← norm_gaussSum_sq χ⁻¹ hχ', Real.sqrt_sq (norm_nonneg _)]
  have key : (∑ n ∈ Ico M (M + N), χ n) * gaussSum χ⁻¹ ψ =
      ∑ x, χ⁻¹ x * ∑ n ∈ Ico M (M + N), ψ x ^ n := by
    rw [sum_mul]
    simp_rw [fourier χ hχ]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm (x : ZMod p)]
  have bound : ‖∑ n ∈ Ico M (M + N), χ n‖ * Real.sqrt p ≤ ∑ x : ZMod p, 2 / ‖ψ x - 1‖ := by
    rw [← hgn, ← norm_mul, key]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    rw [norm_mul]
    by_cases hx : x = 0
    · subst hx; rw [MulChar.map_zero, norm_zero, zero_mul]
      have : ψ (0 : ZMod p) - 1 = 0 := by rw [AddChar.map_zero_eq_one, sub_self]
      rw [this, norm_zero, div_zero]
    · calc ‖χ⁻¹ x‖ * ‖∑ n ∈ Ico M (M + N), ψ x ^ n‖ ≤ 1 * (2 / ‖ψ x - 1‖) :=
            mul_le_mul (norm_apply_le_one χ⁻¹ x) (geom_bound (ψ_ne_one hx) (norm_ψ x) M N)
              (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp.out.pos)
  have hpp : (p : ℝ) = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt (by positivity)).symm
  have h := bound.trans sum_two_div_le
  have e : (p : ℝ) * (1 + Real.log p) = Real.sqrt p * (Real.sqrt p * (1 + Real.log p)) := by
    rw [← mul_assoc, ← hpp]
  rw [e, mul_comm] at h
  exact le_of_mul_le_mul_left h hsp

end PolyaVinogradov
