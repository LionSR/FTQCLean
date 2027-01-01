/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Universality.SpecialUnitaryTwo
import FTQCLean.Quantum.FibonacciAnyons.Model
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The exchanges of three Fibonacci anyons generate a dense subgroup of SU(2)

Three Fibonacci anyons with the total charge `τ` have two states, and the two exchanges act on them
by the matrices `R` and `B = F R F`. The products `U = R B⁻¹` and `V = B⁻¹ R` have the determinant
one, and the trace `φ⁻²`. No eigenvalue `z` of such a matrix is a root of unity: the numbers
`z ^ m + z ^ (-m)` lie in `ℤ[φ]`, and the conjugation of `√5` maps them to the numbers `t m` with
`t 0 = 2`, `t 1 = φ²` and `t (m + 2) = φ² t (m + 1) - t m`, which increase strictly, because
`φ² > 2`. So `z ^ m = 1` is impossible for `m > 0`. Since `U` and `V` do not commute, they generate
a dense subgroup of SU(2), by Lemma 3 of Aharonov and Ben-Or (`FTQCLean.SpecialUnitaryTwo.lemma3`).

## Main statements

* `Fibonacci.pow_ne_one_of_sq`: the eigenvalues of `U` and `V` have infinite order.
* `Fibonacci.dense_closure_twist`: `U` and `V` generate a dense subgroup of SU(2).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
introduction of Chapter 17; M. H. Freedman, M. Larsen and Z. Wang, *A modular functor which is
universal for quantum computation*, Commun. Math. Phys. 227 (2002).
-/

open Matrix
open scoped goldenRatio

namespace Fibonacci

/-! ### An algebraic number of absolute value one and infinite order -/

theorem gi_sq_eq : gi ^ 2 = 1 + (ψ : ℂ) := by
  have h : gi = -(ψ : ℂ) := by
    rw [gi, Real.inv_goldenRatio, Complex.ofReal_neg]
  linear_combination gi_sq_add_gi - h

/-- **The solutions of `z² - φ⁻² z + 1 = 0` are not roots of unity.** -/
theorem pow_ne_one_of_sq {z : ℂ} (hz : z ^ 2 - gi ^ 2 * z + 1 = 0) {n : ℕ} (hn : 0 < n) :
    z ^ n ≠ 1 := by
  obtain ⟨p, hp, hp', hp''⟩ : ∃ p : ℝ, gi ^ 2 = 1 + (p : ℂ) ∧ p ^ 2 = p + 1 ∧ Irrational p :=
    ⟨ψ, gi_sq_eq, Real.goldenConj_sq, Real.goldenConj_irrational⟩
  obtain ⟨q, hq, hq'⟩ : ∃ q : ℝ, q ^ 2 = q + 1 ∧ 1 < q :=
    ⟨φ, Real.goldenRatio_sq, Real.one_lt_goldenRatio⟩
  set w : ℂ := gi ^ 2 - z
  have hw : z * w = 1 := by linear_combination -hz
  have hs : z + w = 1 + (p : ℂ) := by linear_combination hp
  have hψ : (p : ℂ) ^ 2 = p + 1 := by exact_mod_cast hp'
  have key : ∀ m : ℕ, ∃ a b a' b' : ℤ, z ^ m + w ^ m = a + b * (p : ℂ) ∧
      z ^ (m + 1) + w ^ (m + 1) = a' + b' * (p : ℂ) ∧ (2 : ℝ) ≤ a + b * q ∧
      (a + b * q : ℝ) < a' + b' * q := by
    intro m
    induction m with
    | zero =>
      refine ⟨2, 0, 1, 1, by norm_num, by push_cast; linear_combination hs, by norm_num, ?_⟩
      push_cast
      linarith
    | succ m ih =>
      obtain ⟨a, b, a', b', h₁, h₂, h₃, h₄⟩ := ih
      refine ⟨a', b', a' + b' - a, a' + 2 * b' - b, h₂, ?_, h₃.trans h₄.le, ?_⟩
      · push_cast
        linear_combination (z ^ (m + 1) + w ^ (m + 1)) * hs + (1 + (p : ℂ)) * h₂ - h₁ -
          (z ^ m + w ^ m) * hw + b' * hψ
      · push_cast
        have h₅ : (a' + b' * q : ℝ) * 1 < (a' + b' * q) * q :=
          mul_lt_mul_of_pos_left hq' (by linarith)
        have h₆ : (a' + b' - a + (a' + 2 * b' - b) * q : ℝ) =
            (a' + b' * q) * q + (a' + b' * q) - (a + b * q) := by
          linear_combination -(b' : ℝ) * hq
        linarith
  intro h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, b, a', b', -, h₂, h₃, h₄⟩ := key m
  have hw' : w ^ (m + 1) = 1 := by
    have := congrArg (· ^ (m + 1)) hw
    simpa only [mul_pow, h, one_mul, one_pow] using this
  rw [h, hw'] at h₂
  have h₅ : (b' : ℝ) * p = ((2 - a' : ℤ) : ℝ) := by
    have : ((b' * p : ℝ) : ℂ) = (((2 - a' : ℤ) : ℝ) : ℂ) := by
      push_cast
      linear_combination -h₂
    exact_mod_cast this
  rcases eq_or_ne b' 0 with rfl | hb
  · have h₆ : (a' : ℝ) = 2 := by
      push_cast at h₅
      linarith
    rw [h₆] at h₄
    push_cast at h₄
    linarith
  · exact (hp''.intCast_mul hb).ne_int _ h₅

/-! ### The two products of exchanges -/

theorem fibR_mem : fibR ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fibR, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.mul_conj',
      norm_rVac, norm_rTau]

theorem fibF_mem : fibF ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fibF_conjTranspose, fibF_mul_fibF]

theorem fibB_mem : fibB ∈ unitaryGroup (Fin 2) ℂ :=
  mul_mem (mul_mem fibF_mem fibR_mem) fibF_mem

theorem det_fibB : fibB.det = fibR.det := by
  have h : fibF.det * fibF.det = 1 := by rw [← det_mul, fibF_mul_fibF, det_one]
  rw [fibB, det_mul, det_mul]
  linear_combination fibR.det * h

/-- `U = R B⁻¹`, the first exchange after the inverse of the second, on three anyons with the total
charge `τ`. -/
noncomputable def twist : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨fibR * fibBᴴ, mem_specialUnitaryGroup_iff.2
    ⟨mul_mem fibR_mem (Unitary.star_mem fibB_mem), by
      have h := congrArg det (mem_unitaryGroup_iff.1 fibB_mem)
      rw [det_mul, det_one, star_eq_conjTranspose] at h
      rw [det_mul, ← det_fibB, h]⟩⟩

/-- `V = B⁻¹ R`, the inverse of the second exchange after the first. -/
noncomputable def twist' : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨fibBᴴ * fibR, mem_specialUnitaryGroup_iff.2
    ⟨mul_mem (Unitary.star_mem fibB_mem) fibR_mem, by
      rw [det_mul, mul_comm, ← det_mul]
      exact (mem_specialUnitaryGroup_iff.1 twist.property).2⟩⟩

theorem trace_twist : (fibR * fibBᴴ).trace = gi ^ 2 := by
  rw [fibB_eq, fibR]
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, zero_mul, add_zero, zero_add]
  simp only [star_add, star_mul', star_sub, star_gi, gs_mul_gs, rVac_eq, star_pow]
  linear_combination ((1 - gi ^ 2) * rTau + gi ^ 2 * (rTau * star rTau + 1) + (1 - gi) +
    gi * star rTau) * rTau_mul_star - (rTau + 1) * gi_sq_add_gi + gi * rTau_add_star

theorem rTau_sq_ne_one : rTau ^ 2 ≠ 1 := by
  intro h
  have h₁ : gi * rTau = -2 := by linear_combination rTau_sq - h
  have h₂ := congrArg norm h₁
  rw [norm_mul, norm_rTau, gi, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 Real.goldenRatio_pos), norm_neg, mul_one, Complex.norm_ofNat] at h₂
  have := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  linarith

theorem rVac_sub_rTau_ne_zero : rVac - rTau ≠ 0 := by
  intro h
  have h₁ : rTau * (rTau - 1) = 0 := by linear_combination h - rVac_eq
  have h₂ : rTau = 1 := by
    rcases mul_eq_zero.1 h₁ with h₂ | h₂
    · exact absurd h₂ (norm_ne_zero_iff.1 (by rw [norm_rTau]; exact one_ne_zero))
    · exact sub_eq_zero.1 h₂
  exact rTau_sq_ne_one (by rw [h₂, one_pow])

theorem twist_mul_twist'_ne : twist * twist' ≠ twist' * twist := by
  intro h
  have h₁ : fibR * fibBᴴ * (fibBᴴ * fibR) = fibBᴴ * fibR * (fibR * fibBᴴ) :=
    congrArg Subtype.val h
  have h₂ := congrFun (congrFun h₁ 0) 0
  have hb : fibBᴴ 1 0 = fibBᴴ 0 1 := by
    rw [conjTranspose_apply, conjTranspose_apply, fibB_eq]
    simp [mul_comm gi gs]
  have hb' : fibBᴴ 0 1 ≠ 0 := by
    rw [conjTranspose_apply, fibB_eq]
    exact star_ne_zero.2 (mul_ne_zero rVac_sub_rTau_ne_zero (mul_ne_zero gs_ne_zero gi_ne_zero))
  simp only [fibR, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, zero_mul, add_zero, zero_add, mul_zero, hb] at h₂
  have h₃ : fibBᴴ 0 1 * fibBᴴ 0 1 * (rVac ^ 2 - rTau ^ 2) = 0 := by linear_combination h₂
  have h₄ : rVac ^ 2 - rTau ^ 2 = 0 := (mul_eq_zero.1 h₃).resolve_left (mul_ne_zero hb' hb')
  have h₅ : rTau ^ 2 * (rTau ^ 2 - 1) = 0 := by
    rw [rVac_eq] at h₄
    linear_combination h₄
  have h₆ : rTau ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_rTau]; exact one_ne_zero)
  exact rTau_sq_ne_one (sub_eq_zero.1 ((mul_eq_zero.1 h₅).resolve_left (pow_ne_zero 2 h₆)))

/-- **`U` and `V` generate a dense subgroup of SU(2).** -/
theorem dense_closure_twist : Dense (Subgroup.closure {twist, twist'} :
    Set (specialUnitaryGroup (Fin 2) ℂ)) := by
  have key {M : specialUnitaryGroup (Fin 2) ℂ}
      (hM : (M : Matrix (Fin 2) (Fin 2) ℂ).trace = gi ^ 2) :
      ∀ z ∈ spectrum ℂ (M : Matrix (Fin 2) (Fin 2) ℂ), ∀ n : ℕ, 0 < n → z ^ n ≠ 1 := by
    intro z hz n hn
    refine pow_ne_one_of_sq ?_ hn
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_fin_two, hM,
      (mem_specialUnitaryGroup_iff.1 M.property).2] at hz
    simpa using hz
  exact FTQCLean.SpecialUnitaryTwo.lemma3 twist_mul_twist'_ne (key trace_twist)
    (key ((trace_mul_comm _ _).trans trace_twist))

end Fibonacci
