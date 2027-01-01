/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.SolovayKitaev.ApproxRecursion
import FTQCLean.FT.Synthesis.SolovayKitaev.HermitianExp
import FTQCLean.FT.Synthesis.SolovayKitaev.LieCommutator
import FTQCLean.FT.Synthesis.SolovayKitaev.LowerBound

/-!
# Approximate balanced group commutators in `SU(D)`

Every `U ∈ SU(n)` near `1` is, up to `O(‖U - 1‖^{3/2})`, a single group commutator `[V, W]`
with `‖V - 1‖, ‖W - 1‖ = O(√‖U - 1‖)` (Dawson–Nielsen, *The Solovay–Kitaev algorithm*,
Section 4; the ingredient of Gottesman's Theorem 15.1, 2026 draft, Section 15.1.2, that gives
the exponent `log 5 / log (3/2)` for every `D`). The constants depend on `D = card n`:
`HasApproxCommProducts n 1 (2N) (32 N³) (1 / (2 N²))` with `N = D + 1`
(`hasApproxCommProducts_specialUnitary`).

1. **Angles** (`exists_angles_of_prod_eq_one`). Write `U = Q diag(d) Q⋆`
   (`exists_diagonal_specialUnitary`). For `‖U - 1‖ ≤ δ` with `D δ ≤ 1` the arguments
   `θ_j = arg d_j` satisfy `d_j = e^{iθ_j}`, `|θ_j| ≤ (π/2) |d_j - 1| ≤ 2 δ` and, since
   `∏ d_j = 1` and `|∑ θ_j| < 2π`, `∑ θ_j = 0`.

2. **The Lie commutator** (`exists_hermitian_commutator_eq`): `Z = Φ diag(θ) Φ⋆ = i [F, G]` with
   Hermitian traceless `F, G` of norm `≤ D √η`, `η = 2δ`.

3. **The group commutator** (`exists_approx_groupComm_fourierOn_conj`). With `a = e^{iF}`,
   `b = e^{iG}` in `SU(n)` (`hermitianExpSU`) and `s = D √η ≤ 1`:
   `‖[a, b] - 1 - iZ‖ ≤ 10 s³` (`norm_groupComm_sub_one_add_commutator_le`) and
   `‖Φ diag(e^{iθ}) Φ⋆ - 1 - iZ‖ ≤ η²` (`norm_fourierOn_conj_phaseDiag_sub_le`).

4. **Conjugating back** by `P = Q Φ⋆` gives `V = P a P⋆`, `W = P b P⋆`.

Whether a single *exact* balanced commutator exists in `SU(D)`, `D ≥ 3`
(`HasBalancedCommutators`), is not settled here; it needs an implicit-function argument and is
not needed for Theorem 15.1.

## Main statements

* `SolovayKitaev.exists_angles_of_prod_eq_one`: angles of a diagonal special unitary near `1`.
* `SolovayKitaev.norm_fourierOn_conj_phaseDiag_sub_le`: `e^{iZ} = 1 + iZ + O(η²)`.
* `SolovayKitaev.exists_approx_groupComm_fourierOn_conj`: the commutator for diagonal targets.
* `SolovayKitaev.hasApproxCommProducts_specialUnitary`: approximate balanced commutators in
  `SU(D)`, every `D`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace SolovayKitaev

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

section ApproxCommutator

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- **Angles of a diagonal special unitary near `1`**: if `|d_j| = 1`, `∏ d_j = 1`,
`|d_j - 1| ≤ δ` and `D δ ≤ 1` (`D = card n`), there are real `θ_j` with `d_j = e^{iθ_j}`,
`∑ θ_j = 0` and `|θ_j| ≤ 2 δ`. -/
theorem exists_angles_of_prod_eq_one {d : n → ℂ} (hunit : ∀ j, star (d j) * d j = 1)
    (hprod : ∏ j, d j = 1) {δ : ℝ} (hd : ∀ j, ‖d j - 1‖ ≤ δ)
    (hδ : (Fintype.card n : ℝ) * δ ≤ 1) :
    ∃ θ : n → ℝ, (∀ j, d j = Complex.exp (θ j * Complex.I)) ∧ ∑ j, θ j = 0 ∧
      ∀ j, |θ j| ≤ 2 * δ := by
  have hnorm j : ‖d j‖ = 1 := by
    have h : (‖d j‖ ^ 2 : ℝ) = 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_inj, Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_one, ← Complex.star_def, hunit j]
    nlinarith [norm_nonneg (d j)]
  have hexp j : d j = Complex.exp ((Complex.arg (d j) : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (d j)
    rw [hnorm j, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hbound j : |Complex.arg (d j)| ≤ 2 * δ := by
    have h := two_div_pi_mul_le_norm_exp_sub (α := Complex.arg (d j)) (β := 0)
      (by rw [sub_zero]; exact Complex.abs_arg_le_pi _)
    rw [sub_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, ← hexp j] at h
    have h2 := h.trans (hd j)
    have hπ := Real.pi_pos
    have hπ4 := Real.pi_le_four
    have h3 : 2 * |Complex.arg (d j)| ≤ Real.pi * δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at h2
      linarith
    nlinarith [abs_nonneg (Complex.arg (d j))]
  refine ⟨fun j => Complex.arg (d j), hexp, ?_, hbound⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ((∑ j, Complex.arg (d j) : ℝ) : ℂ) * Complex.I =
      k * (2 * Real.pi * Complex.I) := by
    rw [← Complex.exp_eq_one_iff, ← hprod, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    exact Finset.prod_congr rfl fun j _ => (hexp j).symm
  have hk' : (∑ j, Complex.arg (d j) : ℝ) = k * (2 * Real.pi) := by
    have h : ((∑ j, Complex.arg (d j) : ℝ) : ℂ) = ((k * (2 * Real.pi) : ℝ) : ℂ) := by
      refine mul_right_cancel₀ Complex.I_ne_zero ?_
      rw [hk]
      push_cast
      ring
    exact_mod_cast h
  have hsum : |∑ j, Complex.arg (d j)| ≤ 2 := by
    calc |∑ j, Complex.arg (d j)| ≤ ∑ j, |Complex.arg (d j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : n, 2 * δ := Finset.sum_le_sum fun j _ => hbound j
      _ = 2 * ((Fintype.card n : ℝ) * δ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ 2 := by linarith
  rw [hk'] at hsum ⊢
  have hk0 : k = 0 := by
    by_contra hk0
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hk0
    have h2 : |(k : ℝ) * (2 * Real.pi)| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.two_le_pi]
  rw [hk0, Int.cast_zero, zero_mul]

/-- `Φ diag(e^{iθ}) Φ⋆ = 1 + i Φ diag(θ) Φ⋆ + O(η²)` when `|θ_j| ≤ η ≤ 1`. -/
theorem norm_fourierOn_conj_phaseDiag_sub_le (θ : n → ℝ) {η : ℝ} (hη : ∀ j, |θ j| ≤ η)
    (hη1 : η ≤ 1) :
    ‖fourierOn n * phaseDiag θ * star (fourierOn n) - 1 -
        Complex.I • (fourierOn n * diagonal (fun j => (θ j : ℂ)) * star (fourierOn n))‖ ≤
      η ^ 2 := by
  have hΦ : fourierOn n * star (fourierOn n) = 1 :=
    Unitary.mul_star_self_of_mem fourierOn_mem_unitary
  have hdiag : phaseDiag θ - 1 - Complex.I • diagonal (fun j => (θ j : ℂ)) =
      diagonal fun j => Complex.exp (θ j * Complex.I) - 1 - θ j * Complex.I := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [phaseDiag, mul_comm]
    · simp [phaseDiag, hjk]
  have hconj : fourierOn n * phaseDiag θ * star (fourierOn n) - 1 -
      Complex.I • (fourierOn n * diagonal (fun j => (θ j : ℂ)) * star (fourierOn n)) =
      fourierOn n * (phaseDiag θ - 1 - Complex.I • diagonal (fun j => (θ j : ℂ))) *
        star (fourierOn n) := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, hΦ,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj, norm_mul_mul_star_of_unitary fourierOn_mem_unitary, hdiag, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg η)).2 fun j => ?_
  have hj : ‖(θ j : ℂ) * Complex.I‖ = |θ j| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  refine (Complex.norm_exp_sub_one_sub_id_le (hj.le.trans ((hη j).trans hη1))).trans ?_
  rw [hj]
  exact pow_le_pow_left₀ (abs_nonneg _) (hη j) 2

/-- **Approximate balanced commutator of a Fourier-conjugated diagonal special unitary.** If
`∑ θ_j = 0`, `|θ_j| ≤ η` and `D² η ≤ 1` (`D = card n`), there are `a, b ∈ SU(n)` with
`‖[a, b] - Φ diag(e^{iθ}) Φ⋆‖ ≤ 11 D³ η^{3/2}` and `‖a - 1‖, ‖b - 1‖ ≤ D √η`. -/
theorem exists_approx_groupComm_fourierOn_conj (θ : n → ℝ) (hθ : ∑ j, θ j = 0) {η : ℝ}
    (hη : ∀ j, |θ j| ≤ η) (hη1 : (Fintype.card n : ℝ) ^ 2 * η ≤ 1) :
    ∃ a b : SU[n],
      ‖groupComm (a : Matrix n n ℂ) (b : Matrix n n ℂ) -
          fourierOn n * phaseDiag θ * star (fourierOn n)‖ ≤
        11 * (Fintype.card n : ℝ) ^ 3 * η * √η ∧
      ‖(a : Matrix n n ℂ) - 1‖ ≤ Fintype.card n * √η ∧
      ‖(b : Matrix n n ℂ) - 1‖ ≤ Fintype.card n * √η := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨j₀⟩⟩
  · have h0 (X : Matrix n n ℂ) : ‖X‖ = 0 := by rw [Subsingleton.elim X 0, norm_zero]
    refine ⟨1, 1, ?_, ?_, ?_⟩ <;> simp [h0, Fintype.card_eq_zero]
  have hD1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos_iff.2 ⟨j₀⟩
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη j₀)
  have hη1' : η ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hD1) hη0]
  obtain ⟨F, G, hF, hG, hFtr, hGtr, hFn, hGn, hFG⟩ := exists_hermitian_commutator_eq θ hθ hη
  set s := (Fintype.card n : ℝ) * √η with hs
  have hss : s ^ 2 = (Fintype.card n : ℝ) ^ 2 * η := by rw [hs, mul_pow, Real.sq_sqrt hη0]
  have hs1 : s ≤ 1 := by nlinarith [Real.sqrt_nonneg η]
  have hcomm := norm_groupComm_sub_one_add_commutator_le
    (coe_mem_unitary (hermitianExpSU F hF hFtr)) (coe_mem_unitary (hermitianExpSU G hG hGtr))
    hs1 ((norm_hermitianUnitaryPath_sub_one_le hF).trans hFn)
    ((norm_hermitianUnitaryPath_sub_one_le hG).trans hGn) hFn hGn
    ((norm_hermitianUnitaryPath_sub_one_sub_le hF (hFn.trans hs1)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hFn 2))
    ((norm_hermitianUnitaryPath_sub_one_sub_le hG (hGn.trans hs1)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hGn 2))
  have hfour := norm_fourierOn_conj_phaseDiag_sub_le θ hη hη1'
  refine ⟨hermitianExpSU F hF hFtr, hermitianExpSU G hG hGtr, ?_,
    (norm_hermitianUnitaryPath_sub_one_le hF).trans hFn,
    (norm_hermitianUnitaryPath_sub_one_le hG).trans hGn⟩
  simp only [coe_hermitianExpSU] at hcomm ⊢
  rw [hFG, neg_smul, ← sub_eq_add_neg] at hcomm
  have hsplit : groupComm (hermitianUnitaryPath F 1) (hermitianUnitaryPath G 1) -
      fourierOn n * phaseDiag θ * star (fourierOn n) =
      (groupComm (hermitianUnitaryPath F 1) (hermitianUnitaryPath G 1) - 1 -
        Complex.I • (fourierOn n * diagonal (fun j => (θ j : ℂ)) * star (fourierOn n))) -
      (fourierOn n * phaseDiag θ * star (fourierOn n) - 1 -
        Complex.I • (fourierOn n * diagonal (fun j => (θ j : ℂ)) * star (fourierOn n))) := by
    abel
  have hsη : η ≤ √η := (Real.le_sqrt hη0 hη0).2 (by nlinarith)
  have hs3 : s ^ 3 = (Fintype.card n : ℝ) ^ 3 * (η * √η) := by
    rw [hs, mul_pow, pow_succ (√η), Real.sq_sqrt hη0]
  have hηη : η ^ 2 ≤ (Fintype.card n : ℝ) ^ 3 * (η * √η) := by
    calc η ^ 2 ≤ η * √η := by rw [sq]; exact mul_le_mul_of_nonneg_left hsη hη0
      _ ≤ (Fintype.card n : ℝ) ^ 3 * (η * √η) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hD1)
  rw [hsplit]
  calc _ ≤ 10 * s ^ 3 + η ^ 2 := (norm_sub_le _ _).trans (add_le_add hcomm hfour)
    _ ≤ 11 * (Fintype.card n : ℝ) ^ 3 * η * √η := by rw [hs3]; nlinarith

/-- **Approximate balanced commutators in `SU(D)`, every `D`.** With `N = card n + 1`, every
`U ∈ SU(n)` with `‖U - 1‖ ≤ 1 / (2N²)` is within `32 N³ ‖U - 1‖^{3/2}` of a group commutator
`V W V⁻¹ W⁻¹` with `‖V - 1‖, ‖W - 1‖ ≤ 2N √‖U - 1‖`. The constants depend on the dimension. -/
theorem hasApproxCommProducts_specialUnitary :
    HasApproxCommProducts n 1 (2 * ((Fintype.card n : ℝ) + 1))
      (32 * ((Fintype.card n : ℝ) + 1) ^ 3) (1 / (2 * ((Fintype.card n : ℝ) + 1) ^ 2)) := by
  intro U hU
  set δ := ‖(U : Matrix n n ℂ) - 1‖ with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hD0 : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hNδ : δ * (2 * ((Fintype.card n : ℝ) + 1) ^ 2) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 hU
  have hDN : (Fintype.card n : ℝ) ^ 2 ≤ ((Fintype.card n : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ hD0 (by linarith) 2
  have hD2δ : (Fintype.card n : ℝ) ^ 2 * (2 * δ) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hDN hδ0]
  have hDδ : (Fintype.card n : ℝ) * δ ≤ 1 := by nlinarith
  obtain ⟨Q, d, hQ, hUQ, hprod, hunit, hd⟩ := exists_diagonal_specialUnitary U (by nlinarith)
  obtain ⟨θ, hθd, hθ0, hθb⟩ := exists_angles_of_prod_eq_one (δ := δ) hunit hprod hd hDδ
  obtain ⟨a, b, hab, ha, hb⟩ :=
    exists_approx_groupComm_fourierOn_conj (η := 2 * δ) θ hθ0 hθb hD2δ
  have hΦ := fourierOn_mem_unitary (n := n)
  have hP : Q * star (fourierOn n) ∈ unitary (Matrix n n ℂ) := mul_mem hQ (Unitary.star_mem hΦ)
  have hUP : (U : Matrix n n ℂ) = Q * star (fourierOn n) *
      (fourierOn n * phaseDiag θ * star (fourierOn n)) * star (Q * star (fourierOn n)) := by
    have hΦΦ : star (fourierOn n) * fourierOn n = 1 := Unitary.star_mul_self_of_mem hΦ
    rw [star_mul, star_star, hUQ, phaseDiag, ← funext hθd]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (fourierOn n)) (fourierOn n), hΦΦ, Matrix.one_mul,
      ← Matrix.mul_assoc (star (fourierOn n)) (fourierOn n), hΦΦ, Matrix.one_mul]
  have hsq : √(2 * δ) = √2 * √δ := Real.sqrt_mul (by norm_num) δ
  have h2 : √2 ≤ 16 / 11 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h2' : 0 ≤ √2 := Real.sqrt_nonneg 2
  refine ⟨fun _ => conjSU hP a, fun _ => conjSU hP b, ?_, fun _ => ⟨?_, ?_⟩⟩
  · rw [coe_prod_ofFn_groupComm]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_singleton]
    rw [coe_conjSU, coe_conjSU, groupComm_conj hP, hUP, ← Matrix.sub_mul, ← Matrix.mul_sub,
      norm_mul_mul_star_of_unitary hP]
    refine hab.trans ?_
    have hX : 0 ≤ δ * √δ := by positivity
    have hD3 : (Fintype.card n : ℝ) ^ 3 ≤ ((Fintype.card n : ℝ) + 1) ^ 3 :=
      pow_le_pow_left₀ hD0 (by linarith) 3
    calc 11 * (Fintype.card n : ℝ) ^ 3 * (2 * δ) * √(2 * δ)
        = (22 * √2) * (Fintype.card n : ℝ) ^ 3 * (δ * √δ) := by rw [hsq]; ring
      _ ≤ 32 * ((Fintype.card n : ℝ) + 1) ^ 3 * (δ * √δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hD3 (by positivity) (by norm_num))
          hX
      _ = 32 * ((Fintype.card n : ℝ) + 1) ^ 3 * δ * √δ := by ring
  · rw [norm_conjSU_sub_one]
    refine ha.trans ?_
    rw [hsq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
  · rw [norm_conjSU_sub_one]
    refine hb.trans ?_
    rw [hsq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)

end ApproxCommutator

end SolovayKitaev
