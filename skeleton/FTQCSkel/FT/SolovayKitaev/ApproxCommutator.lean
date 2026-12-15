/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SolovayKitaev.ApproxRecursion
import FTQCSkel.FT.SolovayKitaev.HermitianExp
import FTQCSkel.FT.SolovayKitaev.LieCommutator
import FTQCLean.FT.SolovayKitaev.LowerBound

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

-- SKEL unit=g15.sk_approx size=S route=θ_j = Complex.arg (d j); ‖d j‖ = 1 from hunit, so
--   d j = exp (θ_j I) (Complex.norm_mul_exp_arg_mul_I); two_div_pi_mul_le_norm_exp_sub with
--   β = 0 (|arg| ≤ π, Complex.abs_arg_le_pi) and π/2 ≤ 2; exp ((∑ θ) I) = ∏ d = 1, so
--   ∑ θ = 2πk (Complex.exp_eq_one_iff) and |∑ θ| ≤ 2 D δ ≤ 2 < 2π forces k = 0
omit [DecidableEq n] in
/-- **Angles of a diagonal special unitary near `1`**: if `|d_j| = 1`, `∏ d_j = 1`,
`|d_j - 1| ≤ δ` and `D δ ≤ 1` (`D = card n`), there are real `θ_j` with `d_j = e^{iθ_j}`,
`∑ θ_j = 0` and `|θ_j| ≤ 2 δ`. -/
theorem exists_angles_of_prod_eq_one {d : n → ℂ} (hunit : ∀ j, star (d j) * d j = 1)
    (hprod : ∏ j, d j = 1) {δ : ℝ} (hd : ∀ j, ‖d j - 1‖ ≤ δ)
    (hδ : (Fintype.card n : ℝ) * δ ≤ 1) :
    ∃ θ : n → ℝ, (∀ j, d j = Complex.exp (θ j * Complex.I)) ∧ ∑ j, θ j = 0 ∧
      ∀ j, |θ j| ≤ 2 * δ := by
  sorry

-- SKEL unit=g15.sk_approx size=S route=the left side is Φ diag(e^{iθ_j} - 1 - iθ_j) Φ⋆
--   (phaseDiag, Φ Φ⋆ = 1 from fourierOn_mem_unitary, diagonal_sub, smul of diagonal);
--   norm_mul_mul_star_of_unitary, l2_opNorm_diagonal, Complex.norm_exp_sub_one_sub_id_le at
--   θ_j I (‖θ_j I‖ = |θ_j| ≤ η ≤ 1), θ_j² ≤ η²
/-- `Φ diag(e^{iθ}) Φ⋆ = 1 + i Φ diag(θ) Φ⋆ + O(η²)` when `|θ_j| ≤ η ≤ 1`. -/
theorem norm_fourierOn_conj_phaseDiag_sub_le (θ : n → ℝ) {η : ℝ} (hη : ∀ j, |θ j| ≤ η)
    (hη1 : η ≤ 1) :
    ‖fourierOn n * phaseDiag θ * star (fourierOn n) - 1 -
        Complex.I • (fourierOn n * diagonal (fun j => (θ j : ℂ)) * star (fourierOn n))‖ ≤
      η ^ 2 := by
  sorry

-- SKEL unit=g15.sk_approx size=M route=n empty: a = b = 1 (all norms 0). Else η ≥ 0, D ≥ 1,
--   s = D √η ≤ 1, η ≤ 1. F, G from exists_hermitian_commutator_eq; a = hermitianExpSU F,
--   b = hermitianExpSU G; norm_hermitianUnitaryPath_sub_one_le / _sub_one_sub_le give the
--   hypotheses of norm_groupComm_sub_one_add_commutator_le with s; since F G - G F = -iZ,
--   [a, b] - T = ([a, b] - 1 + (F G - G F)) - (T - 1 - iZ), T = Φ phaseDiag θ Φ⋆; bound
--   10 s³ + η² ≤ 11 D³ η √η (η² ≤ η √η as η ≤ 1, and D ≥ 1)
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
  sorry

-- SKEL unit=g15.sk_approx size=M route=δ = ‖U - 1‖ ≤ 1/(2N²) < 2; exists_diagonal_specialUnitary;
--   exists_angles_of_prod_eq_one (D δ ≤ 1); exists_approx_groupComm_fourierOn_conj with η = 2δ
--   (D² η ≤ D²/N² ≤ 1); diagonal d = phaseDiag θ; P = Q Φ⋆ unitary, U = P T P⋆ (Φ⋆ Φ = 1);
--   V = conjSU hP a, W = conjSU hP b; List.ofFn over Fin 1 is a singleton, coe is groupComm,
--   groupComm_conj, norm_mul_mul_star_of_unitary, norm_conjSU_sub_one;
--   11 D³ (2δ)^{3/2} ≤ 32 N³ δ √δ and D √(2δ) ≤ 2 N √δ
/-- **Approximate balanced commutators in `SU(D)`, every `D`.** With `N = card n + 1`, every
`U ∈ SU(n)` with `‖U - 1‖ ≤ 1 / (2N²)` is within `32 N³ ‖U - 1‖^{3/2}` of a group commutator
`V W V⁻¹ W⁻¹` with `‖V - 1‖, ‖W - 1‖ ≤ 2N √‖U - 1‖`. The constants depend on the dimension. -/
theorem hasApproxCommProducts_specialUnitary :
    HasApproxCommProducts n 1 (2 * ((Fintype.card n : ℝ) + 1))
      (32 * ((Fintype.card n : ℝ) + 1) ^ 3) (1 / (2 * ((Fintype.card n : ℝ) + 1) ^ 2)) := by
  sorry

end ApproxCommutator

end SolovayKitaev
