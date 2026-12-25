/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Change of variables in the coefficients of a power series

Let `φ = X · u` with `u` a unit power series. Then substitution of `φ` is invertible, and the
coefficients transform like residues:

`coeff m G = coeff m (G.subst φ · φ' · u⁻¹ ^ (m + 1))`.

This is the formal version of `Res_z G(z) z^{-m-1} dz = Res_s G(φ(s)) φ(s)^{-m-1} φ'(s) ds`.

* `PowerSeries.coeff_eq_coeff_subst`: the identity, over a field of characteristic zero.

## Proof

Both sides are linear in `G`, and the right side only sees the coefficients of `G` up to `m`,
because `φ ^ (m + 1)` is divisible by `X ^ (m + 1)`. For `G = X ^ k` with `k ≤ m` the right side
is the coefficient of `X ^ (m - k)` in `w ^ N + X · w ^ (N + 1) · u'`, where `w = u⁻¹` and
`N = m - k`. Since `(w ^ N)' = - N w ^ (N + 1) u'`, `N` times this series is `N w ^ N - X (w ^ N)'`,
whose coefficient of `X ^ N` is `N a_N - N a_N = 0`. For `N = 0` the coefficient is `1`.
-/

open PowerSeries

namespace PowerSeries

variable {R : Type*} [Field R] [CharZero R]

/-- The kernel of the change of variables at the coefficient `m`. -/
noncomputable def covKernel (u : R⟦X⟧ˣ) (m : ℕ) (G : R⟦X⟧) : R⟦X⟧ :=
  G.subst (X * u.val) * d⁄dX (X * u.val) * u⁻¹.val ^ (m + 1)

omit [CharZero R] in
theorem hasSubst_X_mul (u : R⟦X⟧ˣ) : HasSubst (X * u.val) :=
  HasSubst.of_constantCoeff_zero' (by simp)

omit [CharZero R] in
theorem covKernel_add (u : R⟦X⟧ˣ) (m : ℕ) (G H : R⟦X⟧) :
    covKernel u m (G + H) = covKernel u m G + covKernel u m H := by
  simp only [covKernel, subst_add (hasSubst_X_mul u)]
  ring

omit [CharZero R] in
theorem covKernel_smul (u : R⟦X⟧ˣ) (m : ℕ) (a : R) (G : R⟦X⟧) :
    covKernel u m (a • G) = a • covKernel u m G := by
  simp only [covKernel, subst_smul (hasSubst_X_mul u), smul_mul_assoc]

omit [CharZero R] in
theorem covKernel_sum {ι : Type*} (u : R⟦X⟧ˣ) (m : ℕ) (s : Finset ι) (G : ι → R⟦X⟧) :
    covKernel u m (∑ i ∈ s, G i) = ∑ i ∈ s, covKernel u m (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [covKernel, ← coe_substAlgHom (hasSubst_X_mul u)]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, covKernel_add, ih]

omit [CharZero R] in
/-- The kernel of `X ^ k`. -/
theorem covKernel_X_pow (u : R⟦X⟧ˣ) {k m : ℕ} (hk : k ≤ m) :
    covKernel u m (X ^ k) = X ^ k * (u⁻¹.val ^ (m + 1 - k) *
      (u.val + X * d⁄dX u.val)) := by
  have hw : u⁻¹.val * u.val = 1 := u.inv_mul
  have hd : d⁄dX (X * u.val) = u.val + X * d⁄dX u.val := by
    rw [Derivation.leibniz, derivative_X]; simp only [smul_eq_mul]; ring
  rw [covKernel, subst_pow (hasSubst_X_mul u), subst_X (hasSubst_X_mul u), hd]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show k + j + 1 - k = j + 1 by omega, show k + j + 1 = k + (j + 1) by omega, pow_add,
    mul_pow]
  calc X ^ k * u.val ^ k * (u.val + X * d⁄dX u.val) *
        (u⁻¹.val ^ k * u⁻¹.val ^ (j + 1)) =
      X ^ k * (u⁻¹.val * u.val) ^ k * (u⁻¹.val ^ (j + 1) *
        (u.val + X * d⁄dX u.val)) := by ring
    _ = _ := by rw [hw, one_pow, mul_one]

/-- The coefficient of the kernel of `X ^ k` at `m` is `1` if `k = m` and `0` if `k < m`. -/
theorem coeff_covKernel_X_pow (u : R⟦X⟧ˣ) {k m : ℕ} (hk : k ≤ m) :
    coeff m (covKernel u m (X ^ k)) = if k = m then 1 else 0 := by
  set w : R⟦X⟧ := u⁻¹.val
  have hw : w * u.val = 1 := u.inv_mul
  rw [covKernel_X_pow u hk, coeff_X_pow_mul', ite_eq_left hk]
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show k + N - k = N by omega, show k + N + 1 - k = N + 1 by omega]
  have hF : w ^ (N + 1) * (u.val + X * d⁄dX u.val) =
      w ^ N + X * (w ^ (N + 1) * d⁄dX u.val) := by
    calc w ^ (N + 1) * (u.val + X * d⁄dX u.val) =
        w ^ N * (w * u.val) + X * (w ^ (N + 1) * d⁄dX u.val) := by ring
      _ = _ := by rw [hw, mul_one]
  rw [hF]
  rcases N with _ | N
  · simp
  · rw [ite_eq_right (by omega)]
    have hD : d⁄dX (w ^ (N + 1)) = -((N + 1 : ℕ) : R⟦X⟧) * (w ^ (N + 2) * d⁄dX u.val) := by
      rw [derivative_pow, derivative_inv]
      simp only [w, Nat.add_sub_cancel]
      push_cast; ring
    have hN : ((N + 1 : ℕ) : R) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have key : ((N + 1 : ℕ) : R) * coeff (N + 1) (w ^ (N + 1) +
        X * (w ^ (N + 1 + 1) * d⁄dX u.val)) = 0 := by
      have h1 : ((N + 1 : ℕ) : R⟦X⟧) * (w ^ (N + 1 + 1) * d⁄dX u.val) =
          -d⁄dX (w ^ (N + 1)) := by rw [hD]; ring
      have h2 : coeff N (((N + 1 : ℕ) : R⟦X⟧) * (w ^ (N + 1 + 1) * d⁄dX u.val)) =
          ((N + 1 : ℕ) : R) * coeff N (w ^ (N + 1 + 1) * d⁄dX u.val) := by
        rw [← map_natCast (C (R := R)), coeff_C_mul]
      rw [map_add, coeff_succ_X_mul, mul_add, ← h2, h1, map_neg, coeff_derivative]
      push_cast; ring
    exact (mul_eq_zero.1 key).resolve_left hN

omit [CharZero R] in
/-- The kernel of a multiple of `X ^ (m + 1)` has coefficient `0` at `m`. -/
theorem coeff_covKernel_X_pow_mul (u : R⟦X⟧ˣ) (m : ℕ) (H : R⟦X⟧) :
    coeff m (covKernel u m (X ^ (m + 1) * H)) = 0 := by
  rw [covKernel, subst_mul (hasSubst_X_mul u), subst_pow (hasSubst_X_mul u),
    subst_X (hasSubst_X_mul u), mul_pow, mul_assoc, mul_assoc, mul_assoc, coeff_X_pow_mul',
    ite_eq_right (by omega)]

/-- **Change of variables in the coefficients.** For a unit `u` and `φ = X · u`,
`coeff m G = coeff m (G.subst φ · φ' · u⁻¹ ^ (m + 1))`. -/
theorem coeff_eq_coeff_subst (u : R⟦X⟧ˣ) (G : R⟦X⟧) (m : ℕ) :
    coeff m G = coeff m (G.subst (X * u.val) * d⁄dX (X * u.val) *
      u⁻¹.val ^ (m + 1)) := by
  change coeff m G = coeff m (covKernel u m G)
  set P : R⟦X⟧ := ∑ k ∈ Finset.range (m + 1), coeff k G • X ^ k
  obtain ⟨H, hH⟩ : X ^ (m + 1) ∣ G - P := by
    refine X_pow_dvd_iff.2 fun k hk => ?_
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (m + 1)) k, ite_eq_left (Finset.mem_range.2 hk)]
  have e : G = P + X ^ (m + 1) * H := by rw [← hH]; ring
  conv_rhs => rw [e, covKernel_add, covKernel_sum]
  rw [map_add (coeff m), coeff_covKernel_X_pow_mul, add_zero, map_sum]
  simp only [covKernel_smul, coeff_smul, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.2 (Nat.lt_succ_self m))]
  · rw [coeff_covKernel_X_pow u le_rfl, ite_eq_left rfl, mul_one]
  · intro k hk hkm
    rw [coeff_covKernel_X_pow u (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), ite_eq_right hkm,
      mul_zero]

end PowerSeries
