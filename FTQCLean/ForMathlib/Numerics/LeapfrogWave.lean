/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin

/-!
# Leapfrog for the wave equation: discrete energy and the CFL condition

The leapfrog scheme for `∂ₜₜu = ∂ₓₓu` with Courant number `ν = k/h` on a periodic grid (a finite
additive group `G` with shift `s`, e.g. `ZMod N` with `s = 1`) is
`u^{n+1} = 2uⁿ - u^{n-1} + ν² δ²uⁿ`, `δ²u_j = u_{j+s} - 2u_j + u_{j-s}`.

* `sum_delta2_mul` (**summation by parts**): `∑ δ²b · w = -∑ Db · Dw`, `Du_j = u_{j+s} - u_j`;
* `energy_succ`: the discrete energy
  `E(a, b) = ∑ (a - b)² + ν² ∑ Da · Db` is exactly conserved: `E(u^{n+2}, u^{n+1}) =
  E(u^{n+1}, uⁿ)`;
* `energy_ge`: `E(a, b) ≥ (1 - ν²) ∑ (a - b)²`, using `∑ (Dw)² ≤ 4 ∑ w²`;
* `stable` (**CFL**): for `ν² < 1`, `∑ (u^{n+1} - uⁿ)² ≤ E(u¹, u⁰) / (1 - ν²)` for all `n`;
* `unstable`: for `ν² > 1` any sawtooth mode (`w_{j+s} = -w_j`) is amplified by a real factor
  `g < -1` per step, so the scheme blows up.

## References

* R. Courant, K. Friedrichs, H. Lewy, *Über die partiellen Differenzengleichungen der
  mathematischen Physik*, Math. Ann. 100 (1928).
* B. Gustafsson, H.-O. Kreiss, J. Oliger, *Time Dependent Problems and Difference Methods*,
  Wiley (1995).
-/

open Finset

namespace LeapfrogWave

variable {G : Type*} [AddCommGroup G] [Fintype G] (s : G)

/-- Forward difference. -/
def D (u : G → ℝ) (j : G) : ℝ := u (j + s) - u j

/-- Second difference. -/
def delta2 (u : G → ℝ) (j : G) : ℝ := u (j + s) - 2 * u j + u (j - s)

omit [Fintype G] in
lemma D_sub (a b : G → ℝ) (j : G) : D s (fun i => a i - b i) j = D s a j - D s b j := by
  simp only [D]; ring

lemma sum_shift (f : G → ℝ) : ∑ j, f (j + s) = ∑ j, f j :=
  Fintype.sum_equiv (Equiv.addRight s) _ _ fun _ => rfl

/-- **Summation by parts** on the periodic grid. -/
theorem sum_delta2_mul (b w : G → ℝ) :
    ∑ j, delta2 s b j * w j = -∑ j, D s b j * D s w j := by
  have h1 : ∑ j, b (j - s) * w j = ∑ j, b j * w (j + s) := by
    rw [← sum_shift s fun j => b (j - s) * w j]
    simp only [add_sub_cancel_right]
  have h2 := sum_shift s fun j => b j * w j
  have eL : ∑ j, delta2 s b j * w j =
      ∑ j, b (j + s) * w j - 2 * ∑ j, b j * w j + ∑ j, b (j - s) * w j := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp only [delta2]; ring
  have eR : ∑ j, D s b j * D s w j = ∑ j, b (j + s) * w (j + s) - ∑ j, b (j + s) * w j -
      ∑ j, b j * w (j + s) + ∑ j, b j * w j := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp only [D]; ring
  rw [eL, eR, h1]
  linarith

/-- The discrete energy of two consecutive time levels. -/
def energy (ν : ℝ) (a b : G → ℝ) : ℝ := ∑ j, (a j - b j) ^ 2 + ν ^ 2 * ∑ j, D s a j * D s b j

/-- The leapfrog scheme. -/
def IsLeapfrog (ν : ℝ) (u : ℕ → G → ℝ) : Prop :=
  ∀ n j, u (n + 2) j = 2 * u (n + 1) j - u n j + ν ^ 2 * delta2 s (u (n + 1)) j

/-- **Energy conservation** for leapfrog. -/
theorem energy_succ {ν : ℝ} {u : ℕ → G → ℝ} (hu : IsLeapfrog s ν u) (n : ℕ) :
    energy s ν (u (n + 2)) (u (n + 1)) = energy s ν (u (n + 1)) (u n) := by
  set a := u (n + 2)
  set b := u (n + 1)
  set c := u n
  have hs : ∀ j, (a j - b j) ^ 2 - (b j - c j) ^ 2 = ν ^ 2 * (delta2 s b j * (a j - c j)) :=
    fun j => by simp only [a, b, c]; rw [hu n j]; ring
  have hp := sum_delta2_mul s b fun j => a j - c j
  simp only [D_sub] at hp
  have e1 : ∑ j, (a j - b j) ^ 2 - ∑ j, (b j - c j) ^ 2 =
      ν ^ 2 * ∑ j, delta2 s b j * (a j - c j) := by
    rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun j _ => hs j
  have e2 : ∑ j, D s b j * (D s a j - D s c j) =
      ∑ j, D s a j * D s b j - ∑ j, D s b j * D s c j := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  simp only [energy]
  rw [hp, e2] at e1
  linarith

lemma sum_D_sq_le (w : G → ℝ) : ∑ j, D s w j ^ 2 ≤ 4 * ∑ j, w j ^ 2 := by
  have h := sum_shift s fun j => w j ^ 2
  have : ∑ j, D s w j ^ 2 ≤ ∑ j, (2 * w (j + s) ^ 2 + 2 * w j ^ 2) :=
    sum_le_sum fun j _ => by simp only [D]; nlinarith [sq_nonneg (w (j + s) + w j)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at this
  linarith

/-- **Coercivity of the energy**: `E(a, b) ≥ (1 - ν²) ∑ (a - b)²`. -/
theorem energy_ge (ν : ℝ) (a b : G → ℝ) :
    (1 - ν ^ 2) * ∑ j, (a j - b j) ^ 2 ≤ energy s ν a b := by
  have h4 := sum_D_sq_le s fun j => a j - b j
  simp only [D_sub] at h4
  have hab : ∑ j, (-(D s a j - D s b j) ^ 2) ≤ ∑ j, 4 * (D s a j * D s b j) :=
    sum_le_sum fun j _ => by nlinarith [sq_nonneg (D s a j + D s b j)]
  rw [sum_neg_distrib, ← mul_sum] at hab
  have hν := sq_nonneg ν
  simp only [energy]
  nlinarith

/-- **Stability under the CFL condition** `ν² < 1`: the discrete time derivative stays bounded
by the initial energy. -/
theorem stable {ν : ℝ} (hν : ν ^ 2 < 1) {u : ℕ → G → ℝ} (hu : IsLeapfrog s ν u) (n : ℕ) :
    ∑ j, (u (n + 1) j - u n j) ^ 2 ≤ energy s ν (u 1) (u 0) / (1 - ν ^ 2) := by
  have hE : energy s ν (u (n + 1)) (u n) = energy s ν (u 1) (u 0) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [energy_succ s hu n, ih]
  rw [le_div_iff₀ (by linarith), mul_comm, ← hE]
  exact energy_ge s ν _ _

omit [Fintype G] in
/-- A sawtooth mode is an eigenvector of `δ²` with eigenvalue `-4`. -/
lemma delta2_sawtooth {w : G → ℝ} (hw : ∀ j, w (j + s) = -w j) (j : G) :
    delta2 s w j = -4 * w j := by
  have h : w (j - s) = -w j := by
    have := hw (j - s); rw [sub_add_cancel] at this; linarith
  simp only [delta2, hw, h]; ring

omit [Fintype G] in
/-- **Instability beyond the CFL limit**: for `ν² > 1` there is `g < -1` such that
`uⁿ = gⁿ w` solves the leapfrog scheme for every sawtooth `w`. -/
theorem unstable {ν : ℝ} (hν : 1 < ν ^ 2) :
    ∃ g : ℝ, g < -1 ∧ ∀ w : G → ℝ, (∀ j, w (j + s) = -w j) →
      IsLeapfrog s ν fun n j => g ^ n * w j := by
  set b := 1 - 2 * ν ^ 2
  have hb : b < -1 := by simp only [b]; linarith
  set r := Real.sqrt (b ^ 2 - 1)
  have hr : r ^ 2 = b ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨b - r, by linarith, fun w hw n j => ?_⟩
  have hg : (b - r) ^ 2 = 2 * b * (b - r) - 1 := by nlinarith
  rw [delta2_sawtooth s (w := fun j => (b - r) ^ (n + 1) * w j) (fun j => by
    simp only [hw]; ring) j]
  simp only [pow_succ]
  have e : (b - r) ^ n * (b - r) * (b - r) = (b - r) ^ n * (2 * b * (b - r) - 1) := by
    rw [mul_assoc, ← sq, hg]
  rw [e]
  simp only [b]
  ring

end LeapfrogWave
