/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The 1D discrete Poisson problem: maximum principle, stability, convergence

On the grid `0, 1, …, N` (mesh `h = 1/N`) the finite-difference discretisation of
`-u'' = f`, `u(0) = u(1) = 0` is `-δ²U_j = h² f_j` for `0 < j < N`, `U₀ = U_N = 0`, where
`δ²v_j = v_{j-1} - 2v_j + v_{j+1}`.

* `nonpos_of_subharmonic` (**discrete maximum principle**): if `-δ²v ≤ 0` in the interior
  and `v ≤ 0` on the boundary, then `v ≤ 0` everywhere;
* `abs_le_barrier`: comparison with the barrier `Φ_j = j(N - j)/2` (for which `-δ²Φ = 1`):
  if `|δ²U| ≤ F` in the interior and `U` vanishes on the boundary, then
  `|U_j| ≤ F j(N - j)/2`;
* `abs_le` (**stability**): with `h = 1/N`, `|U_j| ≤ ‖f‖_∞ / 8`;
* `convergence`: if the exact solution satisfies the scheme up to truncation errors
  `|τ_j| ≤ T`, the error is at most `T / 8`; with the usual `T = M h²/12` this is
  second-order convergence.

## References

* A. Iserles, *A First Course in the Numerical Analysis of Differential Equations*,
  Cambridge (2009), Ch. 8.
* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM (2007), §2.10.
-/

open Finset

namespace DiscretePoisson

/-- The second difference (meaningful for `j ≥ 1`). -/
def delta2 (v : ℕ → ℝ) (j : ℕ) : ℝ := v (j - 1) - 2 * v j + v (j + 1)

/-- **Discrete maximum principle**. -/
theorem nonpos_of_subharmonic {N : ℕ} {v : ℕ → ℝ} (h0 : v 0 ≤ 0) (hN : v N ≤ 0)
    (hsub : ∀ j, 0 < j → j < N → 0 ≤ delta2 v j) : ∀ j ≤ N, v j ≤ 0 := by
  classical
  obtain ⟨m, hm, hmax⟩ := (range (N + 1)).exists_max_image v ⟨0, by simp⟩
  have hex : ∃ k, k ≤ N ∧ ∀ i ≤ N, v i ≤ v k :=
    ⟨m, by simpa [Nat.lt_succ_iff] using hm, fun i hi => hmax i (by simp; omega)⟩
  set k := Nat.find hex
  have hkspec : k ≤ N ∧ ∀ i ≤ N, v i ≤ v k := Nat.find_spec hex
  obtain ⟨hkN, hkmax⟩ := hkspec
  have hmin : ∀ i < k, ¬(i ≤ N ∧ ∀ l ≤ N, v l ≤ v i) := fun i hi => Nat.find_min hex hi
  suffices hk : v k ≤ 0 from fun j hj => (hkmax j hj).trans hk
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · rw [hk0]; exact h0
  rcases eq_or_lt_of_le hkN with hkN' | hkN'
  · rw [hkN']; exact hN
  exfalso
  have h1 : v (k - 1) < v k := by
    have := hmin (k - 1) (by omega)
    simp only [not_and, not_forall, not_le] at this
    obtain ⟨l, hl, hlt⟩ := this (by omega)
    linarith [hkmax l hl]
  have h2 : v (k + 1) ≤ v k := hkmax _ (by omega)
  have := hsub k hk0 hkN'
  simp only [delta2] at this
  linarith

/-- The barrier `Φ_j = j (N - j) / 2`. -/
noncomputable def barrier (N : ℕ) (j : ℕ) : ℝ := (j : ℝ) * ((N : ℝ) - j) / 2

lemma delta2_barrier (N : ℕ) {j : ℕ} (hj : 0 < j) : delta2 (barrier N) j = -1 := by
  simp only [delta2, barrier]
  have : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj]; simp
  rw [this]
  push_cast
  ring

/-- **Comparison with the barrier**: `|δ²U| ≤ F` in the interior and `U = 0` on the boundary
give `|U_j| ≤ F j (N - j)/2`. -/
theorem abs_le_barrier {N : ℕ} {U : ℕ → ℝ} {F : ℝ} (h0 : U 0 = 0) (hN : U N = 0)
    (hf : ∀ j, 0 < j → j < N → |delta2 U j| ≤ F) {j : ℕ} (hj : j ≤ N) :
    |U j| ≤ F * barrier N j := by
  have hb0 : barrier N 0 = 0 := by simp [barrier]
  have hbN : barrier N N = 0 := by simp [barrier]
  have hlin : ∀ (a : ℝ) (v w : ℕ → ℝ) (i : ℕ),
      delta2 (fun l => v l + a * w l) i = delta2 v i + a * delta2 w i := fun a v w i => by
    simp only [delta2]; ring
  have up := nonpos_of_subharmonic (N := N) (v := fun l => U l + (-F) * barrier N l)
    (by simp [h0, hb0]) (by simp [hN, hbN]) (fun i hi hiN => by
      rw [hlin, delta2_barrier N hi]
      have := (abs_le.1 (hf i hi hiN)).1
      linarith) j hj
  have lo := nonpos_of_subharmonic (N := N) (v := fun l => -U l + (-F) * barrier N l)
    (by simp [h0, hb0]) (by simp [hN, hbN]) (fun i hi hiN => by
      rw [hlin, delta2_barrier N hi]
      have := (abs_le.1 (hf i hi hiN)).2
      have e : delta2 (fun l => -U l) i = -delta2 U i := by simp only [delta2]; ring
      rw [e]
      linarith) j hj
  rw [abs_le]
  constructor <;> linarith

lemma barrier_le (N : ℕ) (j : ℕ) : barrier N j ≤ (N : ℝ) ^ 2 / 8 := by
  simp only [barrier]
  nlinarith [sq_nonneg ((N : ℝ) - 2 * j)]

/-- **Stability**: with `h = 1/N`, a solution of `-δ²U = h² f` with zero boundary values
satisfies `|U_j| ≤ ‖f‖_∞ / 8`. -/
theorem abs_le {N : ℕ} (hN0 : 0 < N) {U f : ℕ → ℝ} {F : ℝ} (hF0 : 0 ≤ F) (h0 : U 0 = 0)
    (hN : U N = 0)
    (hU : ∀ j, 0 < j → j < N → -delta2 U j = (1 / (N : ℝ)) ^ 2 * f j)
    (hf : ∀ j, 0 < j → j < N → |f j| ≤ F) {j : ℕ} (hj : j ≤ N) :
    |U j| ≤ F / 8 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hF : ∀ i, 0 < i → i < N → |delta2 U i| ≤ (1 / (N : ℝ)) ^ 2 * F := fun i hi hiN => by
    have : delta2 U i = -((1 / (N : ℝ)) ^ 2 * f i) := by rw [← hU i hi hiN]; ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hf i hi hiN) (by positivity)
  have h := abs_le_barrier h0 hN hF hj
  calc |U j| ≤ (1 / (N : ℝ)) ^ 2 * F * barrier N j := h
    _ ≤ (1 / (N : ℝ)) ^ 2 * F * ((N : ℝ) ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left (barrier_le N j) (by positivity)
    _ = F / 8 := by field_simp

/-- **Convergence**: if the exact grid values `u` satisfy the scheme up to truncation errors
`|τ_j| ≤ T`, the error of the discrete solution is at most `T / 8`. -/
theorem convergence {N : ℕ} (hN0 : 0 < N) {u U f τ : ℕ → ℝ} {T : ℝ} (hT0 : 0 ≤ T)
    (hu0 : u 0 = 0) (huN : u N = 0) (hU0 : U 0 = 0) (hUN : U N = 0)
    (hu : ∀ j, 0 < j → j < N → -delta2 u j = (1 / (N : ℝ)) ^ 2 * (f j + τ j))
    (hU : ∀ j, 0 < j → j < N → -delta2 U j = (1 / (N : ℝ)) ^ 2 * f j)
    (hτ : ∀ j, 0 < j → j < N → |τ j| ≤ T) {j : ℕ} (hj : j ≤ N) :
    |u j - U j| ≤ T / 8 := by
  refine abs_le hN0 (U := fun l => u l - U l) (f := τ) hT0 (by simp [hu0, hU0])
    (by simp [huN, hUN]) (fun i hi hiN => ?_) hτ hj
  have e : delta2 (fun l => u l - U l) i = delta2 u i - delta2 U i := by
    simp only [delta2]; ring
  rw [e]
  linear_combination hu i hi hiN - hU i hi hiN

end DiscretePoisson
