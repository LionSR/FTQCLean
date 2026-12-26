/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NoGo.ChiSquare

/-!
# How far the contraction argument can go

`ArbitraryGates.ChiBound.depolSite` says that a depolarized qubit acts at most like a qubit erased
with probability `1 - η`, where `η = 3 λ² / (1 + 2 λ)` and `λ = 1 - q`. This file proves that no
coefficient below `2 λ² / (1 + λ)` has this property (`two_mul_sq_div_le_of_noise_step`), already
for one noisy qubit and one qubit of side information. Without side information the contraction is
`λ²`, which is smaller.

So this argument cannot give a threshold bound for arbitrary two-qubit gates below the solution
`q ≈ 0.3596` of `2 (2 λ² / (1 + λ)) = 1`; the bound proved with `η` is `0.3925`. The optimal
coefficient between the two values is not determined here.

The example is the pair of Bell states `(|01⟩ ± |10⟩) / √2`. They have the same reduced state on the
second qubit, so all the information that distinguishes them needs the noisy first qubit.
-/

open Matrix Finset FreshAncilla UpperBounds
open scoped ComplexOrder MatrixOrder

namespace ArbitraryGates

namespace NoiseLimit

/-- The basis state `01`. -/
def u : Fin 2 → ZMod 2 := ![0, 1]

/-- The basis state `10`. -/
def v : Fin 2 → ZMod 2 := ![1, 0]

/-- The difference of the projections onto `(|01⟩ ± |10⟩) / √2`. -/
def bellDiff : Op (Fin 2) := single u v 1 + single v u 1

/-- The sum of the projections onto `(|01⟩ ± |10⟩) / √2`. -/
def bellSum : Op (Fin 2) := single u u 1 + single v v 1

theorem u_ne_v : u ≠ v := fun h => by simpa [u, v] using congrFun h 0

theorem trace_mul_bellDiff (W : Op (Fin 2)) : (W * bellDiff).trace = W v u + W u v := by
  simp [bellDiff, Matrix.mul_add, trace_mul_single]

theorem trace_mul_bellSum (W : Op (Fin 2)) : (W * bellSum).trace = W u u + W v v := by
  simp [bellSum, Matrix.mul_add, trace_mul_single]

theorem posSemidef_bellSum : bellSum.PosSemidef := by
  have h (w : Fin 2 → ZMod 2) : (single w w (1 : ℂ)).PosSemidef := by
    rw [← diagonal_single]
    exact PosSemidef.diagonal fun x => by
      by_cases hx : x = w <;> simp [hx]
  exact (h u).add (h v)

theorem bellDiff_mul_self : bellDiff * bellDiff = bellSum := by
  simp [bellDiff, bellSum, Matrix.mul_add, Matrix.add_mul, u_ne_v, u_ne_v.symm, add_comm]

theorem isHermitian_bellDiff : bellDiff.IsHermitian := by
  rw [Matrix.IsHermitian, bellDiff, conjTranspose_add, conjTranspose_single, conjTranspose_single]
  simp [add_comm]

theorem chiBound_univ : ChiBound univ 2 bellDiff bellSum := by
  intro W _ hW
  have h1 : W v u = star (W u v) := (hW.apply v u).symm
  have hsq (w w' : Fin 2 → ZMod 2) (hne : w ≠ w') : ‖W w w'‖ ^ 2 ≤ ((W * W) w w).re := by
    have e : ((W * W) w w).re = ∑ z, ‖W w z‖ ^ 2 := by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [← hW.apply z w, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [e]
    exact single_le_sum (f := fun z => ‖W w z‖ ^ 2) (fun z _ => by positivity) (mem_univ w')
  have h2 := hsq u v u_ne_v
  have h3 := hsq v u u_ne_v.symm
  rw [h1, norm_star] at h3
  have h4 : (W u v).re ^ 2 ≤ ‖W u v‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  rw [trace_mul_bellDiff, trace_mul_bellSum, h1, Complex.add_re, Complex.add_re,
    Complex.star_def, Complex.conj_re]
  nlinarith

theorem chiBound_erase : ChiBound (univ.erase 0) 0 bellDiff bellSum := by
  intro W hW _
  have h : twirl 0 W = W := hW 0 (by simp)
  have h1 : W v u = 0 := by
    rw [← h, twirl_apply]
    simp [u, v]
  have h2 : W u v = 0 := by
    rw [← h, twirl_apply]
    simp [u, v]
  rw [trace_mul_bellDiff, h1, h2]
  simp

theorem bellDiff_apply_eq_zero {x y : Fin 2 → ZMod 2} (h : x 0 = y 0) : bellDiff x y = 0 := by
  have h1 : ¬ (u = x ∧ v = y) := by
    rintro ⟨rfl, rfl⟩
    simp [u, v] at h
  have h2 : ¬ (v = x ∧ u = y) := by
    rintro ⟨rfl, rfl⟩
    simp [u, v] at h
  rw [bellDiff, Matrix.add_apply, single_apply, single_apply, ite_eq_right h1, ite_eq_right h2,
    add_zero]

theorem twirl_bellDiff : twirl 0 bellDiff = 0 := by
  ext x y
  rw [twirl_apply]
  split_ifs with hxy
  · rw [avg, sum_eq_zero fun c _ => bellDiff_apply_eq_zero (by simp), mul_zero, Matrix.zero_apply]
  · rfl

theorem bellSum_apply_self (w : Fin 2 → ZMod 2) :
    bellSum w w = if w = u ∨ w = v then 1 else 0 := by
  rw [bellSum, Matrix.add_apply, single_apply, single_apply]
  by_cases h1 : w = u
  · subst h1
    simp [u_ne_v.symm]
  · by_cases h2 : w = v
    · subst h2
      simp [u_ne_v]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem sum_update_u : ∑ c, bellSum (Function.update u 0 c) (Function.update u 0 c) = 1 := by
  have e : Function.update u 0 0 = u := by funext i; fin_cases i <;> simp [u]
  have e' : ¬ (Function.update u 0 1 = u ∨ Function.update u 0 1 = v) := by
    rintro (h | h)
    · simpa [u] using congrFun h 0
    · simpa [u, v] using congrFun h 1
  rw [sum_zmod_two, bellSum_apply_self, bellSum_apply_self, e, ite_eq_right e',
    ite_eq_left (Or.inl rfl), add_zero]

theorem sum_update_v : ∑ c, bellSum (Function.update v 0 c) (Function.update v 0 c) = 1 := by
  have e : Function.update v 0 1 = v := by funext i; fin_cases i <;> simp [v]
  have e' : ¬ (Function.update v 0 0 = u ∨ Function.update v 0 0 = v) := by
    rintro (h | h)
    · simpa [u, v] using congrFun h 1
    · simpa [v] using congrFun h 0
  rw [sum_zmod_two, bellSum_apply_self, bellSum_apply_self, e, ite_eq_right e',
    ite_eq_left (Or.inr rfl), zero_add]

end NoiseLimit

open NoiseLimit in
/-- **No coefficient below `2 λ² / (1 + λ)` satisfies the noise step.** If `h` can replace `η` in
`ChiBound.depolSite` for two qubits, then `2 (1 - q)² / (1 + (1 - q)) ≤ h`. -/
theorem two_mul_sq_div_le_of_noise_step {q h : ℝ} (hq1 : q ≤ 1)
    (H : ∀ (X M : Op (Fin 2)) (a b : ℝ), M.PosSemidef → 0 ≤ a → 0 ≤ b → ChiBound univ a X M →
      ChiBound (univ.erase 0) b X M →
      ChiBound univ (h * a + (1 - h) * b) (depolSite q 0 X) (depolSite q 0 M)) :
    2 * (1 - q) ^ 2 / (1 + (1 - q)) ≤ h := by
  have h1 := H bellDiff bellSum 2 0 posSemidef_bellSum (by norm_num) le_rfl chiBound_univ
    chiBound_erase bellDiff (fun i hi => absurd (mem_univ i) hi) isHermitian_bellDiff
  have hd : bellDiff v u = 1 ∧ bellDiff u v = 1 := by
    constructor <;> simp [bellDiff, u_ne_v, u_ne_v.symm]
  have hX : (bellDiff * depolSite q 0 bellDiff).trace.re = 2 * (1 - q) := by
    rw [depolSite_apply, twirl_bellDiff, smul_zero, add_zero, Matrix.mul_smul, trace_smul,
      trace_mul_bellDiff, hd.1, hd.2, smul_eq_mul, Complex.re_ofReal_mul,
      show ((1 : ℂ) + 1).re = 2 by norm_num]
    ring
  have hM : (bellDiff * bellDiff * depolSite q 0 bellSum).trace.re = 1 + (1 - q) := by
    rw [bellDiff_mul_self, trace_mul_depolSite, trace_mul_bellSum]
    have hu : (depolSite q 0 bellSum) u u = (((1 - q) + q / 2 : ℝ) : ℂ) := by
      rw [depolSite_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, twirl_apply,
        ite_eq_left rfl, avg, sum_update_u, bellSum_apply_self, ite_eq_left (Or.inl rfl)]
      push_cast [smul_eq_mul]
      ring
    have hv : (depolSite q 0 bellSum) v v = (((1 - q) + q / 2 : ℝ) : ℂ) := by
      rw [depolSite_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, twirl_apply,
        ite_eq_left rfl, avg, sum_update_v, bellSum_apply_self, ite_eq_left (Or.inr rfl)]
      push_cast [smul_eq_mul]
      ring
    rw [hu, hv, ← Complex.ofReal_add, Complex.ofReal_re]
    ring
  rw [hX, hM] at h1
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end ArbitraryGates
