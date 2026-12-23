/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.SelfAvoidingWalks
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Self-avoiding walks are non-backtracking: `μ ≤ 3`

* `pos_succ`: `pos w (k + 1) = pos w k + step (w k)`;
* `step_add_two`: opposite directions `d` and `d + 2` cancel;
* `IsSAW.nonbacktracking`: a self-avoiding walk never steps back, `w (i+1) ≠ w i + 2`;
* `card_NB_le`: there are at most `4 · 3ⁿ` non-backtracking walks of length `n + 1`;
* `c_succ_le`: `c (n + 1) ≤ 4 · 3ⁿ`;
* `mu_le_three`: the connective constant of `ℤ²` satisfies `μ ≤ 3`.

Together with `SelfAvoidingWalks.two_le_mu`, `2 ≤ μ ≤ 3` (numerically `μ ≈ 2.638`).

## References

* N. Madras, G. Slade, *The Self-Avoiding Walk*, Birkhäuser (1993), §1.1.
-/

open Finset Filter Topology

namespace SelfAvoidingWalks

theorem pos_succ {n : ℕ} (w : Fin n → Fin 4) {k : ℕ} (hk : k < n) :
    pos w (k + 1) = pos w k + step (w ⟨k, hk⟩) := by
  rw [← sub_eq_iff_eq_add', pos, pos, ← sum_sub_distrib]
  have e : ∀ i : Fin n, ((if (i : ℕ) < k + 1 then step (w i) else 0) -
      if (i : ℕ) < k then step (w i) else 0) =
      if (⟨k, hk⟩ : Fin n) = i then step (w i) else 0 := by
    intro i
    by_cases h : (i : ℕ) = k
    · have : i = ⟨k, hk⟩ := Fin.ext h
      subst this
      simp
    have h' : ¬ (⟨k, hk⟩ : Fin n) = i := fun e => h (by rw [← e])
    simp only [h', ↓reduceIte]
    by_cases h2 : (i : ℕ) < k
    · simp [h2, show (i : ℕ) < k + 1 by omega]
    · simp [h2, show ¬ (i : ℕ) < k + 1 by omega]
  rw [sum_congr rfl fun i _ => e i]
  simp

theorem step_add_two (d : Fin 4) : step (d + 2) = -step d := by
  fin_cases d <;> rfl

theorem IsSAW.nonbacktracking {n : ℕ} {w : Fin n → Fin 4} (hw : IsSAW w) (i : ℕ)
    (h : i + 1 < n) : w ⟨i + 1, h⟩ ≠ w ⟨i, by omega⟩ + 2 := by
  intro he
  have h1 := pos_succ w (k := i + 1) h
  have h0 := pos_succ w (k := i) (by omega)
  rw [he, step_add_two, h0] at h1
  have := hw (i + 1 + 1) i (by omega) (by omega) (by rw [h1]; abel)
  omega

/-- Non-backtracking walks. -/
def NB (n : ℕ) : Finset (Fin n → Fin 4) :=
  univ.filter fun w => ∀ i j : Fin n, (j : ℕ) = i + 1 → w j ≠ w i + 2

theorem init_mem_NB {n : ℕ} {w : Fin (n + 2) → Fin 4} (hw : w ∈ NB (n + 2)) :
    Fin.init w ∈ NB (n + 1) := by
  simp only [NB, mem_filter, mem_univ, true_and] at hw ⊢
  intro i j hij
  exact hw i.castSucc j.castSucc (by simpa using hij)

theorem card_NB_le : ∀ n : ℕ, #(NB (n + 1)) ≤ 4 * 3 ^ n
  | 0 => by
    calc #(NB 1) ≤ #(univ : Finset (Fin 1 → Fin 4)) := card_le_card (subset_univ _)
      _ = 4 * 3 ^ 0 := by simp
  | n + 1 => by
    classical
    rw [card_eq_sum_card_fiberwise (f := Fin.init) (t := NB (n + 1)) fun w hw => init_mem_NB hw]
    have hfib : ∀ v ∈ NB (n + 1), #((NB (n + 2)).filter fun w => Fin.init w = v) ≤ 3 := by
      intro v _
      calc _ ≤ #((univ : Finset (Fin 4)).erase (v (Fin.last n) + 2)) := by
            refine card_le_card_of_injOn (fun w => w (Fin.last (n + 1))) ?_ ?_
            · intro w hw
              simp only [coe_filter, Set.mem_ofPred_eq] at hw
              obtain ⟨hw, rfl⟩ := hw
              simp only [NB, mem_filter, mem_univ, true_and] at hw
              simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
                true_and]
              exact hw (Fin.last n).castSucc (Fin.last (n + 1)) (by simp)
            · intro w hw w' hw' he
              simp only [coe_filter, Set.mem_ofPred_eq] at hw hw'
              rw [← Fin.snoc_init_self (q := w), ← Fin.snoc_init_self (q := w'), hw.2, hw'.2]
              exact congrArg _ he
        _ = 3 := by rw [card_erase_of_mem (mem_univ _)]; simp
    calc _ ≤ ∑ _v ∈ NB (n + 1), 3 := sum_le_sum hfib
      _ = 3 * #(NB (n + 1)) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * (4 * 3 ^ n) := Nat.mul_le_mul_left _ (card_NB_le n)
      _ = 4 * 3 ^ (n + 1) := by ring

theorem c_succ_le (n : ℕ) : c (n + 1) ≤ 4 * 3 ^ n := by
  classical
  refine le_trans (card_le_card fun w hw => ?_) (card_NB_le n)
  simp only [mem_filter, mem_univ, true_and] at hw
  simp only [NB, mem_filter, mem_univ, true_and]
  intro i j hij
  have := hw.nonbacktracking i (by omega)
  have hj : j = ⟨i + 1, by omega⟩ := Fin.ext hij
  rw [hj]
  exact this

/-- The connective constant of the square lattice is at most `3`. -/
theorem mu_le_three : mu ≤ 3 := by
  have hb : ∀ n : ℕ, mu ≤ (4 / 3 : ℝ) ^ (1 / ((n : ℝ) + 1)) * 3 := by
    intro n
    have h := submultiplicative.lim_le_rpow (fun _ => Nat.cast_nonneg _) (Nat.succ_ne_zero n)
    have hc : (c (n + 1) : ℝ) ≤ 4 / 3 * 3 ^ (n + 1) := by
      have := c_succ_le n
      calc (c (n + 1) : ℝ) ≤ ((4 * 3 ^ n : ℕ) : ℝ) := by exact_mod_cast this
        _ = 4 / 3 * 3 ^ (n + 1) := by push_cast; ring
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    calc mu ≤ (c (n + 1) : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := h
      _ ≤ (4 / 3 * 3 ^ (n + 1) : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hc hpos.le
      _ = (4 / 3 : ℝ) ^ (1 / ((n : ℝ) + 1)) * 3 := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast 3 (n + 1),
            ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ (by positivity), Real.rpow_one]
          push_cast
          rw [one_div]
  have ht : Tendsto (fun n : ℕ => (4 / 3 : ℝ) ^ (1 / ((n : ℝ) + 1)) * 3) atTop (𝓝 3) := by
    have h1 := ((Real.continuous_const_rpow (a := (4 / 3 : ℝ)) (by norm_num)).tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using h1.mul_const 3
  exact ge_of_tendsto' ht hb

end SelfAvoidingWalks
