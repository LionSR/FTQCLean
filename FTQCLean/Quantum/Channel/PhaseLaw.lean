/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.ErrorModels
import FTQCLean.Quantum.Channel.PhaseGap

/-!
# Physical coherence budget for independent dephasing

The squared visibility, rather than visibility, enters the collision bound.
The finite-size hypothesis-testing version for the dephasing channel is known
(Renes, arXiv:1504.05376, and Tomamichel, Berta and Renes, arXiv:1504.04617).
Here we apply the same classical comparison to syndrome instruments at any cut.
-/

open Finset

namespace KrausFamily

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Distribution of independent hidden phase flips with site probabilities `p`. -/
noncomputable def phaseLaw (p : A → ℝ) (x : A → F2) : ℝ :=
  ∏ i, if x i = 0 then 1 - p i else p i

omit [DecidableEq A] in
theorem phaseLaw_nonneg {p : A → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, p i ≤ 1) (x : A → F2) :
    0 ≤ phaseLaw p x := by
  unfold phaseLaw
  exact prod_nonneg fun i _ => ite_nonneg (sub_nonneg.mpr (hq i)) (hp i)

private theorem sum_bit (f : F2 → ℝ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

theorem sum_phaseLaw (p : A → ℝ) : ∑ x, phaseLaw p x = 1 := by
  unfold phaseLaw
  rw [← Fintype.prod_sum (fun (i : A) (x : F2) => if x = 0 then 1 - p i else p i)]
  simp [sum_bit]

theorem collision_phaseLaw (p : A → ℝ) :
    2 ^ Fintype.card A * ∑ x, phaseLaw p x ^ 2 = ∏ i, (1 + (1 - 2 * p i) ^ 2) := by
  simp only [phaseLaw, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (i : A) (x : F2) => (if x = 0 then 1 - p i else p i) ^ 2),
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [sum_bit, ↓reduceIte, one_ne_zero]
  ring

namespace HasTestBudget

variable {g : (A → F2) → ℝ} {d b : ℝ}

/-- A finite-size constraint in terms of the individual qubit visibilities. -/
theorem independent (h : HasTestBudget d (b * 2 ^ Fintype.card A) g)
    (hd : 0 ≤ d) (p : A → ℝ) :
    d * (∑ x, phaseLaw p x * g x) ^ 2 ≤ b * ∏ i, (1 + (1 - 2 * p i) ^ 2) := by
  refine (h.collision hd (phaseLaw p)).trans_eq ?_
  rw [mul_comm, mul_assoc, collision_phaseLaw]

/-- Uninterrupted wait of duration `t` and common dephasing time `T₂`. -/
theorem wait (h : HasTestBudget d (b * 2 ^ Fintype.card A) g)
    (hd : 0 ≤ d) (T₂ t : ℝ) :
    d * (∑ x, phaseLaw (fun _ => t2DephasingParam T₂ t) x * g x) ^ 2 ≤
      b * (1 + Real.exp (-(2 * t) / T₂)) ^ Fintype.card A := by
  have h1 : 1 - 2 * t2DephasingParam T₂ t = Real.exp (-t / T₂) := by
    unfold t2DephasingParam
    ring
  refine (h.independent hd (fun _ => t2DephasingParam T₂ t)).trans_eq ?_
  simp only [h1, sq, ← Real.exp_add, Finset.prod_const, Finset.card_univ,
    show -t / T₂ + -t / T₂ = -(2 * t) / T₂ by ring]

end HasTestBudget

end KrausFamily
