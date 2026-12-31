/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorageCliffordExtra
import FTQCLean.Binary.F2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Entropy from hidden uniform shifts

A Bernoulli column can be revealed as either no shift or a fair
coin on that column. The subspace of shifts leaving the revealed
law invariant grows by at least one dimension on each independent
fair coin. Alternatively the entire block becomes invisible to
translation tests with probability at least `(2p)^r`, where `r`
is its rank modulo shifts already known to be uniform.
-/

open Module Real Finset

namespace DephasingStorageClifford

variable {V : Type*} [AddCommGroup V] [Fintype V]
  {P Q : V → ℝ} {p : ℝ}

/-- A normalized law for the sign vector. -/
structure FrameLaw (P : V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ P x
  total : ∑ x, P x = 1

theorem FrameLaw.column (hP : FrameLaw P) (hp : 0 ≤ p) (hp' : p ≤ 1) (c : V) :
    FrameLaw (colNoise p c P) :=
  ⟨colNoise_nonneg hp hp' hP.nonneg c, (sum_colNoise _ _ _).trans hP.total⟩

theorem FrameLaw.run (hP : FrameLaw P) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {n T : ℕ} (M : Fin T → Fin n → V) : FrameLaw (runSteps p T M P) :=
  ⟨runSteps_nonneg hp hp' M hP.nonneg, (sum_runSteps _ _ _).trans hP.total⟩

variable [Module F2 V] {W : Submodule F2 V}

/-- Invariance of a frame law under all translations in a subspace. -/
def UniformAlong (P : V → ℝ) (W : Submodule F2 V) : Prop :=
  ∀ x, ∀ c ∈ W, P (x + c) = P x

omit [Fintype V] in
theorem UniformAlong.reveal (h : UniformAlong P W) (c : V) :
    UniformAlong (colNoise (1 / 2) c P) (W ⊔ Submodule.span F2 {c}) := by
  have h₂ : c + c = 0 := by
    simpa only [add_smul, one_smul, zero_smul] using
      congrArg (fun a : F2 => a • c) (F2.add_self 1)
  intro x y hy
  obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hz' : P (x + z + c) = P (x + c) := by rw [add_right_comm, h _ _ hz]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp only [zero_smul, add_zero, colNoise, h _ _ hz, hz']
  simp only [one_smul, ← add_assoc x, colNoise, hz', add_assoc (x + z), h₂,
    add_zero, h _ _ hz]
  ring

theorem UniformAlong.entropy (h : UniformAlong P W) (hP : FrameLaw P) :
    finrank F2 W * log 2 ≤ DiscreteEntropy.H P := by
  classical
  have hc : (Fintype.card W : ℝ) = 2 ^ finrank F2 W := by
    rw [Module.card_eq_pow_finrank (K := F2), show Fintype.card F2 = 2 by decide]
    push_cast
    rfl
  rw [DiscreteEntropy.H, ← one_mul (finrank F2 W * log 2), ← hP.total, Finset.sum_mul]
  refine sum_le_sum fun x _ => ?_
  rcases (hP.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  have hu : Fintype.card W * P x ≤ 1 := by
    let f := fun c : W => x + c.val
    have hi : Function.Injective f := fun _ _ he => Subtype.ext (add_left_cancel he)
    have he := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image f))
      (fun y _ _ => hP.nonneg y)
    rw [hP.total, sum_image hi.injOn] at he
    simpa only [f, h x _ (Subtype.property _), sum_const, card_univ, nsmul_eq_mul] using he
  rw [hc] at hu
  have hl := log_nonpos (by positivity) hu
  rw [log_mul (by positivity) hx.ne', log_pow] at hl
  rw [negMulLog]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hx.le hl]

end DephasingStorageClifford
