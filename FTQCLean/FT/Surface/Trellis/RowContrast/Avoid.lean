/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.SignedNoise
import FTQCLean.FT.Surface.Trellis.RowContrast.Product

/-!
# Escape from independently forceable local tests

For each of n tests a fresh string of b physical marks can
force the test, whatever the other faults are. Replacing that
string leaves all other tests unchanged. We need no distributional
assumption on their outcomes after a conditioning operation.
-/

open Finset

namespace SurfaceComputation.ToggleLaw

variable {I U : Type} [DecidableEq I] [Fintype I] {b : ℕ} {p : ℝ}

theorem atom (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (R : Finset (Fin b)) :
    p ^ b ≤ weight p R := by
  rw [weight, expand, show p ^ b = ∏ _ : Fin b, p by simp]
  exact prod_le_prod₀ (fun _ _ => hp) (fun i _ => by unfold factor; split <;> linarith)

theorem unit (P : Prop) : 0 ≤ SignedNoise.ind P ∧ SignedNoise.ind P ≤ 1 := by
  by_cases h : P
  · rw [SignedNoise.ind_true h]
    exact ⟨zero_le_one, le_rfl⟩
  rw [SignedNoise.ind_false h]
  exact ⟨le_rfl, zero_le_one⟩

variable (g : U → (Fin b ↪ I)) (bad : U → Finset I → Prop)

def clear (L : Finset U) (s : Finset I) : Prop := ∀ i ∈ L, ¬bad i s

theorem avoid (hp : 0 ≤ p) (hu : p ≤ 1 / 2)
    (force : ∀ i s, ∃ R, bad i (replace (g i) s R))
    (apart : ∀ i j, i ≠ j → ∀ s R, bad j (replace (g i) s R) ↔ bad j s)
    (L : Finset U) :
    ∑ s, weight p s * SignedNoise.ind (clear bad L s) ≤ (1 - p ^ b) ^ L.card := by
  classical
  have u : p ≤ 1 := by linarith
  have pos (s : Finset I) : 0 ≤ weight p s := faultWeight_nonneg (fun _ => hp) (fun _ => u) s
  induction L using Finset.induction_on with
  | empty =>
    have h (s : Finset I) : SignedNoise.ind (clear bad ∅ s) = 1 :=
      SignedNoise.ind_true (by simp [clear])
    simp only [h, mul_one, weight, sum_faultWeight, card_empty, pow_zero, le_refl]
  | @insert i L hi ih =>
    let f := fun s => SignedNoise.ind (clear bad (insert i L) s)
    have step (s : Finset I) : refresh (g i) p f s ≤ SignedNoise.ind (clear bad L s) * (1 - p ^ b)
        := by
      obtain ⟨A, hA⟩ := force i s
      have transport (R) (h : clear bad (insert i L) (replace (g i) s R)) :
          clear bad L s := by
        intro j hj t
        exact h j (by simp [hj]) ((apart i j (fun e => hi (e.symm ▸ hj)) s R).mpr t)
      calc
        _ ≤ ∑ R, weight p R * (SignedNoise.ind (clear bad L s) *
            (1 - if A = R then 1 else 0)) := by
          refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_
            ((atom hp hu R).trans' (pow_nonneg hp b))
          by_cases a : A = R
          · subst R
            have q : ¬clear bad (insert i L) (replace (g i) s A) :=
              fun t => t i (mem_insert_self _ _) hA
            simp [f, SignedNoise.ind_false q]
          simp only [a, ↓reduceIte, sub_zero, mul_one, f]
          by_cases h : clear bad (insert i L) (replace (g i) s R)
          · rw [SignedNoise.ind_true h, SignedNoise.ind_true (transport R h)]
          rw [SignedNoise.ind_false h]
          exact (unit _).1
        _ = SignedNoise.ind (clear bad L s) * (1 - weight p A) := by
          simp_rw [mul_left_comm (weight p _), ← mul_sum, mul_sub, mul_one, mul_ite, mul_zero,
            sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ _),
            show ∑ R : Finset (Fin b), weight p R = 1 from sum_faultWeight _]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left (atom hp hu A) _) (unit _).1
    rw [card_insert_of_notMem hi, pow_succ, ← stationary (g i)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (pow_le_one₀ hp u)))
    rw [sum_mul]
    exact sum_le_sum fun s _ => (mul_le_mul_of_nonneg_left (step s) (pos s)).trans_eq
      (mul_assoc _ _ _).symm

end SurfaceComputation.ToggleLaw
