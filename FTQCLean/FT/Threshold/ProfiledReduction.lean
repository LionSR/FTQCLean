/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Threshold
import FTQCLean.ForMathlib.Probability.ProfiledRecursion

/-!
# Concatenation with a location-dependent error profile

Composes the repository's existing physical level-reduction objects. Their
disjoint-witness and correct-simulation assumptions are inherited, not
discharged by the scalar argument. The hidden variable and all its
probabilities remain the same.
-/

open Finset
open scoped BigOperators

namespace LevelReduction

variable {Loc : ℕ → Type*} [∀ j, DecidableEq (Loc j)] [∀ j, Finite (Loc j)]
  {Out I : Type*} [Fintype Out] [Fintype I]

variable {N : ∀ j, NoisyCircuit (Loc j) Out}
  (R : ∀ j, LevelReduction (N (j + 1)) (N j))

/-- Reduce from any physical depth to the same level-zero ideal circuit.
The recursion starts at the deepest circuit and does not resample noise. -/
noncomputable def reduceTower : (n : ℕ) → AdvNoise (N n) I → AdvNoise (N 0) I
  | 0, ν => ν
  | n + 1, ν => reduceTower n ((R n).reduce ν)

@[simp] theorem reduceTower_zero (ν : AdvNoise (N 0) I) :
    reduceTower R 0 ν = ν := rfl

theorem reduceTower_out {n : ℕ} (ν : AdvNoise (N n) I) :
    (reduceTower R n ν).out = ν.out := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (reduceTower R n ((R n).reduce ν)).out = ν.out
      exact (ih _).trans ((R n).reduce_out ν)

theorem reduceTower_weight {n : ℕ} (ν : AdvNoise (N n) I) :
    (reduceTower R n ν).w = ν.w := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (reduceTower R n ((R n).reduce ν)).w = ν.w
      exact ih _

/-- Each layer can have different baselines, weighted orders and witness
families. The total exponent is still multiplied by `growth ^ n`. -/
theorem reduceTower_rate_profile
    (base : ∀ j, Loc j → ℝ) (order : ∀ j, Loc j → ℕ) (growth : ℕ)
    (H : ∀ j, FTQCLean.WitnessProfile (R j).malignant (base (j + 1)) (base j)
      (order (j + 1)) (order j) growth)
    (hb : ∀ j a, 0 ≤ base j a) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    ∀ (n fuel : ℕ) (ν : AdvNoise (N n) I),
      (∀ a, ν.rate a ≤ base n a * x ^ (order n a * fuel)) →
      ∀ a, (reduceTower R n ν).rate a ≤ base 0 a * x ^ (order 0 a * (growth ^ n * fuel)) := by
  intro n
  induction n with
  | zero =>
      intro fuel ν hν a
      simpa using hν a
  | succ n ih =>
      intro fuel ν hν a
      have hnext (b : Loc n) : ((R n).reduce ν).rate b ≤
          base n b * x ^ (order n b * (growth * fuel)) :=
        (H n).step hx hx₁ fuel (hb (n + 1)) ν.rate_nonneg hν (fun _ => le_rfl) b
      change (reduceTower R n ((R n).reduce ν)).rate a ≤ _
      simpa only [pow_succ, Nat.mul_assoc] using ih (growth * fuel) ((R n).reduce ν) hnext a

/-- A bound on the actual classical output distance, not just on the
synthetic level-zero rates. Weighted orders zero are allowed, but do
not suppress the corresponding exposed locations. -/
theorem totalVariationDistance_reduceTower_profile [Fintype (Loc 0)]
    (base : ∀ j, Loc j → ℝ) (order : ∀ j, Loc j → ℕ) (growth : ℕ)
    (H : ∀ j, FTQCLean.WitnessProfile (R j).malignant (base (j + 1)) (base j)
      (order (j + 1)) (order j) growth)
    (hb : ∀ j a, 0 ≤ base j a) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (n d : ℕ) (hd : ∀ a, d ≤ order 0 a) (ν : AdvNoise (N n) I)
    (hν : ∀ a, ν.rate a ≤ base n a * x ^ order n a) :
    totalVariationDistance ν.out (N 0).ideal ≤ (∑ a, base 0 a) * x ^ (d * growth ^ n) := by
  rw [← reduceTower_out R ν]
  refine (reduceTower R n ν).totalVariationDistance_out_ideal_le_sum_rate.trans ?_
  refine FTQCLean.sum_le_profile univ (order 0) hx hx₁ (growth ^ n) d
    (fun a _ => hb 0 a) (fun a _ => ?_) (fun a _ => hd a)
  simpa only [Nat.mul_one] using
    reduceTower_rate_profile R base order growth H hb hx hx₁ n 1 ν (by simpa) a

/-- A nonuniform threshold conclusion with a certified level and a
polylogarithmic size bound. The noise condition concerns the physical
profile at that level, not a resampled or independent law. -/
theorem exists_depth_profiled_accuracy [∀ j, Fintype (Loc j)]
    (base : ∀ j, Loc j → ℝ) (order : ∀ j, Loc j → ℕ)
    {growth expansion : ℕ} (hg : 1 < growth) (hB₁ : 1 ≤ expansion)
    (hB : ∀ j, Fintype.card (Loc (j + 1)) ≤ expansion * Fintype.card (Loc j))
    (H : ∀ j, FTQCLean.WitnessProfile (R j).malignant (base (j + 1)) (base j)
      (order (j + 1)) (order j) growth)
    (hb : ∀ j a, 0 ≤ base j a) (hd : ∀ a, 1 ≤ order 0 a)
    {x ε : ℝ} (hx : 0 < x) (hx₁ : x < 1) (hε : 0 < ε) :
    ∃ n : ℕ,
      (∀ ν : AdvNoise (N n) I, (∀ a, ν.rate a ≤ base n a * x ^ order n a) →
        totalVariationDistance ν.out (N 0).ideal ≤ ε) ∧
      (Fintype.card (Loc n) : ℝ) ≤
        expansion * FTQCLean.profileDemand (∑ a, base 0 a) x ε ^
          Real.logb growth expansion * Fintype.card (Loc 0) := by
  let z := FTQCLean.profileDemand (∑ a, base 0 a) x ε
  let n := ⌈Real.logb growth z⌉₊
  have hg' : 1 < (growth : ℝ) := by exact_mod_cast hg
  have hz : 1 ≤ z := le_max_left _ _
  refine ⟨n, fun ν hν => ?_, ?_⟩
  · have hacc := totalVariationDistance_reduceTower_profile R base order growth H hb hx.le hx₁.le
      n 1 hd ν hν
    rw [one_mul] at hacc
    refine hacc.trans (FTQCLean.mass_mul_pow_le_of_profileDemand
      hx hx₁ hε ?_)
    exact_mod_cast FTQCLean.le_pow_natCeil_logb hg' hz
  · have hs : (Fintype.card (Loc n) : ℝ) ≤
        (expansion : ℝ) ^ n * Fintype.card (Loc 0) := by
      exact_mod_cast card_loc_le_pow_mul hB n
    exact hs.trans (mul_le_mul_of_nonneg_right
      (pow_natCeil_logb_le hg' (by exact_mod_cast hB₁) hz) (Nat.cast_nonneg _))

end LevelReduction
