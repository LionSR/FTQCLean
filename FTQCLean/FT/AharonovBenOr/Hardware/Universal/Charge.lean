/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Polylog

/-!
# Uniform constants for space, time and the number of locations
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Entrance

theorem absorb {v : ℕ} (hv : 0 < v) (hp : 0 < ε) (w d b a n : ℕ) :
    overhead w d b v (min ε 1) n * a ≤ n * (charge w d b a).cost v ε := by
  let D := (digits v (min ε 1) : ℝ)
  let C := priceFactor w d b
  have hC : 0 ≤ C := priceFactor_nonneg _ _ _
  have hD : 1 ≤ D := digits_one _ _
  have h₁ : (d : ℝ) + Real.logb 2 b ≤ power d b :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have h₂ : D ^ ((d : ℝ) + Real.logb 2 b) ≤ (7 * logSize v ε) ^ power d b := by
    refine (Real.rpow_le_rpow_of_exponent_le hD h₁).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (zero_le_one.trans hD) (digits_scale hv hp) _
  have h₃ : (n : ℝ) * (C * a) ≤ n * (C * a + 1) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  change (n : ℝ) * C * D ^ ((d : ℝ) + Real.logb 2 b) * a ≤
    n * ((C * a + 1) * 7 ^ power d b * logSize v ε ^ power d b)
  calc
    _ = (n : ℝ) * (C * a) * D ^ ((d : ℝ) + Real.logb 2 b) := by ring
    _ ≤ (n : ℝ) * (C * a + 1) * (7 * logSize v ε) ^ power d b :=
      mul_le_mul h₃ h₂ (Real.rpow_nonneg (zero_le_one.trans hD) _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

structure Budget where
  space : Polylog
  time : Polylog
  size : Polylog

def charges (w d p t m b r k : ℕ) : Budget :=
  ⟨charge w d p b, charge w d t r, charge w d m k⟩

structure Budget.Holds {T : Ports} {V : Alphabet T} {I : Type} (Y : Budget)
    (u : Net G J A B) (z : Net V I C D) (n : ℕ) (ε : ℝ) : Prop where
  space : (z.space : ℝ) ≤ n * Y.space.cost u.events.length ε
  time : (z.ticks : ℝ) ≤ u.ticks * Y.time.cost u.events.length ε
  size : (z.events.length : ℝ) ≤ u.events.length * Y.size.cost u.events.length ε

theorem Estimate.budget {T : Ports} {V : Alphabet T} {I : Type} {a p : ℕ}
    {u : Net G J A B} {z : Net V I C D}
    (h : Estimate u z w d s m t p a k r b (min ε 1)) (he : 0 < ε) :
    (charges w d p t m b r k).Holds u z u.space ε :=
  ⟨h.space.trans (absorb u.events_pos he _ _ _ _ _),
    h.time.trans (absorb u.events_pos he _ _ _ _ _),
    h.size.trans (absorb u.events_pos he _ _ _ _ _)⟩

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
