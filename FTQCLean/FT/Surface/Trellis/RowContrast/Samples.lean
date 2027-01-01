/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.Factors

/-!
# Recovering one symbol from the two conditional marks

Summing the unused symbol gives one. The Bernoulli mass pays
the normalizing denominator on the used symbol.
-/

open Finset

namespace SurfaceComputation.Marked.Disintegration

variable {I A : Type} [DecidableEq I] [DecidableEq A] (P : A → Prop) [DecidablePred P]
    (μ : A → ℝ) (q : ℝ)

def pick (S : Finset I) (i : I) (b : A × A) : A := if i ∈ S then b.2 else b.1

def sample (f : I → A × A) (S : Finset I) (i : I) := pick S i (f i)

noncomputable def recorded (S : Finset I) (i : I) (a : A) :=
  if P a ↔ i ∈ S then μ a else 0

noncomputable def atSymbol (S : Finset I) (i : I) (a : A) (b : A × A) :=
  if pick S i b = a then pair P μ q b else 0

variable [Fintype A] {μ q} (hp : 0 < q) (hu : q < 1) (hm : IsProbDist μ)
    (h : ∑ a with P a, μ a = q)

include hp hu hm h in
theorem recover (S : Finset I) (i : I) (a : A) :
    ToggleLaw.factor S q i * ∑ b, atSymbol P μ q S i a b = recorded P μ S i a := by
  have u : 0 < 1 - q := sub_pos.mpr hu
  rw [Fintype.sum_prod_type]
  by_cases e : i ∈ S
  · have t : ∀ x, (∑ y, atSymbol P μ q S i a (x, y)) = low P μ q x * high P μ q a := by
      intro x
      simp [atSymbol, pick, e, pair]
    simp only [t, ← sum_mul, sum_low P hu hm h, one_mul]
    have c : q * (μ a / q) = μ a := by rw [mul_comm, div_mul_cancel₀ _ hp.ne']
    by_cases z : P a <;> simp [ToggleLaw.factor, recorded, high, e, z, c]
  rw [sum_comm]
  have t : ∀ y, (∑ x, atSymbol P μ q S i a (x, y)) = low P μ q a * high P μ q y := by
    intro y
    simp [atSymbol, pick, e, pair]
  simp only [t, ← mul_sum, sum_high P hp h, mul_one]
  have c : (1 - q) * (μ a / (1 - q)) = μ a := by rw [mul_comm, div_mul_cancel₀ _ u.ne']
  by_cases z : P a <;> simp [ToggleLaw.factor, recorded, low, e, z, c]

end SurfaceComputation.Marked.Disintegration
