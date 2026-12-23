/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.Locations
import FTQCLean.ForMathlib.Probability.RateRecursion

/-!
# Suppression below the Aharonov–Ben-Or probabilistic rate

Published Lemma 11 and Definition 23 (the preprint calls these Lemma 10
and Definition 20). Only the bad-path part is proved here. The physical
good-path invariant is not an implicit premise of the counting bound.
-/

open Finset
open scoped BigOperators

namespace FTQCLean.AharonovBenOr

theorem bound_eq_iterate (m k : Nat) (η : ℝ) (r : Nat) :
    bound m k η r = (fun q : ℝ => m.choose (k + 1) * q ^ (k + 1))^[r] η := by
  induction r with
  | zero => simp
  | succ r ih => rw [bound_succ, ih, Function.iterate_succ_apply']

/-- The exact numerical certificate bound reuses FTQCLean's rate
recursion. This normalization does not divide by the number of child
choices, and so also makes sense for the degenerate zero coefficient. -/
theorem bound_eq (m k : Nat) (η : ℝ) (r : Nat) :
    bound m k η r = η * ((m.choose (k + 1) : ℝ) * η ^ k) ^
      (∑ j ∈ range r, (k + 1) ^ j) := by
  rw [bound_eq_iterate, iterate_mul_pow]

theorem normalized_bound (m k : Nat) (η : ℝ) (r : Nat) :
    (m.choose (k + 1) : ℝ) * bound m k η r ^ k =
      ((m.choose (k + 1) : ℝ) * η ^ k) ^ ((k + 1) ^ r) := by
  rw [bound_eq_iterate, mul_iterate_mul_pow_pow]

theorem bound_tendsto_zero {m k : Nat} {η : ℝ} (hη : 0 ≤ η)
    (hsmall : (m.choose (k + 1) : ℝ) * η ^ k < 1) :
    Filter.Tendsto (bound m k η) Filter.atTop (nhds 0) := by
  have hnonneg : 0 ≤ (m.choose (k + 1) : ℝ) * η ^ k :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hη _)
  have ht := (tendsto_pow_sum_range_pow hnonneg hsmall k).const_mul η
  rw [show bound m k η = (fun r => η * ((m.choose (k + 1) : ℝ) * η ^ k) ^
    ∑ j ∈ range r, (k + 1) ^ j) from funext (bound_eq m k η)]
  simpa only [mul_zero] using ht

/-- Uniform in the original fault law and in the circuit locations, provided
the number of top-level rectangles is fixed. It is not a statement about
the quantum behavior of good paths. -/
theorem eventually_badMass_le {m k v : Nat} {η ε : ℝ} (hη : 0 ≤ η)
    (hsmall : (m.choose (k + 1) : ℝ) * η ^ k < 1) (hε : 0 < ε) :
    ∃ r₀ : Nat, ∀ r ≥ r₀, ∀ {L : Type} [Fintype L] [DecidableEq L]
      (loc : Fin v → Address m r ↪ L) {w : Finset L → ℝ}
      (_h : IsLocalStochastic w (fun _ => η)),
      eventMass w (fun φ => ∃ j,
        Labels.bad k (Address.faultLabels (loc j) φ) = true) ≤ ε := by
  have ht := (bound_tendsto_zero hη hsmall).const_mul (v : ℝ)
  rw [mul_zero] at ht
  have he := (tendsto_order.mp ht).2 ε hε
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp he
  refine ⟨r₀, ?_⟩
  intro r hr L _ _ loc w h
  have hb := badMass_of_stochastic (k := k) loc h
  rw [Fintype.card_fin] at hb
  exact hb.trans (hr₀ r hr).le

end FTQCLean.AharonovBenOr
