/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.Certificates
import FTQCLean.ForMathlib.Probability.UnionBound
import Mathlib.Basic.Real.Basic

/-!
# Bad-rectangle mass under local stochastic faults

Aharonov–Ben-Or Lemma 10 bounds non-sparse rectangles under probabilistic
noise. This version counts the same certificates directly. The joint
occurrence bound is imposed on physical leaf supports, so independent
children are sufficient but not necessary.
-/

open Finset
open scoped BigOperators

namespace FTQCLean.AharonovBenOr

variable {Ω : Type} [Fintype Ω]

/-- Event mass under a finite law of fault histories. The bounds also
apply to subnormalized laws. -/
noncomputable def eventMass (w : Ω → ℝ) (P : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω with P ω, w ω

theorem eventMass_union_le {ι : Type} [Fintype ι] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (P : ι → Ω → Prop) :
    eventMass w (fun ω => ∃ i, P i ω) ≤ ∑ i, eventMass w (P i) := by
  classical
  simpa [eventMass] using (Finset.sum_filter_exists_le (M := ℝ) univ P w hw)

/-- The probability that every leaf in a specified support is faulty
is at most `η` to the number of specified leaves. Both the noise law
and the certification retain the same physical labels. -/
def HasLocalBound {m r : Nat} (w : Ω → ℝ) (fault : Ω → Labels m r) (η : ℝ) : Prop :=
  ∀ s : Labels m r, eventMass w (fun ω => Labels.Contained s (fault ω)) ≤ η ^ Labels.weight s

theorem badMass_le {m k r : Nat} {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {fault : Ω → Labels m r} {η : ℝ} (hloc : HasLocalBound w fault η) :
    eventMass w (fun ω => Labels.bad k (fault ω) = true) ≤
      Fintype.card (Certificate m k r) * η ^ ((k + 1) ^ r) := by
  classical
  simp_rw [Certificate.bad_iff_exists_contained]
  calc
    _ ≤ ∑ c : Certificate m k r, eventMass w
        (fun ω => Labels.Contained c.mask (fault ω)) := eventMass_union_le hw _
    _ ≤ ∑ _c : Certificate m k r, η ^ ((k + 1) ^ r) := by
      apply Finset.sum_le_sum
      intro c _
      simpa only [c.mask_weight] using hloc c.mask
    _ = _ := by simp

/-- The numerical upper bound satisfies the precise recursion of Lemma 10. -/
noncomputable def bound (m k : Nat) (η : ℝ) (r : Nat) : ℝ :=
  Fintype.card (Certificate m k r) * η ^ ((k + 1) ^ r)

@[simp] theorem bound_zero (m k : Nat) (η : ℝ) : bound m k η 0 = η := by
  simp [bound, Certificate.card_zero]

theorem bound_succ (m k : Nat) (η : ℝ) (r : Nat) :
    bound m k η (r + 1) = m.choose (k + 1) * (bound m k η r) ^ (k + 1) := by
  rw [bound, Certificate.card_succ, Nat.cast_mul, Nat.cast_pow, Nat.pow_succ, pow_mul,
    bound, mul_pow, mul_assoc]

/-- Every bad circuit history is bad at some root rectangle; the same
union bound applies even when root rectangles are correlated. -/
theorem circuitBadMass_le {ι : Type} [Fintype ι] {m k r : Nat}
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {fault : ι → Ω → Labels m r} {η : ℝ}
    (hloc : ∀ i, HasLocalBound w (fault i) η) :
    eventMass w (fun ω => ∃ i, Labels.bad k (fault i ω) = true) ≤
      Fintype.card ι * bound m k η r := by
  classical
  calc
    _ ≤ ∑ i : ι, eventMass w (fun ω => Labels.bad k (fault i ω) = true) :=
      eventMass_union_le hw _
    _ ≤ ∑ _i : ι, bound m k η r := Finset.sum_le_sum (fun i _ => badMass_le hw (hloc i))
    _ = _ := by simp

end FTQCLean.AharonovBenOr
