/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.RoundCost

/-!
# The parity law under unconditional local-stochastic noise

Only the physical tape is subject to the support bound. All
measurement records at a good tape give the right parity whenever
their squared norm is nonzero. Each bad tape is charged once,
regardless of its number of positive-weight continuations.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Short

variable {r : ℕ} (hr : r ≤ T) {w : ℕ} (D : Decision m T w)

def Recognizes : Prop :=
  ∀ (f : Ledger m T) (b : F2) (o : Reports m T), ¬ risk hr f → born f b o ≠ 0 → D.answer o b = 1

theorem rule_recognizes : Recognizes hr (rule hr m) := by
  intro f b o ok h
  simp only [rule, deterministic, right hr ok h, ↓reduceIte]

variable (faithful : Recognizes hr D)

include faithful in
theorem identifies (f : Ledger m T) (ok : ¬ risk hr f) (b : F2) :
    (∑ o, born f b o * D.answer o b) = 1 := by
  refine Eq.trans (sum_congr rfl fun o _ => ?_) (born_prob f b).sum_eq_one
  by_cases h : born f b o = 0
  · simp only [h, zero_mul]
  rw [faithful f b o ok h, mul_one]

variable {Ω : Type} [Fintype Ω] {p : ℝ}
    (path : Ω → Support m T) (labels : Ω → Location m T → Stamp)

include faithful in
theorem reliable_for (μ : Ω → ℝ) (valid : IsProbDist μ)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p)) (hp : 0 ≤ p)
    (hsmall : p ≤ rate) (b : F2) :
    1 - cost m r target ≤
    ∑ ω, μ ω * ∑ o, born (Merged.draw path labels ω) b o * D.answer o b := by
  classical
  have h := tail hr path labels μ valid.nonneg noise hp positive.le target_le hsmall small
  rw [sum_filter] at h
  refine (sub_le_sub_left h 1).trans ?_
  rw [← valid.sum_eq_one, ← sum_sub_distrib]
  refine sum_le_sum fun ω _ => ?_
  by_cases bad : risk hr (Merged.draw path labels ω)
  · rw [ite_eq_left bad, sub_self]
    exact mul_nonneg (valid.nonneg ω) (sum_nonneg fun o _ =>
      mul_nonneg (mass_nonneg _) ((D.prob o).nonneg _))
  rw [ite_eq_right bad, sub_zero, identifies hr D faithful _ bad, mul_one]

theorem reliable (μ : Ω → ℝ) (valid : IsProbDist μ)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p)) (hp : 0 ≤ p)
    (hsmall : p ≤ rate) (b : F2) :
    1 - cost m r target ≤
    ∑ ω, μ ω * ∑ o, born (Merged.draw path labels ω) b o * (rule hr m).answer o b :=
  reliable_for hr _ (rule_recognizes hr) path labels μ valid noise hp hsmall b

end Short

end LatticeSurgery.Seam.Parallel.Merged.Deadline
