/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Report
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Mass
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ReplayLedger

/-!
# Marginalizing the entire physical draw including its side record
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

open SignedClock PhysicalClock
variable {N Ω : Type} [Fintype N] [DecidableEq N] [Fintype Ω] [Fintype O]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {δ ρ : ℝ}

theorem point_le (y : O → ℝ) (hy : IsProbDist y) (o : O) : y o ≤ 1 :=
  (single_le_sum (f := y) (fun i _ => hy.nonneg i) (mem_univ o)).trans_eq hy.sum_eq_one

omit [Fintype I] [DecidableEq J] in
theorem Family.actual [Finite I] (f : Family I J) (good : ∀ i, Charge (f.event i) δ ρ)
    (hδ : 0 ≤ δ) (hr : 0 ≤ ρ) (law : FaultRecordLaw N Ω)
    (owner : N → I) (hb : ∀ i, ∑ j with owner j = i, law.rates j ≤ δ)
    (out : Finset N × Ω → O → ℝ) (hd : ∀ y, IsProbDist (out y))
    (T : Finset J) (o : O)
    (he : ∀ y, ¬ T ⊆ f.flags (y.1.image owner) → out y o = 0) :
    mix law out o ≤ ρ ^ T.card := by
  classical
  let _ := Fintype.ofFinite I
  let p := law.pushLaw (fun F _ => F.image owner) (fun _ => δ) (Draw.push law owner hb)
  have hp := f.parallel good hδ hr zero_le_one (Seam.marginal_bound p (fun _ => le_rfl)) T
  rw [push_sum, mul_one] at hp
  refine le_trans ?_ ((le_abs_self _).trans hp)
  change _ ≤ ∑ S with T ⊆ f.flags S, ∑ o', law.pushJoint (fun F _ => F.image owner) S o'
  rw [← sum_pairs law (fun F => F.image owner) (fun S => T ⊆ f.flags S), sum_filter]
  refine sum_le_sum fun y _ => ?_
  split
  · exact mul_le_of_le_one_right (law.joint_nonneg _ _) (point_le _ (hd y) o)
  rename_i h
  rw [he y h, mul_zero]

omit [Fintype I] in
theorem injective_rate (law : FaultRecordLaw N Ω) (e : N ↪ I)
    (hδ : 0 ≤ δ) (h : ∀ i, law.rates i ≤ δ) (j : I) :
    ∑ i with e i = j, law.rates i ≤ δ := by
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    simpa [sum_filter, e.injective.eq_iff] using h i
  push Not at hj
  simpa [hj] using hδ

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
