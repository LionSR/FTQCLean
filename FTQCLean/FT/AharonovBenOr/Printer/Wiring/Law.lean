/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Unique
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ReplayLedger

/-!
# Relabelling a local stochastic law with arbitrary side records
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {Ω O : Type} [Fintype Ω]
variable [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]

open PhysicalClock

def pullLaw (e : J ≃ I) (p : FaultRecordLaw I Ω) : FaultRecordLaw J Ω where
  rates j := p.rates (e j)
  joint F := p.joint (e.finsetCongr F)
  joint_nonneg _ := p.joint_nonneg _
  stochastic := by
    refine ⟨fun _ => p.stochastic.nonneg _, ?_, ?_⟩
    · exact (Fintype.sum_equiv e.finsetCongr _ (fun F => ∑ o, p.joint F o)
        (fun _ => rfl)).trans p.stochastic.sum_eq_one
    intro S
    have h := p.stochastic.sum_superset_le (e.finsetCongr S)
    rw [Equiv.finsetCongr_apply, Finset.prod_map] at h
    refine le_trans (le_of_eq ?_) h
    rw [sum_filter, sum_filter]
    refine Fintype.sum_equiv e.finsetCongr _ _ fun F => ?_
    simp only [Equiv.finsetCongr_apply, Finset.map_subset_map]

theorem pullLaw_mix (e : J ≃ I) (p : FaultRecordLaw I Ω)
    (l : Finset J × Ω → O → ℝ) (r : Finset I × Ω → O → ℝ)
    (h : ∀ F o, l (F, o) = r (e.finsetCongr F, o)) :
    mix (pullLaw e p) l = mix p r := by
  funext x
  apply Fintype.sum_equiv (Equiv.prodCongr e.finsetCongr (Equiv.refl Ω))
  rintro ⟨F, o⟩
  rw [h]
  rfl

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
