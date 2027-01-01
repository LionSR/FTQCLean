/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.Supports
import FTQCLean.Stabilizer.CheckCost.Priority.JointSupports
import FTQCLean.ForMathlib.Coding.SupportBall

/-!
# The common graph behind single and double fault converses

Once the empty support is safe, all surviving singleton supports
and the surviving pairs on those sites admit one common recovery.
This step is independent of the noise model.
-/

open Finset

namespace StabCode.Memory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}
  {P : Finset ι → Prop} [DecidablePred P]

theorem ObstructionCover.good_pairs (h : ObstructionCover S P) (h₀ : ¬P ∅) :
    let B := univ.filter fun i => P {i}
    let A := (Bᶜ.powersetCard 2).filter fun U => ¬P U
    S.CorrectsFamily (Bᶜ.supportBall 1 ∪ A) := by
  let B := univ.filter fun i => P {i}
  let A := (Bᶜ.powersetCard 2).filter fun U => ¬P U
  have hh (U) (hU : U ∈ Bᶜ.supportBall 1 ∪ A) : ¬P U := by
    rcases mem_union.mp hU with hU | hU
    · obtain ⟨hi, ht⟩ := mem_supportBall.mp hU
      rcases eq_or_lt_of_le ht with hx | hx
      · obtain ⟨i, rfl⟩ := card_eq_one.mp hx
        exact fun hh => mem_compl.mp (hi (mem_singleton_self _))
          (mem_filter.mpr ⟨mem_univ _, hh⟩)
      rwa [card_eq_zero.mp (show #U = 0 by omega)]
    exact (mem_filter.mp hU).2
  exact fun U hU V hV => h U V (hh U hU) (hh V hV)

end StabCode.Memory
