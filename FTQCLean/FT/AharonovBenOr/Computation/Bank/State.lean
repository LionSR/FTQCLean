/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Registers

/-!
# Reading the default candidate gives the exact input state
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Stored

variable (G : Alphabet Q) (x : Q) [Nonempty A] (b : Wire A Q)

theorem selected_entry {M : Act Q (grid Q A) start}
    (hm : M ∈ (Selector.selected x b (prepare G x A)).path (fun _ => false))
    {c : Wire (grid Q A) Q} {y : Wire start Q} (he : M c y ≠ 0) (i : A) :
    c (x, i) = b i := by
  obtain ⟨N, hn, rfl⟩ := hm
  have hh : N (move Q (choice x b) c) y ≠ 0 := he
  have ha := prepare_path G x A hn hh i (b i)
  have hc : (choice x b).symm (b i, i) = (x, i) :=
    (choice x b).symm_apply_eq.mpr (choice_default x b i).symm
  change c ((choice x b).symm (b i, i)) = b i at ha
  rwa [hc] at ha

theorem read_state :
    (chosenRun (prepare G x A) x b (measure G x A)).ideal.map 1 = Entrance.density b := by
  apply pure_output
  intro M hm c y he
  obtain ⟨_, ⟨N, hn, L, hl, rfl⟩, hh⟩ := entry_span hm he
  rw [Matrix.mul_apply] at hh
  obtain ⟨w, _, hw⟩ := exists_ne_zero_of_sum_ne_zero hh
  funext i
  exact (measure_path G x A hn (left_ne_zero_of_mul hw) i).trans
    (selected_entry G x b hl (right_ne_zero_of_mul hw) i)

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
