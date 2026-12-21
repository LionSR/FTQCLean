/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ComputationInputIssue

/-!
# Both noise bounds for the same repeated-input execution
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

namespace InputCompiler

variable (Y : InputCompiler W S k)
    [Nonempty S] [Nonempty A] [Nonempty B] [Fintype I]
    (hk : 0 < k) (y : Net (alphabet W).clocked I A B) (hn : y.Numbered) (ht : y.Timed)
    (h : Definition20 (alphabet W) W S q 1) (hc : Y.Verified h)
    (hq : 2 * k ≤ q)

include h hc hq in
theorem issued_output (hε : 0 < ε) :
    (Y.issue hk y hn ht ε).Output y Y.rate ε := by
  classical
  let _ := h.universal.alphabet_size
  let ho := Y.expense hk y hn ht ε
  intro x O _ _ f
  constructor
  · have hw := h.corrects.input_law h.range (by omega : k + 1 ≤ q)
      hc.localRule hc.loads hc.readerRule hc.alignment hk y (source_completed _)
      hn ho.timed x f (precision_pos hε) rfl
    intro Ω _ law hl d
    obtain ⟨hp, he⟩ := hw Ω law (fun i => (hl i).trans (min_le_left _ _)) d
    exact ⟨hp, he.trans (by unfold precision; linarith [min_le_left ε (1 : ℝ)])⟩
  have hs := h.corrects.input_coherent h.range (by omega : k + 1 ≤ q)
    hc.localRule hc.loads hc.readerRule hc.alignment Y.schedule Y.goodPeriod Y.goodWidth
    Y.goodSlots hk y (source_completed _) hn ht x f (by positivity : 0 < min ε 1 / 2)
  dsimp only at hs
  rw [signed_level] at hs
  have hw := input_on_rows ho.timed x hs.2.2.2
  intro η hη hr d hd
  obtain ⟨hp, he⟩ := hw η hη (lt_of_lt_of_le hr (min_le_right _ _)) d hd
  exact ⟨hp, he.trans (by linarith [min_le_left ε (1 : ℝ)])⟩

end InputCompiler

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
