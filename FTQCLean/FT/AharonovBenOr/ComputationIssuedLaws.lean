/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ComputationExecutionCost

/-!
# Both experiments on one fixed execution
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock

variable {W : SetUp Q} {ε : ℝ}

namespace NativeCompiler

variable (D : NativeCompiler W S k)

open Release

variable [Nonempty S] [Nonempty B] [Fintype J]
    (h : Definition20 (alphabet W) W S q 1) (hc : D.Compatible h)
    (hk : 0 < k) (hq : 2 * k ≤ q)
    (u : Net (alphabet W).clocked J start B) (hn : u.Numbered) (ht : u.Timed)

variable [Fintype O] [DecidableEq O] (f : Wire B Q → O)

include h hc hq in
theorem issued_law (hε : 0 < ε) :
    let z := D.issue hk u hn ht ε
    z.rows.Accurate z.blank (f ∘ z.vote) (u.expected f) D.rate (ε / 2) := by
  classical
  let _ := h.universal.alphabet_size
  let ho := D.expense hk u hn ht ε
  have hw := h.corrects.timed_law h.range (by omega : k + 1 ≤ q)
    hc.localRule hc.readerRule hc.alignment hk u (source_completed _) hn ho.timed
    (fun _ => W.blank) f (precision_pos hε) rfl
  intro z Ω _ law hl d
  obtain ⟨hp, he⟩ := hw Ω law (fun i => (hl i).trans (min_le_left _ _)) d
  exact ⟨hp, he.trans (by unfold precision; linarith [min_le_left ε (1 : ℝ)])⟩

include h hc hq in
theorem issued_local (hε : 0 < ε) :
    let z := D.issue hk u hn ht ε
    z.rows.net.LocalOutput z.blank (f ∘ z.vote) (u.expected f) D.rate (ε / 2) := by
  classical
  let _ := h.universal.alphabet_size
  let ho := D.expense hk u hn ht ε
  have hs := h.corrects.coherent h.range (by omega : k + 1 ≤ q)
    hc.localRule hc.readerRule D.schedule D.goodPeriod D.goodWidth D.goodSlots hk
    u (source_completed _) hn ht f (by positivity : 0 < min ε 1 / 2)
  dsimp only at hs
  rw [signed_level] at hs
  have hw := coherent_on_rows ho.timed (fun _ => W.blank) hs.2.2.2
  intro z η hη hr d hd
  obtain ⟨hp, he⟩ := hw η hη (lt_of_lt_of_le hr (min_le_right _ _)) d hd
  exact ⟨hp, he.trans (by linarith [min_le_left ε (1 : ℝ)])⟩

end NativeCompiler

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
