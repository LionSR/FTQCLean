/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Rows
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Precision
import FTQCLean.FT.AharonovBenOr.Computation.Input.IssuedInput

/-!
# Unconditional execution bounds from the installed physical book
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

open Target Entrance

variable {h : Definition20 (alphabet W) W S q ℓ} {Y : InputCompiler W S 1}
    [Fintype J] [Nonempty A] [Nonempty B] [Nonempty S]

theorem Valid.issued (hv : Valid Y h w) (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)
    (u : Net (alphabet W).clocked J A B) (hn : u.Numbered) (ht : u.Timed)
    {ε : ℝ} (hε : 0 < ε) :
    (Y.issue Nat.one_pos u hn ht ε).Output u (strength Y.slots w) ε := by
  classical
  let _ := h.universal.alphabet_size
  let r := PhysicalClock.depth 1 (volume u) (precision ε)
  have ho := Y.expense Nat.one_pos u hn ht ε
  obtain ⟨t, s, h₁, h₂⟩ := hv.pair hl hq u hn ht r
  have hm := amount_at_depth Y.slots w (volume u) hε
  intro x O _ _ f
  constructor
  · intro Ω _ law hp d
    obtain ⟨hd, he⟩ := joint_rows h₁ h₂ hn ho.timed x f Ω law hp d
    exact ⟨hd, he.trans hm⟩
  intro η hη h' d hd
  obtain ⟨hp, he⟩ := signed_rows h.range h₁ h₂ hn ho.timed ho.once x f η hη h' d hd
  exact ⟨hp, he.trans hm⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
