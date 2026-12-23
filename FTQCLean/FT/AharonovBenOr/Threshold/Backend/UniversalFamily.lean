/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Subalphabet
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.Backend

/-!
# Actual alphabet membership for same-family simulations

A gate family can contain other instructions besides the universal
letters and the three lab operations. The source and every occupied
target location will use that same family.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Alphabet

def UniversalFamily (H : Alphabet Q) :=
  ∃ T : Target.SetUp Q, T.Valid ∧ H.Contains (Target.alphabet T)

theorem universal_target {T : Target.SetUp Q} (h : T.Valid) :
    (Target.alphabet T).UniversalFamily := ⟨T, h, contains_self _⟩

theorem UniversalFamily.dimension (h : H.UniversalFamily) : Nontrivial Q := by
  obtain ⟨_, hT, _⟩ := h
  exact hT.alphabet_size

end Alphabet

theorem JointBackend.exists_of_family (hh : H.UniversalFamily) (hk : G.Bounded b) (m : ℕ) :
    Nonempty (JointBackend G H m) := by
  obtain ⟨T, h, hc⟩ := hh
  let : Nonempty Q := ⟨T.blank⟩
  have hp := jointLimit_pos m
  have hn := jointLimit_le m
  obtain ⟨_, _, _, L, hc, ⟨ha⟩⟩ := Calibrate.install (hc.complete (Target.complete T h)) hk
    (by positivity : 0 < jointLimit m / 4) (by linarith)
  exact ⟨T.blank, _, _, _, L, hc, ha⟩

end

end FTQCLean.AharonovBenOr.LevelReduction
