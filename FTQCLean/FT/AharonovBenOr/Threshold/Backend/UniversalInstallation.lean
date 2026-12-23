/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.UniversalFamily

/-!
# Installing mixed-arity hardware after bounded synthesis

The complete library need not have one primitive for each letter
of a common-arity generating set. The native instructions may
instead realize each such letter by a finite timed circuit.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

theorem Alphabet.UniversalFamily.complete (h : H.UniversalFamily) : Script.Complete H := by
  obtain ⟨T, ht, hc⟩ := h
  exact hc.complete (Target.complete T ht)

theorem JointBackend.exists_of_complete (hp : Nonempty Q) (hh : Script.Complete H)
    (hk : G.Bounded b) (m : ℕ) : Nonempty (JointBackend G H m) := by
  have ha := jointLimit_pos m
  have hn := jointLimit_le m
  obtain ⟨_, _, _, L, hc, ⟨hv⟩⟩ :=
    Calibrate.install hh hk (by positivity : 0 < jointLimit m / 4) (by linarith)
  exact ⟨Classical.arbitrary Q, _, _, _, L, hc, hv⟩

end

end FTQCLean.AharonovBenOr.LevelReduction
