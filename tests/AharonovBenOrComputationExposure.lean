/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Synthesis

/-!
# Measured thresholds at the two-spread bound
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Seam PhysicalClock Target Entrance

variable {W : SetUp Q}

-- Cancellation at the complete marked set alone does not give
-- cancellation of the alternating sum over its smaller sets.
example :
    let T := fun i : Bool => if i then (0 : ℤ) else 1
    let U := fun _ : Bool => (0 : ℤ)
    T true = U true ∧ T true - T false ≠ U true - U false := by decide

example (m w v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    2 * amount m w (depth 1 v (precision ε)) v ≤ ε / 2 :=
  amount_at_depth m w v hε

-- The two boundary estimates cover all observations of a single run.
example (h : Definition20 (alphabet W) W S 4 2) (D : Control (alphabet W).clocked)
    (hf : W.letters.Finite) (hd : D.Acts h.code W.blank)
    [Fintype I] [Nonempty A] [Nonempty B]
    (y : Net (alphabet W).clocked I A B) (hn : y.Numbered) (ht : y.Timed)
    {ε : ℝ} (hε : 0 < ε) :
    let _ := h.sites
    ∃ (Y : InputCompiler W S 1) (μ : ℝ), 0 < μ ∧
      (Y.issue Nat.one_pos y hn ht ε).Output y μ ε := by
  let _ := h.sites
  obtain ⟨Y, μ, hp, _, hy⟩ := h.paired_compiler hf (by decide) D hd
  exact ⟨Y, μ, hp, hy I A B y hn ht ε hε⟩

#check Seam.joint_rows
#check Seam.signed_distance
#check Definition20.theorem12_13_spread
#check Definition20.theorem14_spread

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
