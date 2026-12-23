/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.EncodedInput

/-!
# Quantum input, physical readout and internal preparations
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open PhysicalClock Target Entrance

variable {W : SetUp Q}

-- Knowing every diagonal report need not determine the channel.
-- A phase flip preserves every diagonal but changes a coherence.
example :
    let Z := Matrix.diagonal (fun b : Bool => if b then (-1 : ℂ) else 1)
    (∀ M : Matrix Bool Bool ℂ, ∀ b, (Z * M * Zᴴ) b b = M b b) ∧
    ∃ M : Matrix Bool Bool ℂ, Z * M * Zᴴ ≠ M := by
  intro Z
  constructor
  · intro M b
    cases b <;> simp [Z]
  refine ⟨Matrix.of fun _ _ => 1, fun h => ?_⟩
  have hh := congrArg (fun M => M false true) h
  norm_num [Z] at hh

-- In particular, we can run this theorem without a control or
-- initial-state hypothesis and with spread greater than one.
example (h : Definition20 (alphabet W) W S 6 3) (hf : W.letters.Finite)
    [Nonempty B] (u : Net (alphabet W).clocked I start B) (ht : u.Timed)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (μ : ℝ) (C : Budget) (z : Execution W S B), 0 < μ ∧ z.Simulates u C μ ε := by
  obtain ⟨μ, C, hp, _, hy⟩ := h.theorem12_13_closed hf (by decide)
  obtain ⟨z, _, hs⟩ := hy I B u ht ε hε
  exact ⟨μ, C, z, hp, hs⟩

example (h : Definition20 (alphabet W) W S 2 1) (hf : W.letters.Finite) :
    let _ := h.sites
    ∃ (Y : NativeCompiler W S 1) (w : ℕ), Seam.Certified Y h w :=
  Seam.certified h hf (by decide)

#check Seam.Trimmed.logical
#check Seam.Logical.mass
#check Seam.AlignedTests.stochastic
#check Seam.AlignedTests.local_bound
#check Definition20.theorem12_13_encoded
#check Definition20.theorem12_13_closed

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
