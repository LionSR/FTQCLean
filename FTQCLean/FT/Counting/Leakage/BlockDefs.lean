/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Leakage.Geometry

/-!
# A record-only decoder for long-lived Pauli leakage

Definitions for the block bound in `LeakageBlocks`. The noise model is exactly
`LeakageThresholdDefs`. Only the decoder changes. It minimizes the number of
spacetime blocks explaining all the labels, without observing the leak times or
discarding syndrome information. This is a finite search, with no claim about
its running time.
-/

open Finset

namespace Toric.Extraction.Leakage

variable {L T : ℕ}

/-- Group the four wires with one HGP coordinate and `ℓ` consecutive start times.
The last block can contain fewer than `ℓ` start times. -/
abbrev Block (L T ℓ : ℕ) := Site L × Fin ((T + ℓ - 1) / ℓ)

/-- A leak starting in block `b` can affect locations through the penultimate
round of the next block. The last detector of the footprint is therefore still
in that next block. -/
noncomputable def blockFootprint (ℓ : ℕ) (b : Block L T ℓ) :
    Finset (ChargedLocation L T) := by
  classical
  exact univ.filter fun i => b.2.val * ℓ ≤ i.val.1.val ∧
    i.val.1.val + 1 < (b.2.val + 2) * ℓ ∧ AtSite b.1 i.val.2

/-- A single site has 16 ordinary locations per round, two more final idles
in the entire experiment, and four possible leak starts per round. -/
def blockRate (ℓ : ℕ) (p pL : ℝ) : ℝ := (16 * ℓ + 2) * p + 4 * ℓ * pL

/-- Peierls ratio for the graph of overlapping blocks. -/
noncomputable def blockRatio (ℓ : ℕ) (p pL : ℝ) : ℝ :=
  (Real.exp 1 * 74) ^ 2 * (4 * blockRate ℓ p pL)

/-- Peierls ratio for the original minimum-mechanism decoder, counting
coarse witnesses with multiplicities among the actual faults. -/
noncomputable def compressedRatio (ℓ : ℕ) (p pL : ℝ) : ℝ :=
  (Real.exp 1 * 74) ^ 2 * (Real.exp 1 * (2 * blockRate ℓ p pL))

end Toric.Extraction.Leakage
