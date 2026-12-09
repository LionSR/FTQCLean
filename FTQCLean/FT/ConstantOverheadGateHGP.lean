/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadChainRun
import FTQCLean.FT.ConstantOverheadMemoryStages

/-!
# Local stochastic laws under a probability kernel

The composition of memory and teleported-gate stages on quantum expander codes under one noise
law (Gottesman, `arXiv:1310.2984v3`, Sections 5 to 7; Fawzi–Grospellier–Leverrier,
`arXiv:1808.03821`, §4 and the proof of Theorem 1) draws extra random variables, such as the
adversary's choices at faulty locations or the ideal records of the ancilla towers, from a
conditional law given the fault path. A random set that depends only on the fault path keeps its
local stochastic law on the enlarged sample space (`SmallSetFlip.IsLocalStochasticSet.kernel`).
The run of the chain on both sectors of `hgp H₁ H₂` under one noise law is
`CSSCode.hgp_sympGateChain_outcome_tv_le_of_jointNoise` (`FT/ConstantOverheadJointNoise.lean`).

## Main statements

* `SmallSetFlip.IsLocalStochasticSet.kernel`: a random set of the first coordinate under a law
  followed by a conditional law.
-/

open Finset Matrix

namespace CSSCode

open SmallSetFlip

variable {Ξ : Type*} [Fintype Ξ]

/-- A random set read off the first coordinate of `α × Ξ`, under a law `Wm a · ν a ξ` (a law of
`a` followed by a conditional law of `ξ`), has the local stochastic law of the random set under
`Wm`. -/
theorem _root_.SmallSetFlip.IsLocalStochasticSet.kernel {α β : Type*} [Fintype α]
    [DecidableEq β] {Wm : α → ℝ} {ν : α → Ξ → ℝ} (hν1 : ∀ a, ∑ ξ, ν a ξ = 1)
    {X : α → Finset β} {p : ℝ} (hX : IsLocalStochasticSet Wm X p) :
    IsLocalStochasticSet (fun ω : α × Ξ ↦ Wm ω.1 * ν ω.1 ω.2) (fun ω ↦ X ω.1) p := by
  intro A
  have h : ∑ ω : α × Ξ with A ⊆ X ω.1, Wm ω.1 * ν ω.1 ω.2 = ∑ a with A ⊆ X a, Wm a := by
    rw [sum_filter, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · dsimp only
      rw [← mul_sum, hν1, mul_one]
    · simp
  rw [h]
  exact hX A

end CSSCode
