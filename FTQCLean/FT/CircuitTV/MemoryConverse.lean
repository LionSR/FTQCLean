/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.ChainConverse

/-!
# The two-sided threshold bound for surface-code memory

For the distance-`d` rotated surface-code memory (`3d` rounds) with minimum-weight decoding, one
reference syndrome gives both bounds.
* Upper bound: on every input state, the decoded outcome has the Born law of logical `Z` up to
  the cluster bound of order `(c √p)^d`.
* Lower bound: on the logical `|0⟩` input, the decoded law is, away from the Born law, at least
  the noise weight of the fault paths that put idle `X` faults on more than half of the first
  column (a weight-`d` logical `X`) at the start.

So the decoded error falls exactly as fast as the exclusive noise weight of `⌈d/2⌉` faults allows.

## Main definitions

* `TVChain.memCol`: the first column of data qubits, a logical `X` of weight `d`.

## Main results

* `TVChain.memoryR_born_two_sided`: **the two-sided threshold bound for surface-code memory**.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open FTQCLean.Semantics

namespace TVChain

/-- The first column of data qubits of the single patch: a logical `X` of weight `d`. -/
def memCol (d : ℕ) : Finset (RQ (chainR d 0) d) :=
  univ.filter fun q => q.2.val = 0

theorem memCol_eq (d : ℕ) : memCol d = patchCol d 0 := by
  ext ⟨x, y⟩
  have hx : x.val < 0 * (d + 1) + d := x.isLt
  simp only [memCol, patchCol, mem_filter, mem_univ, true_and]
  omega

/-- The memory schedule: a single patch, `3d` rounds. -/
abbrev memS (d : ℕ) : TSched (RQ (chainR d 0) d) (3 * d) :=
  chainSched d 0 (3 * d) (fun _ => d) (fun _ => 2 * d)

/-- The excluded comparisons of the memory experiment. -/
abbrev memE (d : ℕ) : Finset (Fin (3 * d + 2) × Fin (rectSched (chainR d 0) d).nZ) :=
  chainE d 0 (3 * d) (fun _ => d) (fun _ => 2 * d)

/-- The observable of the memory experiment: the logical `Z` (first row) at the end. -/
noncomputable abbrev memW (d : ℕ) : Fin 0 ⊕ Fin 1 → Fin (circT (memS d)).numMeas → F2 :=
  chainW d 0 (3 * d) (fun _ => d) (fun _ => 2 * d)

/-- **The two-sided threshold bound for surface-code memory.** For the distance-`d` rotated
surface-code memory with minimum-weight decoding there is a reference syndrome `d₀` such that:
* on every input `ψ` of the patch, the decoded law is the Born law of the logical `Z` up to
  `|faults| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`, for every local stochastic noise of
  strength `p` below threshold;
* on the logical `|0⟩` input, for every local stochastic noise `w`, the decoded law is at least
  `∑ w(idle X faults on Y)` away from the Born law, the sum over the subsets `Y` of the first
  column with `2 |column \ Y| < d`. -/
theorem memoryR_born_two_sided (d : ℕ) (hd : 1 ≤ d) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) (3 * d) → F2) → ℂ},
        ψ ∈ (patchCode d 0 (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
            (rectSched (chainR d 0) d).nZ 4 (3 * d)) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circT (memS d)) (detectorsTM (memS d) (memE d) (memW d))
              (faultModelT (memS d)) (memDemTM (memS d) (memE d) (memW d)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) w)
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := 3 * d)
              (chainLog d 0 o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
                (rectSched (chainR d 0) d).nZ 4 (3 * d)) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ {w : Finset (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
          (rectSched (chainR d 0) d).nZ 4 (3 * d)) → ℝ}
        {q : Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
          (rectSched (chainR d 0) d).nZ 4 (3 * d) → ℝ},
        IsLocalStochastic w q →
        ∑ Y ∈ (memCol d).powerset with 2 * (memCol d \ Y).card < d, w (idleSet (memS d) Y) ≤
          statDist (mixedDecodedOutLaw (circT (memS d)) (detectorsTM (memS d) (memE d) (memW d))
              (faultModelT (memS d)) (memDemTM (memS d) (memE d) (memW d)).minWeightDecoder d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))
                (star (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d) (patchZ d 0)
                  (patchZ_le_dual_bot d 0)))) w)
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := 3 * d)
              (chainLog d 0 o)) (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d)
                (patchZ d 0) (patchZ_le_dual_bot d 0)))) := by
  rw [memCol_eq]
  exact chainR_born_two_sided d 0 hd

end TVChain
