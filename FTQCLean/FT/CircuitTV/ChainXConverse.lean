/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.ChainConverse
import FTQCLean.FT.CircuitTV.ConverseH
import FTQCLean.FT.CircuitTV.ChainXBorn

/-!
# The two-sided threshold bound for `X`-type lattice surgery

The `X`-type chain surgery (the Hadamard dual of `FT/CircuitTV/Chain.lean`) satisfies the
two-sided bound of `FT/CircuitTV/ChainConverse.lean`, with the logical `|+⟩` input in place of the
logical `|0⟩` input. The case `k = 0` is the `X`-basis surface-code memory.

## Main results

* `TVChain.chainXR_born_two_sided`: **the two-sided threshold bound for `X`-type chain surgery**.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open FTQCLean.Semantics

namespace TVChain

/-- The detector error model of the dual chain with the standard windows. -/
noncomputable abbrev chDemH (d k : ℕ) :=
  dem (circHT (chS d k)) (detectorsHTM (chS d k) (chE d k) (chW d k)) (faultModelHT (chS d k))

/-- **The two-sided threshold bound for `X`-type chain lattice surgery.** For the `X`-type chain
surgery of `k + 1` distance-`d` patches with minimum-weight decoding there is a reference
syndrome `d₀` such that:
* on every input `ψ` of the patches, the decoded law is the Born law of `X_j ⊗ X_{j+1}` and
  `X_j` up to `|faults| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`, for every local stochastic
  noise of strength `p` below threshold;
* on the logical `|+⟩` input, for every local stochastic noise `w`, the decoded law is at least
  `∑ w(idle faults on Y)` away from the Born law, the sum over the subsets `Y` of the first
  column of the first patch with `2 |column \ Y| < d`. -/
theorem chainXR_born_two_sided (d k : ℕ) (hd : 1 ≤ d) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
        ψ ∈ (patchHCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
            (rectSched (chainR d k) d).nZ 4 (3 * d)) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circHT (chS d k))
            (detectorsHTM (chS d k) (chE d k) (chW d k))
              (faultModelHT (chS d k)) (chDemH d k).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) w)
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 (3 * d)) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
          (rectSched (chainR d k) d).nZ 4 (3 * d)) → ℝ}
        {q : Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
          (rectSched (chainR d k) d).nZ 4 (3 * d) → ℝ},
        IsLocalStochastic w q →
        ∑ Y ∈ (patchCol d k).powerset with 2 * (patchCol d k \ Y).card < d,
            w (idleSet (chS d k) Y) ≤
          statDist (mixedDecodedOutLaw (circHT (chS d k))
            (detectorsHTM (chS d k) (chE d k) (chW d k))
              (faultModelHT (chS d k)) (chDemH d k).minWeightDecoder d₀
              (vecMulVec (plusInput (rectSched (chainR d k) d) (3 * d))
                (star (plusInput (rectSched (chainR d k) d) (3 * d)))) w)
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) (plusInput (rectSched (chainR d k) d) (3 * d)))) := by
  have hM := windows_ghz d k
  have hW := chainW_detCond_bot hd hM
  obtain ⟨d₀, hup, hlow⟩ := tvRH_born_two_sided (patchZ d k) (patchZ_le_dual_bot d k) cut_isSub
    (chE d k) cut_constAt detCond_patchZ _ (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le
    card_sZ_le hd (distGE_chS hd k) (DistProblem.isMinWeight_minWeightDecoder _)
  rw [dataZ_dReg_chainW hd hM] at hup hlow
  exact ⟨d₀, hup, hlow (patchCol_mem_dual d k) (chainW_dotProduct_patchCol hd hM)⟩

end TVChain
