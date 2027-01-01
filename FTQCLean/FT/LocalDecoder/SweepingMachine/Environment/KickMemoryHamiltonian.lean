/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.KickMemoryScale
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.KickPeriods

/-!
# The memory with coherent kicks, for noise given by Hamiltonians

`field_kick_memory_scaled` with the noise of every round given by the Hamiltonians of a
`KickRound`: in every period, first the terms at the forced slots (`|φ| > η`), of any strength,
then the terms at the other slots, of norm at most `q`.

* `field_kick_memory_hamiltonian`: **the memory with coherent kicks of a long-range correlated
  Gaussian field, with Hamiltonian noise periods**.
-/

open Finset Matrix MeasureTheory PeriodHamiltonian

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

open ScaleWeights in
/-- **The memory with coherent kicks of a long-range correlated Gaussian field, with Hamiltonian
noise periods.** For every `L ≥ 5000 · 128^19` there is one machine such that the following holds
for every number `T` of rounds and every field of `gaussian_memory` with any `δ > 0`. For every
value `x` of the field, every period of every round evolves first with the terms at the forced slots
(`|φ| > η`), of any strength, and then with the terms at the other slots, of norm at most `q`, each
together with a Hamiltonian of a common environment (`KickRound`). The field kicks `exp(-i φ Z)` are
such terms. If the entries of the state are measurable in `x`, then under the conditions of
`field_kick_memory` on the constants the state averaged over the field has trace distance at most
`(#locations + 18 (T + 1) L²) exp(-(A / (2 β^19)) (L / (5000 · 128^20))^κ)`, `κ = log₁₂₈ β`, to
the encoded state.

The model choices: the forced terms of a period act before the others (a Trotter-type split, exact
when they commute); the commutator of a quantum bath is represented by the terms of the periods,
not derived; the field statistics are assumed. -/
theorem field_kick_memory_hamiltonian {L : ℕ} [NeZero L] (hL : 5000 * 128 ^ 19 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T J : ℕ) (K : ScaleWeights L T J) {lam lam₀ δ θ R η A β τ q : ℝ},
        θ ^ 2 = (128 : ℝ) ^ (-δ) → 0 < θ → θ < 1 → 0 ≤ lam → lam ≤ lam₀ → 0 ≤ R →
        lam₀ * R / (1 - θ) ≤ η → 0 ≤ A → 1 < β → β ^ 20 ≤ 2 → β * θ ^ 2 ≤ 1 →
        2 * (A + 92 + 42 / (β - 1)) ≤ R ^ 2 → 0 < τ → τ ≤ 1 → 0 ≤ q →
        (1 + q) ^ (boxRatio ^ 3) - 1 ≤ Real.exp (-A) →
        4 * 2 ^ 308 * boxConst τ ≤ Real.exp (A / 2) →
        ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E]
          (H : (x : Var L T J → ℝ) → (t : Fin T) → KickRound L E q (K.forcedSlots lam δ η x t)),
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace,
        star ψ ⬝ᵥ ψ = 1 → ∀ e : E → ℂ, star e ⬝ᵥ e = 1 →
        (∀ i j, AEStronglyMeasurable (fun x => periodState M ℓ (fun t => (H x t).U)
          (fun t => (H x t).D) ψ e i j) (fieldLaw L T J)) →
        traceDistance (vecMulVec ψ (star ψ)) (meanMatrix (fieldLaw L T J) fun x =>
          periodState M ℓ (fun t => (H x t).U) (fun t => (H x t).D) ψ e) ≤
          (Fintype.card (Fin T × Slot L) + 18 * ((T + 1) * (L : ℝ) ^ 2)) *
            Real.exp (-(A / (2 * β ^ 19)) *
              ((L : ℝ) / (5000 * 128 ^ 20)) ^ Real.logb 128 β) := by
  obtain ⟨B, hB, M, ℓ, hc, hℓ, h⟩ := field_kick_memory_scaled hL
  refine ⟨B, hB, M, ℓ, hc, hℓ, fun T J K lam lam₀ δ θ R η A β τ q hθ hθ0 hθ1 hlam hlam₀ hR0 hη
    hA hβ hβ20 hθβ hR hτ0 hτ1 hq hqA hC E _ _ _ H ψ hψ hψ1 e he hmeas => ?_⟩
  choose N hN using fun x t => (H x t).exists_forcedPeriodNoise
  have key : ∀ x, periodState M ℓ (fun t => (H x t).U) (fun t => (H x t).D) ψ e =
      periodState M ℓ (fun t => (N x t).U) (fun t => (N x t).D) ψ e := fun x => by
    have hU : (fun t => (H x t).U) = fun t => (N x t).U := funext fun t => (hN x t).1.symm
    have hD : (fun t => (H x t).D) = fun t => (N x t).D := funext fun t => (hN x t).2.symm
    rw [hU, hD]
  simp only [key] at hmeas ⊢
  exact h T J K hθ hθ0 hθ1 hlam hlam₀ hR0 hη hA hβ hβ20 hθβ hR hτ0 hτ1 hq hqA hC E N ψ hψ hψ1 e
    he hmeas

end LocalDecoder.Sweep.Circuit
