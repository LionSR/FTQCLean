/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Records

/-!
# Adaptive surface-code threshold with physical stabilizer preparations

`Prepared.uniform_threshold` starts from encoded data alone. It
constructs the work patch, all replacements, the candidate startup,
standby companions, fallback, and every Bell input including both
growth shapes. Physical preparations start from product qubits and
use repeated X and Z extraction with open terminal boundaries. A
folded layer of S, S-dagger and CZ prepares the Y resource.

One local-stochastic set covers preparation, the register and all
factories. A location can mark both output wires. The controller sees
decoded outcomes and normalized physical packets, never a terminal
syndrome oracle. The proof propagates an unknown physical Pauli,
including through T and merged surgery. `Corner.experiment` makes the
initial work patch and joint register genuinely off-code while the
adaptive law is exactly correct.

The source includes H, T, CNOT, measurement with reset, classical
branching and early termination. The clock counts protected ticks,
with supplies available at use. The size bound includes their physical
occurrences. There is no global synchronization at the finer elementary
clock or charge for additional waits between those operations.
Classical processing and communication are perfect and instantaneous.
Pairings, permutations and full-history decoding are unrestricted.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

/-- One logarithmic scale works for every adaptive circuit, seed space,
joint physical path law, set of Pauli labels and normalized logical input.
The execution certificate includes the physical preparation average. -/
theorem uniform_threshold :
    0 < rate ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (hn : 0 < n) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let t := 1 + Real.log (N / ε)
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ L * t ∧ (3 : ℝ) ^ r ≤ L * t ∧
        ((Timing.ticks K r + 1 : ℕ) : ℝ) ≤ 1148 * L * t ∧
        (Fintype.card (Location K r n k) : ℝ) ≤
          32 * (1148 * 124 * N * (L * t) ^ 4 + 190023 * ((8 * k : ℕ) : ℝ) * (L * t) ^ 8) +
          11475 * (L * t) ^ 4 *
            (1148 * (L * t) * N + ((8 * k : ℕ) : ℝ) * (21775 * (L * t) ^ 5)) ∧
        ∀ {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
          (P : Logical.Circuit n Y k) (path : Ω → Finset (Location K r n k))
          (L : FaultLabels Ω K r n k),
          (∀ ω : Ω, Scheduled path L hn P ω) ∧
          ∀ (μ : Ω → ℝ) (p : Location K r n k → ℝ),
            (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) p →
            (∀ l, p l ≤ rate) →
            ∀ ψ : Logical.State n, mass ψ = 1 →
              let actual := output path L hn P μ ψ
              IsProbDist actual ∧ IsProbDist (P.law ψ) ∧ statDist actual (P.law ψ) ≤ ε := by
  obtain ⟨L, hL, bound⟩ := parameters
  refine ⟨rate_pos, L, hL, ?_⟩
  intro n k hn ε hε he N t
  obtain ⟨K, r, hd, hr, pay⟩ := bound n k ε hε he
  refine ⟨K, r, hd, hr, ?_, ?_, ?_⟩
  · rw [mul_assoc]
    exact Sweep.Latency.Concurrent.ticks_le hd hr
  · exact volume hd hr (le_max_right 1 (Sweep.steps n k))
  · intro Ω Y _ _ _ P path M
    refine ⟨scheduled path M hn P, ?_⟩
    intro μ p hμ noise hp ψ unit
    obtain ⟨act, ideal, tv⟩ := output_bound path M hn P hμ noise hp unit
    exact ⟨act, ideal, tv.trans pay⟩

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
