/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.BasisInput.Corner

/-!
# Adaptive surface-code threshold from physical product states

For a nonempty instruction budget, every computational basis word
is prepared on the same physical ledger as all work, replacements,
Bell pairs and recursive factories. No patch is supplied encoded.
The unencoded ideal program may use H, T, CNOT, measurement with
reset, feed-forward and early termination. Immediate classical
outputs are included. The whole unconditional distribution is
compared at a positive uniform local-stochastic Pauli fault rate.

The clock remains the protected instruction clock. The result
counts physical occurrences, assumes instantaneous classical
feedback, arbitrary pairing and full-history decoding, and does
not bill additional waits at a finer clock. For arbitrary encoded
pure input states, use the earlier Prepared.uniform_threshold.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Basis

/-- One logarithmic scale works for every adaptive circuit, seed space,
joint physical path law, set of Pauli labels and input bit string.
The execution certificate includes the physical preparation average. -/
theorem uniform_threshold :
    0 < rate ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (ε : ℝ), 0 < ε → ε ≤ 1 →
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
          (L : FaultLabels Ω K r n k) (x : Logical.Bits n),
          (∀ ω : Ω, Scheduled path L x hn hk P ω) ∧
          ∀ (μ : Ω → ℝ) (p : Location K r n k → ℝ),
            (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) p →
            (∀ l, p l ≤ rate) →
            let actual := output path L x hn hk P μ
            let ideal := P.law (Logical.ket x)
            IsProbDist actual ∧ IsProbDist ideal ∧ statDist actual ideal ≤ ε := by
  obtain ⟨L, hL, bound⟩ := parameters
  refine ⟨rate_pos, L, hL, ?_⟩
  intro n k hn hk ε hε he N t
  obtain ⟨K, r, hd, hr, pay⟩ := bound n k ε hε he
  refine ⟨K, r, hd, hr, ?_, ?_, ?_⟩
  · rw [mul_assoc]
    exact Sweep.Latency.Concurrent.ticks_le hd hr
  · exact volume hd hr (le_max_right 1 (Sweep.steps n k))
  · intro Ω Y _ _ _ P path M x
    refine ⟨scheduled path M x hn hk P, ?_⟩
    intro μ p hμ noise hp
    obtain ⟨act, ideal, tv⟩ := output_bound path M x hn hk P hμ noise hp
    exact ⟨act, ideal, tv.trans pay⟩

end Basis

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
