/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Detection

/-!
# Adaptive surface-code threshold on a native layer clock

The compiler starts with a physical preparation for each input bit
and the work patch. Every instruction uses disjoint pairs for both
the active operation and all spectator memory. Recursive production
and growth, waiting, reset supplies and data steps have absolute
times on the same clock. The bound charges one occurrence for a
joint two-qubit gate. Both output Pauli marks may be arbitrary.

The clock allows single-qubit Clifford pulses, product preparations
including bare T, two-qubit gates, one-qubit readout, idles and
discard. Each interaction may use arbitrary pairing. Wire naming
and classical computation, including full-history decoding, have
zero latency. The theorem does not assert geometric routing, a
bounded decoding window or a fault-tolerant classical processor.

The earlier protected-instruction results are imported unchanged.
Prepared.uniform_threshold also allows arbitrary encoded input.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

/-- A single physical rate, plus uniform choices of distance and
factory level for each width, instruction budget and target error.
The resulting law includes every private outcome, even rejects. -/
theorem uniform_threshold :
    0 < rate ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (hk : 0 < k) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let t := 1 + Real.log (N / ε)
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ L * t ∧ (3 : ℝ) ^ r ≤ L * t ∧
        (depth K r k : ℝ) ≤ 27617 * (L * t) ^ 2 + 192 * k * (L * t) ∧
        (Fintype.card (Space K r n k) : ℝ) ≤
          32 * (1148 * 124 * N * (L * t) ^ 4 + 190023 * ((8 * k : ℕ) : ℝ) * (L * t) ^ 8) +
          11475 * (L * t) ^ 4 *
            (1148 * (L * t) * N + ((8 * k : ℕ) : ℝ) * (21775 * (L * t) ^ 5)) ∧
        ∀ {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
          (P : Logical.Circuit n Y k) (path : Ω → Finset (Space K r n k))
          (L : Marks Ω K r n k) (x : Logical.Bits n),
          (∀ ω : Ω, Implements path L x hk P ω) ∧
          ∀ (μ : Ω → ℝ) (p : Space K r n k → ℝ),
            (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) p →
            (∀ l, p l ≤ rate) →
            let actual := outputLaw path L x hk P μ
            let ideal := P.law (Logical.ket x)
            IsProbDist actual ∧ IsProbDist ideal ∧ statDist actual ideal ≤ ε := by
  obtain ⟨L, hL, sizes⟩ := parameters
  refine ⟨rate_pos, L, hL, ?_⟩
  intro n k hk ε hε he N t
  have plan := sizes (Pad.width n) k ε hε he
  rw [Pad.steps] at plan
  obtain ⟨K, r, hd, hr, pay⟩ := plan
  refine ⟨K, r, hd, hr, depth_bound hd hr k, ?_, ?_⟩
  · exact volume hd hr (show Sweep.steps (Pad.width n) k ≤ N by
      rw [Pad.steps]
      exact le_max_right ..)
  intro Ω Y _ _ _ P path M x
  refine ⟨implements path M x hk P, ?_⟩
  intro μ p hμ noise hp
  obtain ⟨act, ideal, tv⟩ := bound path M x hk P hμ noise hp
  exact ⟨act, ideal, tv.trans pay⟩

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
