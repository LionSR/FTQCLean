/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Corner

/-!
# Adaptive surface-code threshold with live factory and register handoffs

The terminal measurements in both the register and every factory
are destructive reads of two wires per coordinate in an encoded
Bell circuit. No final syndrome oracle, projection back into the
code or packet membership test is used. The outgoing patch may have
a residual Pauli. The proof transports that Pauli through factory
growth, standby, injection, adaptive gates, surgery and readout.

The controller receives the actual decoded bits. Each factory uses
25 raw encoder locations per leaf, two noisy rectangular growth
strips per stage, three attempts per distillation level and fifteen
children per attempt. Only the four recorded checks decide acceptance.
Every rejected private record and the fallback remain in the law.
An untrusted input to the last standby recovery is handled by
`memory_range` without requiring a good child or clean extraction.

One joint local-stochastic draw covers the instruction, hold,
growth, raw and Bell locations. Physical Pauli labels are fixed
functions of that draw. Joint faults at a two-qubit occurrence
use one location. The analysis covers all possible frame origins
before observing any controller decisions or decoder results.

The regression `Corner.experiment` places a single feedback fault
on a selected factory. The accepted state has a nonzero syndrome
on that event and the full output law agrees exactly.

This theorem retains ideal encoded input and stabilizer resets
(including the fresh encoded Bell inputs), the intermediate seam
checks, arbitrary pairing, full-history decoding and instantaneous
noiseless classical control. The clock counts protected instructions.
It makes no elementary synchronization, planar routing or bounded
decoder-window assertion.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open Sweep.Latency (selectSite)
open Sweep.Latency.Concurrent.Live (rate rate_pos)

/-- One logarithmic scale works for every adaptive circuit, seed space,
joint physical path law, set of Pauli labels and normalized logical input.
An execution certificate is given for each seed before averaging. -/
theorem uniform_threshold :
    0 < rate ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (hn : 0 < n) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let t := 1 + Real.log (N / ε)
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ L * t ∧ (3 : ℝ) ^ r ≤ L * t ∧
        ((Timing.ticks K r + 1 : ℕ) : ℝ) ≤ 1148 * L * t ∧
        (Fintype.card (Location K r n k) : ℝ) ≤
          32 * (1148 * 124 * N * (L * t) ^ 4 + 190023 * ((8 * k : ℕ) : ℝ) * (L * t) ^ 8) ∧
        ∀ {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
          (P : Logical.Circuit n Y k) (path : Ω → Finset (Location K r n k))
          (L : FaultLabels Ω K r n k),
          (∀ ω : Ω, Clock.Executes hn K (Timing.ticks K r) k (driver path L ω)
            (root path L ω) (P.compile selectSite) 0 (evaluate path L hn P ω)) ∧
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

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
