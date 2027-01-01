/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Bell.Channels
import FTQCLean.FT.Surface.Live.Bell.Capacity
import FTQCLean.FT.Surface.Live.Bell.Corner

/-!
# Adaptive surface-code output threshold with a live data register

Every data recovery ends in a transversal encoded Bell measurement
and physical Pauli feedback. The two destructive readouts determine the
terminal syndrome bits used by the existing full-history decoder.
An idle or merge can leave an unknown residual Pauli on either patch.
A destructive read, including a T load, consumes the residual on the
replaced patch and leaves spectator frames live. The data output law
uses no ideal terminal syndrome or final projection of a surviving patch.

The one physical draw includes the old factory and extraction ledger,
two-qubit joint faults, Bell readouts, waits and feedback. The data
comparison covers every possible source of each residual before any
outcome is seen. The execution certificate includes a full live
register sweep per protected tick of an on-demand factory.

The physical terminal is factored into local matrices in
`Bell.Native.run_eq`. Theorems `Bell.gate_channel` and
`Bell.merge_channel` compare framed outputs in the presence of an
untouched reference. In `Corner.experiment`, a single last fault
of probability p drives the live register outside the code, with no
change to the subsequent logical read and replacement law.

This is a protected-instruction result. It retains ideal encoded
preparations and resets, the factory's internal terminal reads and
tests, the intermediate seam checks, instantaneous noiseless classical
control, global decoding and arbitrary pairing. There is no assertion
of elementary synchronization, a fixed window or planar routing.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Live

open LatticeSurgery.Seam.Parallel.Bell
open LatticeSurgery.Seam.Parallel.Memory.Extraction (Stamp DeviceDraw)
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω : Type}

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
          [DecidableEq (Locations K r n k)] [DecidableEq (Syndrome.Location K r n k)]
          (P : Logical.Circuit n Y k) (path : Ω → Finset (Location K r n k))
          (L : FaultLabels Ω K r n k),
          (∀ ω : Ω, Executes hn K (Timing.ticks K r) k (driver path L ω)
            (plants path L ω) (P.compile selectSite) 0 (evaluate path L hn P ω)) ∧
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
    exact Concurrent.ticks_le hd hr
  · exact volume hd hr (le_max_right 1 (Sweep.steps n k))
  · intro Ω Y _ _ _ _ _ P path M
    refine ⟨scheduled path M hn P, ?_⟩
    intro μ p hμ noise hp ψ unit
    obtain ⟨act, ideal, tv⟩ := output_bound path M hn P hμ noise hp unit
    exact ⟨act, ideal, tv.trans pay⟩

end LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Live
