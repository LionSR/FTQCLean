/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Joint

/-!
# Adaptive surface threshold with native extraction on both sides of surgery

`Scanned.uniform_threshold` uses one physical fault set for the full
register and the complete factory forest. Each location gets a pair
of Pauli marks, including both outputs of a two-qubit occurrence.
Neither an effective surgery history nor a clean terminal syndrome
is provided by the caller.

Both checks of each repeated merged round now use explicit extraction
circuits. Their raw Kraus operators feed the bridge readout, live
Bell termination, parity-dependent correction and future commands.
`Merged.record_channel` works on every fine record with a reference.
`evaluate_eq` compares the raw adaptive law even on a failed draw,
before any good-event argument. Every rejection and fallback is kept.

`bounded_support` gives an exact worst-case guarantee for any
prescribed number of faulty occurrences. `Corner.experiment` delivers
a genuinely off-code packet on an event of positive probability while
preserving the entire adaptive output law.

The protected-tick schedule still assumes ideal encoded inputs and
stabilizer resets, including the fresh encoded Bell inputs. It allows
arbitrary pairing, permutations and instantaneous noiseless classical
feedback with full-history decoding. It does not give a uniform
fixed-window decoder, planar routing or elementary-layer timing.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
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
  obtain ⟨L, hL, bound⟩ := Relay.parameters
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

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
