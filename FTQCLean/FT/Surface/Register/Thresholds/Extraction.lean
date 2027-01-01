/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Factory.LocationsLaw
import FTQCLean.FT.Surface.Syndrome.Factory.PaddedThreshold
import FTQCLean.FT.Surface.Syndrome.Timeline
import FTQCLean.FT.Surface.Syndrome.NativeLedger

/-!
# An adaptive output threshold with circuit-level memory and code growth

The public law runs a physical data controller and one private draw per
reserved tree. Its hypotheses constrain the physical path distribution.
Each scan pulse is trace preserving. The ledger agrees with the native
parallel layer locations. All effective histories come from the draw, including
joint gate faults, preparations, measurements and waits of each extraction
round. Noise is indexed by physical occurrences, with unused alternatives
reserved in advance. Padding is only used in the upper bound.

The elapsed clock is still in protected instructions. This result retains
ideal terminal syndrome reads, full-history classical decoding, immediate
noiseless classical control, ideal reset and code tests, arbitrary patch
pairing, and the existing seam instrument. The matching construction does
not assert planar routing, elementary synchronization across unlike
instructions, or a fixed decoding window.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Syndrome

open LatticeSurgery.Seam.Parallel.Memory.Extraction
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω : Type}

/-- The protected-instruction rows induced by the physical draw. The simulation
proof uses these rows, and the output law evaluates the physical matrices. -/
noncomputable def compiledRows [DecidableEq (Locations K r n k)]
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k) (ω : Ω) :=
  rows (path' ((table K r n k).path path) L.expand)
    (marks ((table K r n k).path path) L.expand) ω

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
          21 * (1148 * 124 * N * (L * t) ^ 4 + 190023 * ((8 * k : ℕ) : ℝ) * (L * t) ^ 8) ∧
        ∀ {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
          [DecidableEq (Locations K r n k)] [DecidableEq (Location K r n k)]
          (P : Logical.Circuit n Y k) (path : Ω → Finset (Location K r n k))
          (L : FaultLabels Ω K r n k),
          (∀ ω : Ω, Executes hn K (Timing.ticks K r) (steps n (Timing.ticks K r) k)
            (compiledRows path L ω) (P.compile selectSite) 0
            (evaluate (draw path L ω) hn P)) ∧
          ∀ (μ : Ω → ℝ) (p : Location K r n k → ℝ),
            (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) p →
            (∀ l, p l ≤ rate) →
            ∀ ψ : Logical.State n, mass ψ = 1 →
              let actual := output path L hn P μ ψ
              IsProbDist actual ∧ IsProbDist (P.law ψ) ∧ statDist actual (P.law ψ) ≤ ε := by
  obtain ⟨_, L, hL, bound⟩ := padded_threshold
  refine ⟨rate_pos, L, hL, ?_⟩
  intro n k hn ε hε he N t
  obtain ⟨K, r, hd, hr, time, vol, all⟩ := bound n k hn ε hε he
  refine ⟨K, r, hd, hr, time, ?_, ?_⟩
  · apply le_trans _ vol
    exact_mod_cast (table K r n k).volume
  · intro Ω Y _ _ _ _ _ P path M
    obtain ⟨schedule, law⟩ := all P ((table K r n k).path path) M.expand
    refine ⟨schedule, ?_⟩
    intro μ p hμ noise hp ψ unit
    have a := (table K r n k).stochastic path hμ noise rate_pos.le hp
    exact law μ _ hμ a (fun _ => le_rfl) ψ unit

end LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Syndrome
