/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Controller

/-!
# Statistical distance under the original physical law

All probabilities are taken on the physical alphabet. There is
no conditional local-stochasticity premise on a history, a selected
packet or the internal comparison support.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Sweep.Latency (compile_correct)
open Sweep.Latency.Concurrent.Live (rate rate_pos)

variable {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
    {K r n k : ℕ} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (hn : 0 < n) (P : Logical.Circuit n Y k) {μ : Ω → ℝ} {ρ : Location K r n k → ℝ}

def Bad (ω : Ω) : Prop := Relay.Bad (comparePath path) (compareLabels path L) ω

open scoped Classical in
theorem bad_bound (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) ρ) (hp : ∀ l, ρ l ≤ rate) :
    (∑ ω with Bad path L ω, μ ω) ≤ Relay.budget K r n k := by
  have hn := Wiring.stochastic path hμ noise rate_pos.le hp
  exact Witnessed.prob_le hμ hn (witnessed (Wiring.padded path) (Wiring.expand L)
    hn.rate_nonneg (fun _ => le_rfl) (Wiring.admitted path))

omit [Fintype Ω] [Fintype Y] in
theorem good_eq {ω : Ω} (ok : ¬ Bad path L ω) (ψ : Logical.State n) :
    evaluate path L hn P ω (encode (K + 1) ψ) = P.law ψ := by
  rw [evaluate_eq]
  exact Relay.evaluate_eq _ _ hn P ok ψ

theorem output_bound (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) ρ) (hp : ∀ l, ρ l ≤ rate)
    {ψ : Logical.State n} (unit : mass ψ = 1) :
    IsProbDist (output path L hn P μ ψ) ∧ IsProbDist (P.law ψ) ∧
      statDist (output path L hn P μ ψ) (P.law ψ) ≤ Relay.budget K r n k := by
  classical
  have law := prob_seed hμ (noise.mono hp)
  have norm := (encode_mass (K + 1) ψ).trans unit
  have each (ω : Ω) : IsProbDist (evaluate path L hn P ω (encode (K + 1) ψ)) := by
    rw [evaluate_eq]
    exact Relay.evaluate_dist _ _ hn P ω norm
  have ideal : IsProbDist (P.law ψ) := by
    rw [← compile_correct hn (Timing.ticks K r) P (K + 1)]
    exact Controller.ideal_dist _ norm
  refine ⟨⟨fun y => sum_nonneg fun ω _ => mul_nonneg (hμ ω) ((each ω).nonneg y), ?_⟩,
    ideal, ?_⟩
  · unfold output
    rw [sum_comm]
    simp_rw [← Finset.mul_sum, fun ω => (each ω).sum_eq_one, mul_one]
    exact law.sum_eq_one
  · exact (statDist_mixture_le hμ law.sum_eq_one each ideal (Bad path L)
      (fun _ h => good_eq path L hn P h ψ)).trans (bad_bound path L hμ noise hp)

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
