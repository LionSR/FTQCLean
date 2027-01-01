/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Batch
import FTQCLean.FT.Surface.Timed.Factory.Physical

/-!
# Unconditional physical law on the original fault alphabet

Preparation measurements are averaged with their physical weights.
At a fixed physical seed the live controller uses the original
dispatch and tick rules, including the factory attempt at load.
Bad seeds retain their entire private law.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Sweep.Latency (selectSite)

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : Logical.Bits n)
variable (fit : Timed.Fits n) (hk : 0 < k) {Y : Type} [DecidableEq Y]
    (P : Logical.Circuit n Y k)

noncomputable def physical (ω : Ω) (y : Y) :=
  (sample path (Timed.fuse L) x ω).expect fun v =>
    Timed.Clock.controllerRun path L fit P ω v (Basis.input hk v) y

noncomputable def distribution [Fintype Ω] (μ : Ω → ℝ) (y : Y) :=
  ∑ ω, μ ω * physical path L x fit hk P ω y

theorem reduce_batch (ω : Ω) (y : Y) :
    evaluate path L x fit hk P ω y =
      (sample path L x ω).expect fun v =>
        (Timed.roots path L ω v).expect fun R =>
          (P.compile selectSite).eval (Timed.program path L fit ω v R) (Basis.input hk v) y := by
  unfold evaluate batch Draw.expect
  simp only [Draw.bind, Draw.map, Function.comp_apply, Finset.mul_sum, mul_assoc, Timed.run]
  exact Fintype.sum_sigma _

theorem physical_eq (ω : Ω) :
    physical path L x fit hk P ω = evaluate path (Timed.fuse L) x fit hk P ω := by
  funext y
  rw [physical, reduce_batch]
  exact congrArg (sample path (Timed.fuse L) x ω).expect
    (funext fun v => (Timed.Clock.all_steps path L fit P ω v (Basis.input hk v) y).symm)

theorem physical_prob [Fintype Y] (ω : Ω) : IsProbDist (physical path L x fit hk P ω) := by
  rw [physical_eq]
  exact evaluate_dist _ _ _ _ _ _ _

theorem faithful {ω : Ω} (ok : ¬ Bad path (Timed.fuse L) ω) :
    physical path L x fit hk P ω = P.law (Logical.ket x) :=
  (physical_eq path L x fit hk P ω).trans (evaluate_eq path (Timed.fuse L) x fit hk P ok)

theorem distribution_bound [Fintype Ω] [Fintype Y] {μ : Ω → ℝ} {ρ : Location K r n k → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) ρ) (hp : ∀ l, ρ l ≤ rate) :
    IsProbDist (distribution path L x fit hk P μ) ∧ IsProbDist (P.law (Logical.ket x)) ∧
      statDist (distribution path L x fit hk P μ) (P.law (Logical.ket x)) ≤ budget K r n k := by
  classical
  have law := prob_seed hμ (noise.mono hp)
  have each := physical_prob path L x fit hk P
  have ideal := P.law_dist (Basis.unit x)
  refine ⟨⟨fun y => sum_nonneg fun ω _ => mul_nonneg (hμ ω) ((each ω).nonneg y), ?_⟩,
    ideal, ?_⟩
  · unfold distribution
    rw [sum_comm]
    simp_rw [← Finset.mul_sum, fun ω => (each ω).sum_eq_one, mul_one]
    exact law.sum_eq_one
  exact (statDist_mixture_le hμ law.sum_eq_one each ideal (Bad path (Timed.fuse L))
    (fun _ h => faithful path L x fit hk P h)).trans
    (Witnessed.prob_le hμ noise (witnessed path (Timed.fuse L) hk noise.rate_nonneg hp))

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
