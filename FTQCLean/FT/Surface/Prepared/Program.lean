/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Controller
import FTQCLean.FT.Surface.Prepared.Capacity

/-!
# Executing the controller with the same physical samples

The root kernel depends on the actual preparation tapes. These tapes
also determine the register's first work block and later replacements.
The physical law retains this joint dependence. Conditioning here is
only an order for summing the private Kraus records at fixed faults.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Relay (Packet PortIndex RowIndex Roots)
open Relay (Seeds)
open Route (origins history comparison)
open Sweep.Latency (compile steps compile_correct)
open Sweep.Latency.Concurrent (group)
open Relay (RegisterKet)

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

noncomputable def program (ω : Ω) (v : Stock K r n k) (R : Roots K k) :
    Implementation (n + 1) (K + 1) (steps n (Timing.ticks K r) k) 1 :=
  fun i _ => actual (row path L ω v i) (R (group i))

noncomputable def input (ω : Ω) (v : Stock K r n k) (ψ : Logical.State n) :=
  Setup.startWith (work (row path L ω v)) ψ

theorem input_mass (ω : Ω) (v : Stock K r n k) (ψ : Logical.State n) :
    mass (input path L ω v ψ) = mass ψ :=
  Setup.mass_startWith _ _

variable {Y : Type} [DecidableEq Y] (hn : 0 < n) (P : Logical.Circuit n Y k)

noncomputable def fixed (ω : Ω) (v : Stock K r n k) (φ : RegisterKet n (K + 1)) (y : Y) :=
  (roots path L ω v).expect fun R =>
    (compile hn (Timing.ticks K r) P).eval (program path L ω v R) φ y

noncomputable def run (ω : Ω) (ψ : Logical.State n) (y : Y) (x : Batch K r n k) :=
  (compile hn (Timing.ticks K r) P).eval (program path L ω x.1 x.2) (input path L ω x.1 ψ) y

noncomputable def evaluate (ω : Ω) (ψ : Logical.State n) (y : Y) :=
  (batch path L ω).expect (run path L hn P ω ψ y)

noncomputable def output [Fintype Ω] (μ : Ω → ℝ) (ψ : Logical.State n) (y : Y) :=
  ∑ ω, μ ω * evaluate path L hn P ω ψ y

theorem sample_eq (ω : Ω) (ψ : Logical.State n) (y : Y) :
    evaluate path L hn P ω ψ y =
      (Route.sample path L ω).expect fun v => fixed path L hn P ω v (input path L ω v ψ) y := by
  unfold evaluate batch Draw.expect fixed
  simp only [Draw.bind, Draw.map, Function.comp_apply, Finset.mul_sum,
    mul_assoc, run, Draw.expect]
  exact Fintype.sum_sigma _

theorem program_eq {ω : Ω} (ok : ¬ Bad path L ω) {x : Batch K r n k}
    (good : Ready path L ω x) (ψ : Logical.State n) (y : Y) :
    run path L hn P ω ψ y x = P.law ψ y := by
  rw [← compile_correct hn (Timing.ticks K r) P (K + 1)]
  exact with_work _ (row path L ω x.1) (fun i => Route.slot path L ω (.inl i))
    (fun i => x.2 (group i)) (valid ok good.1) (fun _ => good.2 _) ψ y

theorem evaluate_eq {ω : Ω} (ok : ¬ Bad path L ω) (ψ : Logical.State n) :
    evaluate path L hn P ω ψ = P.law ψ := by
  let S := batch path L ω
  funext y
  rw [evaluate]
  refine Eq.trans ?_ (Draw.expect_const S _)
  unfold Draw.expect
  refine sum_congr rfl fun t _ => ?_
  rcases (S.nonneg t).eq_or_lt with zero | pos
  · rw [← zero, zero_mul, zero_mul]
  exact congrArg (S.weight t * ·) (program_eq path L hn P ok (ready ok t pos) ψ y)

theorem evaluate_dist [Fintype Y] (ω : Ω) {ψ : Logical.State n} (unit : mass ψ = 1) :
    IsProbDist (evaluate path L hn P ω ψ) := by
  let A := compile hn (Timing.ticks K r) P
  let S := batch path L ω
  refine ⟨fun y => sum_nonneg fun t _ =>
    mul_nonneg (S.nonneg t) (A.eval_nonneg _ (input path L ω (S.value t).1 ψ) y), ?_⟩
  unfold evaluate Draw.expect run
  rw [sum_comm]
  simp only [← Finset.mul_sum, Controller.sum_eval, input_mass, unit, mul_one, Draw.total]

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
