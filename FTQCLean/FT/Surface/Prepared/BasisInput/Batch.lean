/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.BasisInput.Input

/-!
# Feeding the actual prepared data to the compiled computation

All private preparation and factory records remain in the joint draw.
Every positive branch on a good physical path starts in the tracked
frame and has exactly the intended adaptive output law after summing
the register outcomes.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Basis

open Relay (Packet PortIndex RowIndex Roots Seeds RegisterKet)
open Route (origins history comparison)
open Sweep.Latency (compile steps compile_correct)
open Sweep.Latency.Concurrent (group)
open Initialization (Block Square)

variable {K r n k : ℕ}
variable {Ω : Type} (path : Ω → Finset (Location K r n k))
    (L : FaultLabels Ω K r n k) (x : Logical.Bits n)

variable (hn : 0 < n) (hk : 0 < k) {Y : Type} [DecidableEq Y] (P : Logical.Circuit n Y k)

noncomputable def batch (ω : Ω) : Draw (Batch K r n k) :=
  (sample path L x ω).bind fun v => (roots path L ω v).map (v, ·)

def Ready (ω : Ω) (s : Batch K r n k) :=
  Lands path L x ω s.1 ∧ ∀ j, Packet.Good (origins path L ω) (s.2 j)

theorem ready {ω : Ω} (ok : ¬ Bad path L ω) :
    (batch path L x ω).Ensures (Ready path L x ω) := by
  refine (lands path L x ω).bind fun v h => ?_
  obtain ⟨u, hu⟩ := comparison_stock h
  have e := all_good ok hu
  rw [same_roots] at e
  exact e.map fun R hr => ⟨h, hr⟩

noncomputable def run (ω : Ω) (y : Y) (s : Batch K r n k) :=
  (compile hn (Timing.ticks K r) P).eval (program path L ω s.1 s.2) (input hk s.1) y

theorem program_eq {ω : Ω} (ok : ¬ Bad path L ω) {s : Batch K r n k}
    (good : Ready path L x ω s) (y : Y) :
    run path L hn hk P ω y s = P.law (Logical.ket x) y := by
  obtain ⟨u, hu⟩ := comparison_stock good.1
  obtain ⟨c, hc, e⟩ := Initialization.reverse (loaded hk good.1)
  rw [run, e, Controller.eval_smul, hc, one_mul, ← compile_correct hn (Timing.ticks K r) P (K + 1),
    ← same_program path L ω s.1 u s.2]
  exact controller _ (fun i _ => row path L ω (replace s.1 u) i)
    (fun i _ => Route.slot path L ω (.inl i)) (fun i _ => s.2 (group i))
    (fun i _ => valid ok hu i) (fun _ _ => good.2 _) (live path L hk ω)
    (encode_mem _ _) y

noncomputable def evaluate (ω : Ω) (y : Y) :=
  (batch path L x ω).expect (run path L hn hk P ω y)

noncomputable def output [Fintype Ω] (μ : Ω → ℝ) (y : Y) :=
  ∑ ω, μ ω * evaluate path L x hn hk P ω y

theorem evaluate_eq {ω : Ω} (ok : ¬ Bad path L ω) :
    evaluate path L x hn hk P ω = P.law (Logical.ket x) := by
  let S := batch path L x ω
  funext y
  rw [evaluate]
  refine Eq.trans ?_ (Draw.expect_const S _)
  unfold Draw.expect
  refine sum_congr rfl fun t _ => ?_
  rcases (S.nonneg t).eq_or_lt with zero | pos
  · rw [← zero, zero_mul, zero_mul]
  exact congrArg (S.weight t * ·) (program_eq path L x hn hk P ok (ready path L x ok t pos) y)

theorem evaluate_dist [Fintype Y] (ω : Ω) : IsProbDist (evaluate path L x hn hk P ω) := by
  let A := compile hn (Timing.ticks K r) P
  let S := batch path L x ω
  refine ⟨fun y => sum_nonneg fun t _ =>
    mul_nonneg (S.nonneg t) (A.eval_nonneg _ (input hk (S.value t).1) y), ?_⟩
  unfold evaluate Draw.expect run
  rw [sum_comm]
  simp only [← Finset.mul_sum, Controller.sum_eval, input_mass, mul_one, Draw.total]

end Basis

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
