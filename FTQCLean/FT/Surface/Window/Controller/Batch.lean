/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Direct

/-!
# Fixed-seed adaptive correctness with sliding preparation

Only the proof uses the comparison. The implementation dispatches
the original program and factories on the sampled physical stock.
A good draw works for every nonzero private tape.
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

noncomputable def batch (ω : Ω) : Draw (Batch K r n k) :=
  (sample path L x ω).bind fun v => (Timed.roots path L ω v).map (v, ·)

theorem ready {ω : Ω} (ok : ¬ Bad path L ω) :
    (batch path L x ω).Ensures (Basis.Ready (pool path L).path (pool path L).mark x ω) := by
  refine (lands path L x ω (not_or.mp ok).1).bind fun v h => ?_
  obtain ⟨u, hu⟩ := Basis.comparison_stock h
  have e := Timed.all_good (not_or.mp ok).2 hu
  rw [Timed.same_roots, roots_eq] at e
  exact e.map fun R hr => ⟨h, hr⟩

theorem run_eq {ω : Ω} (ok : ¬ Bad path L ω) {s : Batch K r n k}
    (good : Basis.Ready (pool path L).path (pool path L).mark x ω s) (y : Y) :
    Timed.run path L fit hk P ω y s = P.law (Logical.ket x) y := by
  have h := Timed.program_eq _ _ x fit hk P (not_or.mp ok).2 good y
  unfold Timed.run at h
  rw [program_eq] at h
  exact h

noncomputable def evaluate (ω : Ω) (y : Y) :=
  (batch path L x ω).expect (Timed.run path L fit hk P ω y)

theorem evaluate_eq {ω : Ω} (ok : ¬ Bad path L ω) :
    evaluate path L x fit hk P ω = P.law (Logical.ket x) := by
  let S := batch path L x ω
  funext y
  rw [evaluate]
  refine Eq.trans ?_ (Draw.expect_const S _)
  unfold Draw.expect
  refine sum_congr rfl fun t _ => ?_
  rcases (S.nonneg t).eq_or_lt with zero | pos
  · rw [← zero, zero_mul, zero_mul]
  exact congrArg (S.weight t * ·) (run_eq path L x fit hk P ok (ready path L x ok t pos) y)

theorem evaluate_dist [Fintype Y] (ω : Ω) : IsProbDist (evaluate path L x fit hk P ω) := by
  let A := P.compile selectSite
  let S := batch path L x ω
  refine ⟨fun y => sum_nonneg fun t _ =>
    mul_nonneg (S.nonneg t) (A.eval_nonneg _ (Basis.input hk (S.value t).1) y), ?_⟩
  unfold evaluate Draw.expect Timed.run
  rw [sum_comm]
  simp only [← Finset.mul_sum, Controller.sum_eval, Basis.input_mass, mul_one, Draw.total]

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
