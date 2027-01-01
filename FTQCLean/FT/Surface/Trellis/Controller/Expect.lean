/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Transfer

/-!
# Private draws retain all their Born weights

The pointwise law is required only on positive branches. The
normalization argument nevertheless keeps the entire tape.
These lemmas are used once for the supply and once for the
recursive factory draws.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

variable {V Y : Type} (S : Draw V)

theorem constant_on_support (f : V → ℝ) (c : ℝ) (e : S.Ensures (fun v => f v = c)) :
    S.expect f = c := by
  refine Eq.trans ?_ (Draw.expect_const S c)
  unfold Draw.expect
  refine sum_congr rfl fun t _ => ?_
  rcases (S.nonneg t).eq_or_lt with zero | pos
  · rw [← zero, zero_mul, zero_mul]
  exact congrArg (S.weight t * ·) (e t pos)

theorem average [Fintype Y] (f : V → Y → ℝ) (h : ∀ v, IsProbDist (f v)) :
    IsProbDist (fun y => S.expect (fun v => f v y)) := by
  refine ⟨fun y => sum_nonneg fun t _ => mul_nonneg (S.nonneg t) ((h _).nonneg y), ?_⟩
  unfold Draw.expect
  rw [sum_comm]
  simp only [← Finset.mul_sum, fun v => (h v).sum_eq_one, mul_one, S.total]

open Sweep.Latency (selectSite)

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : Logical.Bits n) (fit : Timed.Fits n) (hk : 0 < k) [DecidableEq Y]
    (P : Logical.Circuit n Y k) (ω : Ω) (v : Stock K r n k)

theorem root_law [Fintype Y] :
    IsProbDist (Timed.Clock.controllerRun path L fit P ω v (Basis.input hk v)) := by
  have h := average (Timed.roots path (Timed.fuse L) ω v)
    (fun R => (P.compile selectSite).eval (Timed.program path (Timed.fuse L) fit ω v R)
      (Basis.input hk v)) (fun R => ⟨(P.compile selectSite).eval_nonneg _ _,
        by rw [Controller.sum_eval, Basis.input_mass]⟩)
  simpa only [Timed.Clock.all_steps] using h

theorem root_ideal (ok : ¬ Bad path L ω)
    (land : Basis.Lands (pool path L).path (pool path L).mark x ω v) (y : Y) :
    (Timed.roots path L ω v).expect (fun R =>
      (P.compile selectSite).eval (Timed.program path L fit ω v R) (Basis.input hk v) y) =
        P.law (Logical.ket x) y := by
  obtain ⟨u, hu⟩ := Basis.comparison_stock land
  have e := Timed.all_good ok hu
  rw [Timed.same_roots, roots_eq] at e
  apply constant_on_support
  intro t pos
  have h := Timed.program_eq (pool path L).path (pool path L).mark x fit hk P ok
    (s := (v, _)) ⟨land, e t pos⟩ y
  rw [Timed.run, program_eq] at h
  exact h

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
