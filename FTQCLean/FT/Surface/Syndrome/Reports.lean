/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Tree
import FTQCLean.FT.Surface.Factory.Distillation.Flags

/-!
# Schedule a physical draw and retain the root reject flag

At level zero the normalized output of the charged five-wire encoder feeds
both growth circuits. Above it each candidate receives all its child draws.
The parent chooses the first success and reports rejection if all fail.
No branch is removed or renormalized.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Parallel.Register.Factory

variable {Ω V : Type} {K r : ℕ}

noncomputable def report : (r : ℕ) → TreeDraw K r → Register.Factory.Draw (Option (Patch (K + 1)))
  | 0, s => terminal (Expansion.finished (LeafDraw.history s)) (Raw.Idle.run (LeafDraw.raw s))
      (Raw.Idle.run_unit _)
  | r + 1, s => (Register.Factory.Draw.all fun c =>
      attempt (fun j => DeviceDraw.device (s.part (panel c j)))
        (fun u => supply r (s.part (Layout.child 24 K r c u)))).map selected

namespace Labels

variable [Fintype V] [DecidableEq V] (L : Labels Ω V (K + 1))
variable (path : Ω → Finset (V × Beat)) (A : Plan V)

private theorem terminal_eq {X : Type} [Fintype X] [DecidableEq X]
    (B : Batch X (K + 1)) (B' : Batch X (K + 1)) (E : B = B')
    (v w : X → ℂ) (hv : mass v = 1) (hw : mass w = 1) (h : v = w) :
    terminal B v hv = terminal B' w hw := by
  subst B' w
  rfl

theorem report_eq (e : Layout.Tree 24 K r ↪ V) (h : (treePlan K r).Part A e) (ω : Ω) :
    (L.placed path A e).tree.report ω = report r ((L.seed path ω).part e) := by
  classical
  cases r with
  | zero =>
    rw [report, placed, Layout.place, Plant.report]
    rw [treePlan] at h
    refine terminal_eq _ _ (congrArg Expansion.finished (funext (L.stage_eq path A e h ω)))
      _ _ _ _ ?_
    refine Eq.trans ?_ (congrArg Raw.Idle.run (L.raw_eq path A e ω))
    exact Raw.Idle.input_eq (L.projected path A) (L.values path A) e ω
  | succ r =>
    rw [report, placed, Layout.place]
    let U := L.projected path A
    let M := Raw.Idle.values U (L.values path A)
    change (Plant.step (Layout.node U M e) (fun c u =>
      (L.placed path A ((Layout.child 24 K r c u).trans e)).tree)).report ω = _
    rw [Plant.report]
    apply congrArg (fun D => (Register.Factory.Draw.all D).map selected)
    funext c
    rw [Plant.trials]
    congr 1
    · funext j
      exact L.hardware_eq path A _ ((panel_part c j).trans h) ω
    · funext u
      exact L.supply_eq path A _ ((child_part c u).trans h) ω

end Labels

end LatticeSurgery.Seam.Parallel.Memory.Extraction
