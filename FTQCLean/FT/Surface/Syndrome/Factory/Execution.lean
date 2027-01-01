/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Controller
import FTQCLean.FT.Surface.Syndrome.Factory.Attempts
import FTQCLean.FT.Surface.Register.Thresholds.Waiting

/-!
# A shared factory and repeated physical memory for the adaptive controller

Reserve one factory tree for each possible load block and one instruction
region for each register row. The reports retain a single draw per tree,
including rejection. Distillation, storage and growth use the physical
branch matrices in the private weights. The register controller acts on
its full quantum state using the physical memory matrices at every gate
and wait.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Syndrome

open LatticeSurgery.Seam.Parallel.Memory.Extraction
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω Y : Type} [DecidableEq Y]

abbrev Address (K r n k : ℕ) := Locations K r n k × Beat

noncomputable def board (K r n k : ℕ) : Plan (Locations K r n k) :=
  ((instruction (K + 1)).copies (Fin (steps n (Timing.ticks K r) k))).sum
    ((treePlan K r).copies (Fin (8 * k)))

theorem data_part (i : Fin (steps n (Timing.ticks K r) k)) :
    (instruction (K + 1)).Part (board K r n k) (dataPort i) :=
  fun _ _ => rfl

theorem factory_part (j : Fin (8 * k)) :
    (treePlan K r).Part (board K r n k) (supplyPort j) :=
  fun _ _ => rfl

abbrev Drawn (K r n k : ℕ) := Seed (Locations K r n k) (K + 1)

variable (s : Drawn K r n k)

def row (i : Fin (steps n (Timing.ticks K r) k)) : DeviceDraw (K + 1) :=
  s.part (dataPort i)

def tree (j : Fin (8 * k)) : TreeDraw K r := s.part (supplyPort j)

noncomputable def roots :=
  Register.Factory.Draw.all fun j => Physical.report r (tree s j)

noncomputable def evaluate (hn : 0 < n) (P : Logical.Circuit n Y k)
    (ψ : Vector n (K + 1)) (y : Y) :=
  (roots s).expect fun R =>
    (compile hn (Timing.ticks K r) P).eval
      (fun i _ => DeviceDraw.actual (row s i) (fill R (group i))) ψ y

variable [DecidableEq (Locations K r n k)] (path : Ω → Finset (Address K r n k))
    (L : Labels Ω (Locations K r n k) (K + 1))

noncomputable def path' := L.projected path (board K r n k)

noncomputable def marks := L.values path (board K r n k)

theorem row_eq (ω : Ω) (i : Fin (steps n (Timing.ticks K r) k)) :
    DeviceDraw.device (row (L.seed path ω) i) =
      hardware (register (path' path L) (marks path L) i) ω :=
  (L.hardware_eq path (board K r n k) _
    (data_part (K := K) (r := r) (n := n) (k := k) i) ω).symm

theorem roots_eq (ω : Ω) : roots (L.seed path ω) = reports (path' path L) (marks path L) ω := by
  apply congrArg Register.Factory.Draw.all
  funext j
  rw [Physical.report_eq]
  exact (L.report_eq path (board K r n k) _
    (factory_part (K := K) (r := r) (n := n) (k := k) j) ω).symm

variable (hn : 0 < n) (P : Logical.Circuit n Y k)

theorem evaluate_eq (ω : Ω) (ψ : Vector n (K + 1)) (y : Y) :
    evaluate (L.seed path ω) hn P ψ y =
      run (rows (path' path L) (marks path L) ω) hn (Timing.ticks K r)
        (P.compile selectSite) 0 ψ y := by
  rw [← shared (path' path L) (marks path L) hn P ω, evaluate, roots_eq]
  apply congrArg (Register.Factory.Draw.expect _)
  funext R
  rw [DeviceDraw.controller (D := fun i _ => row (L.seed path ω) i)
    (v := fun i _ => fill R (group i))]
  simp only [row_eq]

variable [Fintype Ω]

noncomputable def paddedOutput (μ : Ω → ℝ) (ψ : Logical.State n) (y : Y) :=
  ∑ ω, μ ω * evaluate (L.seed path ω) hn P (encode (K + 1) ψ) y

theorem output_eq (μ : Ω → ℝ) (ψ : Logical.State n) :
    paddedOutput path L hn P μ ψ = Concurrent.output (path' path L) (marks path L) hn P μ ψ := by
  funext y
  exact sum_congr rfl fun ω _ => congrArg (μ ω * ·) (evaluate_eq path L hn P ω _ y)

end LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Syndrome
