/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Bell.Ledger

/-!
# The live output law and its statistical distance

The factory tape is averaged at its physical weight. A single event
on the original draw suffices for the ideal adaptive output law.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Live

open Register.Factory.Relay (RowIndex)

/-!
## Evaluating the live adaptive register

The factory run and its private records are unchanged. For a fixed
seed, a single draw of all roots supplies the register. Failed roots
are kept. Zero replacement on an unavailable root is part of the
actual law even on a charged seed.
-/

section Adaptive

open LatticeSurgery.Seam.Parallel.Bell
open LatticeSurgery.Seam.Parallel.Memory.Extraction (Stamp DeviceDraw)
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω : Type}

variable [DecidableEq (Locations K r n k)] [DecidableEq (Syndrome.Location K r n k)]
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

abbrev Roots (K k : ℕ) := Fin (8 * k) → Option (Patch (K + 1))

noncomputable def program (ω : Ω) (R : Roots K k) :
    Implementation (n + 1) (K + 1) (steps n (Timing.ticks K r) k) 1 :=
  fun i _ => Bell.actual (row path L ω i) (ends path L ω i) (fill R (group i))

variable {Y : Type} [DecidableEq Y] (hn : 0 < n) (P : Logical.Circuit n Y k)

noncomputable def evaluate (ω : Ω) (ψ : Vector n (K + 1)) (y : Y) :=
  (Syndrome.roots (source path L ω)).expect fun R =>
    (compile hn (Timing.ticks K r) P).eval (program path L ω R) ψ y

noncomputable def output [Fintype Ω] (μ : Ω → ℝ) (ψ : Logical.State n) (y : Y) :=
  ∑ ω, μ ω * evaluate path L hn P ω (encode (K + 1) ψ) y

theorem program_eq (ω : Ω) (ok : ¬ Fails path L ω) (R : Roots K k)
    (good : ∀ i : RowIndex K r n k, Bell.Delivered (fill R (group i)))
    {ψ : Vector n (K + 1)} (enc : ψ ∈ surfRegCode (n + 1) (K + 1)) (y : Y) :
    (compile hn (Timing.ticks K r) P).eval (program path L ω R) ψ y =
      (compile hn (Timing.ticks K r) P).ideal ψ y := by
  have a := Bell.controller (compile hn (Timing.ticks K r) P) (fun i _ => i)
    (fun i _ => row path L ω i) (fun i _ => fill R (group i))
    (fun i _ => safe path L ok i) (fun i _ => good i)
    (Bell.Live.zero (ends path L ω)) enc y
  rw [Bell.Frame.op_zero, Matrix.one_mulVec] at a
  exact a

theorem evaluate_dist [Fintype Y] (ω : Ω) {ψ : Vector n (K + 1)} (unit : mass ψ = 1) :
    IsProbDist (evaluate path L hn P ω ψ) := by
  let A := compile hn (Timing.ticks K r) P
  let S := Syndrome.roots (source path L ω)
  refine ⟨fun y => sum_nonneg fun t _ =>
    mul_nonneg (S.nonneg t) (A.eval_nonneg (program path L ω (S.value t)) ψ y), ?_⟩
  unfold evaluate Register.Factory.Draw.expect
  rw [sum_comm]
  simp only [← Finset.mul_sum, Controller.sum_eval, unit, mul_one, Register.Factory.Draw.total]

end Adaptive

/-!
## Agreement at a fixed physical seed

Each positive-weight factory record is handled before averaging.
Safety is required on the physical seed alone. The existing delivery
theorem supplies the actual ket even at a controller-selected T load.
-/

section Law

open LatticeSurgery.Seam.Parallel.Bell
open LatticeSurgery.Seam.Parallel.Memory.Extraction (Stamp DeviceDraw)
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω : Type}

variable [DecidableEq (Locations K r n k)] [DecidableEq (Syndrome.Location K r n k)]
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

omit [DecidableEq (Syndrome.Location K r n k)] in
theorem delivered {ω : Ω} (ok : ¬ originalBad path L ω)
    (t : (reports (effective path L) (values path L) ω).Tape)
    (pos : 0 < (reports (effective path L) (values path L) ω).weight t)
    (i : RowIndex K r n k) :
    Bell.Delivered (fill ((reports (effective path L) (values path L) ω).value t) (group i)) := by
  let obs : Observation (effective path L) (values path L) := ⟨⟨ω, t⟩, pos⟩
  exact (Concurrent.good (effective path L) (values path L) obs ok i 0).supply

variable {Y : Type} [DecidableEq Y] (hn : 0 < n) (P : Logical.Circuit n Y k)

theorem evaluate_eq {ω : Ω} (ok : ¬ Bad path L ω) (ψ : Logical.State n) :
    evaluate path L hn P ω (encode (K + 1) ψ) = P.law ψ := by
  have h := not_or.mp ok
  let S := reports (effective path L) (values path L) ω
  have eq : Syndrome.roots (source path L ω) = S :=
    Syndrome.roots_eq (originalPath path) L.original.expand ω
  rw [← compile_correct hn (Timing.ticks K r) P (K + 1)]
  funext y
  rw [evaluate, eq]
  refine Eq.trans ?_ (Register.Factory.Draw.expect_const S _)
  unfold Register.Factory.Draw.expect
  refine sum_congr rfl fun t _ => ?_
  rcases (S.nonneg t).eq_or_lt with zero | pos
  · rw [← zero, zero_mul, zero_mul]
  · exact congrArg (S.weight t * ·)
      (program_eq path L hn P ω h.2 (S.value t) (delivered path L h.1 t pos) (encode_mem _ _) y)

end Law

/-!
## Unconditional adaptive output distance

This sums all seeds and all private records. The only charged event
is a union fixed before the fault draw. No probability estimate is
made on a conditional transcript or an accepted subensemble.
-/

section Output

open LatticeSurgery.Seam.Parallel.Bell
open LatticeSurgery.Seam.Parallel.Memory.Extraction (Stamp DeviceDraw)
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω : Type}

variable [DecidableEq (Locations K r n k)] [DecidableEq (Syndrome.Location K r n k)]
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

variable {Y : Type} [DecidableEq Y] (hn : 0 < n) (P : Logical.Circuit n Y k)

variable [Fintype Ω] [Fintype Y] {μ : Ω → ℝ} {ρ : Location K r n k → ℝ}

theorem output_bound (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) ρ) (hp : ∀ l, ρ l ≤ rate)
    {ψ : Logical.State n} (unit : mass ψ = 1) :
    IsProbDist (output path L hn P μ ψ) ∧ IsProbDist (P.law ψ) ∧
      statDist (output path L hn P μ ψ) (P.law ψ) ≤ budget K r n k := by
  classical
  have law := prob_seed hμ (noise.mono hp)
  have norm := (encode_mass (K + 1) ψ).trans unit
  have each := fun ω => evaluate_dist path L hn P ω norm
  have ideal : IsProbDist (P.law ψ) := by
    rw [← compile_correct hn (Timing.ticks K r) P (K + 1)]
    exact Controller.ideal_dist _ norm
  refine ⟨⟨fun y => sum_nonneg fun ω _ => mul_nonneg (hμ ω) ((each ω).nonneg y), ?_⟩,
    ideal, ?_⟩
  · unfold output
    rw [sum_comm]
    simp_rw [← Finset.mul_sum, fun ω => (each ω).sum_eq_one, mul_one]
    exact law.sum_eq_one
  · refine (statDist_mixture_le hμ law.sum_eq_one each ideal (Bad path L)
      (fun _ h => evaluate_eq path L hn P h ψ)).trans ?_
    exact Witnessed.prob_le hμ noise (witnessed path L noise.rate_nonneg hp)

end Output

end LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Live
