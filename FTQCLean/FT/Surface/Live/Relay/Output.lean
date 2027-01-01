/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Network
import FTQCLean.FT.Surface.Live.Relay.Controller

/-!
# The unconditioned output law of the live register and live factories

A fixed physical draw determines the entire collection of circuits.
The factory records are averaged with their Born weights, retaining
all rejections and the fallback. On a good draw every positive-weight
collection gives the logical law, for arbitrary entangled encoded
inputs and every adaptive continuation.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open Sweep.Latency (steps)
open Sweep.Latency.Concurrent (group supplyCost supplyCost_nonneg)
open Sweep.Latency.Concurrent.Live (q rate small)
open Sweep.Latency (compile compile_correct)

abbrev RegisterKet := Sweep.Latency.Concurrent.Vector

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

noncomputable def program (ω : Ω) (R : Roots K k) :
    Implementation (n + 1) (K + 1) (steps n (Timing.ticks K r) k) 1 :=
  fun i _ => actual (row path L ω i) (R (group i))

variable {Y : Type} [DecidableEq Y] (hn : 0 < n) (P : Logical.Circuit n Y k)

noncomputable def evaluate (ω : Ω) (ψ : RegisterKet n (K + 1)) (y : Y) :=
  (roots path L ω).expect fun R =>
    (compile hn (Timing.ticks K r) P).eval (program path L ω R) ψ y

noncomputable def output [Fintype Ω] (μ : Ω → ℝ) (ψ : Logical.State n) (y : Y) :=
  ∑ ω, μ ω * evaluate path L hn P ω (encode (K + 1) ψ) y

theorem program_eq (ω : Ω) (ok : ¬ Bad path L ω) (R : Roots K k)
    (good : ∀ j, Packet.Good (ends path L ω) (R j))
    {ψ : RegisterKet n (K + 1)} (enc : ψ ∈ surfRegCode (n + 1) (K + 1)) (y : Y) :
    (compile hn (Timing.ticks K r) P).eval (program path L ω R) ψ y =
      (compile hn (Timing.ticks K r) P).ideal ψ y := by
  have a := controller (compile hn (Timing.ticks K r) P)
    (fun i _ => row path L ω i) (fun i _ => R (group i))
    (fun i _ => valid path L ok i) (fun i _ => good _)
    (Bell.Live.zero (ends path L ω)) enc y
  rw [Bell.Frame.op_zero, Matrix.one_mulVec] at a
  exact a

theorem evaluate_dist [Fintype Y] (ω : Ω) {ψ : RegisterKet n (K + 1)} (unit : mass ψ = 1) :
    IsProbDist (evaluate path L hn P ω ψ) := by
  let A := compile hn (Timing.ticks K r) P
  let S := roots path L ω
  refine ⟨fun y => sum_nonneg fun t _ =>
    mul_nonneg (S.nonneg t) (A.eval_nonneg (program path L ω (S.value t)) ψ y), ?_⟩
  unfold evaluate Register.Factory.Draw.expect
  rw [sum_comm]
  simp only [← Finset.mul_sum, Controller.sum_eval, unit, mul_one, Register.Factory.Draw.total]

theorem evaluate_eq {ω : Ω} (ok : ¬ Bad path L ω) (ψ : Logical.State n) :
    evaluate path L hn P ω (encode (K + 1) ψ) = P.law ψ := by
  let S := roots path L ω
  rw [← compile_correct hn (Timing.ticks K r) P (K + 1)]
  funext y
  rw [evaluate]
  refine Eq.trans ?_ (Register.Factory.Draw.expect_const S _)
  unfold Register.Factory.Draw.expect
  refine sum_congr rfl fun t _ => ?_
  rcases (S.nonneg t).eq_or_lt with zero | pos
  · rw [← zero, zero_mul, zero_mul]
  · exact congrArg (S.weight t * ·)
      (program_eq path L hn P ω ok (S.value t) (all_good path L ok t pos) (encode_mem _ _) y)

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

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
