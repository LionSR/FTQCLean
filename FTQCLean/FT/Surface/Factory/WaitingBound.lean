/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.SharedSchedule

/-!
# Charging the register rows and the factory trees separately

The external event is the union over all register rows and all
reserved factory blocks. All physical addresses, including those
for unrealized requests, are fixed before the draw. Each waiting
row adds only its own register cost. A factory contributes once
per block. This uses no noise estimate after seeing a transcript.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Sweep.Latency.Concurrent

open SurfaceDelivery

variable {n k K r : ℕ} {p : ℝ} {Ω : Type} [DecidableEq (Locations K r n k)]
    (path : Ω → Finset (Locations K r n k))
    (L : Raw.Marks Ω (Locations K r n k) (K + 1))

/-- The contribution of one growth and distillation tree. -/
noncomputable def supplyCost (p : ℝ) (K r : ℕ) :=
  factoryBound 15 3 3 (injWeight 25 p) (21774 * cost p (K + 2)) r

theorem supplyCost_nonneg (K r : ℕ) (hp : 0 ≤ p) (small : p < cutoff 25) :
    0 ≤ supplyCost p K r := by
  obtain ⟨hs, -⟩ := below (by norm_num : (0 : ℝ) ≤ 25) hp small
  have hc : 0 ≤ cost p (K + 2) := by
    unfold cost uniformBound
    have h1 : 0 < 1 - 2 * Real.exp 1 * ((10 : ℕ) : ℝ) * Real.sqrt (effectiveRate p) :=
      sub_pos.2 (by exact_mod_cast rate_lt_one hp hs)
    positivity
  exact factoryBound_nonneg (by unfold injWeight; positivity) (by positivity) r

theorem witnessed (hp : 0 ≤ p) (small : p < cutoff 25) :
    Witnessed path (fun _ => p) univ (Grid.Bad (grid path L))
      ((steps n (Timing.ticks K r) k : ℝ) * cost p (K + 2) +
        ((8 * k : ℕ) : ℝ) * supplyCost p K r) := by
  obtain ⟨hs, hr, -⟩ := below (by norm_num : (0 : ℝ) ≤ 25) hp small
  have data := Witnessed.composite (fun _ => hp) (fun i =>
    (register path L i).witnessed (d := K + 2) (by omega) hp hs)
  have plants := Witnessed.composite (fun _ => hp) (fun i =>
    (factory path L i).tree.witnessed (factory path L i).separated hp hs hr)
  refine (data.or (fun _ => hp) plants).mono (subset_univ _) ?_ le_rfl
  rintro ω ⟨i, j, h⟩
  rcases h with h | h
  · exact Or.inl ⟨i, h⟩
  · exact Or.inr ⟨group i, h⟩

variable {Y : Type} [DecidableEq Y] [Fintype Y] [Fintype Ω] {μ : Ω → ℝ}

theorem output_bound (hp : 0 ≤ p) (small : p < cutoff 25) (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p)) (hn : 0 < n)
    (P : Logical.Circuit n Y k) {ψ : Logical.State n} (unit : mass ψ = 1) :
    IsProbDist (output path L hn P μ ψ) ∧ IsProbDist (P.law ψ) ∧
      statDist (output path L hn P μ ψ) (P.law ψ) ≤
        (steps n (Timing.ticks K r) k : ℝ) * cost p (K + 2) +
          ((8 * k : ℕ) : ℝ) * supplyCost p K r := by
  classical
  let D := grid path L
  let W := Timing.ticks K r
  let S := reports path L
  have joint := Draw.dist_observed S (prob_seed hμ noise)
  have norm := (encode_mass (K + 1) ψ).trans unit
  rw [← recorded_eq, ← compile_correct hn W P (K + 1)]
  refine ⟨(compile hn W P).physical_dist (physical path L) joint norm,
    (compile hn W P).ideal_dist norm, ?_⟩
  refine ((compile hn W P).statDist_le (physical path L) joint norm (encode_mem _ _)
    (Grid.Bad D ∘ Draw.seed S) (fun t _ => good path L t)).trans ?_
  exact Witnessed.prob_le joint.nonneg (by rwa [Draw.path_eq S path μ])
    (observed_witness (Draw.seed S) (witnessed path L hp small))

/-- Exact cost of the W extra full-register sweeps, relative to
one sweep per active instruction. This counts no extra factories. -/
theorem charge (n W k : ℕ) (β u : ℝ) :
    (steps n W k : ℝ) * β + ((8 * k : ℕ) : ℝ) * u =
      (Sweep.steps n k : ℝ) * β + ((8 * k : ℕ) : ℝ) * u +
        ((W * width n * (8 * k) : ℕ) : ℝ) * β := by
  unfold steps count pairs Sweep.steps
  push_cast
  ring

theorem budget_le (n k K r : ℕ) (hp : 0 ≤ p) (small : p < cutoff 25) :
    (steps n (Timing.ticks K r) k : ℝ) * cost p (K + 2) +
        ((8 * k : ℕ) : ℝ) * supplyCost p K r ≤
      (steps n (Timing.ticks K r) k : ℝ) * (cost p (K + 2) + supplyCost p K r) := by
  rw [mul_add]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (supplyCost_nonneg K r hp small)
  apply Nat.cast_le.mpr
  unfold steps count
  rw [add_mul, one_mul]
  omega

end Sweep.Latency.Concurrent

end LatticeSurgery.Seam.Parallel.Register.Factory
