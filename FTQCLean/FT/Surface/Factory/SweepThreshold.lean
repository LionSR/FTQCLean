/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Sweep

/-!
# Adaptive output threshold with full-register memory rounds

Use the raw ten-location encoder and the physical retry tree. Charge
every active instruction together with enough two-patch memory
operations to cover the entire register, including spectators. Reserve
the same hardware at all sites, even unused factory slots.

The sweeps protect the data register and its work patch between
instructions. The six candidate patches also undergo memory rounds
before each candidate instruction. Every child has a separately budgeted
waiting interval before its injection. Storage of finished supplies,
waits outside the stated operations, terminal checks and stabilizer
resets remain ideal.
This is a count of locations, without a timing or routing assertion.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Sweep

variable {n m s k : ℕ} {Y : Type}

open SurfaceDelivery

variable {Ω Loc : Type} [DecidableEq Loc] [Fintype Loc] [Fintype Ω]
  {path : Ω → Finset Loc} {K r : ℕ} {p : ℝ} {μ : Ω → ℝ}
  [DecidableEq Y] [Fintype Y]

def steps (n k : ℕ) := (width n + 1) * (8 * k)

def compile (hn : 0 < n) (P : Logical.Circuit n Y k) (sel : Act (n + 1) → Fin s) :
    Controller (n + 1) s Y (steps n k) := insert hn sel (P.compile sel)

omit [Fintype Y] in
theorem compile_correct (hn : 0 < n) (P : Logical.Circuit n Y k)
    (sel : Act (n + 1) → Fin s) (m : ℕ) (ψ : Logical.State n) :
    (compile hn P sel).ideal (encode m ψ) = P.law ψ := by
  exact (ideal_eq hn sel (P.compile sel) (encode m ψ)).trans (P.compile_correct sel m ψ)

noncomputable def physical (hn : 0 < n) (P : Logical.Circuit n Y k)
    (sel : Act (n + 1) → Fin s) (D : Grid path 10 K r (steps n k) s)
    (μ : Ω → ℝ) (ψ : Logical.State n) : Y → ℝ :=
  (compile hn P sel).physical (Grid.schedule D) (Draw.law (Grid.supplies D) μ)
    (encode (K + 1) ψ)

theorem output_bound (hp : 0 ≤ p) (small : p < cutoff 10) (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p)) (hn : 0 < n)
    (P : Logical.Circuit n Y k) (sel : Act (n + 1) → Fin s)
    (D : Grid path 10 K r (steps n k) s) {ψ : Logical.State n} (unit : mass ψ = 1) :
    IsProbDist (physical hn P sel D μ ψ) ∧ IsProbDist (P.law ψ) ∧
      statDist (physical hn P sel D μ ψ) (P.law ψ) ≤
        ((steps n k * s : ℕ) : ℝ) * (cost p (K + 2) +
          factoryBound 15 3 3 (injWeight 10 p) (21774 * cost p (K + 2)) r) := by
  classical
  obtain ⟨hs, hr, -⟩ := below (by norm_num : (0 : ℝ) ≤ 10) hp small
  have joint := Draw.dist (Grid.supplies D) (prob_seed hμ noise)
  have norm := (encode_mass (K + 1) ψ).trans unit
  have each (i : Fin (steps n k)) (j : Fin s) := (D i j).witnessed hp hs hr
  have rows (i : Fin (steps n k)) := Witnessed.composite (fun _ => hp) (each i)
  have w := Witnessed.composite (fun _ => hp) rows
  rw [← compile_correct hn P sel (K + 1)]
  refine ⟨(compile hn P sel).physical_dist (Grid.schedule D) joint norm,
    (compile hn P sel).ideal_dist norm, ?_⟩
  refine ((compile hn P sel).statDist_le (Grid.schedule D) joint norm (encode_mem _ _)
    (fun t => Grid.Bad D t.1) (Grid.good D)).trans ?_
  rw [Draw.marginal, Nat.cast_mul, mul_assoc]
  exact Witnessed.prob_le hμ noise w

abbrev Locations (K r n k s : ℕ) := Raw.Locations K r (steps n k) s

noncomputable def output [DecidableEq (Locations K r n k s)]
    (hn : 0 < n) (P : Logical.Circuit n Y k) (sel : Act (n + 1) → Fin s)
    (path : Ω → Finset (Locations K r n k s))
    (marks : Raw.Marks Ω (Locations K r n k s) (K + 1))
    (μ : Ω → ℝ) (ψ : Logical.State n) : Y → ℝ :=
  physical hn P sel (Layout.grid path (Raw.values path marks)) μ ψ

theorem threshold {p : ℝ} (hp : 0 ≤ p) (small : p < cutoff 10) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {n k s : ℕ} {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
          [DecidableEq (Locations K r n k s)]
          (hn : 0 < n) (P : Logical.Circuit n Y k) (sel : Act (n + 1) → Fin s),
          steps n k * s ≤ N →
          Fintype.card (Locations K r n k s) ≤
            N * ((3 ^ r) ^ 4 * (10 + 190012 * (K + 2) ^ 4)) ∧
          ∀ (path : Ω → Finset (Locations K r n k s))
            (marks : Raw.Marks Ω (Locations K r n k s) (K + 1)) (μ : Ω → ℝ),
            (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) (fun _ => p) →
            ∀ ψ : Logical.State n, mass ψ = 1 →
              IsProbDist (output hn P sel path marks μ ψ) ∧ IsProbDist (P.law ψ) ∧
                statDist (output hn P sel path marks μ ψ) (P.law ψ) ≤ ε := by
  obtain ⟨a, b, h⟩ := Register.choose (cR := 21774) (by norm_num : (0 : ℝ) ≤ 10)
    (by norm_num) hp small
  refine ⟨a, b, fun N ε hN hε he => ?_⟩
  obtain ⟨d, r, hd, hd', hr', hall⟩ := h N ε hN hε he
  obtain ⟨K, rfl⟩ : ∃ K, d = K + 2 := ⟨d - 2, by omega⟩
  refine ⟨K, r, hd', hr', ?_⟩
  intro n k s Ω Y _ _ _ _ hn P sel size
  refine ⟨(Layout.volume 9 K r (steps n k) s).trans (Nat.mul_le_mul_right _ size), ?_⟩
  intro path marks μ hμ noise ψ unit
  let D : Grid path 10 K r (steps n k) s := Layout.grid path (Raw.values path marks)
  obtain ⟨act, ideal, tv⟩ := output_bound hp small hμ noise hn P sel D unit
  exact ⟨act, ideal, tv.trans (hall _ size)⟩

end Sweep

end LatticeSurgery.Seam.Parallel.Register.Factory
