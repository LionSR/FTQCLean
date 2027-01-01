/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Requests

/-!
# A shared factory reservation for mutually exclusive loads

Every physical register row has its own hardware. A block of rows
reserves only one complete factory. Two loads on one execution path
always have distinct blocks by `Executes.separated`. At most eight
factories are therefore needed per source instruction, independent of
the number of data patches and the duration of the factory.

The table is fixed before the physical draw. The private law on any
requested row is sampled on demand using the factory for its block.
There are no auxiliary physical fault locations for unused copies.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Sweep.Latency.Concurrent

variable {n k K r : ℕ}

/-- Separate register and factory regions. -/
abbrev Locations (K r n k : ℕ) :=
  (Fin (steps n (Timing.ticks K r) k) × Layout.Instruction (K + 1)) ⊕
  (Fin (8 * k) × Layout.Tree 24 K r)

def dataPort (i : Fin (steps n (Timing.ticks K r) k)) :
    Layout.Instruction (K + 1) ↪ Locations K r n k :=
  (Layout.fix i).trans (Layout.left _ _)

def supplyPort (j : Fin (8 * k)) : Layout.Tree 24 K r ↪ Locations K r n k :=
  (Layout.fix j).trans (Layout.right _ _)

variable {Ω : Type} [DecidableEq (Locations K r n k)]
    (path : Ω → Finset (Locations K r n k))
    (L : Raw.Marks Ω (Locations K r n k) (K + 1))

noncomputable def register (i : Fin (steps n (Timing.ticks K r) k)) :=
  Layout.port path (Raw.Idle.values path L) (dataPort i)

noncomputable def factory (j : Fin (8 * k)) :=
  Layout.place path (Raw.Idle.values path L) r (supplyPort j)

noncomputable def grid : Grid path 25 K r (steps n (Timing.ticks K r) k) 1 :=
  fun i _ => ⟨register path L i, (factory path L (group i)).tree,
    (factory path L (group i)).separated⟩

theorem data_apart (i : Fin (steps n (Timing.ticks K r) k)) (j : Fin (8 * k)) :
    Disjoint (register path L i).region (factory path L j).tree.region :=
  (Layout.port_within path (Raw.Idle.values path L) (dataPort i)).apart (factory path L j).fits
    fun _ _ h => by cases h

theorem trees_apart {i j : Fin (8 * k)} (ne : i ≠ j) :
    Disjoint (factory path L i).tree.region (factory path L j).tree.region :=
  (factory path L i).fits.apart (factory path L j).fits
    fun _ _ h => ne (congrArg Prod.fst (Sum.inr.inj h))

theorem rows_apart {i j : Fin (steps n (Timing.ticks K r) k)} (ne : i ≠ j) :
    Disjoint (register path L i).region (register path L j).region :=
  (Layout.port_within path (Raw.Idle.values path L) (dataPort i)).apart
    (Layout.port_within path (Raw.Idle.values path L) (dataPort j))
    fun _ _ h => ne (congrArg Prod.fst (Sum.inl.inj h))

/-- A total function for evaluating the finite table. `executes`
bounds the cursor on every branch. `run_congr` makes the extension
beyond the end irrelevant, including for a zero-step circuit. -/
noncomputable def rows (ω : Ω) : Rows (K + 1) := fun i =>
  if h : i < steps n (Timing.ticks K r) k then
    let site := grid path L ⟨i, h⟩ 0
    ⟨hardware site.port ω, site.plant.sample ω⟩
  else ⟨⟨⟨fun _ => [], 0, 0⟩, ⟨∅, ∅⟩, ∅⟩, Draw.point (resetZero _)⟩

theorem rows_at (ω : Ω) (i : Fin (steps n (Timing.ticks K r) k)) :
    rows path L ω i.val =
      let site := grid path L i 0
      ⟨hardware site.port ω, site.plant.sample ω⟩ := by
  rw [rows, dite_eq_left i.isLt]

variable {Y : Type} [DecidableEq Y] (hn : 0 < n) (P : Logical.Circuit n Y k)

/-- Every reached load is supplied at the correct elapsed tick.
This holds for every physical seed and every controller branch. -/
theorem scheduled (ω : Ω) :
    Executes hn K (Timing.ticks K r) (steps n (Timing.ticks K r) k)
      (rows path L ω) (P.compile selectSite) 0
      (run (rows path L ω) hn (Timing.ticks K r) (P.compile selectSite) 0) := by
  refine executes _ _ ?_ _ _ (by rw [zero_add]; exact le_rfl)
  intro i hi
  have eq := rows_at path L ω ⟨i, hi⟩
  rw [show rows path L ω i = _ from eq]
  exact Timing.placed path L ω (supplyPort (group ⟨i, hi⟩))

omit [DecidableEq Y] in
include hn in
/-- The actual trees of any two loads on the same adaptive path
have disjoint physical regions, even when their marks are correlated. -/
theorem requests_apart (ω : Ω) (bits : ℕ → F2) :
    (requests (Timing.ticks K r) bits (P.compile selectSite) 0).Pairwise
      (fun i j => ∀ hi hj,
        Disjoint (grid path L ⟨i, hi⟩ 0).plant.region
          (grid path L ⟨j, hj⟩ 0).plant.region) := by
  classical
  apply ((scheduled path L hn P ω).separated bits).2.imp
  intro i j lt hi hj
  refine trees_apart path L (i := group ⟨i, hi⟩) (j := group ⟨j, hj⟩) ?_
  exact fun h => lt.ne (congrArg Fin.val h)

variable [Fintype Ω]

noncomputable def output (μ : Ω → ℝ) (ψ : Logical.State n) (y : Y) : ℝ :=
  ∑ ω, μ ω * run (rows path L ω) hn (Timing.ticks K r)
    (P.compile selectSite) 0 (encode (K + 1) ψ) y

/-- The concurrent computation has the original on-demand law.
The equality includes every failed delivery. -/
theorem output_eq (μ : Ω → ℝ) (ψ : Logical.State n) :
    output path L hn P μ ψ = Grid.onDemand (grid path L)
      (compile hn (Timing.ticks K r) P) μ (encode (K + 1) ψ) := by
  funext y
  rw [output, Grid.onDemand]
  refine sum_congr rfl fun ω _ => ?_
  rw [run_eq, eval]
  simp only [Nat.zero_add, compile]
  congr 2
  · funext i j
    rw [Subsingleton.elim j 0]
    exact congrArg Row.device (rows_at path L ω i)
  · funext i j
    rw [Subsingleton.elim j 0]
    exact congrArg Row.supply (rows_at path L ω i)

end Sweep.Latency.Concurrent

end LatticeSurgery.Seam.Parallel.Register.Factory
