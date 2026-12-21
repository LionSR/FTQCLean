/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeDevice
import FTQCLean.FT.SurfaceSyndromeLeaf

/-!
# Extraction at all levels of a reserved distillation tree

Each of the three attempts consumes fifteen disjoint subtrees. Every
command and child storage slot in an attempt receives a full memory
circuit. The private law includes all attempts and every failed leaf.
The induction is an equality of draws, before averaging over physics.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Parallel.Register.Factory

variable {K r : ℕ}

noncomputable def treePlan (K : ℕ) : (r : ℕ) → Plan (Layout.Tree 24 K r)
  | 0 => leafPlan K
  | r + 1 => Plan.copies Retry (((instruction (K + 1)).copies Addr).sum
      ((treePlan K r).copies Register.Factory.Label))

abbrev TreeDraw (K r : ℕ) := Seed (Layout.Tree 24 K r) (K + 1)

def panel (c : Retry) (j : Addr) : Layout.Instruction (K + 1) ↪ Layout.Tree 24 K (r + 1) :=
  (Layout.fix j).trans (Layout.firstOf 24 K r c)

theorem panel_part (c : Retry) (j : Addr) :
    (instruction (K + 1)).Part (treePlan K (r + 1)) (panel c j) := by
  rw [treePlan]
  exact fun _ _ => rfl

theorem child_part (c : Retry) (u : Register.Factory.Label) :
    (treePlan K r).Part (treePlan K (r + 1)) (Layout.child 24 K r c u) := by
  rw [treePlan]
  exact fun _ _ => rfl

noncomputable def supply : (r : ℕ) → TreeDraw K r → Register.Factory.Draw (Patch (K + 1))
  | 0, s => LeafDraw.sample s
  | r + 1, s =>
    retry (fun c j => DeviceDraw.device (s.part (panel c j)))
      (fun c u => supply r (s.part (Layout.child 24 K r c u)))

namespace Labels

variable {Ω V : Type} [Fintype V] [DecidableEq V] (L : Labels Ω V (K + 1))
variable (path : Ω → Finset (V × Beat)) (A : Plan V)

noncomputable def placed (e : Layout.Tree 24 K r ↪ V) :=
  Layout.place (L.projected path A) (Raw.Idle.values (L.projected path A) (L.values path A)) r e

theorem supply_eq (e : Layout.Tree 24 K r ↪ V) (h : (treePlan K r).Part A e) (ω : Ω) :
    (L.placed path A e).tree.sample ω = supply r ((L.seed path ω).part e) := by
  induction r with
  | zero =>
    rw [supply, placed, Layout.place, Plant.sample]
    rw [treePlan] at h
    exact L.leaf_eq path A e h ω
  | succ r ih =>
    rw [supply, placed, Layout.place]
    let U := L.projected path A
    let M := Raw.Idle.values U (L.values path A)
    change (Plant.step (Layout.node U M e) (fun c u =>
      (L.placed path A ((Layout.child 24 K r c u).trans e)).tree)).sample ω = _
    rw [Plant.sample]
    congr 1
    · funext c j
      exact L.hardware_eq path A _ ((panel_part c j).trans h) ω
    · funext c u
      exact ih _ ((child_part c u).trans h)

end Labels

end LatticeSurgery.Seam.Parallel.Memory.Extraction
