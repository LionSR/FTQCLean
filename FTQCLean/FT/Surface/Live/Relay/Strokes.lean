/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Coordinates

/-!
# The actual leaf and its four boundary contributions

Use physical marks only when the corresponding location belongs to
the drawn fault set. No spare seam operation occurs in the leaf.
An input release is traced back to the preceding square terminal,
with a separate base case for the raw distance-two patch.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open SurfaceGrowth Layout
open Memory.Extraction (Stamp leafPlan LeafDraw GrowthDraw)
open Expansion.Lines (addZeros addPluses)

namespace Ledger.Growth

noncomputable scoped instance siteEq (K : ℕ) : DecidableEq (Site K) := Classical.decEq _

def table (K : ℕ) := Sweep.Latency.Concurrent.Syndrome.LayoutTable.leaf K

variable {Ω : Type} {K : ℕ}
  (path : Ω → Finset (SeedSpace K)) (mk : Ω → SeedSpace K → Stamp)

def original := (table K).path (firstPath path)

noncomputable def labels : Memory.Extraction.Labels Ω (Site K) (K + 1) where
  pauli ω := (table K).expand fun e => mk ω (.inl e)
  merge _ _ := ⟨fun _ => [], 0, 0⟩

noncomputable def seed (ω : Ω) : LeafDraw K := (labels mk).seed (original path) ω

noncomputable def stroke (ω : Ω) (i : Fin K) :=
  stampAt (path ω) (fun t => mk ω (.inr t)) i

noncomputable def stages (ω : Ω) : Stages K := fun i =>
  ⟨LeafDraw.increase (seed path mk ω) i,
    packet (stroke path mk ω i ∘ first i), packet (stroke path mk ω i ∘ second i)⟩

noncomputable def leaf (ω : Ω) : Leaf K :=
  ⟨LeafDraw.raw (seed path mk ω), stages path mk ω⟩

noncomputable def relation (K : ℕ) :=
  (base (leafPlan K) (table K)).beside (contacts K)

noncomputable def effective := (relation K).reached path

theorem sub (ω : Ω) :
    (labels mk).projected (original path) (leafPlan K) ω ⊆ effective path ω :=
  base_sub (leafPlan K) (table K) (contacts K) path (labels mk).pauli ω

def activeAt {P : Type} (a : Bell.Mask P) (p : P) := a.1 p ≠ 0 ∨ a.2 p ≠ 0

theorem pulse {P : Type} (ω : Ω) (i : Fin K) (e : P ↪ Patches (K + 1)) (u : P)
    (h : activeAt (packet (stroke path mk ω i ∘ e)).arrive u ∨
      activeAt (packet (stroke path mk ω i ∘ e)).release u) :
    ∃ t, Sum.inr ((i, e u), t) ∈ path ω := by
  by_contra none
  push Not at none
  obtain ⟨a, b, c, d⟩ := packet_clear (stroke path mk ω i ∘ e) u
    (fun t => ite_eq_right (none t))
  simp [activeAt, a, b, c, d] at h

theorem inherited (ω : Ω) (i : Fin K) (u : Before i.val)
    (h : activeAt (Stages.frame (stages path mk ω) i.val i.isLt.le) u) :
    ∃ t, Sum.inr ((prev K i, before i u), t) ∈ path ω := by
  rcases i with ⟨_|j, hj⟩
  · simp [Stages.frame, activeAt] at h
  · exact pulse path mk ω ⟨j, by omega⟩ (second ⟨j, by omega⟩) u (Or.inr h)

variable (ω : Ω) (i : Fin K)

theorem start_first {u : Before i.val}
    (h : activeAt (Stages.frame (stages path mk ω) i.val i.isLt.le) u) :
    stageAddr 24 K i (entry₁ 0 (addZeros i.val u)) ∈ effective path ω := by
  obtain ⟨t, ht⟩ := inherited path mk ω i u h
  exact Contact.sees (relation K) path ht (incoming₁ i t u)

theorem end_first {u : First i.val} (h : activeAt (stages path mk ω i).left.arrive u) :
    stageAddr 24 K i (entry₁ (Fin.last (i.val + 2)) u) ∈ effective path ω := by
  obtain ⟨t, ht⟩ := pulse path mk ω i (first i) u (Or.inl h)
  exact Contact.sees (relation K) path ht (last₁ i t u)

theorem start_second {u : First i.val} (h : activeAt (stages path mk ω i).left.release u) :
    stageAddr 24 K i (entry₂ 0 (addPluses i.val u)) ∈ effective path ω := by
  obtain ⟨t, ht⟩ := pulse path mk ω i (first i) u (Or.inr h)
  exact Contact.sees (relation K) path ht (incoming₂ i t u)

theorem end_second {u : Second i.val} (h : activeAt (stages path mk ω i).right.arrive u) :
    stageAddr 24 K i (entry₂ (Fin.last (i.val + 2)) u) ∈ effective path ω := by
  obtain ⟨t, ht⟩ := pulse path mk ω i (second i) u (Or.inl h)
  exact Contact.sees (relation K) path ht (last₂ i t u)

end Ledger.Growth

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
