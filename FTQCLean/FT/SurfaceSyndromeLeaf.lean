/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeWiring
import FTQCLean.FT.SurfaceSyndromeIncrease

/-!
# A factory leaf from a single elementary draw

The raw five-wire encoder uses its twenty-five locations. The rest of the
draw decomposes into successive pairs of rectangular growth circuits. The
result is equality of the full private draw, even when the code test fails.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Parallel.Register.Factory
open Layout

variable {Ω V : Type} {K : ℕ}

noncomputable def leafPlan (K : ℕ) : Plan (SourceAddr 24 K) :=
  (Plan.direct _).sum (Plan.family (Y := fun i : Fin K => Increase i.val)
    (fun i => GrowthDraw.plan i.val))

abbrev LeafDraw (K : ℕ) := Seed (SourceAddr 24 K) (K + 1)

namespace LeafDraw

variable (s : LeafDraw K)

def increase (i : Fin K) : GrowthDraw i.val := s.stamp ∘ stageAddr 24 K i

noncomputable def history : Expansion.History K := fun i => GrowthDraw.lines (increase s i)

theorem stage (i : Fin K) :
    Represents (GrowthDraw.circuit (increase s i)) (history s i).apply :=
  GrowthDraw.represents _

noncomputable def raw : Raw.Idle.Faults := fun a => s.stamp (.inl (Raw.Idle.index a)) single

noncomputable def sample := Raw.Idle.supply (history s) (raw s)

end LeafDraw

namespace Labels

variable [Fintype V] [DecidableEq V] (L : Labels Ω V (K + 1))
variable (path : Ω → Finset (V × Beat)) (A : Plan V) (e : SourceAddr 24 K ↪ V)

noncomputable def leaf := source (L.projected path A)
  (Raw.Idle.values (L.projected path A) (L.values path A)) e

theorem stage_eq (h : (leafPlan K).Part A e) (ω : Ω) (i : Fin K) :
    (L.leaf path A e).lines ω i = LeafDraw.history ((L.seed path ω).part e) i := by
  unfold Plan.Part at h
  simp only [leaf, source, Raw.Idle.values, selectedX, selectedZ, Layout.stageEmb,
    Function.Embedding.trans_apply, h]
  rfl

theorem raw_eq (ω : Ω) :
    Raw.Idle.pattern (L.projected path A) (L.values path A) ω (Raw.Idle.slots e) =
      LeafDraw.raw ((L.seed path ω).part e) := by
  funext a
  rw [Raw.Idle.pattern]
  split_ifs with h
  · rfl
  · exact (L.stamp_zero path A h).symm

theorem leaf_eq (h : (leafPlan K).Part A e) (ω : Ω) :
    (L.leaf path A e).sample ω = LeafDraw.sample ((L.seed path ω).part e) := by
  have g : (L.leaf path A e).lines ω = LeafDraw.history ((L.seed path ω).part e) :=
    funext (L.stage_eq path A e h ω)
  rw [LeafDraw.sample, ← g, ← L.raw_eq path A e ω]
  exact Raw.Idle.sample_eq _ _ _ _

end Labels

end LatticeSurgery.Seam.Parallel.Memory.Extraction
