/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromePauli

/-!
# One physical occurrence per coupling or free wire

Index a matching layer by the chosen CNOTs and one wait for each
unmatched qubit. Every output port reads from a unique occurrence.
Padded coordinates outside their image are irrelevant to the scan.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

namespace Scan

variable {P C : Type} [Fintype P] [Fintype C] [DecidableEq P] [DecidableEq C]
variable (S : Scan P C)

abbrev Events (t : Color) := {b : S.Edge // b ∈ S.gates t} ⊕ (S.stage t).Free

def address (t : Color) : S.Events t ↪ C ⊕ P where
  toFun
    | .inl b => .inl b.val.val.1
    | .inr w => w.val
  inj' := by
    have omitAncilla (t : Color) (b : {b : S.Edge // b ∈ S.gates t})
        (w : (S.stage t).Free) (h : w.val = .inl b.val.val.1) : False :=
      w.property (mem_biUnion.mpr ⟨b.val, b.property, by simp [h, grid, footprint]⟩)
    rintro (a|u) (b|v) h
    · exact congrArg Sum.inl (Subtype.ext (S.unique_edge
        ((S.occupied a.property).trans (S.occupied b.property).symm) (.inl (Sum.inl.inj h))))
    · exact (omitAncilla _ a v h.symm).elim
    · exact (omitAncilla _ b u h).elim
    · exact congrArg Sum.inr (Subtype.ext h)

theorem covers (t : Color) (w : C ⊕ P) :
    ∃! e : S.Events t, S.address t e = (S.slot (link t) w).1 := by
  suffices g : ∃ e, S.address t e = (S.slot (link t) w).1 from
    g.elim fun e he => ⟨e, he, fun a ha => (S.address t).injective (ha.trans he.symm)⟩
  by_cases h : w ∈ (S.stage t).cells.biUnion S.grid.cell
  · obtain ⟨b, hb, hw⟩ := mem_biUnion.mp h
    refine ⟨.inl ⟨b, hb⟩, ?_⟩
    change w ∈ S.footprint b at hw
    rcases mem_insert.mp hw with rfl|h
    · rw [(S.paired hb).1]
      rfl
    · rw [mem_singleton.mp h, (S.paired hb).2]
      rfl
  · exact ⟨.inr ⟨w, h⟩, (congrArg Prod.fst (S.waiting t ⟨w, h⟩)).symm⟩

def Occurrence : Pulse → Type
  | .inl _ => C ⊕ P
  | .inr (.inl t) => S.Events t
  | .inr (.inr _) => C ⊕ P

def locate : (a : Pulse) → S.Occurrence a ↪ C ⊕ P
  | .inl _ => .refl _
  | .inr (.inl t) => S.address t
  | .inr (.inr _) => .refl _

theorem origin (a : Pulse) (w : C ⊕ P) :
    ∃! e, S.locate a e = (S.slot a w).1 := by
  rcases a with _|t|_
  · rw [(S.endpoints w).1]
    exact ⟨w, rfl, fun _ h => h⟩
  · exact S.covers _ _
  · rw [(S.endpoints w).2]
    exact ⟨w, rfl, fun _ h => h⟩

theorem depends_on {f g : Draw P C} (a : Pulse)
    (h : ∀ e, f (S.locate a e) a = g (S.locate a e) a) :
    S.hit f a = S.hit g a := by
  have k (w : C ⊕ P) : S.mark f a w = S.mark g a w := by
    obtain ⟨e, he, _⟩ := S.origin a w
    simp only [mark, ← he, h]
  simp only [hit, k]

end Scan

end LatticeSurgery.Seam.Parallel.Memory.Extraction
