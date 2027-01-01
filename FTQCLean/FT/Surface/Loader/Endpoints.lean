/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.History

/-!
# Removing the endpoint faults leaves both scans unchanged

Only specified occurrences at the first and final data pulses
are removed. Each of their original marks has X type, so the
Z component at those addresses is zero in both draws.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring

open SurfaceComputation.Window FrameDem

open Memory.Extraction

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (M : PatternOf P Z)
    (S : Finset B.Location)

noncomputable def tips : Finset B.Location :=
  (F2.support M.entry).map ⟨startAt B 0,
    fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2⟩ ∪
  (F2.support M.exit).map ⟨Patch.last B,fun _ _ h => Sum.inr.inj h⟩

theorem address {e : B.Location} (he : e ∈ tips B M) :
    (B.table.place e).2 = single ∧ label B M e = stamp 1 := by
  have bit_one (u : F2) (hu : u ≠ 0) : u = 1 :=
    (F2.eq_zero_or_eq_one u).resolve_left hu
  rcases mem_union.mp he with h|h
  · obtain ⟨q,hq,rfl⟩ := mem_map.mp h
    refine ⟨rfl,?_⟩
    change stamp (if (0 : Fin (Fintype.card P + 2)) = 0 then M.entry q
      else if (0 : Fin (Fintype.card P + 2)) = Fin.last _ then M.exit q else 0) = _
    rw [ite_eq_left rfl, bit_one _ (F2.mem_support.mp hq)]
  obtain ⟨q,hq,rfl⟩ := mem_map.mp h
  refine ⟨rfl,?_⟩
  change stamp (if Fin.last (Fintype.card P + 1) = 0 then M.entry q
    else if Fin.last (Fintype.card P + 1) = Fin.last _ then M.exit q else 0) = _
  simp [bit_one _ (F2.mem_support.mp hq)]

noncomputable def omitEnds := physical B M (S \ tips B M)

theorem relation (v t) :
    omitEnds B M S v t = physical B M S v t ∨
      t = single ∧ omitEnds B M S v t = 0 ∧ physical B M S v t = stamp 1 := by
  by_cases h : (v,t) ∈ S.map B.table.place
  · obtain ⟨e,he,p⟩ := mem_map.mp h
    have a := located B M S e
    have c := located B M (S \ tips B M) e
    rw [ite_eq_left he, p] at a
    rw [p] at c
    by_cases ht : e ∈ tips B M
    · obtain ⟨j,g⟩ := address B M ht
      rw [p] at j
      exact Or.inr ⟨j,c.trans (ite_eq_right (fun h => (mem_sdiff.mp h).2 ht)),a.trans g⟩
    exact Or.inl (c.trans ((ite_eq_left (mem_sdiff.mpr ⟨he,ht⟩)).trans a.symm))
  have g : (v,t) ∉ (S \ tips B M).map B.table.place :=
    by
      intro e
      obtain ⟨x,hx,r⟩ := mem_map.mp e
      exact h (mem_map.mpr ⟨x,(mem_sdiff.mp hx).1,r⟩)
  exact Or.inl ((ite_eq_right g).trans (ite_eq_right h).symm)

theorem on_scan (v t) (ht : t ≠ single) :
    omitEnds B M S v t = physical B M S v t :=
  (relation B M S v t).resolve_right (fun h => ht h.1)

theorem phase_bit (v) :
    (omitEnds B M S v single).1.2 = (physical B M S v single).1.2 := by
  rcases relation B M S v single with e|⟨_,i,j⟩
  · rw [e]
  rw [i,j]
  simp [stamp, CharTwo.add_self_eq_zero]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring
