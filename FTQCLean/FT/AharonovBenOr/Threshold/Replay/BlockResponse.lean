/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.Replay
import FTQCLean.FT.AharonovBenOr.Network.Implementation.Basic
import FTQCLean.FT.AharonovBenOr.Network.Response.Adversary

/-!
# From the physical post-gate model to whole-transition faults

A fault in any slot damages its parent transition. With no faults the
entire circuit for a transition contributes just its ideal channel.
Grouping is an inclusion of linear spaces, so noise shared across
different implementations in a tick is allowed.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

theorem Net.response_clean (u : Net G J A B) :
    u.response (fun _ => false) ≤ Submodule.span ℂ {u.ideal.adjoint.map} := by
  induction u with
  | gate j g => exact le_refl _
  | thenDo u v hu hv =>
    refine paired_le fun L hl R hr => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hu hl)
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (hv hr)
    refine Submodule.mem_span_singleton.mpr ⟨a * b, ?_⟩
    change _ = (a • u.ideal.adjoint.map).comp (b • v.ideal.adjoint.map)
    have he : (u.thenDo v).ideal.adjoint.map =
        u.ideal.adjoint.map.comp v.ideal.adjoint.map := LinearMap.ext (pull_comp _ _)
    rw [he, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
  | both u v hu hv =>
    refine paired_le fun L hl R hr => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hu hl)
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (hv hr)
    refine Submodule.mem_span_singleton.mpr ⟨a * b, ?_⟩
    rw [map_smul weaving, LinearMap.smul_apply, map_smul, smul_smul]
    exact congrArg (fun t => (a * b) • t) (pullPair_pull u.ideal v.ideal).symm
  | wires u i o hu =>
    rintro _ ⟨L, hl, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hu hl)
    refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
    rw [map_smul, realign_pull]
    rfl

namespace Implementation

variable (L : Implementation G H s)

def blocks (J : Type) : Hardware G J where
  replace _ g := (L.body g).ideal
  complete _ g := (L.body g).ideal_tp

def damage (h : J × Fin s → Bool) (j : J) := decide (∃ i, h (j,i) = true)

theorem response_blocks (u : Net G J A B) (h : J × Fin s → Bool) :
    (L.expand u).response h ≤ u.full (L.blocks J) (damage h) := by
  induction u with
  | gate j g =>
    rw [expand, Net.full]
    split
    · exact le_top
    rename_i he
    have hn (i) : h (j,i) = false :=
      Bool.eq_false_iff.mpr fun hi => he (decide_eq_true ⟨i, hi⟩)
    rw [Net.response_index _ _ _ (fun _ => false) (fun i _ => hn i)]
    exact (L.body g).response_clean
  | thenDo u v hu hv => exact paired_le fun _ hx _ hy => Net.full_seq (hu hx) (hv hy)
  | both u v hu hv => exact paired_le fun _ hx _ hy => Net.full_both (hu hx) (hv hy)
  | wires u i o hu =>
    rintro _ ⟨M, hm, rfl⟩
    exact Net.full_wires i o (hu hm)

theorem expand_reorders {L : Implementation G H s} (h : L.Fits t w)
    {u v : Net G J A B} (e : Reorders u v) :
    Reorders (L.expand u) (L.expand v) := by
  induction e with
  | refl => exact .refl _
  | trans _ _ a b => exact a.trans b
  | seq _ _ a b => exact a.seq b
  | par _ _ a b => exact a.par b
  | ports _ i o a => exact a.ports i o
  | assoc => exact .assoc _ _ _
  | swap u v a b hu hv =>
    exact .swap (L.expand u) (L.expand v) (L.expand a) (L.expand b)
      (by rw [h.ticks_expand, h.ticks_expand, hu]) (by rw [h.ticks_expand, h.ticks_expand, hv])
  | spread => exact .spread _ _ _ _

end Implementation

end

end FTQCLean.AharonovBenOr.LevelReduction
