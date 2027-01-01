/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Band

/-!
# Exchanging corrections on an isolated component

A component is cut out in the union of several supports. It can
include coordinates where two compared corrections agree. Isolation
in the full graph means each check sees only the inside or only the
outside of the exchange, up to zero summands.
-/

open Finset Matrix

namespace SurfaceComputation.Window

variable {J O V : Type} [Fintype J] [Fintype O] [Fintype V]
  {P : DistProblem J O V}

section Words

variable [DecidableEq V] (C : Finset V) (a b : V → F2)

theorem weight_paste : hammingNorm (Finset.piecewise C a b) =
    (C ∩ F2.support a).card + (Cᶜ ∩ F2.support b).card := by
  have eq : F2.support (Finset.piecewise C a b) = C ∩ F2.support a ∪ Cᶜ ∩ F2.support b := by
    ext v
    by_cases h : v ∈ C <;> simp [Finset.piecewise, h]
  rw [← F2.card_support, eq, card_union_of_disjoint]
  exact disjoint_left.mpr fun v h k => (mem_compl.mp (mem_inter.mp k).1) (mem_inter.mp h).1

theorem weight_split : hammingNorm a =
    (C ∩ F2.support a).card + (Cᶜ ∩ F2.support a).card := by
  have h : Finset.piecewise C a a = a := by ext; simp [Finset.piecewise]
  simpa only [h] using weight_paste C a a

theorem compare : hammingNorm a ≤ hammingNorm (Finset.piecewise C b a) ↔
    (C ∩ F2.support a).card ≤ (C ∩ F2.support b).card := by
  rw [weight_paste, weight_split C a, add_le_add_iff_right]

theorem replace_le : hammingNorm (Finset.piecewise C a b) ≤ hammingNorm b ↔
    (C ∩ F2.support a).card ≤ (C ∩ F2.support b).card := by
  rw [weight_paste, weight_split C b, add_le_add_iff_right]

end Words

variable [DecidableEq V] {C S : Finset V} {a b : V → F2}

omit [DecidableEq V] in
/-- Check values only depend on the incident columns. -/
theorem check_congr {j : J} (h : ∀ v, P.H j v ≠ 0 → a v = b v) :
    (P.H *ᵥ a) j = (P.H *ᵥ b) j := by
  refine sum_congr rfl fun v _ => ?_
  change P.H j v * a v = P.H j v * b v
  by_cases e : P.H j v = 0
  · rw [e, zero_mul, zero_mul]
  rw [h v e]

theorem check_outside {j : J} (h : ∀ v ∈ C, P.H j v = 0) :
    (P.H *ᵥ Finset.piecewise C a b) j = (P.H *ᵥ b) j := by
  apply check_congr
  intro v hv
  exact ite_eq_right (fun k => hv (h v k))

theorem exchange
    (iso : ∀ x ∈ C, ∀ y ∈ S \ C, ¬ P.adjGraph.Adj x y)
    (ha : F2.support a ⊆ S) (hb : F2.support b ⊆ S)
    {j : J} (h : (P.H *ᵥ a) j = (P.H *ᵥ b) j) :
    (P.H *ᵥ Finset.piecewise C a b) j = (P.H *ᵥ b) j := by
  by_cases hit : ∃ x ∈ C, P.H j x ≠ 0
  · obtain ⟨x, hx, e⟩ := hit
    refine Eq.trans (check_congr ?_) h
    intro y hy
    by_cases k : y ∈ C
    · exact ite_eq_left k
    have out : y ∉ S :=
      fun t => iso x hx y (mem_sdiff.mpr ⟨t, k⟩)
        ⟨fun m => k (m ▸ hx), j, e, hy⟩
    have z (w : V → F2) (hw : F2.support w ⊆ S) : w y = 0 :=
      Classical.byContradiction fun ny => out (hw (F2.mem_support.mpr ny))
    simp [Finset.piecewise, k, z _ hb, z _ ha]
  push Not at hit
  exact check_outside hit

theorem third {f g u : V → F2}
    (hc : C ⊆ (F2.support f ∪ F2.support g) ∪ F2.support u)
    (h₁ : hammingNorm g ≤ hammingNorm (Finset.piecewise C f g))
    (h₂ : hammingNorm u ≤ hammingNorm (Finset.piecewise C g u)) :
    C.card ≤ 3 * (C ∩ F2.support f).card := by
  have hf := (compare ..).mp h₁
  have hg := (compare ..).mp h₂
  have sub : C ⊆ (C ∩ F2.support f ∪ C ∩ F2.support g) ∪ C ∩ F2.support u := by
    intro v hv
    rcases mem_union.mp (hc hv) with m|t
    · apply mem_union_left
      rcases mem_union.mp m with mf|mg
      · exact mem_union_left _ (mem_inter.mpr ⟨hv, mf⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨hv, mg⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hv, t⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le (C ∩ F2.support f) (C ∩ F2.support g)
  omega

end SurfaceComputation.Window
