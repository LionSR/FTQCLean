/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Intersections

/-!
# Arbitrarily many disjoint memories on one common signed fault record
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

open SignedClock RecordChronology

variable {Z : Type} [AddCommGroup Z] {g : Gauge Z} {c δ ρ σ : ℝ}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {W : Finset I → Z} {P : Finset J → Prop}

/-- Local tests may have different footprints, sizes and depths.
Disjointness only concerns addresses in the common physical record. -/
structure Family (I L : Type) where
  dom : L → Ports
  event : ∀ i, Finset (dom i) → Prop
  embed : ∀ i, dom i ↪ I
  apart : ∀ i j, i ≠ j → ∀ u v, embed i u ≠ embed j v

namespace Family

variable (f : Family I L)

def atPin (i : L) (F : Finset I) := f.event i (cut (f.embed i) F)

def All (T : Finset L) (F : Finset I) := ∀ i ∈ T, f.atPin i F

open Classical in
theorem requests (good : ∀ i, Charge (f.event i) δ ρ)
    (hδ : 0 ≤ δ) (hr : 0 ≤ ρ) (hc : 0 ≤ c) (hw : Bounded g W c δ)
    (T : Finset L) (a : Finset I) (ha : ∀ i ∈ T, ∀ j, f.embed i j ∉ a) :
    g.size (∑ F with f.All T F ∧ a ⊆ F, W F) ≤ ρ ^ T.card * (δ ^ a.card * c) := by
  induction T using Finset.induction_on generalizing a with
  | empty =>
    simpa [All] using hw a
  | @insert i T hi ih =>
    have he (F : Finset I) : f.All (insert i T) F ∧ a ⊆ F ↔
        f.atPin i F ∧ (f.All T F ∧ a ⊆ F) := by simp [All, and_assoc]
    simp_rw [he, card_insert_of_notMem hi, pow_succ', mul_assoc]
    refine (good i).on_key (cut (f.embed i)) (fun F => f.All T F ∧ a ⊆ F)
      (by positivity) ?_
    intro S
    have hh : ∀ j ∈ T, ∀ u, f.embed j u ∉ S.map (f.embed i) ∪ a := by
      intro j hj u hu
      rcases mem_union.mp hu with hm | hm
      · obtain ⟨v, _, hv⟩ := mem_map.mp hm
        exact f.apart i j (fun e => hi (e ▸ hj)) v u hv
      exact ha j (mem_insert_of_mem hj) u hm
    have ho (F : Finset I) : S ⊆ cut (f.embed i) F ∧ (f.All T F ∧ a ⊆ F) ↔
        f.All T F ∧ S.map (f.embed i) ∪ a ⊆ F := by
      rw [cut_iff, union_subset_iff, and_left_comm]
    simp_rw [ho]
    apply (ih _ hh).trans
    rw [cut_card _ _ _ (ha i (mem_insert_self _ _)), pow_add]
    exact le_of_eq (by ring)

variable [Fintype L] [DecidableEq L]

open Classical in
def flags (F : Finset I) := univ.filter fun i => f.atPin i F

theorem parallel (good : ∀ i, Charge (f.event i) δ ρ)
    (hδ : 0 ≤ δ) (hr : 0 ≤ ρ) (hc : 0 ≤ c) (hw : Bounded g W c δ) :
    Bounded g (push f.flags W) c ρ := by
  classical
  intro T
  rw [push_sum]
  have he (F : Finset I) : T ⊆ f.flags F ↔ f.All T F := by
    simp [Finset.subset_iff, flags, All]
  simp_rw [he]
  simpa only [empty_subset, and_true, card_empty, pow_zero, one_mul] using
    f.requests good hδ hr hc hw T ∅ (by simp)

end Family

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
