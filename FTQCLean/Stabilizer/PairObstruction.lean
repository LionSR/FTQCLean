/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.PairTrade
import FTQCLean.Stabilizer.LightBasis
import FTQCLean.Stabilizer.DegenerateHamming
import FTQCLean.Circuit.Loss

/-!
# Logical triples in a perfect one-error code

In a perfect syndrome assignment any sum of labels at different
sites is a third single-site label. The resulting weight-three
normalizer word is logical because every nonidentity check has
weight at least four. This supplies the pair-trade hypothesis
for *any* set of supports which can be corrected jointly.
-/

open Finset Symp Symp.Checks

namespace Symp.Checks

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {g : κ → Symp ι F2}

theorem Separate.complete (h : Separate g)
    (he : 3 * Fintype.card ι + 1 = 2 ^ Fintype.card κ) {w : κ → F2} (hw : w ≠ 0) :
    ∃ p, columns g p = w := by
  classical
  have ht : syndromes g = univ := eq_univ_of_card _ (by rw [h.card, he]; simp [F2, ZMod.card])
  have hm : w ∈ syndromes g := ht.symm ▸ mem_univ w
  obtain ⟨p, _, hp⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left hw)
  exact ⟨p, hp⟩

omit [Fintype ι] in
private theorem letter_sum_ne [Finite ι] [DecidableEq ι] {i j : ι} (h : i ≠ j) (a b : Fin 3)
    (p : ι × Fin 3) : letter (i, a) + letter (j, b) - letter p ≠ 0 := by
  let := Fintype.ofFinite ι
  intro hh
  have hx := support_add_subset (letter p) (-letter (j, b))
  have hy := support_add_subset (letter p) (-letter (i, a))
  rw [← sub_eq_add_neg] at hx hy
  nth_rw 1 [← sub_eq_zero.mp hh] at hx hy
  rw [add_sub_cancel_right] at hx
  rw [add_sub_cancel_left] at hy
  have hi : i = p.1 := by simpa [h] using hx
  have hj : j = p.1 := by simpa [Ne.symm h] using hy
  exact h (hi.trans hj.symm)

end Symp.Checks

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}

/-- Binary sphere-packing equality and distance at least three.
The length hypothesis excludes the trivial one-site parameter. -/
structure PerfectOne (S : StabCode ι) : Prop where
  length : 5 ≤ Fintype.card ι
  distance : S.DistGE 3
  complete : 3 * Fintype.card ι + 1 = 2 ^ S.rank

omit [DecidableEq ι] in
theorem PerfectOne.pure (h : S.PerfectOne) : ¬S.IsDegenerateFor 1 := by
  refine not_isDegenerateFor_of_perfect (by decide) (by have := h.length; omega) h.distance ?_
  rw [← h.complete]
  simp [QCode.volume, sum_range_succ, add_comm]

theorem PerfectOne.triple {M : Fin S.rank → Pauli ι} (h : S.PerfectOne)
    (hm : S.IsBasis M)
    {i j : ι} (hij : i ≠ j) (a b : Fin 3) :
    let g := fun j => (M j).toSymp
    ∃ u c, columns g (i, a) + columns g (j, b) = columns g (u, c) ∧
      ¬S.CorrectsErasure ({i, j} ∪ {u}) := by
  let g := fun j => (M j).toSymp
  have hs : Separate g := hm.isGeneratedBy.separate h.distance h.pure
  have he : 3 * Fintype.card ι + 1 = 2 ^ Fintype.card (Fin S.rank) := by
    rw [Fintype.card_fin, h.complete]
  have hn : columns g (i, a) + columns g (j, b) ≠ 0 :=
    fun hx => hij (Prod.mk.inj (hs.2 (F2.vec_add_eq_zero_iff.mp hx))).1
  obtain ⟨⟨u, c⟩, hu⟩ := hs.complete he hn
  refine ⟨u, c, hu.symm, ?_⟩
  intro hc
  let v := letter (i, a) + letter (j, b) - letter (u, c)
  have hv : v ∈ S.hat := by
    apply correctsErasure_iff_symp.mp hc
    constructor
    · change v ∈ Symp.dual S.hat
      rw [hm.isGeneratedBy.hat_eq, mem_dual_iff]
      change readout g v = 0
      unfold v
      rw [map_sub, map_add, readout_letter, readout_letter, readout_letter,
        hu, sub_self]
    apply Symp.mem_supported_iff.mpr
    apply coe_subset.mpr
    unfold v
    rw [sub_eq_add_neg]
    refine (support_add_subset _ _).trans (union_subset_union
      ((support_add_subset _ _).trans ?_) ?_) <;> simp
  rw [hm.isGeneratedBy.hat_eq] at hv
  have hw := hs.perfect_weight he hv (letter_sum_ne hij a b _)
  have ht : weight v ≤ 3 := by
    unfold v
    rw [sub_eq_add_neg]
    refine (weight_add_le _ _).trans ?_
    rw [weight_neg, weight_letter]
    exact Nat.add_le_add_right ((weight_add_le _ _).trans (by simp : _ ≤ 2)) 1
  have := h.length
  omega

end StabCode
