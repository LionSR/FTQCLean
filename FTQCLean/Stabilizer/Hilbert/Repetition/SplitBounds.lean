/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Repetition.SplitMasks

/-!
# Bounds on the number of splits in a repetition product

There are between `d-1` and `2(d-1)` ordered cuts on every critical
set of marked columns. Equality at the lower bound requires exactly
`t-1` distinct nonzero inverse columns on every anchored restriction.
-/

open Finset Matrix CSSCode

namespace HGP.RepBasis

variable {m d t : ℕ} {H K : Matrix (Fin m) (Fin (m + 1)) F2}
  {C : Finset (Fin (m + 1))} {a : Fin (m + 1)}

noncomputable def splits (K : Matrix (Fin m) (Fin (m + 1)) F2) (t : ℕ) (C : Finset (Fin (m + 1))) :=
  ((splitMasks K (m + 1) t).filter fun P => P.1 ∪ P.2 = C).card

theorem split_fiber (k : RepBasis K) (ht : C.card = t) (hm : m + 1 = 2 * t - 1) :
    m ≤ splits K t C ∧ splits K t C ≤ 2 * m := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨X, hx, hx'⟩ := k.normalized_inverse a
  rw [splits, k.split_fiber_eq ha ht hm hx hx']
  have hh := distinct_columns (k.restricted_surjective hx hx' (notMem_erase a C))
  rw [Fintype.card_coe, card_erase_of_mem ha, ht] at hh
  have hl : t - 1 ≤ (traces X (C.erase a)).card := hh
  have hu : (traces X (C.erase a)).card ≤ m := by
    refine card_erase_le.trans (card_image_le.trans ?_)
    rw [card_univ, Fintype.card_fin]
  omega

theorem sum_splits (K : Matrix (Fin m) (Fin (m + 1)) F2) (t : ℕ) :
    (splitMasks K (m + 1) t).card = ∑ C ∈ univ.powersetCard t, splits K t C := by
  let T := (univ : Finset (Fin (m + 1))).powersetCard t
  have h (p) (hp : p ∈ splitMasks K (m + 1) t) : p.1 ∪ p.2 ∈ T := by
    obtain ⟨_, ht, _, _, s, x, y, _, _, he, _, h₁, h₂⟩ := mem_splitMasks.mp hp
    have hd : Disjoint p.1 p.2 := disjoint_left.mpr (fun j hj hj' => h₂ j hj' (he j (h₁ j hj)))
    exact mem_powersetCard.mpr ⟨subset_univ _, (card_union_of_disjoint hd).trans ht⟩
  exact card_eq_sum_card_fiberwise (s := splitMasks K (m + 1) t)
    (f := fun p => p.1 ∪ p.2) (t := T) (fun {_} hp => h _ hp)

private theorem sum_const_patches (m t b : ℕ) :
    (∑ _C ∈ (univ : Finset (Fin (m + 1))).powersetCard t, b) = b * (m + 1).choose t := by
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

theorem split_bounds (k : RepBasis K) (hm : m + 1 = 2 * t - 1) :
    m * (m + 1).choose t ≤ (splitMasks K (m + 1) t).card ∧
    (splitMasks K (m + 1) t).card ≤ 2 * m * (m + 1).choose t := by
  rw [sum_splits, ← sum_const_patches m t m, ← sum_const_patches m t (2 * m)]
  exact ⟨sum_le_sum fun _ h => (k.split_fiber (mem_powersetCard.mp h).2 hm).1,
    sum_le_sum fun _ h => (k.split_fiber (mem_powersetCard.mp h).2 hm).2⟩

theorem split_min_iff (k : RepBasis K) (hm : m + 1 = 2 * t - 1) :
    (splitMasks K (m + 1) t).card = m * (m + 1).choose t ↔
      ∀ C : Finset (Fin (m + 1)), C.card = t → splits K t C = m := by
  rw [sum_splits, ← sum_const_patches m t m, eq_comm]
  refine (sum_eq_sum_iff_of_le fun _ h => (k.split_fiber (mem_powersetCard.mp h).2 hm).1).trans ?_
  exact ⟨fun h C hc => (h C (mem_powersetCard.mpr ⟨subset_univ _, hc⟩)).symm,
    fun h C hc => (h C (mem_powersetCard.mp hc).2).symm⟩

end HGP.RepBasis
