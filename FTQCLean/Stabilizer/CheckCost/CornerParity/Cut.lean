/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.CornerParity.Occupied

/-!
# The two edges of a triangle crossing a Pauli cut

If a site repeats all three locally anticommuting pairs, the
three rows have three different nonidentity Pauli values at
that site. Any one of its three syndrome cuts must therefore
separate two of the pairs.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {p : ι}

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem split_three {a b c : κ} (t : Fin 3)
    (hx : cross g p a c ≠ 0) (hz : cross g p b c ≠ 0) (hy : cross g p a b ≠ 0) :
    let f := columns g (p, t)
    (f a ≠ f c ∧ f b ≠ f c) ∨ (f a ≠ f c ∧ f a ≠ f b) ∨ (f b ≠ f c ∧ f a ≠ f b) := by
  have h : ∀ x z y w u v : F2, ∀ t : Fin 3, x * v + u * z ≠ 0 → y * v + u * w ≠ 0 →
      x * w + y * z ≠ 0 →
      let a := triple x z t
      let b := triple y w t
      let c := triple u v t
      (a ≠ c ∧ b ≠ c) ∨ (a ≠ c ∧ a ≠ b) ∨ (b ≠ c ∧ a ≠ b) := by decide
  have hh := h _ _ _ _ _ _ t hx hz hy
  fin_cases t <;> exact hh

/-- Pairs going from one on-site syndrome to its complement
among the rows that see this site. -/
def bridges (g : κ → Symp ι F2) (p : ι) (t : Fin 3) : Finset (Finset κ) :=
  let A := labels g (p, t)
  (A ×ˢ (active g p \ A)).image fun q => {q.1, q.2}

theorem bridges_bound (g : κ → Symp ι F2) (p : ι) (t : Fin 3) :
    #(bridges g p t) ≤ #(labels g (p, t)) * (siteLoad g p - #(labels g (p, t))) := by
  apply card_image_le.trans
  rw [card_product, card_sdiff_of_subset (label_active _ _ _)]
  exact le_rfl

private theorem bridge {a b : κ} {t : Fin 3} (h : cross g p a b ≠ 0)
    (hne : columns g (p, t) a ≠ columns g (p, t) b) :
    {a, b} ∈ bridges g p t := by
  have ha : a ∈ active g p := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra hn
    obtain ⟨hx, hz⟩ := notMem_support.mp hn
    simp [cross, hx, hz] at h
  have hb : b ∈ active g p := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra hn
    obtain ⟨hx, hz⟩ := notMem_support.mp hn
    simp [cross, hx, hz] at h
  by_cases he : columns g (p, t) a = 0
  · have hh : columns g (p, t) b ≠ 0 := fun hh => hne (he.trans hh.symm)
    rw [Finset.pair_comm]
    exact mem_image.mpr ⟨(b, a), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hh⟩,
      mem_sdiff.mpr ⟨ha, fun h => (mem_filter.mp h).2 he⟩⟩, rfl⟩
  have hh : columns g (p, t) b = 0 := by
    by_contra hn
    exact hne ((F2.eq_one_of_ne_zero he).trans (F2.eq_one_of_ne_zero hn).symm)
  exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, he⟩,
    mem_sdiff.mpr ⟨hb, fun h => (mem_filter.mp h).2 hh⟩⟩, rfl⟩

/-- Positions of the three labels that land in `E`. -/
def hits (g : κ → Symp ι F2) (E : Finset (Finset κ)) (i : ι) :=
  univ.filter fun t => labels g (i, t) ∈ E

theorem two_bridges {a b c : κ} {i : ι} (t : Fin 3)
    (ha : labels g (i, 0) = {a, c}) (hb : labels g (i, 1) = {b, c})
    (hc : labels g (i, 2) = {a, b})
    (hx : cross g p a c ≠ 0) (hz : cross g p b c ≠ 0) (hy : cross g p a b ≠ 0) :
    2 ≤ #(hits g (bridges g p t) i) := by
  let E := bridges g p t
  have hh (u : Fin 3) {x y : κ} (he : labels g (i, u) = {x, y}) (h : cross g p x y ≠ 0)
      (hn : columns g (p, t) x ≠ columns g (p, t) y) : u ∈ hits g E i :=
    mem_filter.mpr ⟨mem_univ _, by rw [he]; exact bridge h hn⟩
  apply one_lt_card.mpr
  rcases split_three t hx hz hy with h | h | h
  · exact ⟨0, hh 0 ha hx h.1, 1, hh 1 hb hz h.2, by decide⟩
  · exact ⟨0, hh 0 ha hx h.1, 2, hh 2 hc hy h.2, by decide⟩
  exact ⟨1, hh 1 hb hz h.1, 2, hh 2 hc hy h.2, by decide⟩

end Symp.Checks.Corners
