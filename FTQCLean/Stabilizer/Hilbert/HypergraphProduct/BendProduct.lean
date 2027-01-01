/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.ClassicalFactors

/-!
# The bend count factors over the two classical matrices

Every center has exactly two active rows. After orienting their
unordered pair once, the marked columns on those two rows recover
a unique ordered pair of subsets. Existence of a completing bend
is the only compatibility condition.
-/

open Finset Matrix CSSCode

namespace HGP

variable {R I S J M N U V : Type}
variable {H : Matrix R I F2} {K : Matrix S J F2} {d t : ℕ}
  {e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))} {X Y : Finset ((U × V) ⊕ (M × N))}
  {Z : Finset ((U × V) ⊕ (M × N))}

variable [DecidableEq M] [DecidableEq N] [DecidableEq U] [DecidableEq V]
  {p q : I × I} {C A : Finset J × Finset J}

private def place (e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N)))
    (p : I × I) (C : Finset J × Finset J) :=
  C.1.image (fun j => e (.inl (p.1, j))) ∪ C.2.image (fun j => e (.inl (p.2, j)))

private theorem mem_place {i j} : e (.inl (i, j)) ∈ place e p C ↔
    (i = p.1 ∧ j ∈ C.1) ∨ (i = p.2 ∧ j ∈ C.2) := by
  classical
  simp [place, eq_comm (a := p.1), eq_comm (a := p.2), and_comm]

private theorem place_card (e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N)))
    (C : Finset J × Finset J) (hp : p.1 ≠ p.2) :
    (place e p C).card = C.1.card + C.2.card := by
  have hi (i : I) : Function.Injective (fun j => e (.inl (i, j))) :=
    fun _ _ h => congrArg Prod.snd (Sum.inl.inj (e.injective h))
  rw [place, card_union_of_disjoint, card_image_of_injective _ (hi p.1),
    card_image_of_injective _ (hi p.2)]
  apply disjoint_left.mpr
  intro q hq hq'
  obtain ⟨i, _, rfl⟩ := mem_image.mp hq
  obtain ⟨j, _, h⟩ := mem_image.mp hq'
  exact hp (congrArg Prod.fst (Sum.inl.inj (e.injective h.symm)))

private theorem place_injective (hp : p.1 ≠ p.2) (hc : C.1.Nonempty) (hc' : C.2.Nonempty)
    (hh : place e p C = place e q A) : s(p.1, p.2) = s(q.1, q.2) := by
  obtain ⟨a, ha⟩ := hc
  obtain ⟨b, hb⟩ := hc'
  have h₁ : e (.inl (p.1, a)) ∈ place e q A :=
    hh ▸ mem_place.mpr (.inl ⟨rfl, ha⟩)
  have h₂ : e (.inl (p.2, b)) ∈ place e q A :=
    hh ▸ mem_place.mpr (.inr ⟨rfl, hb⟩)
  rw [mem_place] at h₁ h₂
  rw [Sym2.eq_iff]
  grind

private theorem colors_injective (hp : p.1 ≠ p.2) (hh : place e p C = place e p A) :
    C = A := by
  apply Prod.ext
  · ext j
    simpa only [mem_place, eq_self, true_and, hp, false_and, or_false]
      using Finset.ext_iff.mp hh (e (.inl (p.1, j)))
  · ext j
    simpa only [mem_place, eq_self, true_and, hp.symm, false_and, false_or]
      using Finset.ext_iff.mp hh (e (.inl (p.2, j)))

variable [Fintype I] [Fintype R] [Fintype J] [DecidableEq I] [DecidableEq S]
  [Fintype U] [Fintype V] [Fintype M] [Fintype N]

private theorem place_center (he : GridMap e)
    (hp : Link H p.1 p.2) (hc : C ∈ splitMasks K d t) :
    place e p C ∈ centers H K e d t := by
  obtain ⟨hn, hi, r, hr⟩ := hp
  obtain ⟨hd, ht, ⟨a, ha⟩, ⟨b, hb⟩, s, x, y, hx, hy, hh, hw, hu, hv⟩ := mem_splitMasks.mp hc
  refine mem_centers.mpr ⟨hd, (place_card e C hn).trans ht, ?_,
    ⟨p.1, p.2, r, s, x, y, hn, mem_activeSites.mp hi, hr, hx, hy, hh, hw⟩, ?_⟩
  · refine ⟨_, mem_place.mpr (.inl ⟨rfl, ha⟩), _, mem_place.mpr (.inr ⟨rfl, hb⟩),
      (he.separate _ _).mpr ⟨hn, ?_⟩⟩
    exact fun h : a = b => hv b hb (hh b (hu b (h ▸ ha)))
  · intro w h
    rcases mem_union.mp h with h | h
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      exact .inl ⟨j, rfl, hu j hj⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      exact .inr ⟨j, rfl, hv j hj⟩

private theorem center_place (he : GridMap e) (hx : X ∈ centers H K e d t) :
    ∃ p : links H, ∃ C ∈ splitMasks K d t, place e (ends p) C = X := by
  obtain ⟨hd, ht, ho, D, hD⟩ := mem_centers.mp hx
  let C := (rowMarks e X D.a, rowMarks e X D.b)
  have hX : place e (D.a, D.b) C = X := by
    apply Subset.antisymm
    · exact union_subset (image_subset_iff.mpr fun _ h => (mem_filter.mp h).2)
        (image_subset_iff.mpr fun _ h => (mem_filter.mp h).2)
    · intro v h
      rcases hD v h with ⟨j, rfl, _⟩ | ⟨j, rfl, _⟩
      · exact mem_place.mpr (.inl ⟨rfl, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
      · exact mem_place.mpr (.inr ⟨rfl, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  have hc : C.1.card + C.2.card = t := by
    rw [← place_card e C (p := (D.a, D.b)) D.ne, hX, ht]
  have ha : C.1.card < t := (rowMarks_lt he ho D.a).trans_eq ht
  have hb : C.2.card < t := (rowMarks_lt he ho D.b).trans_eq ht
  have hm : C ∈ splitMasks K d t := by
    refine mem_splitMasks.mpr ⟨hd, hc, card_pos.mp (by omega), card_pos.mp (by omega),
      D.s, D.x, D.y, D.leftCheck, D.rightCheck, D.apart, D.weight, ?_, ?_⟩
    · intro j hj
      have hh := hD (e (.inl (D.a, j))) (mem_filter.mp hj).2
      simpa [Bend.OnSegment, D.ne.symm] using hh
    · intro j hj
      have hh := hD (e (.inl (D.b, j))) (mem_filter.mp hj).2
      simpa [Bend.OnSegment, D.ne] using hh
  let p : links H := ⟨s(D.a, D.b), mem_links.mpr
    ⟨(D.a, D.b), rfl, D.ne, mem_activeSites.mpr D.active, D.r, D.edge⟩⟩
  refine ⟨p, ?_⟩
  have h : s((ends p).1, (ends p).2) = s(D.a, D.b) := (ends_spec p).1
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨C, hm, by rw [show ends p = (D.a, D.b) from Prod.ext h₁ h₂, hX]⟩
  · refine ⟨C.swap, swap_mem_splitMasks hm, ?_⟩
    rw [show ends p = (D.b, D.a) from Prod.ext h₁ h₂]
    exact (union_comm _ _).trans hX

omit [DecidableEq M] [DecidableEq N] [DecidableEq U] [DecidableEq V] in
/-- **Separation into two classical counts.** This depends only on
the marked endpoints and ignores multiplicities of completions. -/
theorem card_centers (H : Matrix R I F2) (K : Matrix S J F2) (d t : ℕ) (he : GridMap e) :
    (centers H K e d t).card = bendCount H K d t := by
  classical
  let P := ↥(links H) × ↥(splitMasks K d t)
  let g (z : P) := place e (ends z.1) z.2.val
  have hg : Function.Injective g := by
    rintro ⟨p, C⟩ ⟨q, A⟩ h
    have h₁ := (ends_spec p).2.1
    have h₂ := (mem_splitMasks.mp C.property).2.2
    have hpq := place_injective (e := e) (q := ends q) (A := A.val) h₁ h₂.1 h₂.2.1 h
    rw [(ends_spec p).1, (ends_spec q).1] at hpq
    obtain rfl := Subtype.ext hpq
    exact Prod.ext rfl (Subtype.ext (colors_injective h₁ h))
  have him : univ.image g = centers H K e d t := by
    ext X
    constructor
    · intro h
      obtain ⟨⟨p, C⟩, _, rfl⟩ := mem_image.mp h
      exact place_center he (ends_spec p).2 C.property
    · intro h
      obtain ⟨p, C, hc, hx⟩ := center_place he h
      exact mem_image.mpr ⟨(p, ⟨C, hc⟩), mem_univ _, hx⟩
  rw [← him, card_image_of_injective _ hg, card_univ, bendCount, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_coe]

end HGP
