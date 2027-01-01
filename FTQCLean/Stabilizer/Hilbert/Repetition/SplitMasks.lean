/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Repetition.Restrictions

/-!
# Every repetition basis supplies many distinct two-color masks

A nonzero restriction to the non-anchor sites and its color swap
give two different masks on the same chosen columns. Distinct
restrictions stay distinct and different sets of columns cannot
overlap. This makes the lower bound uniform in the check basis.
-/

open Finset Matrix CSSCode

namespace HGP.RepBasis

variable {m d t : ℕ} {H K : Matrix (Fin m) (Fin (m + 1)) F2}
  {C : Finset (Fin (m + 1))} {a : Fin (m + 1)}

private def paint (D : Finset (Fin (m + 1))) (v : D → F2) :=
  (univ.filter fun j => v j ≠ 0).image Subtype.val

private theorem painted {D : Finset (Fin (m + 1))} {v : D → F2} {i : D} :
    i.val ∈ paint D v ↔ v i ≠ 0 := by
  simp [paint]

private theorem paint_injective (D : Finset (Fin (m + 1))) : Function.Injective (paint D) := by
  intro v w h
  funext i
  have hh : v i ≠ 0 ↔ w i ≠ 0 := by rw [← painted, ← painted, h]
  rcases eq_or_ne (v i) 0 with hv | hv
  · exact hv.trans (of_not_not fun h' => hh.mpr h' hv).symm
  · exact (F2.eq_one_of_ne_zero hv).trans (F2.eq_one_of_ne_zero (hh.mp hv)).symm

private theorem paint_subset (D : Finset (Fin (m + 1))) (v : D → F2) : paint D v ⊆ D := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := mem_image.mp hj
  exact i.property

private theorem paint_pair (k : RepBasis K) (ha : a ∈ C) (ht : C.card = t)
    (hm : m + 1 = 2 * t - 1) {x : Fin (m + 1) → F2} {s : Fin m}
    (hc : K *ᵥ x = Pi.single s 1) (hx : x a = 0)
    (v : C.erase a → F2) (hv : v ≠ 0) (he : ∀ i, v i = x i.val) :
    (paint (C.erase a) v, C \ paint (C.erase a) v) ∈ splitMasks K (m + 1) t := by
  let A := paint (C.erase a) v
  have hs : A ⊆ C.erase a := paint_subset _ _
  have hu : K *ᵥ 1 = 0 :=
    (repetition_kernel (Eq.trans k (ofCheck_openRepCheck_eq_span m)) _).mpr (.inr rfl)
  have hl : A.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact ⟨i.val, painted.mpr hi⟩
  have hr : a ∈ C \ A := mem_sdiff.mpr ⟨ha, fun h => notMem_erase _ _ (hs h)⟩
  refine mem_splitMasks.mpr ⟨by omega, (add_comm _ _).trans
    ((card_sdiff_add_card_eq_card (hs.trans (erase_subset ..))).trans ht), hl, ⟨_, hr⟩,
    s, x, x + 1, hc, by rw [mulVec_add, hc, hu, add_zero], ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [Pi.add_apply, F2.eq_one_of_ne_zero hj, Pi.one_apply, F2.add_self]
  · have heq : x + x = 0 := funext fun _ => F2.add_self _
    rw [← add_assoc, heq, zero_add]
    simp [hammingNorm]
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact he i ▸ (mem_filter.mp hi).2
  · intro j hj
    obtain ⟨hj, hn⟩ := mem_sdiff.mp hj
    have hz : x j = 0 := by
      rcases eq_or_ne j a with rfl | hh
      · exact hx
      let i : C.erase a := ⟨j, mem_erase.mpr ⟨hh, hj⟩⟩
      exact of_not_not fun h => hn (painted.mpr (show v i ≠ 0 by rw [he]; exact h))
    simp [hz]

/-- The distinct nonzero restrictions of the columns to a marked set. -/
def traces {I S : Type} [Fintype S] (X : Matrix I S F2) (D : Finset I) :=
  (univ.image (X.submatrix (fun i : D => i.val) id).col).erase 0

variable {X : Matrix (Fin (m + 1)) (Fin m) F2}

private theorem recover_color (k : RepBasis K) (hx : K * X = 1) (hx' : ∀ s, X a s = 0)
    {A B : Finset (Fin (m + 1))} {s : Fin m} {x : Fin (m + 1) → F2}
    (hu : A ∪ B = C) (ha : A.Nonempty) (hc : K *ᵥ x = Pi.single s 1)
    (hz : x a = 0) (h₁ : ∀ j ∈ A, x j ≠ 0) (h₂ : ∀ j ∈ B, x j = 0) :
    ∃ v ∈ traces X (C.erase a), paint (C.erase a) v = A ∧ C \ paint (C.erase a) v = B := by
  let D := C.erase a
  let L := X.submatrix (fun i : D => i.val) id
  have he : X.col s = x := by
    rw [← mulVec_single_one, ← hc, k.normalized_solve hx hx' hz]
  have hv (i : D) : L.col s i = x i.val := congrFun he i.val
  have hp : paint D (L.col s) = A := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      have hi' := (mem_erase.mp i.property).2
      rw [← hu, mem_union] at hi'
      exact hi'.resolve_right fun h => (mem_filter.mp hi).2 ((hv i).trans (h₂ _ h))
    · intro hj
      have hj' : j ∈ D := mem_erase.mpr
        ⟨fun e => h₁ _ hj ((congrArg x e).trans hz), hu ▸ mem_union_left B hj⟩
      exact (painted (i := (⟨j, hj'⟩ : D)) (v := L.col s)).mpr (by rw [hv]; exact h₁ _ hj)
  have hn : L.col s ≠ 0 := by
    intro h
    rw [h] at hp
    have hh : A = ∅ := by rw [← hp]; simp [paint]
    exact ha.ne_empty hh
  refine ⟨L.col s, mem_erase.mpr ⟨hn, mem_image_of_mem _ (mem_univ s)⟩, hp, ?_⟩
  rw [hp, ← hu, union_sdiff_left]
  exact sdiff_eq_self_of_disjoint (disjoint_left.mpr fun j hj hj' => h₁ j hj' (h₂ j hj))

/-- For each marked anchor, the distinct restricted inverse columns
count the unordered cuts exactly. -/
theorem split_fiber_eq (k : RepBasis K) (ha : a ∈ C) (ht : C.card = t)
    (hm : m + 1 = 2 * t - 1) (hx : K * X = 1) (hx' : ∀ s, X a s = 0) :
    ((splitMasks K (m + 1) t).filter fun P => P.1 ∪ P.2 = C).card =
      2 * (traces X (C.erase a)).card := by
  let D := C.erase a
  let L := X.submatrix (fun i : D => i.val) id
  let T := (univ.image L.col).erase 0
  let P (v : D → F2) := (paint D v, C \ paint D v)
  have hp : Function.Injective P := fun _ _ h => paint_injective D (congrArg Prod.fst h)
  have hpair (v) (hv : v ∈ T) : P v ∈ splitMasks K (m + 1) t := by
    obtain ⟨hn, h⟩ := mem_erase.mp hv
    obtain ⟨s, _, rfl⟩ := mem_image.mp h
    have hc : K *ᵥ X.col s = Pi.single s 1 := by
      rw [← mulVec_single_one, mulVec_mulVec, hx, one_mulVec]
    exact paint_pair k ha ht hm hc (hx' s) _ hn (fun _ => rfl)
  have hs (v) : (P v).1 ∪ (P v).2 = C :=
    union_sdiff_of_subset ((paint_subset D v).trans (erase_subset ..))
  have hdis : Disjoint (T.image P) (T.image (Prod.swap ∘ P)) := by
    rw [disjoint_left]
    intro p h h'
    obtain ⟨v, _, rfl⟩ := mem_image.mp h
    obtain ⟨u, _, he⟩ := mem_image.mp h'
    have hn (v) : a ∉ paint D v := fun h => notMem_erase _ _ (paint_subset D v h)
    have hh : a ∈ (P v).1 := by rw [← he]; exact mem_sdiff.mpr ⟨ha, hn u⟩
    exact hn v hh
  have hcard : (T.image P ∪ T.image (Prod.swap ∘ P)).card = 2 * T.card := by
    rw [card_union_of_disjoint hdis, card_image_of_injective _ hp,
      card_image_of_injective _ (Prod.swap_injective.comp hp), two_mul]
  change _ = 2 * T.card
  rw [← hcard]
  apply congrArg Finset.card
  apply Subset.antisymm
  · rintro ⟨A, B⟩ h
    obtain ⟨hh, hu⟩ := mem_filter.mp h
    obtain ⟨_, _, hA, hB, s, x, y, hc, hc', he, _, h₁, h₂⟩ := mem_splitMasks.mp hh
    by_cases hz : x a = 0
    · obtain ⟨v, hv, h₃, h₄⟩ := k.recover_color hx hx' hu hA hc hz h₁
        (fun j hj => of_not_not fun h => h₂ j hj (he j h))
      exact mem_union_left _ (mem_image.mpr ⟨v, hv, Prod.ext h₃ h₄⟩)
    · obtain ⟨v, hv, h₃, h₄⟩ := k.recover_color hx hx' ((union_comm _ _).trans hu) hB hc'
        (he _ hz) h₂ (fun j hj => he j (h₁ j hj))
      exact mem_union_right _ (mem_image.mpr ⟨v, hv, Prod.ext h₄ h₃⟩)
  intro p h
  rcases mem_union.mp h with h | h
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨hpair v hv, hs v⟩
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨swap_mem_splitMasks (hpair v hv), (union_comm _ _).trans (hs v)⟩

end HGP.RepBasis
