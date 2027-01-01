/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.BitFlips

/-!
# Short bends in different Pauli sectors share at most three qubits

When the segments are in opposite blocks, any common qubit is one of
the two corners. In the same block the two columns of the transverse
bend pick at most two data qubits on the first bend. Only its corner
can supply one further qubit.
-/

open Finset Matrix CSSCode Edmonds

namespace HGP

section

variable {Q : Type} {A : Finset Q}

private theorem two_corners {x y : Q} {P R : Q → Prop}
    (h₁ : ∀ a ∈ A, a = x ∨ P a) (h₂ : ∀ a ∈ A, a = y ∨ R a)
    (h : ∀ a, P a → R a → False) : A.card ≤ 2 := by
  classical
  have hs : A ⊆ {x, y} := by
    intro a ha
    rw [mem_insert, mem_singleton]
    exact (h₁ a ha).imp_right fun hp => (h₂ a ha).resolve_right (h a hp)
  exact (card_le_card hs).trans card_le_two

end

section

variable {R I S J : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq S]
  {H : Matrix R I F2} {K : Matrix S J F2} {d t : ℕ}
  {X Y : Finset ((I × J) ⊕ (R × S))}

variable {M N U V : Type}
  [DecidableEq M] [DecidableEq N] [DecidableEq U] [DecidableEq V]
variable {e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))}
  {f : ((J × I) ⊕ (S × R)) ≃ ((U × V) ⊕ (M × N))}
  {A B : Finset ((U × V) ⊕ (M × N))}

omit [DecidableEq J] in
private theorem contains_bend (ht : 2 * t ≤ d + 1) (ha : Across A B t)
    (h : BendIn H K d e (A ∪ B)) :
    ∃ D : Bend H K d, A ⊆ D.path e := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨_, _, _, _, he⟩ := D.partition ht ha.1.le ha.2.1.le (D.path_subset_iff.mpr hD)
  exact ⟨D, he.symm ▸ subset_union_left⟩

omit [DecidableEq M] [DecidableEq N] [DecidableEq U] [DecidableEq V] in
private theorem transverse {D : Bend H K d} {E : Bend K H d}
    (ha : A ⊆ D.path e) (hb : A ⊆ E.path f)
    (he : ∀ i j, e (.inl (i, j)) = f (.inl (j, i))) : A.card ≤ 3 := by
  classical
  let p (j : J) := e (.inl (if D.x j ≠ 0 then D.a else D.b, j))
  have hs : A ⊆ {D.corner e, p E.a, p E.b} := by
    intro q hq
    rw [mem_insert, mem_insert, mem_singleton]
    rcases D.mem_path.mp (ha hq) with h | h
    · exact .inl h
    have hq' : ∃ j, p j = q := by
      rcases h with ⟨j, rfl, hx⟩ | ⟨j, rfl, hy⟩
      · exact ⟨j, by simp [p, hx]⟩
      · have hx : D.x j = 0 := Classical.byContradiction fun hx => hy (D.apart j hx)
        exact ⟨j, by simp [p, hx]⟩
    obtain ⟨j, rfl⟩ := hq'
    right
    rcases E.mem_path.mp (hb hq) with h | ⟨i, h, _⟩ | ⟨i, h, _⟩
    · simp [p, he, Bend.corner] at h
    · have h' : E.a = j := congrArg Prod.fst (Sum.inl.inj (f.injective (h.trans (he _ _))))
      exact .inl (congrArg p h'.symm)
    · have h' : E.b = j := congrArg Prod.fst (Sum.inl.inj (f.injective (h.trans (he _ _))))
      exact .inr (congrArg p h'.symm)
  exact (card_le_card hs).trans card_le_three

end

variable {R I S J : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq S]
  {H : Matrix R I F2} {K : Matrix S J F2} {d t : ℕ}
  {X Y : Finset ((I × J) ⊕ (R × S))}

/-- A common mask of an X edge and a Z edge has size at most three. -/
theorem crossing_size (ht : 2 * t ≤ d + 1)
    (hx : X ∈ cover (bitFlipGraph H K d t)) (hz : X ∈ cover (phaseFlipGraph H K d t)) :
    t ≤ 3 := by
  obtain ⟨g, hg, hx⟩ := mem_cover.mp hx
  obtain ⟨Y, rfl⟩ := Sym2.mem_iff_exists.mp hx
  obtain ⟨g, hg', hz⟩ := mem_cover.mp hz
  obtain ⟨Z, rfl⟩ := Sym2.mem_iff_exists.mp hz
  obtain ⟨ha, ha'⟩ := mem_sectorGraph.mp hg
  obtain ⟨hb, hb'⟩ := mem_sectorGraph.mp hg'
  rw [← ha.1]
  rcases ha' with h | h <;> rcases hb' with h' | h'
  all_goals
    obtain ⟨D, hD⟩ := contains_bend ht ha h
    obtain ⟨E, hE⟩ := contains_bend ht hb h'
  · exact transverse hD hE (fun _ _ => rfl)
  · refine le_trans (two_corners (fun _ h => D.mem_path.mp (hD h))
      (fun _ h => E.mem_path.mp (hE h)) ?_) (by decide)
    intro q h₁ h₂
    obtain ⟨x, rfl⟩ := h₁.data
    obtain ⟨y, hy⟩ := h₂.data
    exact Sum.inr_ne_inl hy
  · refine le_trans (two_corners (fun _ h => D.mem_path.mp (hD h))
      (fun _ h => E.mem_path.mp (hE h)) ?_) (by decide)
    intro q h₁ h₂
    obtain ⟨x, rfl⟩ := h₁.data
    obtain ⟨y, hy⟩ := h₂.data
    exact Sum.inl_ne_inr hy
  · exact transverse hD hE (fun _ _ => rfl)

end HGP
