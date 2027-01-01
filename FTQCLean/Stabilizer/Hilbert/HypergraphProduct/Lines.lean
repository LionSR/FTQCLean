/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.Carrier
import FTQCLean.Stabilizer.Hilbert.Recovery.SyndromeMatching

/-!
# Classical tables on the four families of HGP lines

Any active coordinate indexes a distinct logical line. The labels are
classical errors and the keys are their classical syndromes. The same
construction works on each block in either Pauli sector.
-/

open Finset Matrix CSSCode

namespace HGP

variable {R I S J : Type} {H : Matrix R I F2} {K : Matrix S J F2} {d : ℕ}
variable [Fintype I] [Fintype J] [Fintype R] [DecidableEq I] [DecidableEq J]
variable {Q : Type} [Fintype Q] {e : ((I × J) ⊕ (R × S)) ≃ Q}
  {C : StabCode Q} {t : ℕ} {X Y : Finset Q}

/-- All active rows in one orientation of the product. -/
structure Lines (C : StabCode Q) (H : Matrix R I F2) (K : Matrix S J F2)
    (e : ((I × J) ⊕ (R × S)) ≃ Q) where
  line : H.activeSites → C.BinaryLine K
  embed : ∀ i j, (line i).embed j = e (Sum.inl (i.val, j))

namespace Lines

omit [Fintype Q] [Fintype R] [Fintype I] [Fintype J] [DecidableEq J] in
private theorem mark (i : I) (v : J → F2) (q : Q) :
    (hgpLogicalX R S i v ∘ e.symm) q ≠ 0 ↔
      ∃ j, e (Sum.inl (i, j)) = q ∧ v j ≠ 0 := by
  obtain ⟨p, rfl⟩ := e.surjective q
  rcases p with ⟨a, b⟩ | p
  · by_cases h : a = i
    · simp [hgpLogicalX, h]
    · simp [hgpLogicalX, h, Ne.symm h]
  · simp [hgpLogicalX]

section

variable [Fintype S] [DecidableEq S]

/-- Transport the canonical X-line vectors through a coordinate
equivalence and a choice of Pauli type. -/
def ofSector (e : ((I × J) ⊕ (R × S)) ≃ Q) (P : (Q → F2) → Pauli Q)
    (hp : ∀ v q, q ∈ (P v).support ↔ v q ≠ 0)
    (hl : ∀ v w, Sector H K ((w - v) ∘ e) →
      (P v)⁻¹ * P w ∈ C.normalizer ∧ ((P v)⁻¹ * P w).toSymp ∉ C.hat) :
    Lines C H K e where
  line i := {
    embed := ⟨fun j => e (Sum.inl (i.val, j)), by
      intro a b h
      simpa using h⟩
    err := fun v => P (hgpLogicalX R S i.val v ∘ e.symm)
    mark := fun v q => (hp _ q).trans (mark _ _ _)
    logical := by
      intro x y h hn
      apply hl
      obtain ⟨u, hu, hi⟩ := mem_activeSites.mp i.property
      have he : ((hgpLogicalX R S i.val y ∘ e.symm - hgpLogicalX R S i.val x ∘ e.symm) ∘ e)
          = hgpLogicalX R S i.val (y - x) := by
        funext q
        rcases q with ⟨a, b⟩ | q
        · by_cases ha : a = i.val <;> simp [hgpLogicalX, ha]
        · simp [hgpLogicalX]
      rw [he]
      exact sector_line hu hi (by rw [← neg_sub, mulVec_neg, h, neg_zero])
        (sub_ne_zero.mpr hn.symm) }
  embed _ _ := rfl

def ofX {D : CSSCode Q} (e : ((I × J) ⊕ (R × S)) ≃ Q)
    (h : ∀ v, Sector H K (v ∘ e) → v ∈ D.C_Z.dual ∧ v ∉ D.C_X) :
    Lines D.toStabCode H K e :=
  ofSector e Pauli.ofX (by simp) (by
    intro v w hv
    obtain ⟨hm, hn⟩ := h _ hv
    rw [GenPauli.ofX_inv, ← GenPauli.ofX_add, add_comm, ← sub_eq_add_neg,
      ofX_mem_normalizer_toStabCode_iff, mem_hat_toStabCode]
    exact ⟨hm, fun h => hn h.1⟩)

def ofZ {D : CSSCode Q} (e : ((I × J) ⊕ (R × S)) ≃ Q)
    (h : ∀ v, Sector H K (v ∘ e) → v ∈ D.C_X.dual ∧ v ∉ D.C_Z) :
    Lines D.toStabCode H K e :=
  ofSector e Pauli.ofZ (by simp) (by
    intro v w hv
    obtain ⟨hm, hn⟩ := h _ hv
    rw [GenPauli.ofZ_inv, ← GenPauli.ofZ_add, add_comm, ← sub_eq_add_neg,
      ofZ_mem_normalizer_toStabCode_iff, mem_hat_toStabCode]
    exact ⟨hm, fun h => hn h.2⟩)

end

variable (L : Lines C H K e)

theorem mem_sites (i : H.activeSites) (q : Q) :
    q ∈ ((L.line i).table t).sites ↔ ∃ j, e (Sum.inl (i.val, j)) = q := by
  change q ∈ univ.map (L.line i).embed ↔ _
  simp [Finset.mem_map, L.embed]

theorem explains [DecidableEq Q] (hx : X.card ≤ t) (hy : Y.card ≤ t) (h : LineIn H K e (X ∪ Y)) :
    ∃ i : H.activeSites, ((L.line i).table t).Explains X Y := by
  obtain ⟨i, hi, c, hc, hn, hs⟩ := h
  refine ⟨⟨i, hi⟩, (L.line _).explains t hx hy hc hn fun j hj => ?_⟩
  rw [L.embed]
  exact hs j hj

/-- Every size-`t` part of a lighter-than-`2t` word on an active row
is forced, even when it also participates in an off-row ambiguity. -/
theorem forces {i : I} (hi : i ∈ H.activeSites) {c : J → F2}
    (hc : K *ᵥ c = 0) (hn : c ≠ 0) (hw : hammingNorm c < 2 * t) (hx : X.card = t)
    (hs : ∀ q ∈ X, ∃ j, e (Sum.inl (i, j)) = q ∧ c j ≠ 0) :
    ((L.line ⟨i, hi⟩).table t).Forces X := by
  classical
  let U := (univ.filter fun j => c j ≠ 0).map (L.line ⟨i, hi⟩).embed
  have hX : X ⊆ U := by
    intro q hq
    obtain ⟨j, rfl, hj⟩ := hs q hq
    exact Finset.mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, L.embed _ _⟩
  have hy : (U \ X).card < t := by
    rw [card_sdiff_of_subset hX, hx, show U.card = hammingNorm c by unfold U; rw [card_map]; rfl]
    omega
  refine ⟨U \ X, hy, (L.line _).explains t hx.le hy.le hc hn ?_⟩
  rw [union_sdiff_of_subset hX]
  exact fun j hj => mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, hj⟩)

end Lines

end HGP
