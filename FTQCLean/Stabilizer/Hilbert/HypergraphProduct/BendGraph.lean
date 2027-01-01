/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.Layer

/-!
# Recognizing residual edges without quantum operators

Both masks of an edge escape every line. A classical line collision
would force one endpoint to be contained in the line. Thus the graph
is specified entirely by classical bends and can only be nonempty
at odd distance.
-/

open Finset Matrix CSSCode Edmonds

namespace HGP

section Line

variable {R I S J M N U V : Type}
variable {H : Matrix R I F2} {K : Matrix S J F2} {d t : ℕ}
  {e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))} {X Y : Finset ((U × V) ⊕ (M × N))}
variable [Fintype I] [Fintype J] [Fintype R] [DecidableEq I]
variable [Fintype U] [Fintype V] [Fintype M] [Fintype N]
  {C : StabCode ((U × V) ⊕ (M × N))}
variable [DecidableEq U] [DecidableEq V] [DecidableEq M] [DecidableEq N]

private theorem no_line (L : Lines C H K e) (he : GridMap e)
    (hd : C.DistGE d) (ht : 2 * t ≤ d + 1) (ha : Across X Y t) :
    ¬ LineIn H K e (X ∪ Y) := by
  classical
  intro h
  obtain ⟨i, hx⟩ := L.explains ha.1.le ha.2.1.le h
  let T := (L.line i).table t
  have small {Z : Finset ((U × V) ⊕ (M × N))} (hz : Z.card = t) (ho : OffLine Z)
      (j : T.Label) (hj : j ∈ T.labels) (hs : (T.err j).support ⊆ Z) :
      (T.err j).support.card < t := by
    by_contra! hn
    have heq := eq_of_subset_of_card_le hs (hz.le.trans hn)
    exact he.not_subset (t := t) ho L i (heq ▸ T.inside j hj)
  obtain ⟨j, hj, k, hk, he', hn, hj', hk'⟩ := hx
  have h1 := small ha.1 ha.2.2.1 j hj hj'
  have h2 := small ha.2.1 ha.2.2.2.1 k hk hk'
  have hh := (C.rivals_iff_union (T.err j).support (T.err k).support).mpr
    ⟨_, _, le_rfl, le_rfl, T.collision _ hj _ hk he' hn⟩
  exact hh (QCode.detects_iff_avoiding.mp (StabCode.distGE_codeSpace_iff.mpr hd _
    ((card_union_le ..).trans_lt (by omega))))

end Line

variable {R I S J : Type}
variable [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq S]
variable (H : Matrix R I F2) (K : Matrix S J F2) (d : ℕ)

/-- A single bend supported in a physical set, in any of the four orientations. -/
def BendsIn (W : Finset ((I × J) ⊕ (R × S))) : Prop :=
  (BendIn H K d (Equiv.refl _) W ∨ BendIn Kᵀ Hᵀ d (reverseBlocks R I S J) W) ∨
  (BendIn K H d (hgpSwapEquiv S J R I) W ∨ BendIn Hᵀ Kᵀ d (Equiv.sumComm _ _) W)

/-- At least one of the four classical pairs admits single-bend data. -/
def HasBend : Prop :=
  (Nonempty (Bend H K d) ∨ Nonempty (Bend Kᵀ Hᵀ d)) ∨
  (Nonempty (Bend K H d) ∨ Nonempty (Bend Hᵀ Kᵀ d))

variable {H K d} {t : ℕ} {X Y : Finset ((I × J) ⊕ (R × S))}

theorem edge_iff (hd : (hgp H K).toStabCode.DistGE d)
    (ht : 2 * t ≤ d + 1) :
    s(X, Y) ∈ bendGraph (hgp H K).toStabCode t ↔ Across X Y t ∧ BendsIn H K d (X ∪ Y) := by
  rw [mem_bendGraph]
  refine and_congr_right fun ha => ?_
  have hw : (X ∪ Y).card ≤ d + 1 :=
    (card_union_le ..).trans (by rw [ha.1, ha.2.1, ← two_mul]; exact ht)
  rw [short_region_iff hd hw, BendsIn, or_iff_right (no_line (rowX H K) grid_refl hd ht ha),
    or_iff_right (no_line (colX H K) grid_reverse hd ht ha),
    or_iff_right (no_line (colZ H K) grid_swap hd ht ha),
    or_iff_right (no_line (rowZ H K) grid_exchange hd ht ha)]

theorem bend_of_edge (hd : (hgp H K).toStabCode.DistGE d) (ht : 2 * t ≤ d + 1)
    (h : s(X, Y) ∈ bendGraph (hgp H K).toStabCode t) :
    d + 1 = 2 * t ∧ HasBend H K d := by
  obtain ⟨ha, hb⟩ := (edge_iff hd ht).mp h
  rcases hb with (⟨D, h⟩ | ⟨D, h⟩) | (⟨D, h⟩ | ⟨D, h⟩)
  · exact ⟨(D.partition ht ha.1.le ha.2.1.le (D.path_subset_iff.mpr h)).1, .inl (.inl ⟨D⟩)⟩
  · exact ⟨(D.partition ht ha.1.le ha.2.1.le (D.path_subset_iff.mpr h)).1, .inl (.inr ⟨D⟩)⟩
  · exact ⟨(D.partition ht ha.1.le ha.2.1.le (D.path_subset_iff.mpr h)).1, .inr (.inl ⟨D⟩)⟩
  · exact ⟨(D.partition ht ha.1.le ha.2.1.le (D.path_subset_iff.mpr h)).1, .inr (.inr ⟨D⟩)⟩

theorem leadingRisk_eq_lineLoss (hd : (hgp H K).toStabCode.DistGE d)
    (ht : 2 * t ≤ d + 1) (ht₀ : 2 ≤ t) (hb : ¬ (d + 1 = 2 * t ∧ HasBend H K d)) :
    (hgp H K).toStabCode.leadingRisk t = lineLoss H K t := by
  have he : bendGraph (hgp H K).toStabCode t = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro f h
    induction f using Sym2.ind with
    | mk X Y => exact hb (bend_of_edge hd ht h)
  rw [leadingRisk_eq hd ht ht₀, he, matchingNumber_empty, Nat.cast_zero, add_zero]

end HGP
