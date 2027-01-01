/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Panels

/-!
# The common site and the small extra panels

One data site carries all checks. Its three classes correspond to
the row, column and symbol registers. The additional panels touch
only the heavy centers of the symbol register. All error labels
of these sites are distinct from the short labels.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.PairedLatin

variable {H D W J : Type*}

def edgeAxis (b : Bool) : Track (H ⊕ D) W ↪ Vertex H D W :=
  ⟨axis b, by intro x y; simp [axis]⟩

def edgeMark : Symbol H D ↪ Vertex H D W := .inr

variable [Fintype H] [Fintype D] [Fintype W]

def common : Piece (Vertex H D W) where
  a := univ.map (edgeAxis false)
  b := univ.map (edgeAxis true)
  c := univ.map edgeMark

theorem common_valid : (common (H := H) (D := D) (W := W)).Valid := by
  refine ⟨disjoint_left.mpr ?_, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  all_goals
    intro j hj hk
    obtain ⟨x, _, rfl⟩ := mem_map.mp hj
    obtain ⟨y, _, he⟩ := mem_map.mp hk
    cases he

theorem common_price :
    (common (H := H) (D := D) (W := W)).price = Fintype.card (Vertex H D W) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, two_mul]
  simp [common, Piece.price]

variable [DecidableEq H] [DecidableEq D] [DecidableEq W]

theorem common_sign (j k : Vertex H D W) :
    common.sign j k =
      (∑ a, ∑ b, Piece.edgeSign j k (axis false a, axis true b)) +
      ∑ b, ∑ i, ∑ z, Piece.edgeSign j k (axis b i, mark z) := by
  simp only [common, Piece.sign, Piece.wedge_map, Fintype.sum_bool]
  rw [add_assoc, add_comm (∑ x, ∑ y, Piece.edgeSign j k (edgeAxis false x, edgeMark y))]
  rfl

namespace Panels

open Piece

variable [Fintype J] {M : Chords H W} (B : Panels M J)

/-- The common site and one additional site per panel. -/
def blocks (D : Type*) [Fintype D] : Option J → Piece (Vertex H D W)
    := fun i => Option.elim i common (B.panel anchor)

private theorem distinct {i : J} {a b : Fin 3}
    (ht : 4 ≤ Fintype.card (Track (H ⊕ D) W)) :
    (common (H := H) (D := D) (W := W)).cuts a ≠ (B.panel anchor i).cuts b := by
  intro he
  obtain ⟨x, hx, hx'⟩ := cut_meets (p := common (H := H) (D := D) (W := W))
    (by simpa [common] using ht) (by simpa [common] using ht) a
  rw [he] at hx
  obtain ⟨h, _, rfl⟩ := mem_map.mp (B.cut_panel _ _ _ hx)
  rcases mem_union.mp hx' with ha | hb
  · obtain ⟨u, _, hu⟩ := mem_map.mp ha
    cases hu
  obtain ⟨u, _, hu⟩ := mem_map.mp hb
  cases hu

/-- Joint large-label certificate. -/
def heavy (ht : 4 ≤ Fintype.card (Track (H ⊕ D) W)) :
    Heavy (Vertex H D W) (Option J) where
  sites := B.blocks D
  valid := by
    rintro (_ | i)
    · exact common_valid
    exact B.panel_valid _ _
  large := by
    rintro (_ | i) a
    · apply cuts_large
      · simpa [blocks, common] using ht
      simpa [blocks, common] using ht
    exact cuts_large (B.left_large _ i) (B.right_large _ i) _
  unique := by
    rintro ⟨_ | i, a⟩ ⟨_ | j, b⟩ he
    · exact Prod.ext rfl (cuts_unique common_valid
        (by simpa [common] using ht) (by simpa [common] using ht) he)
    · exact (B.distinct (i := j) (a := a) (b := b) ht he).elim
    · exact (B.distinct (i := i) (a := b) (b := a) ht he.symm).elim
    have hh : (i, a) = (j, b) := B.panel_inj (anchor (D := D)) he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    rfl

theorem heavy_price (ht : 4 ≤ Fintype.card (Track (H ⊕ D) W)) :
    ∑ i, ((B.heavy ht).sites i).price ≤ Fintype.card (Vertex H D W) + Fintype.card H := by
  rw [Fintype.sum_option]
  change (common (H := H) (D := D) (W := W)).price +
    ∑ i, (B.panel (anchor (D := D)) i).price ≤ _
  rw [common_price]
  exact Nat.add_le_add_left (B.panel_price _) _

theorem heavy_sign (ht : 4 ≤ Fintype.card (Track (H ⊕ D) W)) (j k : Vertex H D W) :
    ∑ i, ((B.heavy ht).sites i).sign j k =
      common.sign j k + ∑ b, ∑ w, edgeSign j k (anchor (M.x b w), anchor (M.y b w)) := by
  rw [Fintype.sum_option]
  exact congrArg (common.sign j k + ·) (B.panel_sign anchor j k)

end Panels

end Symp.Checks.PairedLatin
