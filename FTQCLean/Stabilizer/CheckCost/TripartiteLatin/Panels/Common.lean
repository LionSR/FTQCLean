/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Embed
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Singletons

/-!
# The common site and the extra panels

All rows take part in the common site. Every additional panel
uses only symbol rows, so a line row distinguishes each common
label from every panel label.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

variable {H X D J R : Type*} {ρ : ℕ}

def edgeLine (b : Bool) : Index H X D ↪ Row H X D ρ :=
  ⟨line b, by intro x y; simp [line]⟩

def edgeSymbol : Alphabet H X D ρ ↪ Row H X D ρ := .inr

variable [Fintype H] [Fintype D] [Fintype X]

def common : Piece (Row H X D ρ) where
  a := univ.map (edgeLine false)
  b := univ.map (edgeLine true)
  c := univ.map edgeSymbol

theorem common_valid : (common (H := H) (D := D) (ρ := ρ) (X := X)).Valid := by
  refine ⟨disjoint_left.mpr ?_, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  all_goals
    intro j hj hk
    obtain ⟨x, _, rfl⟩ := mem_map.mp hj
    obtain ⟨y, _, he⟩ := mem_map.mp hk
    cases he

theorem common_price :
    (common (H := H) (D := D) (ρ := ρ) (X := X)).price = Fintype.card (Row H X D ρ) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, two_mul]
  simp [common, Piece.price]

variable [DecidableEq H] [DecidableEq D] [DecidableEq X]

theorem common_sign (j k : Row H X D ρ) :
    common.sign j k =
      (∑ a, ∑ b, Piece.edgeSign j k (line false a, line true b)) +
      ∑ b, ∑ i, ∑ z, Piece.edgeSign j k (line b i, symbol z) := by
  simp only [common, Piece.sign, Piece.wedge_map, Fintype.sum_bool]
  rw [add_assoc, add_comm (∑ x, ∑ y, Piece.edgeSign j k (edgeLine false x, edgeSymbol y))]
  rfl

namespace Layout

open Piece

variable [Fintype J] [Fintype R] {M : Pairs H X (Slots H X D ρ)} (L : Layout M J R)

def sites : Option J → Piece (Row H X D ρ) :=
  fun i => Option.elim i common (liftSites anchor L.blocks).sites

private theorem distinct {i : J} {a b : Fin 3}
    (ht : 4 ≤ Fintype.card (Index H X D)) :
    (common (H := H) (D := D) (ρ := ρ) (X := X)).cuts a ≠
      (embed anchor (L.blocks.sites i)).cuts b := by
  intro he
  obtain ⟨x, hx, hx'⟩ := cut_meets (p := common (H := H) (D := D) (ρ := ρ) (X := X))
    (by simpa [common] using ht) (by simpa [common] using ht) a
  rw [he, embed_cuts] at hx
  obtain ⟨h, _, rfl⟩ := mem_map.mp hx
  rcases mem_union.mp hx' with ha | hb
  · obtain ⟨u, _, hu⟩ := mem_map.mp ha
    cases hu
  obtain ⟨u, _, hu⟩ := mem_map.mp hb
  cases hu

/-- The common site and all additional panels together. -/
def heavy (ht : 4 ≤ Fintype.card (Index H X D)) :
    Heavy (Row H X D ρ) (Option J) where
  sites := L.sites
  valid := by
    rintro (_ | i)
    · exact common_valid
    exact (liftSites anchor L.blocks).valid i
  large := by
    rintro (_ | i) a
    · apply cuts_large
      · simpa [sites, common] using ht
      simpa [sites, common] using ht
    exact (liftSites anchor L.blocks).large i _
  unique := by
    rintro ⟨_ | i, a⟩ ⟨_ | j, b⟩ he
    · exact Prod.ext rfl (cuts_unique common_valid
        (by simpa [common] using ht) (by simpa [common] using ht) he)
    · exact (L.distinct (i := j) (a := a) (b := b) ht he).elim
    · exact (L.distinct (i := i) (a := b) (b := a) ht he.symm).elim
    have hh : (i, a) = (j, b) := (liftSites (anchor (D := D) (ρ := ρ)) L.blocks).unique he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    rfl

theorem heavy_price (ht : 4 ≤ Fintype.card (Index H X D)) :
    ∑ i, ((L.heavy ht).sites i).price = Fintype.card (Row H X D ρ) + L.price := by
  rw [Fintype.sum_option]
  change (common (H := H) (D := D) (ρ := ρ) (X := X)).price +
    ∑ i, (embed (anchor (D := D) (ρ := ρ)) (L.blocks.sites i)).price = _
  simp only [common_price, embed_price, Layout.price]

theorem heavy_sign (ht : 4 ≤ Fintype.card (Index H X D)) (j k : Row H X D ρ) :
    ∑ i, ((L.heavy ht).sites i).sign j k =
      common.sign j k + ((∑ b, ∑ w, edgeSign j k (anchor (M.x b w), anchor (M.y b w))) +
        ∑ r, corners (L.extra r) (fun x y => edgeSign j k (anchor x, anchor y))) := by
  rw [Fintype.sum_option]
  refine congrArg (common.sign j k + ·) ?_
  change (∑ i, (embed anchor (L.blocks.sites i)).sign j k) = _
  simp only [embed_sign]
  exact L.tally _

end Layout

end Symp.Checks.TripartiteLatin
