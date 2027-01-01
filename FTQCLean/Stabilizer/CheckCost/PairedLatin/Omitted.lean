/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Chords

/-!
# Filling all the off-diagonal cells

New combinatorial lemma. With `u` centers, each of the three
parts has size `u`. At most `(u-4)/4` centers may be designated
as heavy. Reserve those and the extra symbol first, then split
the remaining graph into three Latin fillings. Two independent
permutations match the leaf symbols and one permutes ordinary
centers.
-/

open Finset BipartiteEdgeColoring
open BipartiteEdgeColoring.PartialLatin

namespace Symp.Checks.PairedLatin

abbrev Symbol (H D : Type*) := Option H ⊕ D ⊕ (H ⊕ D) ⊕ (H ⊕ D)

/-- A specified ordinary center position. -/
def ordinary {H D W : Type*} : D ↪ Track (H ⊕ D) W :=
  Function.Embedding.inr.trans inner

variable {H D W : Type*} [DecidableEq H] [DecidableEq D] [DecidableEq W]
  [Fintype H] [Fintype D] [Fintype W] (M : Chords H W)

theorem demands (hw : Fintype.card W = Fintype.card (H ⊕ D)) (b : Bool) (x : Track (H ⊕ D) W) :
    demand ordinary x + demand inner x + demand outer x +
      Fintype.card (Option H) + (if free x then 0 else 1) =
    Fintype.card (Track (H ⊕ D) W) +
      #(univ.filter fun z => x ∈ M.omitAt D b z) := by
  rw [Fintype.card_sum] at hw
  have h₁ := demand_add ordinary x
  have h₂ := demand_add inner x
  have h₃ := demand_add outer x
  rcases x with p | (h | d) | w
  · have hh : #(univ.filter fun z => outer p ∈ M.omitAt D b z) = 0 := by simp
    erw [hh]
    simp [demand, ordinary, outer, inner, free, Track, Fintype.card_sum] at h₁ h₂ h₃ ⊢
    omega
  · have hh : #(univ.filter fun z => inner (.inl h) ∈ M.omitAt D b z) = 1 := by
      have he : (univ.filter fun z => inner (.inl h) ∈ M.omitAt D b z) = {some h} := by
        ext; simp
      rw [he, card_singleton]
    erw [hh]
    simp [demand, ordinary, outer, inner, free, Track, Fintype.card_sum] at h₁ h₂ h₃ ⊢
    omega
  · have hh : #(univ.filter fun z => inner (.inr d) ∈ M.omitAt D b z) = 0 := by simp
    erw [hh]
    simp [demand, ordinary, outer, inner, free, Track, Fintype.card_sum] at h₁ h₂ h₃ ⊢
    omega
  have hh := M.patch_missing (D := D) b w
  erw [hh]
  simp [demand, ordinary, outer, inner, free, Track, Fintype.card_sum] at h₁ h₂ h₃ ⊢
  omega

/-- The missing rows for each symbol. -/
def missingLeft : Symbol H D → Finset (Track (H ⊕ D) W) :=
  Sum.elim (M.omitAt D false) (Sum.elim (fun d => {ordinary d})
    (Sum.elim (fun p => {inner p}) (fun p => {outer p})))

/-- The missing columns, after permuting the three ordinary parts. -/
def missingRight (σ : Equiv.Perm D) (τ ν : Equiv.Perm (H ⊕ D)) :
    Symbol H D → Finset (Track (H ⊕ D) W) :=
  Sum.elim (M.omitAt D true) (Sum.elim (fun d => {ordinary (σ d)})
    (Sum.elim (fun p => {outer (τ p)}) (fun p => {inner (ν p)})))

/-- An ordinary partial Latin rectangle together with the three
bijections that identify its missing positions. -/
structure Filling (D : Type*) [Fintype D] [DecidableEq D] where
  σ : Equiv.Perm D
  τ : Equiv.Perm (H ⊕ D)
  ν : Equiv.Perm (H ⊕ D)
  latin : PartialLatin (board (H ⊕ D) W) (missingLeft M) (missingRight M σ τ ν)

theorem exists_filling (hw : Fintype.card W = Fintype.card (H ⊕ D))
    (hh : 4 * Fintype.card H + 4 ≤ Fintype.card W) : Nonempty (Filling M D) := by
  let n := 3 * Fintype.card W
  have hn : Fintype.card (Track (H ⊕ D) W) = n := by
    rw [Fintype.card_sum, Fintype.card_sum (α := H ⊕ D) (β := W), ← hw]
    unfold n
    omega
  obtain ⟨Q, hq, ⟨F⟩⟩ := prescribed (d := 1) (board (H ⊕ D) W)
    (M.omitAt D false) (M.omitAt D true) hn hn M.omit_balance
    (fun z => by
      have := M.omit_bound (D := D) false z
      rw [Fintype.card_option]
      unfold n
      omega)
    (fun x => by have := board_row x; split_ifs at this <;> omega)
    (fun y => by have := board_col y; split_ifs at this <;> omega)
  have hd : n + 4 ≤ 4 * Fintype.card D := by
    rw [Fintype.card_sum] at hw
    unfold n
    omega
  have hp : n + 4 ≤ 4 * Fintype.card (H ⊕ D) := by rw [← hw]; unfold n; omega
  obtain ⟨σ, τ, ν, ⟨G⟩⟩ := three (board (H ⊕ D) W \ Q) ordinary ordinary inner outer outer inner
    hn hn hd hp hp (fun x => by
      have := F.row_total x
      have := degL_sdiff hq x
      have := board_row x
      have := demands M hw false x
      omega) (fun y => by
      have := F.col_total y
      have := degR_sdiff hq y
      have := board_col y
      have := demands M hw true y
      omega)
  exact ⟨σ, τ, ν, F.append hq G⟩

end Symp.Checks.PairedLatin
