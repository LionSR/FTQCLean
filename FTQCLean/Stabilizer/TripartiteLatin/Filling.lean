/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TripartiteLatin.Omissions

/-!
# Latin filling with additional endpoint symbols

Heavy symbols are placed by dense matchings. The remaining
three alphabets can be assigned in a single application of
the balanced three-family factorization. Its permutations
are kept to identify the two leaves of each star.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin
open BipartiteEdgeColoring BipartiteEdgeColoring.PartialLatin

variable {H X D : Type*} [DecidableEq H] [DecidableEq X] [DecidableEq D]
  [Fintype H] [Fintype X] [Fintype D] {M : Pairs H X (Outer H X D)}

omit [DecidableEq H] [DecidableEq X] [DecidableEq D] in
theorem index_count : Fintype.card (Index H X D) =
    3 * Fintype.card (H ⊕ D) + 2 * Fintype.card X := by
  simp only [Index, Track, Outer, Fintype.card_sum]
  omega

omit [DecidableEq H] [DecidableEq X] [DecidableEq D] in
theorem alphabet_count : Fintype.card (Alphabet H X D) = Fintype.card (Index H X D) + 1 := by
  rw [index_count]
  simp only [Alphabet, Hub, Fintype.card_option, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool]
  omega

variable (M)

theorem demands (b : Bool) (i : Index H X D) :
    demand basic i + demand middle i + demand first i +
      Fintype.card (Option (Hub H X)) + (if free i then 0 else 1) =
    Fintype.card (Index H X D) + #(univ.filter fun z => i ∈ M.absent b z) := by
  have h₁ := demand_add basic i
  have h₂ := demand_add middle i
  have h₃ := demand_add first i
  rw [index_count]
  rcases i with (p | x) | ((h | d) | x) | p
  case' inl.inl =>
    have hh : #(univ.filter fun z => first p ∈ M.absent b z) = 0 := by simp
    erw [hh]
  case' inl.inr =>
    have hh : #(univ.filter fun z => outer (.inr x) ∈ M.absent b z) = 1 := by simp [filter_eq']
    erw [hh]
  case' inr.inl.inl.inl =>
    have hh : #(univ.filter fun z => middle (.inl h) ∈ M.absent b z) = 1 := by
      have he : (univ.filter fun z => middle (.inl h) ∈ M.absent b z) =
          {some (.inl h)} := by ext; simp
      rw [he, card_singleton]
    erw [hh]
  case' inr.inl.inl.inr =>
    have hh : #(univ.filter fun z => middle (.inr d) ∈ M.absent b z) = 0 := by simp
    erw [hh]
  case' inr.inl.inr => erw [M.edge_count b (.inr x)]
  case' inr.inr => erw [M.edge_count b (.inl p)]
  all_goals
    simp [demand, basic, first, middle, outer, PairedLatin.inner, free,
      Hub, Fintype.card_sum] at h₁ h₂ h₃ ⊢
    omega

def missingL : Alphabet H X D → Finset (Index H X D) :=
  Sum.elim (M.absent false) (Sum.elim (fun d => {basic d})
    (Sum.elim (fun p => {middle p}) (fun p => {first p})))

def missingR (σ : Equiv.Perm D) (τ ν : Equiv.Perm (H ⊕ D)) :
    Alphabet H X D → Finset (Index H X D) :=
  Sum.elim (M.absent true) (Sum.elim (fun d => {basic (σ d)})
    (Sum.elim (fun p => {first (τ p)}) (fun p => {middle (ν p)})))

/-- A coloring with the required holes in each symbol. -/
structure Filling where
  σ : Equiv.Perm D
  τ : Equiv.Perm (H ⊕ D)
  ν : Equiv.Perm (H ⊕ D)
  latin : PartialLatin (board (Outer H X D) (H ⊕ D)) (missingL M) (missingR M σ τ ν)

theorem fill (hh : 4 * Fintype.card H + 2 * Fintype.card X + 4 ≤ Fintype.card (H ⊕ D)) :
    Nonempty (Filling M) := by
  let n := Fintype.card (Index H X D)
  have hn : n = 3 * Fintype.card (H ⊕ D) + 2 * Fintype.card X := index_count
  obtain ⟨Q, hq, ⟨F⟩⟩ := prescribed (n := n) (d := 1) (board (Outer H X D) (H ⊕ D))
    (M.absent false) (M.absent true) rfl rfl M.absent_balance
    (fun z => by
      have := M.absent_le z false
      rw [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
      rw [Fintype.card_sum] at this
      omega)
    (fun x => by have := board_row x; unfold n Index; split_ifs at this <;> omega)
    (fun y => by have := board_col y; unfold n Index; split_ifs at this <;> omega)
  have hp : n + 4 ≤ 4 * Fintype.card (H ⊕ D) := by omega
  have hd : n + 4 ≤ 4 * Fintype.card D := by rw [Fintype.card_sum] at hn hh; omega
  obtain ⟨σ, τ, ν, ⟨G⟩⟩ := three (board (Outer H X D) (H ⊕ D) \ Q)
    basic basic middle first first middle rfl rfl hd hp hp (fun x => by
      have := F.row_total x
      have := degL_sdiff hq x
      have := board_row x
      have := demands M false x
      unfold Index at this
      omega) (fun y => by
      have := F.col_total y
      have := degR_sdiff hq y
      have := board_col y
      have := demands M true y
      unfold Index at this
      omega)
  exact ⟨σ, τ, ν, F.append hq G⟩

end Symp.Checks.TripartiteLatin
