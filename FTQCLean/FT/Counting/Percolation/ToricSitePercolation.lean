/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Percolation.SitePaths
import FTQCLean.FT.Counting.Percolation.ToricPercolation

/-!
# Site obstructions to a winding cycle on a torus

A missing edge may be caused by either endpoint. A winding dual
obstruction then gives a connected set of marked primal sites meeting
all transverse cuts. Follow a shortest path inside the marked set to an
opposite cut. After the first step only five of eight neighbours can
continue the path, since the previous two closed neighbourhoods overlap
in at least four sites. This pays only once for every distinct marked site.
-/

open Finset LabelledCycles

namespace Toric.Percolation.Sites

variable {L : ℕ}

private def row (i : Fin L) : Finset (Fin L) := {i,finRotate L i,(finRotate L).symm i}

private theorem row_self (i : Fin L) : i ∈ row i := mem_insert_self ..

private theorem row_symm {i j : Fin L} (h : j ∈ row i) : i ∈ row j := by
  simp only [row,mem_insert,mem_singleton] at *
  rcases h with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inr (Equiv.symm_apply_apply _ _).symm)
  · exact .inr (.inl (Equiv.apply_symm_apply _ _).symm)

private theorem row_size (i : Fin L) : (row i).card ≤ 3 := by
  unfold row
  exact (card_insert_le ..).trans (Nat.add_le_add_right (card_le_two ..) _)

private theorem row_overlap (hL : 2 ≤ L) {i j : Fin L} (h : j ∈ row i) :
    2 ≤ (row j ∩ row i).card := by
  by_cases e : i = j
  · subst j
    rw [inter_self]
    have hs : {i,finRotate L i} ⊆ row i :=
      insert_subset (row_self i) (singleton_subset_iff.mpr
        (mem_insert_of_mem (mem_insert_self ..)))
    simpa [-finRotate_apply,(rotate_ne hL i).symm] using card_le_card hs
  · have hs : {i,j} ⊆ row j ∩ row i :=
      insert_subset (mem_inter.mpr ⟨row_symm h,row_self i⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨row_self j,h⟩))
    simpa [e] using card_le_card hs

private def box (x : Site L) := row x.1 ×ˢ row x.2

private def graph (L : ℕ) : SimpleGraph (Site L) where
  Adj x y := x ≠ y ∧ y ∈ box x
  symm := ⟨fun _ _ h => ⟨h.1.symm,mem_product.mpr
    ⟨row_symm (mem_product.mp h.2).1,row_symm (mem_product.mp h.2).2⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem nb (x y : Site L) : y ∈ box x ↔ (graph L).Adj x y ∨ y = x := by
  by_cases e : y = x
  · subst y
    exact iff_of_true (mem_product.mpr ⟨row_self _,row_self _⟩) (.inr rfl)
  exact ⟨fun h => .inl ⟨Ne.symm e,h⟩, fun h => (h.resolve_right e).2⟩

private theorem size (x : Site L) : (box x).card ≤ 9 := by
  rw [box, card_product]
  exact Nat.mul_le_mul (row_size _) (row_size _)

private theorem first (x : Site L) : (box x \ {x}).card ≤ 8 := by
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr ((nb x x).mpr (.inr rfl))),card_singleton]
  have := size x
  omega

private theorem step (hL : 2 ≤ L) (x : Site L) (y : Site L) (hy : y ∈ box x) :
    (box y \ box x).card ≤ 5 := by
  have overlap : 4 ≤ (box y ∩ box x).card := by
    rw [box, box, product_inter_product, card_product]
    exact Nat.mul_le_mul (row_overlap hL (mem_product.mp hy).1)
      (row_overlap hL (mem_product.mp hy).2)
  have := card_sdiff_add_card_inter (box y) (box x)
  have := size y
  omega

private def axis (o : Bool) (x : Site L) := if o then x.2 else x.1

private def depth (i : Fin L) := min i.val (L - i.val)

private theorem depth_rot (hL : 2 ≤ L) (i : Fin L) :
    depth (finRotate L i) ≤ depth i + 1 ∧ depth i ≤ depth (finRotate L i) + 1 := by
  have : NeZero L := ⟨by omega⟩
  have h1 : ((1 : Fin L) : ℕ) = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt hL]
  unfold depth
  rw [finRotate_apply,Fin.val_add,h1]
  by_cases h : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [show i.val + 1 = L by omega, Nat.mod_self]
    omega

private theorem lip (hL : 2 ≤ L) (o : Bool) (x y : Site L) (h : (graph L).Adj x y) :
    depth (axis o y) ≤ depth (axis o x) + 1 := by
  have hy : axis o y ∈ row (axis o x) := by
    obtain ⟨h1,h2⟩ := mem_product.mp h.2
    cases o
    · exact h1
    · exact h2
  generalize axis o x = i at *
  generalize axis o y = j at *
  simp only [row, mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · omega
  · exact (depth_rot hL i).1
  · simpa only [Equiv.apply_symm_apply] using (depth_rot hL ((finRotate L).symm i)).2

private abbrev swap (L : ℕ) := hgpSwapEquiv (Fin L) (Fin L) (Fin L) (Fin L)

/-- The primal site `x` lies on the plaquette indexed by dual site `t`. -/
private def corner (t x : Site L) :=
  (x.1 = t.2 ∨ x.1 = (finRotate L).symm t.2) ∧ (x.2 = t.1 ∨ x.2 = finRotate L t.1)

private theorem is_corner {x t : Site L} {e : Edge L}
    (ht : Incident edgeEnds e t) (hx : Incident edgeEnds (swap L e) x) : corner t x := by
  rcases e with ⟨i,j⟩ | ⟨i,j⟩ <;> rcases ht with rfl | rfl <;>
    rcases hx with rfl | rfl <;>
      simp [corner, swap, hgpSwapEquiv,edgeEnds,-finRotate_apply,-finRotate_symm_apply]

private theorem corner_adj {x y t : Site L} (hx : corner t x) (hy : corner t y) : y ∈ box x := by
  refine mem_product.mpr ⟨?_,?_⟩
  · rcases hx.1 with e | e <;> rcases hy.1 with h | h <;>
      simp [row,e,h,-finRotate_apply,-finRotate_symm_apply]
  · rcases hx.2 with e | e <;> rcases hy.2 with h | h <;>
      simp [row,e,h,-finRotate_apply,-finRotate_symm_apply]

private theorem across {e : Edge L} {x : Site L} {o : Bool} {i : Fin L}
    (he : CrossesCut o i e) (hx : Incident edgeEnds (swap L e) x) : axis o x = i := by
  cases o <;> simp only [CrossesCut, Bool.false_eq_true, ite_false, ite_true] at he <;>
    obtain ⟨j,rfl⟩ := he <;> rcases hx with rfl | rfl <;> rfl

/-- A closed dual walk around the torus, every step of which is
obstructed by a marked site at one of the two ends of the crossed edge. -/
def blocks (o : Bool) (F : Finset (Site L)) : Prop :=
  ∃ C : Finset (Edge L), Wraps o C ∧ ∀ e ∈ C, ∃ x ∈ F, Incident edgeEnds (swap L e) x

private theorem connected [NeZero L] {o : Bool} {F : Finset (Site L)} (h : blocks o F) :
    ∃ S ⊆ F, (graph L).IsConnectedFinset S ∧ ∀ i, ∃ x ∈ S, axis o x = i := by
  classical
  obtain ⟨C,⟨A,sub,walk,-,hw⟩,cover⟩ := h
  have choices (e : Edge L) : ∃ x, Incident edgeEnds (swap L e) x ∧ (e ∈ A → x ∈ F) := by
    by_cases he : e ∈ A
    · obtain ⟨x,hx,hi⟩ := cover _ (sub he)
      exact ⟨x,hi,fun _ => hx⟩
    exact ⟨_,.inl rfl,fun ha => (he ha).elim⟩
  choose f hf hmem using choices
  obtain ⟨e,he,-⟩ := exists_mem_crossesCut hw 0
  have hc := isConnectedFinset_of_isWalkSet walk ⟨e,he⟩
  refine ⟨A.image f,image_subset_iff.mpr hmem,hc.image_of_adj_or_eq f ?_,fun i => ?_⟩
  · intro a b hab
    obtain ⟨-,t,ha,hb⟩ := touchGraph_adj.mp hab
    exact ((nb _ _).mp (corner_adj (is_corner ha (hf _)) (is_corner hb (hf _)))).imp_right Eq.symm
  · obtain ⟨a,ha,hi⟩ := exists_mem_crossesCut hw i
    exact ⟨f a,mem_image_of_mem f ha,across hi (hf _)⟩

/-- Exponential bound for a site obstruction, with a linear prefactor. -/
noncomputable def bound (L : ℕ) (r : ℝ) :=
  L * 8 * r ^ 2 * (5 * r) ^ (L / 2 - 1)

theorem bound_nonneg (L : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ bound L r := by
  unfold bound
  positivity

open Classical in
/-- **Site obstruction bound.** A site may block *all* four edges
incident to it. No independence assumption is needed. -/
theorem prob_blocks_le (hL : 2 ≤ L) {w : Finset (Site L) → ℝ} {r : ℝ}
    (h : IsLocalStochastic w (fun _ => r)) (o : Bool) :
    eventProb w (blocks o) ≤ bound L r := by
  classical
  have : NeZero L := ⟨by omega⟩
  let cut : Fin L → Site L := fun i => if o then (i,0) else (0,i)
  have hr := h.rate_nonneg (0,0)
  rw [← sum_filter_eq_eventProb]
  refine (SimpleGraph.SitePaths.prob_path_le box (n := L / 2 - 1) nb first (step hL)
    (univ.image cut) (fun x => depth (axis o x)) (lip hL o) hr h (blocks o) ?_).trans ?_
  · intro F hF
    obtain ⟨C,sub,conn,all⟩ := connected hF
    obtain ⟨x,hx,he⟩ := all 0
    obtain ⟨z,hz,hz'⟩ := all ⟨L / 2,by omega⟩
    refine ⟨C,sub,conn,x,hx,?_,z,hz,?_⟩
    · rcases x with ⟨a,b⟩
      cases o
      · exact mem_image.mpr ⟨b,mem_univ _,by change a = 0 at he; rw [he]; rfl⟩
      · exact mem_image.mpr ⟨a,mem_univ _,by change b = 0 at he; rw [he]; rfl⟩
    · rw [he,hz']
      simp only [depth, Fin.val_zero]
      omega
  · have hc : (univ.image cut).card ≤ L := card_image_le.trans (by simp)
    norm_num [bound]
    gcongr

end Toric.Percolation.Sites
