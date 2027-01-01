/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.CombinePairs
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Design

/-!
# An additive calculus of panel layouts

A layout records its vertex counts, the size of each side
list, the number of panels, the number of internal triangles
and the total load. These are all additive. Filling the board
and building the clock are needed only once, after composition.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

namespace Combine

private theorem mapped {V U : Type*} [DecidableEq V] [DecidableEq U] (e : V ↪ U) (x y : V) :
    ends (e x, e y) = (ends (x, y)).map e := by simp [ends]

variable {H X K Y W U : Type*} [DecidableEq H] [DecidableEq X] [DecidableEq K]
  [DecidableEq Y] [Fintype W] [Fintype U] {P : Pairs H X W} {Q : Pairs K Y U}
variable {J R I T : Type*} [Fintype J] [Fintype R] [Fintype I] [Fintype T]
  (A : Layout P J R) (B : Layout Q I T)

def blocks : Heavy (V H X K Y) (J ⊕ I) where
  sites := Sum.elim (liftSites left A.blocks).sites (liftSites right B.blocks).sites
  valid := by
    rintro (j | i)
    · exact (liftSites left A.blocks).valid j
    exact (liftSites right B.blocks).valid i
  large := by
    rintro (j | i) d
    · exact (liftSites left A.blocks).large j d
    exact (liftSites right B.blocks).large i d
  unique := by
    rintro ⟨j | i, a⟩ ⟨k | l, b⟩ he
    · have hh : (j, a) = (k, b) := (liftSites left A.blocks).unique he
      exact congrArg (Prod.map Sum.inl id) hh
    · simp only [Sum.elim_inl, Sum.elim_inr, liftSites, embed_cuts] at he
      exact (separate (by have := A.blocks.large j a; omega) he).elim
    · simp only [Sum.elim_inl, Sum.elim_inr, liftSites, embed_cuts] at he
      exact (separate (by have := A.blocks.large k b; omega) he.symm).elim
    have hh : (i, a) = (l, b) := (liftSites right B.blocks).unique he
    exact congrArg (Prod.map Sum.inr id) hh

def layout : Layout (pairs P Q) (J ⊕ I) (R ⊕ T) where
  blocks := blocks A B
  extra := Sum.elim (liftTrio left ∘ A.extra) (liftTrio right ∘ B.extra)
  two := by
    rintro (r | t) d
    · simpa only [Sum.elim_inl, comp_apply, lift_ends, card_map] using A.two r d
    simpa only [Sum.elim_inr, comp_apply, lift_ends, card_map] using B.two t d
  simple := by
    rintro ⟨r | t, a⟩ ⟨s | u, b⟩ he
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, comp_apply, lift_ends] at he
    · have hh : (r, a) = (s, b) := A.simple (map_injective _ he)
      exact congrArg (Prod.map Sum.inl id) hh
    · exact (separate (by rw [A.two]; decide) he).elim
    · exact (separate (by rw [A.two]; decide) he.symm).elim
    have hh : (t, a) = (u, b) := B.simple (map_injective _ he)
    exact congrArg (Prod.map Sum.inr id) hh
  apart := by
    rintro (r | t) i b (w | u) he
    all_goals
      simp only [pairs, Sum.elim_inl, Sum.elim_inr, comp_apply, lift_ends] at he
      rw [mapped] at he
    · exact A.apart r i b w (map_injective _ he)
    · exact separate (by rw [A.two]; decide) he
    · exact separate (by simp [ends]) he.symm
    exact B.apart t i b u (map_injective _ he)
  tally f := by
    simp only [blocks, liftSites, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, embed_total,
      pairs, comp_apply, lift_corners, sum_add_distrib]
    rw [A.tally, B.tally]
    ac_rfl

theorem price : (layout A B).price = A.price + B.price := by
  simp only [Layout.price, layout, blocks, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    liftSites, embed_price]

end Combine

/-- `h` heavy centers, `x` extra endpoints per side, `w` edges
per side, `j` panels, `r` internal triangles and load at most `p`. -/
def Component (h x w j r p : ℕ) : Prop :=
  ∃ (H X W J R : Type) (_ : Fintype H) (_ : Fintype X) (_ : Fintype W) (_ : Fintype J)
    (_ : Fintype R) (_ : DecidableEq H) (_ : DecidableEq X) (P : Pairs H X W) (L : Layout P J R),
    Fintype.card H = h ∧ Fintype.card X = x ∧ Fintype.card W = w ∧
    Fintype.card J = j ∧ Fintype.card R = r ∧ L.price ≤ p

namespace Component

variable {h x w j r p h' x' w' j' r' p' : ℕ}

theorem add (a : Component h x w j r p) (b : Component h' x' w' j' r' p') :
    Component (h + h') (x + x') (w + w') (j + j') (r + r') (p + p') := by
  obtain ⟨H, X, W, J, R, _, _, _, _, _, _, _, P, A, rfl, rfl, rfl, rfl, rfl, ha⟩ := a
  obtain ⟨K, Y, U, I, T, _, _, _, _, _, _, _, Q, B, rfl, rfl, rfl, rfl, rfl, hb⟩ := b
  exact ⟨H ⊕ K, X ⊕ Y, W ⊕ U, J ⊕ I, R ⊕ T, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, _, Combine.layout A B,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
    (Combine.price A B).le.trans (Nat.add_le_add ha hb)⟩

/-- Convert the six layout parameters to a certificate in the
three resource budgets. -/
theorem design (a : Component h x w j r p) {k b e : ℕ}
    (hb : b + x = 3 * w) (hh : 4 * h + 3 * x + 4 ≤ w) (ht : 10 + 4 * (h + 2 * x) + j ≤ b)
    (hk : k + 2 * w = b ^ 2 + j + r) (he : 8 * b + p ≤ e + w + 3 * j) : Design k b e := by
  obtain ⟨H, X, W, J, R, _, _, _, _, _, _, _, P, A, rfl, rfl, rfl, rfl, rfl, ha⟩ := a
  refine ⟨Fintype.card W - Fintype.card X, _, H, X, W, J, R, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, P, A, rfl, ?_, ?_, ?_, ?_, hk, ?_⟩
  all_goals first | omega | rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]; omega

end Component

end Symp.Checks.TripartiteLatin
