/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Combine
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Rectangles
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Packing

/-!
# Correcting the number of edge positions

An even residual list length can use the paired construction's
two small rectangles. This changes the panel load only by the
square root of the residual, and uses no additional endpoints.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

namespace Rectangle

variable {H W J : Type*} [DecidableEq H] [Fintype W] [Fintype J]
  {M : Chords H W} (B : Panels M J)

def pairs (B : Panels M J) : Pairs H Empty W where
  x b w := .inl (M.x b w)
  y b w := .inl (M.y b w)
  apart b w := fun he => M.apart b w (Sum.inl.inj he)
  simple := by
    intro i j h
    apply B.simple
    change ends (_, _) = ends (_, _)
    simpa only [ends_eq, Sum.inl.injEq] using h
  balance := by
    rintro (h | ⟨_, x⟩)
    · simpa only [ends, mem_insert, mem_singleton, Sum.inl.injEq, bias, add_zero]
        using M.balance h
    cases x

def blocks : Heavy (Hub H Empty) J where
  sites := B.panel .inl
  valid := B.panel_valid _
  large i := Piece.cuts_large (B.left_large _ i) (B.right_large _ i)
  unique := B.panel_inj _

def layout : Layout (pairs B) J Empty :=
  Layout.basic (blocks B) (by
    intro f
    simp only [blocks, total, Panels.panel, sum_map, sum_empty, sum_const_zero, add_zero]
    exact B.tally fun x y => f (.inl x) (.inl y))

end Rectangle

namespace Component

open PairedLatin.Rectangles

theorem panels {H W J : Type} [Fintype H] [DecidableEq H] [Fintype W] [Fintype J]
    {M : Chords H W} (B : Panels M J) :
    Component (Fintype.card H) 0 (Fintype.card W) (Fintype.card J) 0 (Fintype.card H) :=
  ⟨H, Empty, W, J, Empty, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, _, Rectangle.layout B, rfl, Fintype.card_empty,
    rfl, rfl, Fintype.card_empty, B.panel_price _⟩

theorem rectangles {J : Type} [Fintype J] (a b : J → ℕ)
    (ha : ∀ j, 2 ≤ a j) (hb : ∀ j, 2 ≤ b j) :
    let h := 2 * (∑ j, a j) + 2 * ∑ j, b j
    Component h 0 (2 * ∑ j, a j * b j) (Fintype.card J) 0 h := by
  classical
  simpa only [hub_count, slot_count] using panels (Rectangles.panels a b ha hb)

theorem empty : Component 0 0 0 0 0 0 := by
  simpa using rectangles (fun _ : Empty => 0) (fun _ => 0) (by simp) (by simp)

theorem one {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    Component (2 * x + 2 * y) 0 (2 * (x * y)) 1 0 (2 * x + 2 * y) := by
  simpa using rectangles (fun _ : Unit => x) (fun _ => y) (fun _ => hx) (fun _ => hy)

theorem two {x y t : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (ht : 2 ≤ t) :
    let h := 2 * (x + 2) + 2 * (y + t)
    Component h 0 (2 * (x * y + 2 * t)) 2 0 h := by
  simpa [Fintype.sum_bool] using rectangles
    (fun j : Bool => if j then x else 2) (fun j => if j then y else t)
    (by simp [hx]) (by simp [hy, ht])

theorem even {m : ℕ} (hm : 256 ≤ m) :
    ∃ h ≤ 6 * m.sqrt + 14, Component h 0 (2 * m) 2 0 h := by
  obtain ⟨x, y, t, hx, hy, ht, he, hp⟩ := pack hm
  subst m
  exact ⟨_, by have := pack_short hm; omega, two hx hy ht⟩

end Component

end Symp.Checks.TripartiteLatin
