/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Wiring

/-!
# Constructing the reserved factory and register layout

The two sources of disjointness used by the stochastic argument are
derived from the physical addresses. The attempt number separates
the three candidates. Within an attempt, the nonzero column separates
the fifteen child plants. No noise or tape values enter this argument.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Layout

open SurfaceGrowth

variable {Ω Loc : Type} [DecidableEq Loc] {B K r k s : ℕ}
  (path : Ω → Finset Loc) (L : Marks Ω Loc (K + 1) B)

structure Placed (e : Tree B K r ↪ Loc) where
  tree : Plant path (B + 1 : ℕ) K r
  separated : tree.Separated
  fits : Within e tree.region

noncomputable def node (e : Tree B K (r + 1) ↪ Loc) (c : Retry) : Node path (K + 1) :=
  fun j => port path L ((fix j).trans ((firstOf B K r c).trans e))

/-- Instruction ports and spectator memory ports are disjoint even
for the same active command in the same attempt. -/
theorem node_disjoint (e : Tree B K (r + 1) ↪ Loc) (c : Retry)
    {j k : Addr} (ne : j ≠ k) :
    Disjoint (node path L e c j).region (node path L e c k).region := by
  let f := (firstOf B K r c).trans e
  refine (port_within path L ((fix j).trans f)).apart
    (port_within path L ((fix k).trans f)) ?_
  intro x y h
  exact ne (congrArg Prod.fst (f.injective h))

theorem node_within (e : Tree B K (r + 1) ↪ Loc) (c : Retry) :
    Within ((attemptAddr B K r c).trans e) (Node.region (node path L e c)) := by
  apply Within.all
  intro j
  exact Within.trans (f := (fix j).trans (left _ _))
    (port_within path L ((fix j).trans ((firstOf B K r c).trans e)))

noncomputable def combine (e : Tree B K (r + 1) ↪ Loc)
    (kids : (c : Retry) → (u : QRM15Point) → Placed path ((child B K r c u).trans e)) :
    Placed path e := by
  let D := node path L e
  let C := fun c i => (kids c i).tree
  have blk (c : Retry) : Within ((attemptAddr B K r c).trans e) (Plant.block (D c) (C c)) :=
    (node_within path L e c).union
      (Within.all fun i => Within.trans (f := (fix i).trans (right _ _)) (kids c i).fits)
  refine ⟨.step D C, ?_, ?_⟩
  · rw [Plant.Separated]
    refine ⟨fun c i => (kids c i).separated, ?_, ?_⟩
    · intro c i j ne
      refine (kids c i).fits.apart (kids c j).fits ?_
      intro x y h
      have H := e.injective h
      change ((c, Sum.inr (i, x)) : Retry × ((Addr × Instruction (K + 1)) ⊕
        (QRM15Point × Tree B K r))) = (c, Sum.inr (j, y)) at H
      exact ne (congrArg Prod.fst (Sum.inr.inj (congrArg Prod.snd H)))
    · intro c d ne
      refine (blk c).apart (blk d) ?_
      intro x y h
      have H := e.injective h
      change (c, x) = (d, y) at H
      exact ne (congrArg Prod.fst H)
  · rw [Plant.region]
    exact Within.all fun c => Within.trans (f := attemptAddr B K r c) (blk c)

noncomputable def place : (r : ℕ) → (e : Tree B K r ↪ Loc) → Placed path e
  | 0, e => ⟨.leaf (source path L e), by rw [Plant.Separated]; trivial,
      by rw [Plant.region]; exact source_within path L e⟩
  | r + 1, e => combine path L e (fun c u => place r ((child B K r c u).trans e))

variable [DecidableEq (Locations B K r k s)]

noncomputable def grid (F : Ω → Finset (Locations B K r k s))
    (marks : Marks Ω (Locations B K r k s) (K + 1) B) : Grid F (B + 1 : ℕ) K r k s :=
  fun i j =>
    let e : SiteAddr B K r ↪ Locations B K r k s := fix (i, j)
    let p := place F marks r ((right _ _).trans e)
    ⟨port F marks ((left _ _).trans e), p.tree, p.separated⟩

end Layout

end LatticeSurgery.Seam.Parallel.Register.Factory
