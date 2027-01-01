/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.FrameWitness

/-!
# Temporal support of a detector model

A column can affect its own row of checks and the next row.
Consequently a connected cluster from slice i to slice j must
contain at least one vertex at each intervening time. This
uses the full detector graph, including checks beyond the
current decoding window.
-/

open Finset Matrix

namespace SurfaceComputation.Window

variable {J O V : Type} [Fintype J] [Fintype O] [Fintype V]
  {P : DistProblem J O V}

/-- Timing of physical data errors and report flips relative to the
detectors they can affect. Rows and columns may be identically zero. -/
structure Band (P : DistProblem J O V) where
  time : V → ℕ
  row : J → ℕ
  span : ∀ j v, P.H j v ≠ 0 → time v ≤ row j ∧ row j ≤ time v + 1

namespace Band

variable (B : Band P)

theorem step {u v : V} (h : P.adjGraph.Adj u v) : B.time v ≤ B.time u + 1 := by
  obtain ⟨-, j, hu, hv⟩ := h
  exact (B.span j v hv).1.trans (B.span j u hu).2

private theorem crosses {U : Type} {G : SimpleGraph U} (t : U → ℕ)
    (edge : ∀ {x y}, G.Adj x y → t y ≤ t x + 1)
    {x y : U} (p : G.Walk x y) (n : ℕ) (hx : t x ≤ n) (hy : n ≤ t y) :
    ∃ z, t z = n := by
  induction p with
  | nil => exact ⟨_, le_antisymm hx hy⟩
  | @cons x y z h _ ih =>
    by_cases e : t x = n
    · exact ⟨x, e⟩
    have := edge h
    exact ih (by omega) hy

theorem diameter {C : Finset V} (conn : P.adjGraph.IsConnectedFinset C)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) : B.time v < B.time u + C.card := by
  obtain ⟨p⟩ := conn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have sub : Icc (B.time u) (B.time v) ⊆ C.image B.time := by
    intro i hi
    obtain ⟨a, b⟩ := mem_Icc.mp hi
    obtain ⟨x, h⟩ := crosses (G := P.adjGraph.induce (C : Set V))
      (fun x : (C : Set V) => B.time x.val)
      (fun h => B.step h) p i a b
    exact mem_image.mpr ⟨x.val, x.property, h⟩
  have h := (card_le_card sub).trans card_image_le
  rw [Nat.card_Icc] at h
  have := conn.nonempty.card_pos
  omega

end Band

variable [DecidableEq V]

/-- A single bad event, fixed on the original graph before any
prefix is decoded. It pays for all window positions at once. -/
def Dense (P : DistProblem J O V) (b : ℕ) (f : V → F2) : Prop :=
  ∃ C : Finset V, b ≤ C.card ∧ P.adjGraph.IsConnectedFinset C ∧
    C.card ≤ 3 * (C ∩ F2.support f).card

omit [Fintype V] in
/-- Find the isolated component containing a specified site. -/
theorem component (G : SimpleGraph V) {S : Finset V} {v : V} (h : v ∈ S) :
    ∃ C : Finset V, C ⊆ S ∧ G.IsConnectedFinset C ∧
      (∀ x ∈ C, ∀ y ∈ S \ C, ¬ G.Adj x y) ∧ v ∈ C := by
  have pos : ∑ x ∈ S, (if x = v then 1 else 0 : ℕ) ≠ 0 := by simp [h]
  obtain ⟨C, hc, conn, iso, hit⟩ := G.exists_isolated_connected_sum_ne_zero S _ pos
  refine ⟨C, hc, conn, iso, ?_⟩
  by_contra miss
  simp [miss] at hit

end SurfaceComputation.Window
