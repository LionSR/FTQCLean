/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Layout

/-!
# Exchanging internal triangles for pairs on the boundary

A layout may keep a subfamily of its triangles and return
the edges of the other triangles to its two lists. It suffices
to check a bijection on edge positions and equal incidence
in the two returned lists. The panels and their cost are unchanged.
-/

open Finset Function

namespace Symp.Checks.TripartiteLatin.Layout

open PairedLatin

variable {H X W U J R K : Type*} [DecidableEq H] [DecidableEq X] [Fintype W] [Fintype U]
  [Fintype J] [Fintype R] [Fintype K] {M : Pairs H X W}
  (L : Layout M J R) (p : Bool → U → R × Fin 3) (k : K → R)

def edge (i : R × Fin 3) := sides (L.extra i.1) i.2

def partition : (Bool × U) ⊕ (K × Fin 3) → R × Fin 3 :=
  Sum.elim (fun w => p w.1 w.2) (fun t => (k t.1, t.2))

variable (hp : Bijective (partition p k))
  (hb : ∀ v, (∑ u, if v ∈ ends (L.edge (p false u)) then 1 else 0) =
    ∑ u, if v ∈ ends (L.edge (p true u)) then 1 else 0)

def extend : Pairs H X (W ⊕ U) where
  x b := Sum.elim (M.x b) fun u => (L.edge (p b u)).1
  y b := Sum.elim (M.y b) fun u => (L.edge (p b u)).2
  apart := by
    rintro b (w | u)
    · exact M.apart b w
    change (L.edge (p b u)).1 ≠ (L.edge (p b u)).2
    intro he
    have hh : #(ends (L.edge (p b u))) = 2 := L.two _ _
    simp [ends, he] at hh
  simple := by
    rintro ⟨s, w | u⟩ ⟨t, a | v⟩ he
    · have h := M.simple (a₁ := (s, w)) (a₂ := (t, a)) he
      cases h
      rfl
    · exact (L.apart (p t v).1 (p t v).2 s w he.symm).elim
    · exact (L.apart (p s u).1 (p s u).2 t a he).elim
    have h := L.simple (a₁ := p s u) (a₂ := p t v) he
    have hh := hp.1 (a₁ := .inl (s, u)) (a₂ := .inl (t, v)) h
    cases Sum.inl.inj hh
    rfl
  balance := by
    intro v
    have h := M.balance v
    rw [card_filter, card_filter] at h ⊢
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_right_comm,
      add_right_comm _ _ (bias true v)]
    exact congrArg₂ (· + ·) h (hb v)

include hp in
private theorem sum_edges (f : Hub H X → Hub H X → F2) :
    ∑ r, corners (L.extra r) f =
      (∑ b, ∑ u, f (L.edge (p b u)).1 (L.edge (p b u)).2) +
      ∑ i, corners (L.extra (k i)) f := by
  let g (i : R × Fin 3) := f (L.edge i).1 (L.edge i).2
  have hh := Equiv.sum_comp (Equiv.ofBijective _ hp) g
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type g] at hh
  exact hh.symm

/-- Reuse all panels with a new number of internal triangles. -/
def exchange : Layout (L.extend p k hp hb) J K where
  blocks := L.blocks
  extra i := L.extra (k i)
  two i := L.two (k i)
  simple := by
    intro a b he
    exact Sum.inr.inj (hp.1 (a₁ := .inr a) (a₂ := .inr b) (L.simple he))
  apart := by
    rintro i j s (w | u) he
    · exact L.apart _ _ _ _ he
    have h := L.simple (a₁ := (k i, j)) (a₂ := p s u) he
    cases hp.1 (a₁ := .inr (i, j)) (a₂ := .inl (s, u)) h
  tally f := by
    rw [L.tally, L.sum_edges p k hp, ← add_assoc, ← sum_add_distrib]
    simp only [Fintype.sum_sum_type]
    rfl

end Symp.Checks.TripartiteLatin.Layout
