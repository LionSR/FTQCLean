/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.PlanarSignature
import FTQCLean.FT.FowlerThreshold

/-!
# Counting the crossings of the matching graph of the planar surface code

Fowler (`1206.0800`, p. 3) bounds the number of paths of lines that connect opposite boundaries: a
vertex has at most twelve neighbours, so after the first step there are at most eleven ways to
continue a path that does not turn back. This file proves these facts for the matching graph derived
from the circuit in `PlanarLines.lean`, with `m + 1` rows, `C` columns of `Z`-checks and `T + 1`
layers of detection events. On the left boundary a vertex has at most three neighbours.

## Main definitions

* `PlanarCode.matchingGraph m C T`: two vertices are adjacent if a line joins them.
* `PlanarCode.crossings m C T`: the sets of lines of the crossings from left to right.

## Main results

* `PlanarCode.degree_matchingGraph_le`: every vertex has at most `12` neighbours.
* `PlanarCode.card_leftSteps_le`: there are at most `3 (m + 1) (T + 1)` first steps.
* `PlanarCode.le_card_of_mem_crossings`: a crossing has at least `C + 1` lines.
* `PlanarCode.card_crossings_le`: there are at most `3 (m + 1) (T + 1) 11 ^ (k - 1)` crossings with
  `k` lines.
-/

open Finset

namespace PlanarCode

variable {m C T : ℕ}

variable (m C T) in
/-- The matching graph as a simple graph: two vertices are adjacent if a line joins them. -/
def matchingGraph : SimpleGraph (Vertex m C T) where
  Adj u v := ∃ e : Line m C T, s((ends e).1, (ends e).2) = s(u, v)
  symm := ⟨fun u v ⟨e, he⟩ => ⟨e, he.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun u ⟨e, he⟩ => by
    have h : (ends e).1 = (ends e).2 := by
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    cases e <;>
      simp only [ends, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h <;> omega⟩

/-- The displacements along the lines, in both directions. -/
def offsets : Finset (ℤ × ℤ × ℤ) :=
  {(0, 1, 0), (0, -1, 0), (1, 0, 0), (-1, 0, 0), (0, 0, 1), (0, 0, -1), (0, 1, 1), (0, -1, -1),
    (1, 0, 1), (-1, 0, -1), (1, -1, 1), (-1, 1, -1)}

/-- The displacement from one vertex to another. -/
def disp (u v : Vertex m C T) : ℤ × ℤ × ℤ :=
  ((v.1.val : ℤ) - u.1.val, (v.2.1.val : ℤ) - u.2.1.val, (v.2.2.val : ℤ) - u.2.2.val)

theorem disp_injective (u : Vertex m C T) : Function.Injective (disp u) := by
  intro v w h
  simp only [disp, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem disp_mem_offsets {u v : Vertex m C T} (h : (matchingGraph m C T).Adj u v) :
    disp u v ∈ offsets := by
  obtain ⟨e, he⟩ := h
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases e <;>
    simp [disp, ends, offsets]

/-- **Every vertex has at most twelve neighbours** (Fowler `1206.0800`, p. 3). -/
theorem degree_matchingGraph_le [DecidableRel (matchingGraph m C T).Adj] (u : Vertex m C T) :
    ((matchingGraph m C T).neighborFinset u).card ≤ 12 := by
  have h : offsets.card = 12 := by decide
  rw [← h]
  refine card_le_card_of_injOn (disp u) (fun v hv => ?_) (disp_injective u).injOn
  exact disp_mem_offsets ((SimpleGraph.mem_neighborFinset _ _ _).1 hv)

/-- A step from the left boundary leads to the first column. -/
theorem col_eq_one_of_adj {u v : Vertex m C T} (h : (matchingGraph m C T).Adj u v)
    (hu : u.2.1.val = 0) : v.2.1.val = 1 := by
  obtain ⟨e, he⟩ := h
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases e <;>
    simp only [ends, Fin.val_castSucc, Fin.val_succ] at hu ⊢ <;> omega

open Classical in
variable (m C T) in
/-- The first steps of the crossings: the pairs of neighbours of which the first is on the left
boundary. -/
noncomputable def leftSteps : Finset (Vertex m C T × Vertex m C T) :=
  univ.filter fun e => (matchingGraph m C T).Adj e.1 e.2 ∧ IsLeft e.1

/-- There are at most three steps from every vertex on the left boundary. -/
theorem card_leftSteps_le : (leftSteps m C T).card ≤ 3 * ((m + 1) * (T + 1)) := by
  classical
  have h3 : (offsets.filter fun o => o.2.1 = 1).card = 3 := by decide
  have h1 : (leftSteps m C T).card ≤
      ((univ : Finset (Fin (m + 1) × Fin (T + 1))) ×ˢ offsets.filter fun o => o.2.1 = 1).card := by
    refine card_le_card_of_injOn (fun e => ((e.1.1, e.1.2.2), disp e.1 e.2)) ?_ ?_
    · intro e he
      obtain ⟨-, hadj, hl⟩ := mem_filter.1 (mem_coe.1 he)
      have hl' : e.1.2.1.val = 0 := congrArg Fin.val hl
      have h4 := col_eq_one_of_adj hadj hl'
      refine mem_coe.2 (mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨disp_mem_offsets hadj, ?_⟩⟩)
      simp only [disp]
      omega
    · intro e he e' he' h
      obtain ⟨-, -, hl⟩ := mem_filter.1 (mem_coe.1 he)
      obtain ⟨-, -, hl'⟩ := mem_filter.1 (mem_coe.1 he')
      simp only [Prod.mk.injEq] at h
      have h5 : e.1 = e'.1 := Prod.ext h.1.1 (Prod.ext (hl.trans hl'.symm) h.1.2)
      refine Prod.ext h5 (disp_injective e.1 ?_)
      rw [h.2, h5]
  refine h1.trans_eq ?_
  rw [card_product, h3, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-! ### Crossings -/

section Crossing

variable {k : ℕ} {v : Fin (k + 1) → Vertex m C T} {e : Fin k → Line m C T}

theorem isSimplePath_of_isCrossing (h : Fowler.IsCrossing ends IsLeft IsRight v e) :
    (matchingGraph m C T).IsSimplePath v where
  adj i := ⟨e i, h.step i⟩
  injective := h.injective

/-- A crossing has at least `C + 1` lines. -/
theorem le_of_isCrossing (h : Fowler.IsCrossing ends IsLeft IsRight v e) : C + 1 ≤ k := by
  have key : ∀ j : ℕ, ∀ hj : j < k + 1, (v ⟨j, hj⟩).2.1.val ≤ j := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact (congrArg Fin.val h.left_first).le
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : ∀ o ∈ offsets, o.2.1 ≤ 1 := by decide
      have h3 := h2 _ (disp_mem_offsets ((isSimplePath_of_isCrossing h).adj ⟨j, by omega⟩))
      simp only [disp, Fin.castSucc_mk, Fin.succ_mk] at h3
      omega
  have h4 := key k (by omega)
  have h5 : (v (Fin.last k)).2.1.val = C + 1 := congrArg Fin.val h.right_last
  change (v (Fin.last k)).2.1.val ≤ k at h4
  omega

end Crossing

open Classical in
variable (m C T) in
/-- The sets of lines of the crossings from the left to the right boundary. -/
noncomputable def crossings : Finset (Finset (Line m C T)) :=
  univ.filter fun P => ∃ (k : ℕ) (v : Fin (k + 1) → Vertex m C T) (e : Fin k → Line m C T),
    Fowler.IsCrossing ends IsLeft IsRight v e ∧ univ.image e = P

theorem card_image_of_isCrossing {k : ℕ} {v : Fin (k + 1) → Vertex m C T} {e : Fin k → Line m C T}
    (h : Fowler.IsCrossing ends IsLeft IsRight v e) : (univ.image e).card = k := by
  rw [card_image_of_injective _ h.injective_line, card_univ, Fintype.card_fin]

/-- Every crossing has at least `C + 1` lines. -/
theorem le_card_of_mem_crossings {P : Finset (Line m C T)} (hP : P ∈ crossings m C T) :
    C + 1 ≤ P.card := by
  classical
  obtain ⟨-, k, v, e, h, rfl⟩ := mem_filter.1 hP
  convert le_of_isCrossing h
  convert card_image_of_isCrossing h

/-- **There are at most `3 (m + 1) (T + 1) 11 ^ (k - 1)` crossings with `k` lines** (Fowler
`1206.0800`, p. 3). -/
theorem card_crossings_le {k : ℕ} (hk : 1 ≤ k) :
    ((crossings m C T).filter fun P => P.card = k).card ≤
      3 * ((m + 1) * (T + 1)) * 11 ^ (k - 1) := by
  classical
  let g : (Fin (k + 1) → Vertex m C T) → Finset (Line m C T) := fun v =>
    univ.filter fun l => s((ends l).1, (ends l).2) ∈ SimpleGraph.walkSym2Edges v
  have h1 : (crossings m C T).filter (fun P => P.card = k) ⊆
      ((matchingGraph m C T).nonBacktrackingWalksFromEdges (leftSteps m C T) k hk).image g := by
    intro P hP
    obtain ⟨hP, hc⟩ := mem_filter.1 hP
    obtain ⟨-, k', v, e, h, he⟩ := mem_filter.1 hP
    have hk' : k' = k := by
      rw [← hc, ← he]
      convert (card_image_of_isCrossing h).symm
    subst hk'
    refine mem_image.2 ⟨v, mem_filter.2 ⟨mem_univ _,
      (isSimplePath_of_isCrossing h).isNonBacktrackingWalk, ?_⟩, ?_⟩
    · exact mem_filter.2 ⟨mem_univ _, (isSimplePath_of_isCrossing h).adj ⟨0, by omega⟩,
        h.left_first⟩
    · rw [← he]
      ext l
      simp only [g, SimpleGraph.walkSym2Edges, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, sym2_ends_injective ((h.step i).trans hi)⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i, (h.step i).symm⟩
  calc _ ≤ _ := card_le_card h1
    _ ≤ _ := card_image_le
    _ ≤ _ := SimpleGraph.card_nonBacktrackingWalk_le _ degree_matchingGraph_le card_leftSteps_le hk

end PlanarCode
