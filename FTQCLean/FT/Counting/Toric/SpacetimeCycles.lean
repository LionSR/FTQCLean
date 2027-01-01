/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.SelfAvoidingWalks.ToricWalks
import FTQCLean.FT.Counting.Toric.SpacetimeWitness
import FTQCLean.ForMathlib.Combinatorics.Walks.StepGraphCycles
import FTQCLean.ForMathlib.Combinatorics.Walks.SelfAvoidingCert3D

/-!
# Simple cycles of the toric spacetime lattice

The detector graph of `T` rounds of noisy toric star measurements (`Toric.Spacetime`) has the
vertices `Fin (T + 1) × Site L`, spatial edges in the layers `t < T` and temporal edges from `t` to
`t + 1` for `t < T`. Closing time periodically and adding the missing edges (the spatial edges of
the last layer and the temporal edges from the last layer to the first) gives a lattice in which
every vertex has six steps, `Toric.Spacetime.G3`. A real fault set is a set of edges of it, and its
detector boundary is the vertex boundary there (`Toric.Spacetime.bd_emb`).

## Main statements

* `Toric.Spacetime.G3`: the periodic spacetime lattice as a step graph, for `L ≥ 2`, `T ≥ 1`.
* `Toric.Spacetime.endpt_eq`: the vertex reached is the start shifted by the displacement in `ℤ³`.
* `Toric.Spacetime.bd_emb`: the boundary of an embedded fault set is its detector boundary.
-/

open Finset

namespace Toric.Spacetime

variable {L T : ℕ}

/-- The edges of the periodic spacetime lattice: spatial edges in every layer, and temporal edges
from every layer to the next, cyclically. -/
abbrev E3 (L T : ℕ) := (Fin (T + 1) × Edge L) ⊕ (Fin (T + 1) × Site L)

/-- The neighbour in direction `d`: `±x`, `±y` in the layer, then `±t`. -/
def nb3 (u : Detector L T) : Fin 6 → Detector L T
  | 0 => (u.1, Toric.nb u.2 0)
  | 1 => (u.1, Toric.nb u.2 1)
  | 2 => (u.1, Toric.nb u.2 2)
  | 3 => (u.1, Toric.nb u.2 3)
  | 4 => (finRotate (T + 1) u.1, u.2)
  | 5 => ((finRotate (T + 1)).symm u.1, u.2)

/-- The edge in direction `d`. -/
def edge3 (u : Detector L T) : Fin 6 → E3 L T
  | 0 => .inl (u.1, Toric.edgeOf u.2 0)
  | 1 => .inl (u.1, Toric.edgeOf u.2 1)
  | 2 => .inl (u.1, Toric.edgeOf u.2 2)
  | 3 => .inl (u.1, Toric.edgeOf u.2 3)
  | 4 => .inr (u.1, u.2)
  | 5 => .inr ((finRotate (T + 1)).symm u.1, u.2)

/-- The opposite direction. -/
def opp3 : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4

/-- The ends of an edge. -/
def ends3 : E3 L T → Detector L T × Detector L T
  | .inl (t, e) => ((t, (toricEnds e).1), (t, (toricEnds e).2))
  | .inr (t, v) => ((t, v), (finRotate (T + 1) t, v))

theorem joins3 (u : Detector L T) (d : Fin 6) :
    ends3 (edge3 u d) = (u, nb3 u d) ∨ ends3 (edge3 u d) = (nb3 u d, u) := by
  have h := fun i => Toric.joins_edgeOf u.2 i
  unfold GreedyMatching.Joins at h
  fin_cases d
  · rcases h 0 with h | h <;> simp only [edge3, ends3, nb3, h] <;> simp
  · rcases h 1 with h | h <;> simp only [edge3, ends3, nb3, h] <;> simp
  · rcases h 2 with h | h <;> simp only [edge3, ends3, nb3, h] <;> simp
  · rcases h 3 with h | h <;> simp only [edge3, ends3, nb3, h] <;> simp
  · simp [edge3, ends3, nb3]
  · simp [edge3, ends3, nb3]

theorem ends3_eq {v v' : Detector L T} {d d' : Fin 6} (h : edge3 v d = edge3 v' d') :
    v' = v ∨ v' = nb3 v d := by
  have h1 := joins3 v d
  have h2 := joins3 v' d'
  rw [h] at h1
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;>
    simp only [Prod.mk.injEq] at h2 <;> tauto

theorem nb3_opp (u : Detector L T) (d : Fin 6) : nb3 (nb3 u d) (opp3 d) = u := by
  have h := fun i => Toric.nb_opp u.2 i
  fin_cases d
  · exact Prod.ext rfl (h 0)
  · exact Prod.ext rfl (h 1)
  · exact Prod.ext rfl (h 2)
  · exact Prod.ext rfl (h 3)
  · simp only [nb3, opp3, Equiv.symm_apply_apply]
  · simp only [nb3, opp3, Equiv.apply_symm_apply]

theorem edge3_opp (u : Detector L T) (d : Fin 6) : edge3 (nb3 u d) (opp3 d) = edge3 u d := by
  have h := fun i => Toric.edgeOf_opp u.2 i
  fin_cases d
  · simpa [nb3, edge3, opp3, Toric.opp] using h 0
  · simpa [nb3, edge3, opp3, Toric.opp] using h 1
  · simpa [nb3, edge3, opp3, Toric.opp] using h 2
  · simpa [nb3, edge3, opp3, Toric.opp] using h 3
  · simp only [nb3, edge3, opp3, Equiv.symm_apply_apply]
  · simp only [nb3, edge3, opp3]

theorem nb3_ne (hL : 2 ≤ L) (hT : 1 ≤ T) (u : Detector L T) (d : Fin 6) : nb3 u d ≠ u := by
  have h := fun i => Toric.nb_ne hL u.2 i
  have ht := Toric.rotate_ne (L := T + 1) (by omega) u.1
  have ht' : (finRotate (T + 1)).symm u.1 ≠ u.1 := fun h' => ht (by
    conv_lhs => rw [← h']
    exact Equiv.apply_symm_apply _ _)
  intro heq
  fin_cases d
  · exact h 0 (congrArg Prod.snd heq)
  · exact h 1 (congrArg Prod.snd heq)
  · exact h 2 (congrArg Prod.snd heq)
  · exact h 3 (congrArg Prod.snd heq)
  · exact ht (congrArg Prod.fst heq)
  · exact ht' (congrArg Prod.fst heq)

theorem edge3_injective (hL : 2 ≤ L) (hT : 1 ≤ T) (u : Detector L T) :
    Function.Injective (edge3 u) := by
  intro d d' hdd
  have hi := Toric.edgeOf_injective hL u.2
  have ht := Toric.rotate_ne (L := T + 1) (by omega) u.1
  have ht' : u.1 ≠ (finRotate (T + 1)).symm u.1 := fun h' => ht (by
    conv_lhs => rw [h']
    exact Equiv.apply_symm_apply _ _)
  fin_cases d <;> fin_cases d' <;> simp only [edge3, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    Prod.mk.injEq, true_and] at hdd <;>
    first
    | rfl
    | exact absurd (hi hdd) (by decide)
    | exact absurd hdd.1 ht'
    | exact absurd hdd.1.symm ht'

theorem edge3_surj (e : E3 L T) : ∃ v d, edge3 v d = e := by
  rcases e with ⟨t, e⟩ | ⟨t, v⟩
  · obtain ⟨v, d, rfl⟩ := Toric.exists_edgeOf e
    fin_cases d
    · exact ⟨(t, v), 0, rfl⟩
    · exact ⟨(t, v), 1, rfl⟩
    · exact ⟨(t, v), 2, rfl⟩
    · exact ⟨(t, v), 3, rfl⟩
  · exact ⟨(t, v), 4, rfl⟩

/-- **The periodic spacetime lattice as a step graph.** -/
def G3 (hL : 2 ≤ L) (hT : 1 ≤ T) : StepGraph (Detector L T) (E3 L T) 6 where
  nb := nb3
  edgeOf := edge3
  opp := opp3
  nb_opp := nb3_opp
  edgeOf_opp := edge3_opp
  ends := ends3_eq
  inj := edge3_injective hL hT
  nb_ne := nb3_ne hL hT
  surj := edge3_surj

/-- **The vertex reached is the start shifted by the displacement** in `ℤ³`, the third coordinate
being time. -/
theorem endpt_eq (hL : 2 ≤ L) (hT : 1 ≤ T) (u : Detector L T) (w : List (Fin 6)) :
    (G3 hL hT).endpt u w =
      ((finRotate (T + 1) ^ (LatWalk.disp LatWalk.step3 w).2.2) u.1,
        ((finRotate L ^ (LatWalk.disp LatWalk.step3 w).1) u.2.1,
          (finRotate L ^ (LatWalk.disp LatWalk.step3 w).2.1) u.2.2)) := by
  induction w generalizing u with
  | nil => simp
  | cons d w ih =>
    rw [StepGraph.endpt_cons, ih, LatWalk.disp_cons]
    fin_cases d <;>
      simp only [G3, nb3, Toric.nb, LatWalk.step3, Prod.fst_add, Prod.snd_add,
        Toric.rot_zpow_rot, Toric.rot_zpow_rot_symm, zero_add, Int.reduceNeg]

theorem endpt_eq_of_disp (hL : 2 ≤ L) (hT : 1 ≤ T) (u : Detector L T) {w : List (Fin 6)}
    (h : LatWalk.disp LatWalk.step3 w = 0) : (G3 hL hT).endpt u w = u := by
  rw [endpt_eq, h]
  simp

/-! ### Real fault locations as edges -/

/-- A real fault location as an edge of the periodic lattice. -/
def emb : Location L T → E3 L T
  | .inl (t, e) => .inl (t.castSucc, e)
  | .inr (t, v) => .inr (t.castSucc, v)

theorem emb_injective : Function.Injective (emb (L := L) (T := T)) := by
  rintro (⟨t, e⟩ | ⟨t, v⟩) (⟨t', e'⟩ | ⟨t', v'⟩) h <;>
    simp_all [emb, Fin.castSucc_inj]

/-- The embedding as a function embedding. -/
def embE : Location L T ↪ E3 L T := ⟨emb, emb_injective⟩

theorem rot_symm_zero : (finRotate (T + 1)).symm 0 = Fin.last T := by
  rw [Equiv.symm_apply_eq, finRotate_last]

theorem rot_castSucc (s : Fin T) : finRotate (T + 1) s.castSucc = s.succ := by
  ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last s).ne]
  simp

theorem rot_symm_succ (s : Fin T) : (finRotate (T + 1)).symm s.succ = s.castSucc := by
  rw [Equiv.symm_apply_eq, rot_castSucc]

theorem ind_inl (S : Finset (Location L T)) (t : Fin (T + 1)) (e : Edge L) :
    F2.indicator (S.map embE) (.inl (t, e)) =
      Fin.snoc (α := fun _ => Edge L → F2) (ofSet S).data 0 t e := by
  induction t using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last, Pi.zero_apply, F2.indicator_apply, mem_map, embE,
      Function.Embedding.coeFn_mk]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    rintro ⟨(⟨s, e'⟩ | ⟨s, v⟩), -, h⟩ <;> simp [emb, Fin.castSucc_ne_last] at h
  | cast s =>
    simp only [Fin.snoc_castSucc, ofSet, F2.indicator_apply, mem_map, embE,
      Function.Embedding.coeFn_mk]
    congr 1
    apply propext
    constructor
    · rintro ⟨(⟨s', e'⟩ | ⟨s', v⟩), hm, h⟩ <;>
      simp only [emb, Sum.inl.injEq, reduceCtorEq, Prod.mk.injEq,
        Fin.castSucc_inj] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hm
    · intro hm
      exact ⟨.inl (s, e), hm, rfl⟩

theorem ind_inr (S : Finset (Location L T)) (t : Fin (T + 1)) (v : Site L) :
    F2.indicator (S.map embE) (.inr (t, v)) =
      Fin.snoc (α := fun _ => Site L → F2) (ofSet S).readout 0 t v := by
  induction t using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last, Pi.zero_apply, F2.indicator_apply, mem_map, embE,
      Function.Embedding.coeFn_mk]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    rintro ⟨(⟨s, e'⟩ | ⟨s, v'⟩), -, h⟩ <;> simp [emb, Fin.castSucc_ne_last] at h
  | cast s =>
    simp only [Fin.snoc_castSucc, ofSet, F2.indicator_apply, mem_map, embE,
      Function.Embedding.coeFn_mk]
    congr 1
    apply propext
    constructor
    · rintro ⟨(⟨s', e'⟩ | ⟨s', v'⟩), hm, h⟩ <;>
      simp only [emb, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq,
        Fin.castSucc_inj] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hm
    · intro hm
      exact ⟨.inr (s, v), hm, rfl⟩

theorem ind_inr_prev (S : Finset (Location L T)) (t : Fin (T + 1)) (v : Site L) :
    F2.indicator (S.map embE) (.inr ((finRotate (T + 1)).symm t, v)) =
      Fin.cons (α := fun _ => Site L → F2) 0 (ofSet S).readout t v := by
  induction t using Fin.cases with
  | zero =>
    rw [rot_symm_zero, ind_inr, Fin.snoc_last, Fin.cons_zero]
  | succ s =>
    rw [rot_symm_succ, ind_inr, Fin.snoc_castSucc, Fin.cons_succ]

/-- **The vertex boundary of an embedded fault set is its detector boundary.** -/
theorem bd_emb (hL : 2 ≤ L) (hT : 1 ≤ T) (S : Finset (Location L T)) (t : Fin (T + 1))
    (v : Site L) :
    StepGraph.bd (G3 hL hT) (F2.indicator (S.map embE)) (t, v) = chainBoundary (ofSet S) t v := by
  rw [StepGraph.bd_apply, Fin.sum_univ_six, chainBoundary, Pi.add_apply, Pi.add_apply,
    Toric.boundary_eq_sum_edgeOf, Fin.sum_univ_four]
  simp only [G3, edge3]
  rw [ind_inr_prev]
  simp only [ind_inl, ind_inr]

end Toric.Spacetime
