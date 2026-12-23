/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.KindRates
import FTQCLean.FT.FowlerCircuit.PlanarGraph
import FTQCLean.FT.FowlerCircuit.WalkWeight

/-!
# The weight of the lines at a vertex of the matching graphs

Every vertex of the matching graph of the surface code (Fowler `1206.0800`, Fig. 4) has at most two
lines of each of the six types, so at most twelve neighbours. A vertex in the first or in the last
row has at most nine: three of the lines that change the row are missing. This file proves these
facts for the matching graphs of the `Z`-checks and of the `X`-checks at the same time, and deduces
bounds for the sum over the lines at a vertex of a weight that depends on the type of the line. Such
bounds are what the count of the weighted paths in `WalkWeight.lean` needs.

## Main definitions

* `PlanarCode.bulkSum φ`, `PlanarCode.edgeSum φ`: the sums over the lines at a vertex in the middle
  and at a vertex in the first or in the last row, for the weight `φ`.

## Main results

* `PlanarCode.sum_stepsFrom_le_max`: **the total weight of the lines at any vertex**.
* `PlanarCode.le_of_isCrossing_endsX`: a crossing of the graph of the `X`-checks has at least as
  many lines as there are columns to cross.
* `PlanarCode.card_isLeft_le`: the number of vertices on the left boundary.
-/

open Finset

namespace PlanarCode

variable {m C T : ℕ}

/-- The sum of a weight over the lines at a vertex in the middle: two lines of every type. -/
def bulkSum (φ : LineKind → Bool → ℝ) : ℝ :=
  2 * (φ .h false + φ .v false + φ .s false + φ .hs false + φ .vs false + φ .ds false)

/-- The sum of a weight over the lines at a vertex in the first or in the last row: two lines of
every type that stays in the row, and one line of the other types. -/
def edgeSum (φ : LineKind → Bool → ℝ) : ℝ :=
  2 * (φ .h true + φ .s true + φ .hs true) + (φ .v false + φ .vs false + φ .ds false)

theorem sum_lineKind (f : LineKind → ℝ) :
    ∑ k, f k = f .h + f .v + f .s + f .hs + f .vs + f .ds := by
  have h : (univ : Finset LineKind) = {.h, .v, .s, .hs, .vs, .ds} := rfl
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

/-- A sum over lines that are told apart by their types. -/
theorem sum_le_sum_kind {S : Finset (Line m C T)} (hS : Set.InjOn Line.kind (S : Set (Line m C T)))
    {F : Line m C T → ℝ} {g : LineKind → ℝ} (hg : ∀ k, 0 ≤ g k) (h : ∀ e ∈ S, F e ≤ g e.kind) :
    ∑ e ∈ S, F e ≤ ∑ k, g k := by
  refine (sum_le_sum h).trans ?_
  rw [← sum_image (f := g) hS]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hg k

/-- In both graphs a line is determined by its type and its first end. -/
theorem Line.eq_of_fst {E : Line m C T → Vertex m C T × Vertex m C T} (hE : E = ends ∨ E = endsX)
    {e e' : Line m C T} (hk : e.kind = e'.kind) (h : (E e).1 = (E e').1) : e = e' := by
  rcases hE with rfl | rfl <;> cases e <;> cases e' <;>
    simp_all [Line.kind, endsX, ends, Fin.ext_iff]

/-- In both graphs a line is determined by its type and its second end. -/
theorem Line.eq_of_snd {E : Line m C T → Vertex m C T × Vertex m C T} (hE : E = ends ∨ E = endsX)
    {e e' : Line m C T} (hk : e.kind = e'.kind) (h : (E e).2 = (E e').2) : e = e' := by
  rcases hE with rfl | rfl <;> cases e <;> cases e' <;>
    simp_all [Line.kind, endsX, ends, Fin.ext_iff]

/-- **The total weight of the lines at any vertex**, for a weight that depends on the type of the
line and on whether it stays in the first or in the last row. -/
theorem sum_stepsFrom_le_max {E : Line m C T → Vertex m C T × Vertex m C T}
    (hE : E = ends ∨ E = endsX) {φ : LineKind → Bool → ℝ} (hφ : ∀ k x, 0 ≤ φ k x) {G : ℝ}
    (h1 : bulkSum φ ≤ G) (h2 : edgeSum φ ≤ G) (u : Vertex m C T) :
    ∑ p ∈ Fowler.stepsFrom E u, φ p.1.kind p.1.extreme ≤ G := by
  have hsum : ∀ g₁ g₂ : LineKind → ℝ, (∀ k, 0 ≤ g₁ k) → (∀ k, 0 ≤ g₂ k) →
      (∀ e, (E e).1 = u → φ e.kind e.extreme ≤ g₁ e.kind) →
      (∀ e, (E e).2 = u → φ e.kind e.extreme ≤ g₂ e.kind) →
      ∑ k, g₁ k + ∑ k, g₂ k ≤ G →
      ∑ p ∈ Fowler.stepsFrom E u, φ p.1.kind p.1.extreme ≤ G := by
    intro g₁ g₂ hg₁ hg₂ hu₁ hu₂ hG
    refine (Fowler.sum_stepsFrom_le u (φ := fun e : Line m C T => φ e.kind e.extreme)
      fun e => hφ _ _).trans (le_trans (add_le_add ?_ ?_) hG)
    · refine sum_le_sum_kind (fun e he e' he' h => ?_) hg₁ fun e he => hu₁ e (mem_filter.1 he).2
      exact Line.eq_of_fst hE h
        ((mem_filter.1 (mem_coe.1 he)).2.trans (mem_filter.1 (mem_coe.1 he')).2.symm)
    · refine sum_le_sum_kind (fun e he e' he' h => ?_) hg₂ fun e he => hu₂ e (mem_filter.1 he).2
      exact Line.eq_of_snd hE h
        ((mem_filter.1 (mem_coe.1 he)).2.trans (mem_filter.1 (mem_coe.1 he')).2.symm)
  -- the lines that stay in the row, and those that change it
  let row : LineKind → ℝ := fun k => match k with
    | .h => φ .h true
    | .s => φ .s true
    | .hs => φ .hs true
    | _ => 0
  let all : LineKind → ℝ := fun k => match k with
    | .h => φ .h true
    | .s => φ .s true
    | .hs => φ .hs true
    | .v => φ .v false
    | .vs => φ .vs false
    | .ds => φ .ds false
  let up : LineKind → ℝ := fun k => match k with
    | .ds => 0
    | k => all k
  let down : LineKind → ℝ := fun k => match k with
    | .ds => φ .ds false
    | k => row k
  have hrow : ∀ k, 0 ≤ row k := fun k => by
    cases k <;> first | exact hφ _ _ | exact le_rfl
  have hall : ∀ k, 0 ≤ all k := fun k => by cases k <;> exact hφ _ _
  have hup : ∀ k, 0 ≤ up k := fun k => by
    cases k <;> first | exact hφ _ _ | exact le_rfl
  have hdown : ∀ k, 0 ≤ down k := fun k => by
    cases k <;> first | exact hφ _ _ | exact le_rfl
  have hG1 : ∑ k, row k + ∑ k, all k ≤ G := by
    simp only [sum_lineKind, row, all]
    unfold edgeSum at h2
    linarith
  have hG2 : ∑ k, up k + ∑ k, down k ≤ G := by
    simp only [sum_lineKind, row, all, up, down]
    unfold edgeSum at h2
    linarith
  rcases Nat.eq_zero_or_pos u.1.val with h0 | h0
  · have hx : ∀ {k : LineKind} {r : Fin (m + 1)}, r.val = 0 →
        φ k (decide (r.val = 0 ∨ r.val = m)) ≤ φ k true :=
      fun h => (congrArg (φ _) (decide_eq_true (Or.inl h))).le
    rcases hE with rfl | rfl
    · refine hsum all row hall hrow (fun e he => ?_) (fun e he => ?_)
        (by rw [add_comm]; exact hG1) <;> subst he <;> cases e <;>
        first | exact hx h0 | exact le_rfl | exact absurd h0 (Nat.succ_ne_zero _)
    · refine hsum up down hup hdown (fun e he => ?_) (fun e he => ?_) hG2 <;> subst he <;>
        cases e <;> first | exact hx h0 | exact le_rfl | exact absurd h0 (Nat.succ_ne_zero _)
  · by_cases hm : u.1.val = m
    · have hx : ∀ {k : LineKind} {r : Fin (m + 1)}, r.val = m →
          φ k (decide (r.val = 0 ∨ r.val = m)) ≤ φ k true :=
        fun h => (congrArg (φ _) (decide_eq_true (Or.inr h))).le
      have hlt : ∀ r : Fin m, r.castSucc.val ≠ m := fun r => r.isLt.ne
      rcases hE with rfl | rfl
      · refine hsum row all hrow hall (fun e he => ?_) (fun e he => ?_) hG1 <;> subst he <;>
          cases e <;> first | exact hx hm | exact le_rfl | exact absurd hm (hlt _)
      · refine hsum down up hdown hup (fun e he => ?_) (fun e he => ?_)
          (by rw [add_comm]; exact hG2) <;> subst he <;> cases e <;>
          first | exact hx hm | exact le_rfl | exact absurd hm (hlt _)
    · have hx : ∀ e : Line m C T, (E e).1 = u ∨ (E e).2 = u → e.extreme = false := by
        intro e he
        rcases hE with rfl | rfl <;> rcases he with rfl | rfl <;> cases e <;>
          first | rfl | exact decide_eq_false fun h => h.elim h0.ne' hm
      refine hsum (fun k => φ k false) (fun k => φ k false) (fun k => hφ _ _) (fun k => hφ _ _)
        (fun e he => by rw [hx e (Or.inl he)]) (fun e he => by rw [hx e (Or.inr he)]) ?_
      simp only [sum_lineKind]
      unfold bulkSum at h1
      linarith

/-! ### Crossings of the graph of the `X`-checks -/

/-- A crossing of the matching graph of the `X`-checks has at least `C + 1` lines, where `C` is the
number of its columns between the boundaries. -/
theorem le_of_isCrossing_endsX {k : ℕ} {v : Fin (k + 1) → Vertex m C T} {e : Fin k → Line m C T}
    (h : Fowler.IsCrossing endsX IsLeft IsRight v e) : C + 1 ≤ k := by
  have hstep : ∀ i : Fin k, (v i.succ).2.1.val ≤ (v i.castSucc).2.1.val + 1 := by
    intro i
    have h1 : ∀ l : Line m C T, (endsX l).2.2.1.val ≤ (endsX l).1.2.1.val + 1 ∧
        (endsX l).1.2.1.val ≤ (endsX l).2.2.1.val + 1 := by
      intro l
      cases l <;> simp only [endsX, ends, Fin.val_castSucc, Fin.val_succ] <;> omega
    rcases Sym2.eq_iff.1 (h.step i) with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [← h2, ← h3]
      exact (h1 _).1
    · rw [← h2, ← h3]
      exact (h1 _).2
  have key : ∀ j : ℕ, ∀ hj : j < k + 1, (v ⟨j, hj⟩).2.1.val ≤ j := by
    intro j
    induction j with
    | zero => exact fun _ => (congrArg Fin.val h.left_first).le
    | succ j ih => exact fun hj => (hstep ⟨j, by omega⟩).trans (Nat.succ_le_succ (ih (by omega)))
  have h4 := key k (by omega)
  have h5 : (v (Fin.last k)).2.1.val = C + 1 := congrArg Fin.val h.right_last
  change (v (Fin.last k)).2.1.val ≤ k at h4
  omega

/-- The left boundary has `(m + 1) (T + 1)` vertices. -/
theorem card_isLeft_le :
    ((univ.filter (IsLeft : Vertex m C T → Prop)).card : ℝ) ≤ (m + 1) * (T + 1) := by
  have h : (univ.filter (IsLeft : Vertex m C T → Prop)).card ≤
      (univ : Finset (Fin (m + 1) × Fin (T + 1))).card := by
    refine card_le_card_of_injOn (fun v => (v.1, v.2.2)) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    intro v hv w hw hvw
    have h1 : v.2.1 = 0 := (mem_filter.1 (mem_coe.1 hv)).2
    have h2 : w.2.1 = 0 := (mem_filter.1 (mem_coe.1 hw)).2
    simp only [Prod.mk.injEq] at hvw
    exact Prod.ext hvw.1 (Prod.ext (h1.trans h2.symm) hvw.2)
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact_mod_cast h

end PlanarCode
