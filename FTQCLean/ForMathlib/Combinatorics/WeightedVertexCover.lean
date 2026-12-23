/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The primal–dual 2-approximation for weighted vertex cover

Vertices `V` carry weights `w v ≥ 0`; edges are a list of pairs `(u, v)` with `u ≠ v`. The
algorithm of Bar-Yehuda and Even scans the edges keeping residual weights `r` (initially `w`):
on edge `(u, v)` it *pays* `δ = min (r u) (r v)` — a dual variable for the edge — subtracting
`δ` from both endpoints. At the end the vertices of residual `0` are returned.

`WeightedVertexCover.two_approx`: **the returned set is a vertex cover of weight at most twice
that of any vertex cover.**

**Proof** (`WeightedVertexCover.Inv`). The payments form a dual packing: every vertex pays in
total `w v - r v ≤ w v`. Each edge leaves an endpoint of residual `0`, which stays `0`. The
returned set `C` costs `∑_{v ∈ C} (w v - r v) ≤ ∑_v (w v - r v) = 2 ∑_e δ_e`, while any vertex
cover `C*` costs at least `∑_{v ∈ C*} (w v - r v) ≥ ∑_e δ_e`, each payment being collected at an
endpoint lying in `C*`.

## References

* R. Bar-Yehuda and S. Even, *A linear-time approximation algorithm for the weighted vertex cover
  problem*, J. Algorithms 2 (1981).
-/

open Finset

namespace WeightedVertexCover

variable {V : Type*} [Fintype V] [DecidableEq V] (w : V → ℝ)

/-- `C` covers the edges `E`. -/
def Covers (C : Finset V) (E : List (V × V)) : Prop := ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C

/-- Processing one edge: pay `δ = min (r u) (r v)` at both endpoints. -/
noncomputable def step (s : (V → ℝ) × ℝ) (e : V × V) : (V → ℝ) × ℝ :=
  (fun x => if x = e.1 ∨ x = e.2 then s.1 x - min (s.1 e.1) (s.1 e.2) else s.1 x,
    s.2 + min (s.1 e.1) (s.1 e.2))

/-- Residual weights and total payment after scanning `E`. -/
noncomputable def run (E : List (V × V)) : (V → ℝ) × ℝ := E.foldl step (w, 0)

/-- The invariant. -/
structure Inv (E : List (V × V)) (s : (V → ℝ) × ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ s.1 v
  le : ∀ v, s.1 v ≤ w v
  total : ∑ v, (w v - s.1 v) = 2 * s.2
  dual : ∀ C : Finset V, Covers C E → s.2 ≤ ∑ v ∈ C, (w v - s.1 v)
  tight : ∀ e ∈ E, s.1 e.1 = 0 ∨ s.1 e.2 = 0

theorem inv_step {E : List (V × V)} {r : V → ℝ} {T : ℝ} (h : Inv w E (r, T)) {u v : V}
    (huv : u ≠ v) : Inv w (E ++ [(u, v)]) (step (r, T) (u, v)) := by
  have hn : ∀ x, 0 ≤ r x := h.nonneg
  have hl : ∀ x, r x ≤ w x := h.le
  have ht : ∑ x, (w x - r x) = 2 * T := h.total
  have hd : ∀ C : Finset V, Covers C E → T ≤ ∑ x ∈ C, (w x - r x) := h.dual
  have hti : ∀ e ∈ E, r e.1 = 0 ∨ r e.2 = 0 := h.tight
  set δ := min (r u) (r v) with hδ
  have hδu : δ ≤ r u := min_le_left _ _
  have hδv : δ ≤ r v := min_le_right _ _
  have hδ0 : 0 ≤ δ := le_min (hn u) (hn v)
  set r' : V → ℝ := fun x => if x = u ∨ x = v then r x - δ else r x with hr'
  have hr'le : ∀ x, r' x ≤ r x := fun x => by
    simp only [r']; split_ifs <;> linarith
  have hr'0 : ∀ x, 0 ≤ r' x := fun x => by
    simp only [r']
    split_ifs with hx
    · rcases hx with rfl | rfl <;> linarith
    · exact hn x
  -- the paid amount at each vertex grows by `δ` on `{u, v}`
  have hsum : ∀ C : Finset V, ∑ x ∈ C, (w x - r' x) =
      ∑ x ∈ C, (w x - r x) + ∑ x ∈ C, (if x = u ∨ x = v then δ else 0) := by
    intro C
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [r']; split_ifs <;> ring
  have hpair : ∀ C : Finset V, ∑ x ∈ C, (if x = u ∨ x = v then δ else 0) =
      (if u ∈ C then δ else 0) + (if v ∈ C then δ else 0) := by
    intro C
    rw [← sum_filter]
    have : C.filter (fun x => x = u ∨ x = v) =
        (C.filter (· = u)) ∪ (C.filter (· = v)) := by ext x; simp [and_or_left]
    rw [this, sum_union (disjoint_filter.2 fun x _ (hxu : x = u) (hxv : x = v) =>
      huv (hxu.symm.trans hxv)),
      filter_eq' C u, filter_eq' C v]
    split_ifs <;> simp
  refine ⟨hr'0, fun x => (hr'le x).trans (hl x), ?_, fun C hC => ?_, fun e he => ?_⟩
  · change ∑ x, (w x - r' x) = 2 * (T + δ)
    rw [hsum, hpair, ht]
    simp only [mem_univ, ite_true]; ring
  · change T + δ ≤ ∑ x ∈ C, (w x - r' x)
    have hCE : Covers C E := fun e he => hC e (List.mem_append_left _ he)
    have hcov : u ∈ C ∨ v ∈ C := hC (u, v) (by simp)
    rw [hsum, hpair]
    have := hd C hCE
    rcases hcov with hu | hv
    · simp only [hu, ite_true]; split_ifs <;> linarith
    · simp only [hv, ite_true]; split_ifs <;> linarith
  · change r' e.1 = 0 ∨ r' e.2 = 0
    rcases List.mem_append.1 he with he | he
    · rcases hti e he with h0 | h0
      · left; exact le_antisymm (h0 ▸ hr'le e.1) (hr'0 _)
      · right; exact le_antisymm (h0 ▸ hr'le e.2) (hr'0 _)
    · obtain rfl : e = (u, v) := by simpa using he
      simp only [r', true_or, or_true, ite_true]
      rcases le_total (r u) (r v) with hle | hle
      · left; rw [hδ, min_eq_left hle]; ring
      · right; rw [hδ, min_eq_right hle]; ring

theorem inv_run (hw : ∀ v, 0 ≤ w v) (E : List (V × V)) (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    Inv w E (run w E) := by
  induction E using List.reverseRecOn with
  | nil =>
    exact ⟨hw, fun v => le_rfl, by simp [run], fun C _ => by simp [run],
      fun e he => by simp at he⟩
  | append_singleton E e ih =>
    rw [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have he := hE e (by simp)
    have := inv_step w (ih fun e' he' => hE e' (List.mem_append_left _ he')) he
    exact this

/-- The returned cover: vertices whose residual weight dropped to `0`. -/
noncomputable def cover (E : List (V × V)) : Finset V := univ.filter fun v => (run w E).1 v = 0

/-- **Bar-Yehuda–Even.** The primal–dual algorithm returns a vertex cover of weight at most
twice the minimum. -/
theorem two_approx (hw : ∀ v, 0 ≤ w v) (E : List (V × V)) (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    Covers (cover w E) E ∧
      ∀ C : Finset V, Covers C E → ∑ v ∈ cover w E, w v ≤ 2 * ∑ v ∈ C, w v := by
  have h := inv_run w hw E hE
  refine ⟨fun e he => ?_, fun C hC => ?_⟩
  · rcases h.tight e he with h0 | h0
    · left; exact mem_filter.2 ⟨mem_univ _, h0⟩
    · right; exact mem_filter.2 ⟨mem_univ _, h0⟩
  · set r := (run w E).1
    have h1 : ∑ v ∈ cover w E, w v = ∑ v ∈ cover w E, (w v - r v) :=
      sum_congr rfl fun v hv => by
        have : r v = 0 := (mem_filter.1 hv).2
        rw [this, sub_zero]
    have h2 : ∑ v ∈ cover w E, (w v - r v) ≤ ∑ v, (w v - r v) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => by
        linarith [h.le v]
    have h3 := h.dual C hC
    have h4 : ∑ v ∈ C, (w v - r v) ≤ ∑ v ∈ C, w v :=
      sum_le_sum fun v _ => by linarith [h.nonneg v]
    linarith [h.total]

end WeightedVertexCover
