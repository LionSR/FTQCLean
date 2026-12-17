/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Bellman–Ford algorithm

Let `E` be the arc relation of a finite digraph with integer arc weights `w` (possibly
negative), and `s` a source. Walks are encoded as sequences `f : ℕ → V` with a length `j`
(only `f 0, …, f j` matter). The Bellman–Ford table is
`bf 0 = [s ↦ 0, else ⊤]`, `bf (k+1) v = min (bf k v) (min_{u → v} bf k u + w u v)`.

* `BellmanFord.bf_le`: `bf k v` is at most the cost of every walk `s ⇝ v` with at most `k`
  arcs.
* `BellmanFord.bf_achieved`: every finite `bf k v` is the cost of such a walk.
* `BellmanFord.shorten`: if no cycle reachable from `s` is negative, every walk from `s` can be
  replaced by one with fewer than `|V|` arcs, the same endpoints and no larger cost.
* `BellmanFord.bf_shortest`, `BellmanFord.bf_stable`: in that case `bf (|V| - 1) v` is the
  minimum cost over all walks `s ⇝ v` of any length, and later rounds change nothing.
* `BellmanFord.detects`: round `|V|` changes nothing iff no closed walk through a vertex
  reachable from `s` has negative cost. So the algorithm decides reachable negative cycles.

## References

* R. Bellman, *On a routing problem*, Quart. Appl. Math. 16 (1958).
* L. R. Ford Jr., *Network flow theory*, RAND P-923 (1956).
-/

namespace BellmanFord

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (E : V → V → Prop) [DecidableRel E]
  (w : V → V → ℤ)

/-- `f` is a walk of length `j`: consecutive vertices `f i, f (i+1)` (`i < j`) are arcs. -/
def IsWalk (f : ℕ → V) (j : ℕ) : Prop := ∀ i < j, E (f i) (f (i + 1))

/-- The cost of the walk `f` of length `j`. -/
def cost (f : ℕ → V) (j : ℕ) : ℤ := ∑ i ∈ range j, w (f i) (f (i + 1))

/-- `u` is reachable from `s`. -/
def Reach (s u : V) : Prop := ∃ f j, IsWalk E f j ∧ f 0 = s ∧ f j = u

/-- One relaxation round. -/
def step (d : V → WithTop ℤ) (v : V) : WithTop ℤ :=
  d v ⊓ univ.inf fun u => if E u v then d u + (w u v : WithTop ℤ) else ⊤

/-- The Bellman–Ford table after `k` rounds. -/
def bf (s : V) : ℕ → V → WithTop ℤ
  | 0 => fun v => if v = s then 0 else ⊤
  | k + 1 => step E w (bf s k)

omit [Fintype V] [DecidableEq V] [DecidableRel E] in
theorem cost_succ (f : ℕ → V) (j : ℕ) :
    cost w f (j + 1) = cost w f j + w (f j) (f (j + 1)) := sum_range_succ _ _

omit [DecidableEq V] in
theorem step_le_self (d : V → WithTop ℤ) (v : V) : step E w d v ≤ d v := inf_le_left

omit [DecidableEq V] in
theorem step_le_edge (d : V → WithTop ℤ) {u v : V} (h : E u v) :
    step E w d v ≤ d u + (w u v : WithTop ℤ) :=
  inf_le_right.trans ((inf_le (mem_univ u)).trans (by simp [h]))

theorem bf_succ_le (s : V) (k : ℕ) (v : V) : bf E w s (k + 1) v ≤ bf E w s k v :=
  step_le_self E w _ _

/-- `bf k v` is a lower bound for the cost of every walk `s ⇝ v` with at most `k` arcs. -/
theorem bf_le (s : V) (f : ℕ → V) : ∀ k j, IsWalk E f j → f 0 = s → j ≤ k →
    bf E w s k (f j) ≤ (cost w f j : WithTop ℤ)
  | 0, j, _, h0, hj => by
    obtain rfl : j = 0 := by omega
    simp [bf, h0, cost]
  | k + 1, j, hw, h0, hj => by
    rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · exact (bf_succ_le E w s k _).trans (bf_le s f k j hw h0 (by omega))
    · obtain rfl : j = k + 1 := by omega
      calc bf E w s (k + 1) (f (k + 1)) ≤ bf E w s k (f k) + (w (f k) (f (k + 1)) : WithTop ℤ) :=
            step_le_edge E w _ (hw k (by omega))
        _ ≤ (cost w f k : WithTop ℤ) + (w (f k) (f (k + 1)) : WithTop ℤ) := by
            gcongr
            exact bf_le s f k k (fun i hi => hw i (by omega)) h0 le_rfl
        _ = cost w f (k + 1) := by rw [cost_succ]; push_cast; rfl

/-- Every finite entry of the table is the cost of a walk with at most `k` arcs. -/
theorem bf_achieved (s : V) : ∀ k v, bf E w s k v ≠ ⊤ →
    ∃ f j, IsWalk E f j ∧ f 0 = s ∧ f j = v ∧ j ≤ k ∧ bf E w s k v = cost w f j
  | 0, v, h => by
    have hv : v = s := by
      by_contra hne
      simp [bf, hne] at h
    exact ⟨fun _ => s, 0, fun i hi => absurd hi (Nat.not_lt_zero _), rfl, hv.symm, le_rfl,
      by simp [bf, hv, cost]⟩
  | k + 1, v, h => by
    change step E w (bf E w s k) v ≠ ⊤ at h
    change ∃ f j, IsWalk E f j ∧ f 0 = s ∧ f j = v ∧ j ≤ k + 1 ∧
      step E w (bf E w s k) v = cost w f j
    unfold step at h ⊢
    set g : V → WithTop ℤ := fun u => if E u v then bf E w s k u + (w u v : WithTop ℤ) else ⊤
    rcases le_total (bf E w s k v) (univ.inf g) with hle | hle
    · rw [inf_eq_left.2 hle] at h ⊢
      obtain ⟨f, j, hw, h0, hj, hjk, heq⟩ := bf_achieved s k v h
      exact ⟨f, j, hw, h0, hj, by omega, heq⟩
    · rw [inf_eq_right.2 hle] at h ⊢
      obtain ⟨u, -, hu⟩ := exists_mem_eq_inf univ ⟨v, mem_univ v⟩ g
      rw [hu] at h ⊢
      have hE : E u v := by
        by_contra hn
        simp [g, hn] at h
      simp only [g, hE, ↓reduceIte] at h ⊢
      have hk : bf E w s k u ≠ ⊤ := fun h' => h (by rw [h']; rfl)
      obtain ⟨f, j, hw, h0, hj, hjk, heq⟩ := bf_achieved s k u hk
      refine ⟨fun i => if i ≤ j then f i else v, j + 1, ?_, ?_, ?_, by omega, ?_⟩
      · intro i hi
        by_cases hij : i < j
        · simp only [show i ≤ j by omega, show i + 1 ≤ j by omega, ↓reduceIte]
          exact hw i hij
        · obtain rfl : i = j := by omega
          simp only [le_refl, ↓reduceIte, show ¬ i + 1 ≤ i by omega, hj]
          exact hE
      · simp [h0]
      · simp
      · rw [cost_succ, heq]
        have hc : cost w (fun i => if i ≤ j then f i else v) j = cost w f j := by
          refine sum_congr rfl fun i hi => ?_
          rw [mem_range] at hi
          simp only [show i ≤ j by omega, show i + 1 ≤ j by omega, ↓reduceIte]
        simp only [le_refl, ↓reduceIte, show ¬ j + 1 ≤ j by omega, hj, hc]
        push_cast; rfl

omit [Fintype V] [DecidableEq V] [DecidableRel E] in
/-- Cutting the closed sub-walk `f p = f (p + d)` out of a walk. -/
theorem cut (f : ℕ → V) {p d r : ℕ} (hf : IsWalk E f (p + d + r)) (hpq : f p = f (p + d)) :
    IsWalk E (fun i => if i ≤ p then f i else f (i + d)) (p + r) ∧
    (fun i => if i ≤ p then f i else f (i + d)) (p + r) = f (p + d + r) ∧
    cost w (fun i => if i ≤ p then f i else f (i + d)) (p + r) +
      cost w (fun i => f (p + i)) d = cost w f (p + d + r) := by
  set g : ℕ → V := fun i => if i ≤ p then f i else f (i + d)
  have hlow : ∀ i ≤ p, g i = f i := fun i hi => by simp [g, hi]
  have hhigh : ∀ t, g (p + t) = f (p + d + t) := by
    intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [g, hpq]
    · simp only [g, show ¬ p + t ≤ p by omega, ↓reduceIte]
      congr 1; omega
  refine ⟨?_, by rw [hhigh], ?_⟩
  · intro i hi
    by_cases hip : i < p
    · rw [hlow i hip.le, hlow (i + 1) hip]
      exact hf i (by omega)
    · obtain ⟨t, rfl⟩ : ∃ t, i = p + t := ⟨i - p, by omega⟩
      rw [hhigh, show p + t + 1 = p + (t + 1) by omega, hhigh]
      exact hf (p + d + t) (by omega)
  · simp only [cost]
    rw [sum_range_add, sum_range_add, sum_range_add]
    have h1 : ∑ i ∈ range p, w (g i) (g (i + 1)) = ∑ i ∈ range p, w (f i) (f (i + 1)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [hlow i hi.le, hlow (i + 1) hi]
    have h2 : ∑ t ∈ range r, w (g (p + t)) (g (p + t + 1)) =
        ∑ t ∈ range r, w (f (p + d + t)) (f (p + d + t + 1)) := by
      refine sum_congr rfl fun t _ => ?_
      rw [hhigh, show p + t + 1 = p + (t + 1) by omega, hhigh]
      rfl
    have h3 : ∑ t ∈ range d, w (f (p + t)) (f (p + (t + 1))) =
        ∑ t ∈ range d, w (f (p + t)) (f (p + t + 1)) := rfl
    rw [h1, h2, h3]
    ring

omit [DecidableEq V] [DecidableRel E] in
/-- **Cycle removal.** If no closed walk through a vertex reachable from `s` is negative,
every walk from `s` can be shortened to fewer than `|V|` arcs without increasing its cost. -/
theorem shorten (s : V)
    (hneg : ∀ c L, IsWalk E c L → c L = c 0 → Reach E s (c 0) → 0 ≤ cost w c L) :
    ∀ j f, IsWalk E f j → f 0 = s → ∃ g j', IsWalk E g j' ∧ g 0 = s ∧ g j' = f j ∧
      j' < Fintype.card V ∧ cost w g j' ≤ cost w f j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro f hf h0
    by_cases hj : j < Fintype.card V
    · exact ⟨f, j, hf, h0, rfl, hj, le_rfl⟩
    obtain ⟨p, q, hpq, hfeq, hq⟩ : ∃ p q, p < q ∧ f p = f q ∧ q ≤ j := by
      have hc : (univ : Finset V).card < (range (j + 1)).card := by
        rw [card_range, card_univ]; omega
      obtain ⟨a, ha, b, hb, hab, he⟩ :=
        exists_ne_map_eq_of_card_lt_of_maps_to hc (f := f) (fun a _ => mem_univ (f a))
      rw [mem_range] at ha hb
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, h, he, by omega⟩
      · exact ⟨b, a, h, he.symm, by omega⟩
    have hjs : j = p + (q - p) + (j - q) := by omega
    have hf' : IsWalk E f (p + (q - p) + (j - q)) := by rw [← hjs]; exact hf
    have hfeq' : f p = f (p + (q - p)) := by rw [Nat.add_sub_cancel' hpq.le]; exact hfeq
    obtain ⟨hgw, hgend, hgcost⟩ := cut E w f hf' hfeq'
    have hcyc : 0 ≤ cost w (fun i => f (p + i)) (q - p) := by
      refine hneg _ _ (fun i hi => hf (p + i) (by omega)) ?_ ⟨f, p, ?_, h0, rfl⟩
      · simp only [add_zero]; exact hfeq'.symm
      · exact fun i hi => hf i (by omega)
    obtain ⟨g, j', hg, hg0, hgj, hj', hc⟩ := ih (p + (j - q)) (by omega) _ hgw
      (by simp [h0])
    refine ⟨g, j', hg, hg0, ?_, hj', ?_⟩
    · rw [hgj]; exact hgend.trans (congrArg f hjs.symm)
    · rw [hjs]; linarith

/-- With no reachable negative cycle, `bf (|V| - 1) v` is a lower bound for the cost of every
walk `s ⇝ v`. -/
theorem bf_shortest (s : V)
    (hneg : ∀ c L, IsWalk E c L → c L = c 0 → Reach E s (c 0) → 0 ≤ cost w c L)
    (f : ℕ → V) (j : ℕ) (hw : IsWalk E f j) (h0 : f 0 = s) :
    bf E w s (Fintype.card V - 1) (f j) ≤ (cost w f j : WithTop ℤ) := by
  obtain ⟨g, j', hg, hg0, hgj, hj', hc⟩ := shorten E w s hneg j f hw h0
  rw [← hgj]
  exact (bf_le E w s g _ j' hg hg0 (by omega)).trans (WithTop.coe_le_coe.2 hc)

/-- With no reachable negative cycle, the table is final after `|V| - 1` rounds. -/
theorem bf_stable (s : V)
    (hneg : ∀ c L, IsWalk E c L → c L = c 0 → Reach E s (c 0) → 0 ≤ cost w c L)
    (k : ℕ) (v : V) : bf E w s (Fintype.card V - 1) v ≤ bf E w s k v := by
  by_cases h : bf E w s k v = ⊤
  · rw [h]; exact le_top
  obtain ⟨f, j, hw, h0, hj, -, heq⟩ := bf_achieved E w s k v h
  rw [heq, ← hj]
  exact bf_shortest E w s hneg f j hw h0

/-- **Negative-cycle detection.** Round `|V|` of Bellman–Ford changes nothing iff every closed
walk through a vertex reachable from `s` has nonnegative cost. -/
theorem detects (s : V) :
    (∀ v, bf E w s (Fintype.card V) v = bf E w s (Fintype.card V - 1) v) ↔
      ∀ c L, IsWalk E c L → c L = c 0 → Reach E s (c 0) → 0 ≤ cost w c L := by
  constructor
  · intro hfix c L hc hcl hr
    have hn : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨c 0⟩
    set m := Fintype.card V - 1
    have hm : Fintype.card V = m + 1 := by omega
    set d := bf E w s m
    have hstep : ∀ v, step E w d v = d v := fun v => by
      have := hfix v; rw [hm] at this; exact this
    have hall : ∀ t, bf E w s (m + t) = d := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        funext v
        change step E w (bf E w s (m + t)) v = d v
        rw [ih, hstep]
    obtain ⟨f, j, hfw, hf0, hfj⟩ := hr
    have hfin : d (c 0) ≠ ⊤ := by
      have := bf_le E w s f (m + j) j hfw hf0 (by omega)
      rw [hall, hfj] at this
      exact ne_top_of_le_ne_top WithTop.coe_ne_top this
    have hrel : ∀ i ≤ L, d (c i) ≤ d (c 0) + (cost w c i : WithTop ℤ) := by
      intro i
      induction i with
      | zero => intro; simp [cost]
      | succ i ih =>
        intro hi
        calc d (c (i + 1)) = step E w d (c (i + 1)) := (hstep _).symm
          _ ≤ d (c i) + (w (c i) (c (i + 1)) : WithTop ℤ) := step_le_edge E w d (hc i hi)
          _ ≤ d (c 0) + (cost w c i : WithTop ℤ) + (w (c i) (c (i + 1)) : WithTop ℤ) := by
              gcongr; exact ih (by omega)
          _ = d (c 0) + (cost w c (i + 1) : WithTop ℤ) := by
              rw [cost_succ, add_assoc]; push_cast; rfl
    have := hrel L le_rfl
    rw [hcl] at this
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hfin
    rw [← ha, ← WithTop.coe_add, WithTop.coe_le_coe] at this
    linarith
  · intro hneg v
    have hn : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
    refine le_antisymm ?_ (bf_stable E w s hneg _ v)
    have := bf_succ_le E w s (Fintype.card V - 1) v
    rwa [Nat.sub_add_cancel hn] at this

end BellmanFord
