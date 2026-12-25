/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFindSchedule

/-!
# Weighted union-find growth with adversarial ties fails on the cycle of length 5

Delfosse–Nickerson (arXiv:1709.06218v3), Section 5, propose *weighted growth*: "always growing
the cluster with the smallest boundary size". The source does not say what happens when several
odd clusters have the smallest boundary size, and states no correction guarantee for this rule.

This file shows that Theorem 1 (`t + 2s < d` is corrected) fails for weighted growth when ties are
broken adversarially, that is, when a round may grow any nonempty set of odd clusters of smallest
boundary size. Growing all of them, or exactly one of them, is not covered by this example: one
per round is correct (`UnionFind.uf_corrects_sequential`); all of them is open.

The graph is the cycle of length `5` (vertices and edges `Fin 5`, edge `e` joins `e` and `e + 1`),
with no open vertex and no stabilizer, so `d = 5`. The error is on the edges `0` and `2` (`t = 0`,
`s = 2`, `t + 2s = 4 < 5`); its syndrome is `{0, 1, 2, 3}`. In every round each odd cluster has one
vertex and two edges at its boundary, so all odd clusters tie, and the schedule grows:

1. the cluster of vertex `0`;
2. the cluster of vertex `3`;
3. the clusters of vertices `0` and `1` (both grow the half of edge `0` at vertex `1`);
4. the clusters of vertices `2` and `3` (both grow the half of edge `2` at vertex `2`).

Then every half-edge is grown, no cluster is odd, and peeling on the spanning tree of the edges
`1, 2, 3, 4` returns the edges `1, 3, 4`: the residual is the whole cycle, a nontrivial logical
operator (`ring_counterexample`).
-/

open Finset Peeling

namespace UnionFind.Ring

/-- The cycle of length `5`: edge `e` joins `e` and `e + 1`. -/
def ends : Fin 5 → Fin 5 × Fin 5 := fun e => (e, e + 1)

/-- No open vertex. -/
def O : Fin 5 → Prop := fun _ => False

instance : DecidablePred O := fun _ => instDecidableFalse

/-- The error: edges `0` and `2`. -/
def z : Fin 5 → F2 := ![1, 0, 1, 0, 0]

/-- The syndrome of the error. -/
theorem relBd_z : relBd ends O z = ![1, 1, 1, 1, 0] := by
  funext v; fin_cases v <;> rfl

/-- A component labelling decides reachability: adjacent nodes have the same label, and
following `par` (an adjacent node, or the node itself) `n` times maps nodes with the same label to
the same node. -/
theorem reachable_iff_label {N : Type*} {G : SimpleGraph N} (ℓ : N → ℕ) (par : N → N) (n : ℕ)
    (h1 : ∀ x y, G.Adj x y → ℓ x = ℓ y) (h2 : ∀ x, par x = x ∨ G.Adj x (par x))
    (h3 : ∀ x y, ℓ x = ℓ y → par^[n] x = par^[n] y) {x y : N} :
    G.Reachable x y ↔ ℓ x = ℓ y := by
  have hpar : ∀ k x, G.Reachable x (par^[k] x) := by
    intro k
    induction k with
    | zero => exact fun _ => .refl _
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply']
      refine (ih x).trans ?_
      rcases h2 (par^[k] x) with h | h
      · rw [h]
      · exact h.reachable
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih => exact (h1 _ _ h).trans ih
  · intro h
    exact (hpar n x).trans ((h3 x y h) ▸ (hpar n y).symm)

/-- Nodes of the subdivided graph: vertices `inl v` and midpoints `inr e`. -/
abbrev N := Fin 5 ⊕ Fin 5

/-- A labelling of the components of `halfGraph ends H`, checked by `decide`. -/
structure Lab (H : Finset (Fin 5 × Bool)) where
  ℓ : N → ℕ
  par : N → N
  n : ℕ
  h1 : ∀ x y : N, ∀ h ∈ H, ((x = .inl (endOf ends h) ∧ y = .inr h.1) ∨
    (y = .inl (endOf ends h) ∧ x = .inr h.1)) → ℓ x = ℓ y
  h2 : ∀ x, par x = x ∨ ∃ h ∈ H, ((x = .inl (endOf ends h) ∧ par x = .inr h.1) ∨
    (par x = .inl (endOf ends h) ∧ x = .inr h.1))
  h3 : ∀ x y, ℓ x = ℓ y → par^[n] x = par^[n] y

variable {H : Finset (Fin 5 × Bool)}

theorem Lab.reach (L : Lab H) {x y : N} : (halfGraph ends H).Reachable x y ↔ L.ℓ x = L.ℓ y :=
  reachable_iff_label (G := halfGraph ends H) L.ℓ L.par L.n
    (fun x y ⟨h, hh, hxy⟩ => L.h1 x y h hh hxy) L.h2 L.h3

/-- The syndrome, as a vector. -/
def σ : Fin 5 → F2 := ![1, 1, 1, 1, 0]

/-- Oddness read off a labelling. -/
def Lab.odd (L : Lab H) (p : N) : Prop :=
  ∑ v ∈ univ.filter (fun v : Fin 5 => L.ℓ p = L.ℓ (.inl v)), σ v = 1

instance (L : Lab H) : DecidablePred L.odd := fun _ => by unfold Lab.odd; infer_instance

theorem Lab.isOdd_iff (L : Lab H) {p : N} : IsOdd ends O H σ p ↔ L.odd p := by
  unfold IsOdd Lab.odd
  simp only [L.reach, O, not_false_eq_true, implies_true, true_and]

theorem Lab.grows_iff (L : Lab H) {C : N → Prop} {x : N} :
    Grows ends O σ C H x ↔ ∃ p, C p ∧ L.odd p ∧ L.ℓ p = L.ℓ x := by
  unfold Grows
  simp only [L.isOdd_iff, L.reach]

theorem Lab.growSome_eq (L : Lab H) {C : N → Prop} {H' : Finset (Fin 5 × Bool)}
    (h : ∀ i, i ∈ H' ↔ i ∈ H ∨ (∃ p, C p ∧ L.odd p ∧ L.ℓ p = L.ℓ (.inl (endOf ends i))) ∨
      ∃ p, C p ∧ L.odd p ∧ L.ℓ p = L.ℓ (.inr i.1)) :
    growSome ends O σ C H = H' := by
  ext i
  rw [mem_growSome, L.grows_iff, L.grows_iff, h]

/-! ### The schedule -/

/-- The half-edges grown after each round. -/
def H1 : Finset (Fin 5 × Bool) := {(0, false), (4, true)}
def H2 : Finset (Fin 5 × Bool) := {(0, false), (4, true), (3, false), (2, true)}
def H3 : Finset (Fin 5 × Bool) :=
  {(0, false), (4, true), (3, false), (2, true), (0, true), (4, false), (1, false)}

/-- Component labellings of the four states. -/
def L0 : Lab ∅ where
  ℓ := Sum.elim (fun v => v) (fun e => 5 + e)
  par := id
  n := 0
  h1 := by decide
  h2 := by decide
  h3 := by decide

def L1 : Lab H1 where
  ℓ := Sum.elim ![0, 1, 2, 3, 4] ![0, 6, 7, 8, 0]
  par := Sum.elim (fun v => .inl v) ![.inl 0, .inr 1, .inr 2, .inr 3, .inl 0]
  n := 1
  h1 := by decide
  h2 := by decide
  h3 := by decide

def L2 : Lab H2 where
  ℓ := Sum.elim ![0, 1, 2, 3, 4] ![0, 6, 3, 3, 0]
  par := Sum.elim (fun v => .inl v) ![.inl 0, .inr 1, .inl 3, .inl 3, .inl 0]
  n := 1
  h1 := by decide
  h2 := by decide
  h3 := by decide

def L3 : Lab H3 where
  ℓ := Sum.elim ![0, 0, 2, 3, 0] ![0, 0, 3, 3, 0]
  par := Sum.elim ![.inl 0, .inr 0, .inl 2, .inl 3, .inr 4]
    ![.inl 0, .inl 1, .inl 3, .inl 3, .inl 0]
  n := 3
  h1 := by decide
  h2 := by decide
  h3 := by decide

def L4 : Lab univ where
  ℓ := fun _ => 0
  par := Sum.elim ![.inl 0, .inr 0, .inr 1, .inr 3, .inr 4]
    ![.inl 0, .inl 1, .inl 3, .inl 4, .inl 0]
  n := 5
  h1 := by decide
  h2 := by decide
  h3 := by decide

theorem round1 : growSome ends O σ (· = .inl 0) ∅ = H1 := L0.growSome_eq (by decide)
theorem round2 : growSome ends O σ (· = .inl 3) H1 = H2 := L1.growSome_eq (by decide)
theorem round3 : growSome ends O σ (fun p => p = .inl 0 ∨ p = .inl 1) H2 = H3 :=
  L2.growSome_eq (by decide)
theorem round4 : growSome ends O σ (fun p => p = .inl 2 ∨ p = .inl 3) H3 = univ :=
  L3.growSome_eq (by decide)

/-! ### The weighted rule -/

variable (H) in
open Classical in
/-- The **boundary size** of the cluster of `p`: the edges at its vertices that are not grown
completely. -/
noncomputable def bsize (p : N) : ℕ :=
  #(univ.filter fun e : Fin 5 => ¬ ((e, false) ∈ H ∧ (e, true) ∈ H) ∧
    ((halfGraph ends H).Reachable p (.inl (ends e).1) ∨
      (halfGraph ends H).Reachable p (.inl (ends e).2)))

variable (H) in
open Classical in
/-- The number of vertices of the cluster of `p`. -/
noncomputable def vsize (p : N) : ℕ :=
  #(univ.filter fun v : Fin 5 => (halfGraph ends H).Reachable p (.inl v))

variable (H) in
/-- A round allowed by weighted growth with adversarial ties: it grows a nonempty set of odd
clusters, each of smallest boundary size (and, here, also of smallest number of vertices). -/
def WeightedRound (C : N → Prop) : Prop :=
  (∃ p, C p ∧ IsOdd ends O H σ p) ∧ ∀ p, C p → IsOdd ends O H σ p ∧
    ∀ q, IsOdd ends O H σ q → bsize H p ≤ bsize H q ∧ vsize H p ≤ vsize H q

def Lab.bsize (L : Lab H) (p : N) : ℕ :=
  #(univ.filter fun e : Fin 5 => ¬ ((e, false) ∈ H ∧ (e, true) ∈ H) ∧
    (L.ℓ p = L.ℓ (.inl (ends e).1) ∨ L.ℓ p = L.ℓ (.inl (ends e).2)))

def Lab.vsize (L : Lab H) (p : N) : ℕ := #(univ.filter fun v : Fin 5 => L.ℓ p = L.ℓ (.inl v))

theorem Lab.weightedRound_iff (L : Lab H) {C : N → Prop} :
    WeightedRound H C ↔ (∃ p, C p ∧ L.odd p) ∧ ∀ p, C p → L.odd p ∧
      ∀ q, L.odd q → L.bsize p ≤ L.bsize q ∧ L.vsize p ≤ L.vsize q := by
  unfold WeightedRound Ring.bsize Ring.vsize Lab.bsize Lab.vsize
  simp only [L.isOdd_iff, L.reach]

theorem weighted1 : WeightedRound ∅ (· = .inl 0) := L0.weightedRound_iff.2 (by decide)
theorem weighted2 : WeightedRound H1 (· = .inl 3) := L1.weightedRound_iff.2 (by decide)
theorem weighted3 : WeightedRound H2 (fun p => p = .inl 0 ∨ p = .inl 1) :=
  L2.weightedRound_iff.2 (by decide)
theorem weighted4 : WeightedRound H3 (fun p => p = .inl 2 ∨ p = .inl 3) :=
  L3.weightedRound_iff.2 (by decide)

theorem not_isOdd_univ (p : N) : ¬ IsOdd ends O univ σ p := by
  rw [L4.isOdd_iff]
  revert p
  decide

/-! ### Peeling -/

/-- The spanning tree used by the peeling decoder: the edges `1, 2, 3, 4`. -/
def F : Finset (Fin 5) := {1, 2, 3, 4}

theorem grownEdges_univ : grownEdges (univ : Finset (Fin 5 × Bool)) = univ := by decide

theorem isForest_F : IsForest ends O F := by
  intro w hw h0
  have hw' : ∀ e ∉ F, w e = 0 := hw
  clear hw
  revert w
  decide

theorem spans_F : Spans ends O (grownEdges univ) F := by
  rw [grownEdges_univ]
  refine ⟨subset_univ _, fun w _ => ?_⟩
  have key : ∀ w : Fin 5 → F2, ∃ a : Fin 5 → F2, (∀ e ∉ F, a e = 0) ∧
      relBd ends O a = relBd ends O w := by decide
  obtain ⟨a, ha, h⟩ := key w
  exact ⟨a, ha, h⟩

/-! ### The counterexample -/

/-- The choices of the four rounds: the cluster of vertex `0`; of vertex `3`; of vertices `0`
and `1`; of vertices `2` and `3`. -/
def C1 : N → Prop := (· = .inl 0)
def C2 : N → Prop := (· = .inl 3)
def C3 : N → Prop := fun p => p = .inl 0 ∨ p = .inl 1
def C4 : N → Prop := fun p => p = .inl 2 ∨ p = .inl 3

/-- **Weighted growth with adversarial ties does not satisfy Theorem 1 of Delfosse–Nickerson.**
On the cycle of length `5`, every relative cycle of weight below `d = 5` is zero, and the error
`z` on the edges `0` and `2` has `t + 2s = 4 < 5`. The four rounds `C1`–`C4` are allowed by
weighted growth (DN Section 5: "always growing the cluster with the smallest boundary size"),
each growing a nonempty set of odd clusters of smallest boundary size. After them all half-edges
are grown and no cluster is odd. The peeling decoder on the spanning tree `F` of the grown edges
has a complete run, and every complete run returns a correction `C` with `z + C ≠ 0`, a
nontrivial logical operator. -/
theorem ring_counterexample :
    (∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < 5 →
      w ∈ (⊥ : Submodule F2 (Fin 5 → F2))) ∧
    #(∅ : Finset (Fin 5)) + 2 * #(univ.filter (z · ≠ 0) \ ∅) < 5 ∧
    relBd ends O z = σ ∧
    growSome ends O σ C4 (growSome ends O σ C3 (growSome ends O σ C2
      (growSome ends O σ C1 (initHalves ∅)))) = univ ∧
    WeightedRound (initHalves ∅) C1 ∧ WeightedRound H1 C2 ∧ WeightedRound H2 C3 ∧
    WeightedRound H3 C4 ∧
    (∀ p, ¬ IsOdd ends O univ σ p) ∧
    IsForest ends O F ∧ Spans ends O (grownEdges univ) F ∧
    (∃ σ' C, Run ends O (F, relBd ends O z, 0) (∅, σ', C)) ∧
    ∀ σ' C, Run ends O (F, relBd ends O z, 0) (∅, σ', C) →
      z + C ∉ (⊥ : Submodule F2 (Fin 5 → F2)) := by
  have hinit : initHalves (∅ : Finset (Fin 5)) = ∅ := by decide
  have hz : z ∈ supp (grownEdges (univ : Finset (Fin 5 × Bool))) := by
    rw [grownEdges_univ]; exact fun e he => absurd (mem_univ e) he
  have hpeel := peeling_decoder isForest_F spans_F hz
  refine ⟨fun w h0 hlt => ?_, by decide, relBd_z, ?_, hinit ▸ weighted1, weighted2, weighted3,
    weighted4, not_isOdd_univ, isForest_F, spans_F, hpeel.1, fun σ' C hrun => ?_⟩
  · rw [Submodule.mem_bot]
    revert w
    decide
  · rw [hinit]
    exact (congrArg _ (congrArg _ (congrArg _ round1))).trans
      ((congrArg _ (congrArg _ round2)).trans ((congrArg _ round3).trans round4))
  · -- the correction is the vector on the edges `1, 3, 4` of the tree
    have hc : (![0, 1, 0, 1, 1] : Fin 5 → F2) ∈ supp F := by
      rw [mem_supp]; decide
    have hcσ : relBd ends O ![0, 1, 0, 1, 1] = relBd ends O z := by
      funext v; fin_cases v <;> rfl
    rw [Run.eq_of_isForest isForest_F hrun hc hcσ, Submodule.mem_bot]
    decide

end UnionFind.Ring
