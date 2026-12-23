/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Ring

/-!
# Forests and the arboricity lower bound

* `IsAcyclic.card_edgeFinset_add_one_le`: a forest on a nonempty vertex set `V` has at most
  `|V| - 1` edges (extend it to a spanning tree of the complete graph);
* `card_edgeFinset_le_of_cover`: if `G` is covered by `t` forests, `e(G) ≤ t (|V| - 1)`;
* `card_edgeFinset_induce_le_of_cover`: the same holds on every vertex subset `W`:
  `e(G[W]) ≤ t (|W| - 1)` — the easy direction of the Nash-Williams arboricity theorem;
* `le_mul_of_top_cover`: covering the complete graph `K_n` by `t` forests needs `n ≤ 2t`.
-/

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A forest on a nonempty finite vertex set has at most `|V| - 1` edges. -/
theorem IsAcyclic.card_edgeFinset_add_one_le [Nonempty V] [Fintype G.edgeSet]
    (h : G.IsAcyclic) : #G.edgeFinset + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨F, hGF, -, hF, hreach⟩ :=
    (⊤ : SimpleGraph V).exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic le_top h
  have hconn : F.Connected := by
    rw [connected_iff_exists_forall_reachable]
    obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨v, fun w => ?_⟩
    rw [hreach]
    by_cases hvw : v = w
    · subst hvw; rfl
    · exact (show (⊤ : SimpleGraph V).Adj v w from hvw).reachable
  have htree : F.IsTree := ⟨hconn, hF⟩
  rw [← htree.card_edgeFinset]
  gcongr

/-- A graph covered by `t` forests has at most `t (|V| - 1)` edges. -/
theorem card_edgeFinset_le_of_cover [DecidableRel G.Adj] {t : ℕ}
    (F : Fin t → SimpleGraph V) (hF : ∀ i, (F i).IsAcyclic)
    (hcover : G ≤ ⨆ i, F i) : #G.edgeFinset ≤ t * (Fintype.card V - 1) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : G.edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | mk u v => exact hV.elim u
    simp [this]
  have hsub : G.edgeFinset ⊆ univ.biUnion fun i => (F i).edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | mk u v =>
      simp only [mem_edgeFinset, mem_edgeSet] at he
      obtain ⟨i, hi⟩ := iSup_adj.mp (hcover he)
      simp only [mem_biUnion, mem_univ, true_and, mem_edgeFinset, mem_edgeSet]
      exact ⟨i, hi⟩
  calc #G.edgeFinset ≤ #(univ.biUnion fun i => (F i).edgeFinset) := card_le_card hsub
    _ ≤ ∑ i, #(F i).edgeFinset := card_biUnion_le
    _ ≤ ∑ _i : Fin t, (Fintype.card V - 1) := sum_le_sum fun i _ => by
        have := (hF i).card_edgeFinset_add_one_le; omega
    _ = t * (Fintype.card V - 1) := by simp

omit [Fintype V] in
/-- **Nash-Williams lower bound**: a graph covered by `t` forests has
`e(G[W]) ≤ t (|W| - 1)` for every vertex subset `W`. -/
theorem card_edgeFinset_induce_le_of_cover [DecidableRel G.Adj] {t : ℕ}
    (F : Fin t → SimpleGraph V) (hF : ∀ i, (F i).IsAcyclic)
    (hcover : G ≤ ⨆ i, F i) (W : Finset V) :
    #(G.induce (W : Set V)).edgeFinset ≤ t * (#W - 1) := by
  classical
  have h := card_edgeFinset_le_of_cover (G := G.induce (W : Set V))
    (fun i => (F i).induce (W : Set V)) (fun i => (hF i).induce _) (fun u v huv => by
      obtain ⟨i, hi⟩ := iSup_adj.mp (hcover huv)
      exact iSup_adj.mpr ⟨i, hi⟩)
  simpa using h

/-- Covering `K_n` by `t` forests requires `n ≤ 2t`. -/
theorem le_mul_of_top_cover {t : ℕ} (F : Fin t → SimpleGraph V)
    (hF : ∀ i, (F i).IsAcyclic)
    (hcover : (⊤ : SimpleGraph V) ≤ ⨆ i, F i) (hV : 2 ≤ Fintype.card V) :
    Fintype.card V ≤ 2 * t := by
  classical
  have h := card_edgeFinset_le_of_cover F hF hcover
  rw [card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right] at h
  set m := Fintype.card V
  have hm : 0 < m - 1 := by omega
  have h2 : m * (m - 1) / 2 * 2 = m * (m - 1) :=
    Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd
  have : m * (m - 1) ≤ 2 * t * (m - 1) := by
    calc m * (m - 1) = m * (m - 1) / 2 * 2 := h2.symm
      _ ≤ t * (m - 1) * 2 := Nat.mul_le_mul_right 2 h
      _ = 2 * t * (m - 1) := by ring
  exact Nat.le_of_mul_le_mul_right this hm

end SimpleGraph
