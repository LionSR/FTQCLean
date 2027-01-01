/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card

/-!
# Greedy colourings

The parallel schedules of the constant-overhead constructions colour a conflict graph greedily:
the generators of a quantum expander code are split into `χ` classes with pairwise disjoint
syndrome neighbourhoods, `χ` one more than the degree of the conflict graph (Fawzi, Grospellier,
Leverrier, arXiv:1808.03821v1, Lemma 21 (`partition`), lines 994–1006), and the two-register
gates of one layer of a computation are scheduled by an edge colouring of the graph of registers
(Yamasaki–Koashi, arXiv:2207.08826v3, `main_file.tex`, lines 2351–2357).

* `Finset.exists_coloring_of_card_filter_le`: **greedy colouring.** A finite set with a symmetric
  conflict relation in which every element conflicts with at most `m` others has a colouring
  with `m + 1` colours in which conflicting elements get different colours.
* `Finset.exists_disjoint_coloring_of_card_filter_le`: the same for a family of finite sets,
  conflict meaning a common element: sets of one colour are pairwise disjoint (FGL18, Lemma 21).
* `SimpleGraph.exists_edgeColoring_of_degree_le`: **greedy edge colouring.** The edges of a
  finite graph of maximum degree at most `K` are coloured with `2 (K - 1) + 1` colours so that
  edges of one colour share no vertex.

**Note on edge colouring (`K + 1` colours):** Vizing's sharp `K + 1` edge-colouring bound used by
Yamasaki–Koashi (their reference [B22]) is now proved separately in
`FTQCLean/ForMathlib/Combinatorics/Latin/Vizing.lean` (`SimpleGraph.exists_edgeColoring_vizing`),
resolving `docs/paper-gaps/yk22_edge_coloring.tex`. The greedy `2K - 1` bound is retained here as
a lightweight corollary of `Finset.exists_coloring_of_card_filter_le`.
-/

open Finset

namespace Finset

variable {ι : Type*} [DecidableEq ι]

/-- **Greedy colouring** (FGL, arXiv:1808.03821v1, proof of Lemma 21: "the chromatic number is
upper bounded by the degree of the graph (plus 1)"). If `R` is a symmetric relation and every
`i ∈ s` is in relation with at most `m` elements `j ≠ i` of `s`, there is `c : ι → Fin (m + 1)`
with `c i ≠ c j` whenever `i ≠ j` in `s` are in relation. -/
theorem exists_coloring_of_card_filter_le (s : Finset ι) (R : ι → ι → Prop) [DecidableRel R]
    (hsymm : ∀ i j, R i j → R j i) {m : ℕ}
    (hdeg : ∀ i ∈ s, (s.filter fun j => j ≠ i ∧ R i j).card ≤ m) :
    ∃ c : ι → Fin (m + 1), ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j → c i ≠ c j := by
  suffices h : ∀ t ⊆ s, ∃ c : ι → Fin (m + 1), ∀ i ∈ t, ∀ j ∈ t, i ≠ j → R i j → c i ≠ c j from
    h s Subset.rfl
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => 0, by simp⟩
  | insert a t ha ih =>
    intro hts
    obtain ⟨c, hc⟩ := ih ((subset_insert a t).trans hts)
    have has : a ∈ s := hts (mem_insert_self a t)
    have hused : ((t.filter (R a)).image c).card < (univ : Finset (Fin (m + 1))).card := by
      rw [card_univ, Fintype.card_fin, Nat.lt_succ_iff]
      refine card_image_le.trans ((card_le_card fun j hj => ?_).trans (hdeg a has))
      obtain ⟨hjt, hj⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hts (mem_insert_of_mem hjt), fun h => ha (h ▸ hjt), hj⟩
    obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card hused
    have hk' : ∀ j ∈ t, R a j → c j ≠ k := fun j hj hR h =>
      hk (mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, hR⟩, h⟩)
    have hne : ∀ x ∈ t, x ≠ a := fun x hx (h : x = a) => ha (h ▸ hx)
    refine ⟨Function.update c a k, fun i hi j hj hij hR => ?_⟩
    rcases mem_insert.mp hi with hi | hi <;> rcases mem_insert.mp hj with hj | hj
    · exact (hij (hi.trans hj.symm)).elim
    · rw [hi, Function.update_self, Function.update_of_ne (hne j hj)]
      exact (hk' j hj (hi ▸ hR)).symm
    · rw [hj, Function.update_self, Function.update_of_ne (hne i hi)]
      exact hk' i hi (hsymm _ _ (hj ▸ hR))
    · rw [Function.update_of_ne (hne i hi), Function.update_of_ne (hne j hj)]
      exact hc i hi j hj hij hR

/-- **A partition into classes of pairwise disjoint sets** (FGL, arXiv:1808.03821v1, Lemma 21,
lines 994–1006, with `N g = Γ_X(Γ_Z(g))` the syndrome neighbourhood of a generator `g`). If each
`N i`, `i ∈ s`, meets at most `m` of the sets `N j`, `j ∈ s`, `j ≠ i`, then `s` splits into
`m + 1` classes `c⁻¹(k)` such that distinct members of one class have disjoint sets. -/
theorem exists_disjoint_coloring_of_card_filter_le {κ : Type*} [DecidableEq κ] (s : Finset ι)
    (N : ι → Finset κ) {m : ℕ}
    (hdeg : ∀ i ∈ s, (s.filter fun j => j ≠ i ∧ (N i ∩ N j).Nonempty).card ≤ m) :
    ∃ c : ι → Fin (m + 1), ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i = c j → Disjoint (N i) (N j) := by
  obtain ⟨c, hc⟩ := s.exists_coloring_of_card_filter_le (fun i j => (N i ∩ N j).Nonempty)
    (fun i j h => by rwa [inter_comm]) hdeg
  refine ⟨c, fun i hi j hj hij hcij => ?_⟩
  by_contra h
  exact hc i hi j hj hij (not_disjoint_iff_nonempty_inter.mp h) hcij

end Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Greedy edge colouring** (Yamasaki–Koashi, arXiv:2207.08826v3, `main_file.tex`,
lines 2351–2357, with `2K - 1` colours in place of Vizing's `K + 1`). If every vertex has degree
at most `K`, the edges are coloured with `2 (K - 1) + 1` colours so that two distinct edges of
one colour share no vertex: each colour class is a matching. -/
theorem exists_edgeColoring_of_degree_le {K : ℕ} (hK : ∀ v, (G.neighborFinset v).card ≤ K) :
    ∃ c : Sym2 V → Fin (2 * (K - 1) + 1), ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f →
      c e = c f → ∀ v ∈ e, v ∉ f := by
  classical
  have hdeg : ∀ e ∈ G.edgeFinset, (G.edgeFinset.filter fun f => f ≠ e ∧
      ∃ v, v ∈ e ∧ v ∈ f).card ≤ 2 * (K - 1) := by
    intro e he
    have hinc : ∀ x ∈ e, ((G.incidenceFinset x).erase e).card ≤ K - 1 := by
      intro x hx
      have hmem : e ∈ G.incidenceFinset x := mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp he, hx⟩
      rw [card_erase_of_mem hmem, card_incidenceFinset_eq_degree, ← card_neighborFinset_eq_degree]
      exact Nat.sub_le_sub_right (hK x) 1
    induction e using Sym2.ind with
    | _ u w =>
    have hsub : (G.edgeFinset.filter fun f => f ≠ s(u, w) ∧ ∃ v, v ∈ s(u, w) ∧ v ∈ f) ⊆
        (G.incidenceFinset u).erase s(u, w) ∪ (G.incidenceFinset w).erase s(u, w) := by
      intro f hf
      obtain ⟨hfE, hfe, v, hve, hvf⟩ := mem_filter.mp hf
      have hfv : f ∈ (G.incidenceFinset v).erase s(u, w) :=
        mem_erase.mpr ⟨hfe, mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp hfE, hvf⟩⟩
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact mem_union_left _ hfv
      · exact mem_union_right _ hfv
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ (K - 1) + (K - 1) :=
          add_le_add (hinc u (Sym2.mem_mk_left u w)) (hinc w (Sym2.mem_mk_right u w))
      _ = 2 * (K - 1) := (two_mul _).symm
  obtain ⟨c, hc⟩ := G.edgeFinset.exists_coloring_of_card_filter_le
    (fun e f => ∃ v, v ∈ e ∧ v ∈ f) (fun e f ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩) hdeg
  exact ⟨c, fun e he f hf hef hcef v hve hvf =>
    hc e (G.mem_edgeFinset.mpr he) f (G.mem_edgeFinset.mpr hf) hef ⟨v, hve, hvf⟩ hcef⟩

end SimpleGraph
