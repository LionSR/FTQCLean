/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum

/-!
# List colouring

A *list assignment* gives each vertex `v` a finite set `L v` of allowed colours. `G[s]` is
*`k`-choosable* if it has a proper colouring from any lists of size at least `k`
(`ListColouring.Choosable`). Choosability bounds the chromatic number from above.

**Theorem** (`ListColouring.choosable_of_degenerate`). If every nonempty `t ⊆ s` has a vertex with
fewer than `k` neighbours in `t`, then `G[s]` is `k`-choosable: remove such a vertex, colour the
rest, and give it a colour of its list unused by its neighbours. So graphs of maximum degree `Δ`
are `(Δ + 1)`-choosable.

**Theorem** (`ListColouring.not_choosable`; Erdős, Rubin and Taylor 1979). The complete bipartite
graph `K_{m,m}` with `m = C(2k - 1, k)` is not `k`-choosable, although it is `2`-colourable. Give
the vertices on each side the `k`-subsets of `{0, …, 2k - 2}` as lists. If the left side uses a set
`U` of at least `k` colours, the right vertex whose list is a `k`-subset of `U` clashes with a left
vertex; otherwise at least `k` colours are unused on the left, and the left vertex whose list
consists of them has no colour.

## References

* P. Erdős, A. L. Rubin and H. Taylor, *Choosability in graphs*, Congr. Numer. 26 (1979).
* V. G. Vizing, *Vertex colorings with given colors*, Metody Diskret. Analiz. 29 (1976).
-/

open Finset

namespace ListColouring

variable {V : Type*} {G : SimpleGraph V}

variable (G) in
/-- `G[s]` has a proper colouring choosing `f v ∈ L v`. -/
def ListCol (s : Finset V) (L : V → Finset ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ v ∈ s, f v ∈ L v) ∧ ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → f u ≠ f v

variable (G) in
/-- `G[s]` is `k`-choosable. -/
def Choosable (s : Finset V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v ∈ s, k ≤ #(L v)) → ListCol G s L

/-- A list colouring of `s - v` extends to `s` if `v` has fewer neighbours in `s` than colours in
its list. -/
theorem listCol_insert [DecidableEq V] [DecidableRel G.Adj] {s : Finset V} {v : V}
    {L : V → Finset ℕ} (h : ListCol G (s.erase v) L) (hdeg : #(s.filter (G.Adj v)) < #(L v)) :
    ListCol G s L := by
  obtain ⟨f, hfL, hf⟩ := h
  obtain ⟨j, hj⟩ : (L v \ (s.filter (G.Adj v)).image f).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, sdiff_eq_empty_iff_subset]
    intro hsub
    have := (card_le_card hsub).trans card_image_le
    omega
  rw [mem_sdiff] at hj
  have hnb : ∀ w ∈ s, G.Adj v w → f w ≠ j := fun w hw hvw hfw =>
    hj.2 (mem_image.2 ⟨w, mem_filter.2 ⟨hw, hvw⟩, hfw⟩)
  refine ⟨Function.update f v j, fun u hu => ?_, fun u hu w hw huw => ?_⟩
  · by_cases huv : u = v
    · subst huv; simpa using hj.1
    · rw [Function.update_of_ne huv]; exact hfL u (mem_erase.2 ⟨huv, hu⟩)
  · by_cases huv : u = v <;> by_cases hwv : w = v
    · subst huv; subst hwv; exact absurd huw G.irrefl
    · subst huv
      rw [Function.update_self, Function.update_of_ne hwv]
      exact (hnb w hw huw).symm
    · subst hwv
      rw [Function.update_self, Function.update_of_ne huv]
      exact hnb u hu huw.symm
    · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
      exact hf u (mem_erase.2 ⟨huv, hu⟩) w (mem_erase.2 ⟨hwv, hw⟩) huw

/-- **Degenerate graphs are choosable.** If every nonempty `t ⊆ s` has a vertex with fewer than
`k` neighbours in `t`, then `G[s]` is `k`-choosable. -/
theorem choosable_of_degenerate [DecidableRel G.Adj] {k : ℕ} (s : Finset V)
    (h : ∀ t ⊆ s, t.Nonempty → ∃ v ∈ t, #(t.filter (G.Adj v)) < k) : Choosable G s k := by
  classical
  intro L hL
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨fun _ => 0, by simp, by simp⟩
  obtain ⟨v, hv, hdeg⟩ := h s Subset.rfl hs
  have := ih (s.erase v) (erase_ssubset hv)
    (fun t ht htne => h t (ht.trans (erase_subset _ _)) htne)
    (fun u hu => hL u (mem_of_mem_erase hu))
  exact listCol_insert this (hdeg.trans_le (hL v hv))

/-- Graphs of maximum degree at most `Δ` are `(Δ + 1)`-choosable. -/
theorem choosable_of_degree_le [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, ∀ t : Finset V, #(t.filter (G.Adj v)) ≤ Δ) (s : Finset V) :
    Choosable G s (Δ + 1) :=
  choosable_of_degenerate s fun t _ ⟨v, hv⟩ => ⟨v, hv, Nat.lt_succ_of_le (hΔ v t)⟩

/-! ### The Erdős–Rubin–Taylor example -/

/-- The `k`-subsets of `{0, …, 2k - 2}`. -/
abbrev Ksub (k : ℕ) := {S : Finset (Fin (2 * k - 1)) // #S = k}

theorem card_ksub (k : ℕ) : Fintype.card (Ksub k) = (2 * k - 1).choose k := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

/-- Each vertex of `K_{m,m}` gets its own `k`-subset as list. -/
def lists (k : ℕ) : Ksub k ⊕ Ksub k → Finset ℕ :=
  Sum.elim (fun S => S.val.map Fin.valEmbedding) (fun S => S.val.map Fin.valEmbedding)

/-- **Erdős–Rubin–Taylor.** `K_{m,m}` with `m = C(2k - 1, k)` is not `k`-choosable. -/
theorem not_choosable (k : ℕ) :
    ¬ Choosable (completeBipartiteGraph (Ksub k) (Ksub k)) univ k := by
  intro h
  obtain ⟨f, hf, hp⟩ := h (lists k) fun v _ => by
    rcases v with S | S <;> simp [lists, S.property]
  have hmem : ∀ v, ∃ c ∈ Sum.elim (fun S : Ksub k => S.val) (fun S : Ksub k => S.val) v,
      c.val = f v := by
    intro v
    have := hf v (mem_univ v)
    rcases v with S | S <;> simpa [lists] using this
  let U : Finset (Fin (2 * k - 1)) := univ.filter fun c => ∃ S : Ksub k, f (Sum.inl S) = c.val
  by_cases hU : k ≤ #U
  · obtain ⟨T, hTU, hT⟩ := exists_subset_card_eq hU
    obtain ⟨c, hc, hcf⟩ := hmem (Sum.inr ⟨T, hT⟩)
    obtain ⟨S, hS⟩ := (mem_filter.1 (hTU hc)).2
    exact hp (Sum.inl S) (mem_univ _) (Sum.inr ⟨T, hT⟩) (mem_univ _) (by simp)
      (hS.trans hcf)
  · have : k ≤ #Uᶜ := by rw [card_compl, Fintype.card_fin]; omega
    obtain ⟨T, hTU, hT⟩ := exists_subset_card_eq this
    obtain ⟨c, hc, hcf⟩ := hmem (Sum.inl ⟨T, hT⟩)
    exact mem_compl.1 (hTU hc) (mem_filter.2 ⟨mem_univ _, ⟨T, hT⟩, hcf.symm⟩)

/-- `K_{m,m}` is `2`-colourable. -/
theorem listCol_two (k : ℕ) : ListCol (completeBipartiteGraph (Ksub k) (Ksub k)) univ
    (fun _ => {0, 1}) :=
  ⟨Sum.elim (fun _ => 0) (fun _ => 1), fun v _ => by rcases v with _ | _ <;> simp,
    fun u _ v _ huv => by rcases u with _ | _ <;> rcases v with _ | _ <;> simp_all⟩

end ListColouring
