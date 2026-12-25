/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Peeling
import FTQCLean.Binary.LabelledCycles

/-!
# Syndromes realisable inside an erasure

Lemma 1 of Delfosse–Nickerson (arXiv:1709.06218v3, Section 2): *if `ε` is a connected set of
edges and `σ` a set of vertices of `ε`, some `Z` error inside `ε` has syndrome `σ` if and only if
`σ` has even cardinality.* With open vertices (a surface with boundaries) the condition is
relaxed on components that meet an open vertex. The union-find decoder grows clusters until
every cluster satisfies this condition, and then calls the peeling decoder.

## Main results

* `bd_of_reachable`: a path inside `X` from `u` to `w` gives a vector supported in `X` whose
  (unmasked) boundary is `{u, w}`.
* `realisable_iff_of_reachable`: **Lemma 1** of Delfosse–Nickerson, for a set `X` whose edges
  form one connected graph containing the support of `σ`, and no open vertices.
* `realisable_of_components`: the form the decoder uses, on any set of edges `X` and with open
  vertices. If `σ` vanishes on open vertices and every connected component of `X` that meets no
  open vertex carries an even number of vertices of `σ`, then `σ` is the syndrome of a vector
  supported in `X`.
* `components_of_realisable`: the converse: the syndrome of a vector supported in `X` has even
  weight on each component of `X` without open vertices.

Source: N. Delfosse and N. H. Nickerson, *Almost-linear time decoding algorithm for topological
codes*, arXiv:1709.06218v3 (Quantum 5, 595 (2021)), Lemma 1. The source proves it only by "this
is straightforward"; the proof here pairs vertices of `σ` along paths, and sends an unpaired
vertex along a path to an open vertex.
-/

open Finset

namespace Peeling

variable {V E : Type*} [DecidableEq V] [Fintype E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

/-- The boundary with no open vertex. -/
abbrev bd (ends : E → V × V) : (E → F2) →ₗ[F2] (V → F2) := relBd ends (fun _ => False)

theorem relBd_eq_ite (z : E → F2) (v : V) :
    relBd ends O z v = if O v then 0 else bd ends z v := by
  simp [relBd_apply]

theorem bd_apply (z : E → F2) (v : V) :
    bd ends z v = ∑ e, z e * EndpointPairing.mark (ends e).1 (ends e).2 v := by
  simp [relBd_apply]

theorem mark_self (u : V) : EndpointPairing.mark u u = 0 := F2.vec_add_self _

theorem mark_add_mark (u v w : V) :
    EndpointPairing.mark u v + EndpointPairing.mark v w = EndpointPairing.mark u w := by
  unfold EndpointPairing.mark
  have := F2.vec_add_self (Pi.single v (1 : F2) : V → F2)
  calc Pi.single u 1 + Pi.single v 1 + (Pi.single v 1 + Pi.single w 1)
      = Pi.single u 1 + (Pi.single v 1 + Pi.single v 1) + Pi.single w 1 := by abel
    _ = _ := by rw [this, add_zero]

theorem mark_comm (u v : V) : EndpointPairing.mark u v = EndpointPairing.mark v u :=
  add_comm _ _

theorem bd_single [DecidableEq E] (e : E) :
    bd ends (Pi.single e 1) = EndpointPairing.mark (ends e).1 (ends e).2 := by
  funext v
  simp only [relBd_apply, ite_false]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ e) h

/-- **A path gives a vector with two-point boundary.** If `w` is reachable from `u` in the graph
of the edges of `X`, some vector supported in `X` has boundary `{u, w}` (`0` if `u = w`). -/
theorem bd_of_reachable {X : Finset E} {u w : V}
    (h : (LabelledCycles.graph ends X).Reachable u w) :
    ∃ z ∈ supp X, bd ends z = EndpointPairing.mark u w := by
  classical
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨0, Submodule.zero_mem _, by rw [map_zero, mark_self]⟩
  | @cons a b c hadj p ih =>
    obtain ⟨z, hz, hbd⟩ := ih
    obtain ⟨-, i, hi, hfp⟩ := hadj
    refine ⟨Pi.single i 1 + z, Submodule.add_mem _ (single_mem_supp hi 1) hz, ?_⟩
    rw [map_add, bd_single, hbd]
    have : EndpointPairing.mark (ends i).1 (ends i).2 = EndpointPairing.mark a b := by
      unfold LabelledCycles.footprint at hfp
      rcases Sym2.eq_iff.1 hfp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, mark_comm]
    rw [this, mark_add_mark]

theorem sum_mark (K : Finset V) (a b : V) :
    ∑ v ∈ K, EndpointPairing.mark a b v =
      (if a ∈ K then 1 else 0) + (if b ∈ K then 1 else 0) := by
  simp [EndpointPairing.mark, Pi.single_apply, Finset.sum_add_distrib]

omit [DecidableEq V] in
theorem card_support_lt [Fintype V] {σ σ' : V → F2} {u : V} (hu : σ u ≠ 0) (hu' : σ' u = 0)
    (h : ∀ v, σ' v ≠ 0 → σ v ≠ 0) :
    #(univ.filter fun v => σ' v ≠ 0) < #(univ.filter fun v => σ v ≠ 0) := by
  refine Finset.card_lt_card ⟨fun v hv => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact h v hv
  · have := hsub (mem_filter.2 ⟨mem_univ u, hu⟩)
    simp [hu'] at this

open Classical in
/-- **Syndromes realisable inside a set of edges** (Lemma 1 of Delfosse–Nickerson, the form used
by the union-find decoder, with open vertices). If `σ` vanishes on the open vertices and every
connected component of the graph of `X` that contains no open vertex carries an even number of
vertices of `σ`, then `σ` is the syndrome of a vector supported in `X`. -/
theorem realisable_of_components [Fintype V] (X : Finset E) (σ : V → F2)
    (hO : ∀ v, O v → σ v = 0)
    (hcomp : ∀ u, (∀ w, (LabelledCycles.graph ends X).Reachable u w → ¬ O w) →
      ∑ w ∈ univ.filter ((LabelledCycles.graph ends X).Reachable u), σ w = 0) :
    ∃ z ∈ supp X, relBd ends O z = σ := by
  classical
  set G := LabelledCycles.graph ends X with hG
  induction hn : #(univ.filter fun v => σ v ≠ 0) using Nat.strong_induction_on
    generalizing σ with
  | _ n ih =>
  by_cases h0 : σ = 0
  · exact ⟨0, Submodule.zero_mem _, by simp [h0]⟩
  obtain ⟨u, hu⟩ : ∃ u, σ u ≠ 0 := by
    by_contra h; push Not at h; exact h0 (funext h)
  have hu1 : σ u = 1 := F2.eq_one_of_ne_zero hu
  have huO : ¬ O u := fun h => hu (hO u h)
  by_cases hw : ∃ w ≠ u, G.Reachable u w ∧ σ w ≠ 0
  · obtain ⟨w, hwu, hreach, hw⟩ := hw
    have hw1 : σ w = 1 := F2.eq_one_of_ne_zero hw
    have hwO : ¬ O w := fun h => hw (hO w h)
    obtain ⟨z, hz, hbd⟩ := bd_of_reachable hreach
    have hrel : relBd ends O z = EndpointPairing.mark u w := by
      funext v
      rw [relBd_eq_ite, hbd]
      split_ifs with hv
      · have h1 : v ≠ u := fun h => huO (h ▸ hv)
        have h2 : v ≠ w := fun h => hwO (h ▸ hv)
        simp [EndpointPairing.mark, h1, h2]
      · rfl
    set σ' := σ + EndpointPairing.mark u w with hσ'
    have hσ'u : σ' u = 0 := by
      simp [hσ', EndpointPairing.mark, Ne.symm hwu, hu1, F2.add_self]
    have hσ'w : σ' w = 0 := by
      simp [hσ', EndpointPairing.mark, hwu, hw1, F2.add_self]
    have hsupp : ∀ v, σ' v ≠ 0 → σ v ≠ 0 := by
      intro v hv
      by_cases h1 : v = u
      · exact absurd (h1 ▸ hσ'u) hv
      by_cases h2 : v = w
      · exact absurd (h2 ▸ hσ'w) hv
      simpa [hσ', EndpointPairing.mark, Pi.single_apply, h1, h2] using hv
    obtain ⟨z', hz', hrel'⟩ := ih _ (hn ▸ card_support_lt hu hσ'u hsupp) σ'
      (fun v hv => by
        have h1 : v ≠ u := fun h => huO (h ▸ hv)
        have h2 : v ≠ w := fun h => hwO (h ▸ hv)
        simp [hσ', EndpointPairing.mark, h1, h2, hO v hv])
      (fun x hx => by
        rw [hσ']
        simp only [Pi.add_apply, Finset.sum_add_distrib, sum_mark, hcomp x hx, zero_add]
        have : G.Reachable x u ↔ G.Reachable x w :=
          ⟨fun h => h.trans hreach, fun h => h.trans hreach.symm⟩
        simp only [mem_filter, mem_univ, true_and, this]
        split_ifs <;> simp [F2.add_self])
      rfl
    refine ⟨z + z', Submodule.add_mem _ hz hz', ?_⟩
    rw [map_add, hrel, hrel', hσ']
    calc EndpointPairing.mark u w + (σ + EndpointPairing.mark u w)
        = σ + (EndpointPairing.mark u w + EndpointPairing.mark u w) := by abel
      _ = σ := by rw [F2.vec_add_self, add_zero]
  · push Not at hw
    -- the component of `u` has odd weight, so it meets an open vertex
    have hodd : ∑ w ∈ univ.filter (G.Reachable u), σ w ≠ 0 := by
      rw [Finset.sum_eq_single_of_mem u (mem_filter.2 ⟨mem_univ u, SimpleGraph.Reachable.refl u⟩)]
      · exact hu
      · intro w hw' hwu
        exact hw w hwu (mem_filter.1 hw').2
    obtain ⟨w, hreach, hwO⟩ : ∃ w, G.Reachable u w ∧ O w := by
      by_contra hno
      push Not at hno
      exact hodd (hcomp u hno)
    obtain ⟨z, hz, hbd⟩ := bd_of_reachable hreach
    have hwu : w ≠ u := fun h => huO (h ▸ hwO)
    have hrel : relBd ends O z = Pi.single u 1 := by
      funext v
      rw [relBd_eq_ite, hbd]
      split_ifs with hv
      · have h1 : v ≠ u := fun h => huO (h ▸ hv)
        simp [h1]
      · have h2 : v ≠ w := fun h => hv (h ▸ hwO)
        simp [EndpointPairing.mark, Pi.single_apply, h2]
    set σ' := σ + Pi.single u 1 with hσ'
    have hσ'u : σ' u = 0 := by simp [hσ', hu1, F2.add_self]
    have hsupp : ∀ v, σ' v ≠ 0 → σ v ≠ 0 := by
      intro v hv
      by_cases h1 : v = u
      · exact absurd (h1 ▸ hσ'u) hv
      simpa [hσ', Pi.single_apply, h1] using hv
    obtain ⟨z', hz', hrel'⟩ := ih _ (hn ▸ card_support_lt hu hσ'u hsupp) σ'
      (fun v hv => by
        have h1 : v ≠ u := fun h => huO (h ▸ hv)
        simp [hσ', h1, hO v hv])
      (fun x hx => by
        have hxu : ¬ G.Reachable x u := fun h => hx w (h.trans hreach) hwO
        rw [hσ']
        simp only [Pi.add_apply, Finset.sum_add_distrib, hcomp x hx, zero_add]
        refine Finset.sum_eq_zero fun v hv => ?_
        have : v ≠ u := fun h => hxu (h ▸ (mem_filter.1 hv).2)
        simp [this])
      rfl
    refine ⟨z + z', Submodule.add_mem _ hz hz', ?_⟩
    rw [map_add, hrel, hrel', hσ']
    calc Pi.single u 1 + (σ + Pi.single u 1)
        = σ + ((Pi.single u 1 : V → F2) + Pi.single u 1) := by abel
      _ = σ := by rw [F2.vec_add_self, add_zero]

open Classical in
/-- **The converse**: on every connected component of the graph of `X` that contains no open
vertex, the syndrome of a vector supported in `X` has even weight. -/
theorem components_of_realisable [Fintype V] {X : Finset E} {z : E → F2} (hz : z ∈ supp X)
    (u : V) (hu : ∀ w, (LabelledCycles.graph ends X).Reachable u w → ¬ O w) :
    ∑ w ∈ univ.filter ((LabelledCycles.graph ends X).Reachable u), relBd ends O z w = 0 := by
  set G := LabelledCycles.graph ends X
  set K := univ.filter (G.Reachable u)
  have h1 : ∀ w ∈ K, relBd ends O z w = bd ends z w := fun w hw => by
    rw [relBd_eq_ite]; simp [hu w (mem_filter.1 hw).2]
  rw [Finset.sum_congr rfl h1]
  simp only [bd_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [← Finset.mul_sum, sum_mark]
  by_cases he : e ∈ X
  · have hiff : (ends e).1 ∈ K ↔ (ends e).2 ∈ K := by
      by_cases hne : (ends e).1 = (ends e).2
      · rw [hne]
      have hadj : G.Adj (ends e).1 (ends e).2 := ⟨hne, e, he, rfl⟩
      simp only [K, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
    by_cases h : (ends e).2 ∈ K
    · simp [hiff.2 h, h, F2.add_self]
    · simp [mt hiff.1 h, h]
  · rw [hz e he, zero_mul]

/-- **Lemma 1 of Delfosse–Nickerson.** Let `X` be a set of edges and `σ` a set of vertices lying
in one connected component of the graph of `X` (for instance, `X` connected and `σ` among its
vertices), with no open vertices. Some vector supported in `X` has boundary `σ` if and only if
`σ` has even cardinality. -/
theorem realisable_iff_of_reachable [Fintype V] (X : Finset E) (σ : V → F2)
    (hconn : ∀ a b, σ a ≠ 0 → σ b ≠ 0 → (LabelledCycles.graph ends X).Reachable a b) :
    (∃ z ∈ supp X, bd ends z = σ) ↔ Even #(univ.filter fun v => σ v ≠ 0) := by
  classical
  have hsum : ∑ v, σ v = (#(univ.filter fun v => σ v ≠ 0) : F2) := by
    rw [← Finset.sum_filter_ne_zero, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    simpa using F2.eq_one_of_ne_zero (mem_filter.1 hv).2
  rw [← ZMod.natCast_eq_zero_iff_even, ← hsum]
  constructor
  · rintro ⟨z, -, rfl⟩
    simp only [bd_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [← Finset.mul_sum, sum_mark]
    simp [F2.add_self]
  · intro h0
    obtain ⟨z, hz, hrel⟩ := realisable_of_components (O := fun _ => False) X σ
      (fun _ h => h.elim) (fun x _ => by
        by_cases hx : ∃ a, (LabelledCycles.graph ends X).Reachable x a ∧ σ a ≠ 0
        · obtain ⟨a, hxa, ha⟩ := hx
          rw [← h0]
          refine Finset.sum_subset (subset_univ _) fun b _ hb => ?_
          by_contra hσb
          exact hb (mem_filter.2 ⟨mem_univ _, hxa.trans (hconn a b ha hσb)⟩)
        · push Not at hx
          exact Finset.sum_eq_zero fun a ha => hx a (mem_filter.1 ha).2)
    exact ⟨z, hz, hrel⟩

end Peeling
