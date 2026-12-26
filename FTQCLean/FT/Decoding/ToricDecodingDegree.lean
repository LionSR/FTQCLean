/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricSpacetime
import FTQCLean.FT.Decoding.MergedChecks

/-!
# Degrees of the phenomenological spacetime decoding graph of the toric code

Cain et al., arXiv:2505.13587v2, Appendix *Proof details*, Lemma *Reduced number of syndrome
rounds* (`lemma:fewer_se`), part (a) of the proof: every error mechanism of the decoding
subgraph triggers at most two checks, and every check is triggered by at most seven mechanisms
(four data-qubit errors and at most three measurement errors).

Here the decoding graph is read off the phenomenological spacetime model of the toric code
in `FTQCLean/Codes/Quantum/ToricSpacetime.lean` (`Toric.Spacetime.History`,
`Toric.Spacetime.chainBoundary`): the checks are the detectors `(t, v)`, `t ≤ T`, `v` a site;
the mechanisms are the data errors `(t, e)` of round `t < T` on an edge `e` and the readout
flips `(t, v)` of round `t < T` at a site `v`; a mechanism triggers the detectors at which the
`chainBoundary` of the history consisting of that mechanism alone is nonzero (`ends`).

## Main results

* `Toric.Spacetime.DecodingGraph.card_ends_le`: every mechanism triggers at most two detectors;
* `Toric.Spacetime.DecodingGraph.card_filter_mem_ends_le`: every detector is triggered by at
  most six mechanisms (four data errors on its incident edges, the readout flips before and after);
* `Toric.Spacetime.DecodingGraph.mergedDegree_le`: after removing measurements in clusters of at
  most `r` adjacent measurements, every merged detector has degree at most `4 r + 6`, hence at
  most `5 r + 7` (`mergedDegree_le_five_mul_add_seven`), the bound of `lemma:fewer_se`.

**Scope restriction (toric memory instance):** this is the decoding graph of one Pauli type of
the toric code in memory under phenomenological noise, with no transversal gates; the decoding
subgraph of a reliable product of a surface-code transversal Clifford circuit (Lemma *matchable
decoding subgraph*), whose checks can carry three measurement errors, is not constructed.
Documented in `docs/paper-gaps/cain25_reduced_rounds.tex`.
-/

open Finset

namespace Toric.Spacetime.DecodingGraph

variable {L T : ℕ}

/-- The error mechanisms: a data error `(t, e)` in round `t` on the edge `e`, or a readout flip
`(t, v)` in round `t` at the site `v`. -/
abbrev Mechanism (L T : ℕ) := (Fin T × Edge L) ⊕ (Fin T × Site L)

/-- The checks (detectors) `(t, v)`, `t ≤ T`, of the spacetime decoding graph. -/
abbrev Check (L T : ℕ) := Fin (T + 1) × Site L

/-- The history consisting of one error mechanism. -/
def single : Mechanism L T → History L T
  | .inl (t, e) => ⟨fun t' e' ↦ if t' = t ∧ e' = e then 1 else 0, 0⟩
  | .inr (t, v) => ⟨0, fun t' v' ↦ if t' = t ∧ v' = v then 1 else 0⟩

/-- **The checks triggered by a mechanism**: the detectors at which the spacetime boundary
`chainBoundary` of the mechanism alone is nonzero. -/
def ends (i : Mechanism L T) : Finset (Check L T) :=
  univ.filter fun c ↦ chainBoundary (single i) c.1 c.2 ≠ 0

/-- The four edges incident to a site. -/
def incident (v : Site L) : Finset (Edge L) :=
  [Sum.inl v, Sum.inl (finRotate L v.1, v.2), Sum.inr v,
    Sum.inr (v.1, (finRotate L).symm v.2)].toFinset

/-- The two endpoints of an edge. -/
def endpoints : Edge L → Finset (Site L)
  | .inl (i, j) => {(i, j), ((finRotate L).symm i, j)}
  | .inr (i, j) => {(i, j), (i, finRotate L j)}

theorem card_incident_le (v : Site L) : #(incident v) ≤ 4 :=
  List.toFinset_card_le _

theorem card_endpoints_le (e : Edge L) : #(endpoints e) ≤ 2 := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> exact card_le_two

theorem mem_endpoints_of_mem_incident {v : Site L} {e : Edge L} (h : e ∈ incident v) :
    v ∈ endpoints e := by
  obtain ⟨a, b⟩ := v
  simp only [incident, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [endpoints, mem_insert, mem_singleton, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply, true_or, or_true]

theorem snoc_zero_apply {α : Type*} [Zero α] (s : Fin (T + 1)) :
    Fin.snoc (α := fun _ ↦ α) (0 : Fin T → α) 0 s = 0 := by
  cases s using Fin.lastCases <;> simp

theorem cons_zero_apply {α : Type*} [Zero α] (s : Fin (T + 1)) :
    Fin.cons (α := fun _ ↦ α) 0 (0 : Fin T → α) s = 0 := by
  cases s using Fin.cases <;> simp

/-- A data error `(t, e)` triggers only detectors `(t, v)` with `e` incident to `v`. -/
theorem data_of_chainBoundary_ne_zero {t : Fin T} {e : Edge L} {s : Fin (T + 1)} {v : Site L}
    (h : chainBoundary (single (.inl (t, e))) s v ≠ 0) :
    s = t.castSucc ∧ e ∈ incident v := by
  simp only [chainBoundary, single, snoc_zero_apply, cons_zero_apply, add_zero] at h
  cases s using Fin.lastCases with
  | last => simp at h
  | cast t' =>
    rw [Fin.snoc_castSucc] at h
    by_cases ht : t' = t
    · subst ht
      refine ⟨rfl, ?_⟩
      by_contra hn
      simp only [incident, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at hn
      obtain ⟨h1, h2, h3, h4⟩ := hn
      apply h
      simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, true_and, Ne.symm h1, Ne.symm h2,
        Ne.symm h3, Ne.symm h4, ↓reduceIte, add_zero]
    · apply absurd _ h
      simp [boundary, ht]

/-- A readout flip `(t, v)` triggers only the detectors `(t, v)` and `(t + 1, v)`. -/
theorem readout_of_chainBoundary_ne_zero {t : Fin T} {v₀ : Site L} {s : Fin (T + 1)}
    {v : Site L} (h : chainBoundary (single (.inr (t, v₀))) s v ≠ 0) :
    v = v₀ ∧ (s = t.castSucc ∨ s = t.succ) := by
  simp only [chainBoundary, single, Pi.add_apply, snoc_zero_apply, map_zero,
    zero_add] at h
  by_contra hn
  apply h
  have h1 : Fin.snoc (α := fun _ ↦ Site L → F2)
      (fun t' v' ↦ if t' = t ∧ v' = v₀ then (1 : F2) else 0) 0 s v = 0 := by
    cases s using Fin.lastCases with
    | last => simp
    | cast t' =>
      rw [Fin.snoc_castSucc]
      by_cases hv : v = v₀
      · have ht : t' ≠ t := fun ht ↦ hn ⟨hv, Or.inl (by rw [ht])⟩
        simp [ht]
      · simp [hv]
  have h2 : Fin.cons (α := fun _ ↦ Site L → F2) 0
      (fun t' v' ↦ if t' = t ∧ v' = v₀ then (1 : F2) else 0) s v = 0 := by
    cases s using Fin.cases with
    | zero => simp
    | succ t' =>
      rw [Fin.cons_succ]
      by_cases hv : v = v₀
      · have ht : t' ≠ t := fun ht ↦ hn ⟨hv, Or.inr (by rw [ht])⟩
        simp [ht]
      · simp [hv]
  rw [h1, h2, add_zero]

/-- **Edge degree at most two** (arXiv:2505.13587v2, Lemma *matchable decoding subgraph*, in
the toric memory instance): every mechanism triggers at most two detectors. -/
theorem card_ends_le (i : Mechanism L T) : #(ends i) ≤ 2 := by
  rcases i with ⟨t, e⟩ | ⟨t, v₀⟩
  · refine (card_le_card (t := (endpoints e).image fun v ↦ (t.castSucc, v)) ?_).trans
      (card_image_le.trans (card_endpoints_le e))
    intro c hc
    obtain ⟨hs, he⟩ := data_of_chainBoundary_ne_zero (mem_filter.1 hc).2
    exact mem_image.2 ⟨c.2, mem_endpoints_of_mem_incident he, by rw [← hs]⟩
  · refine (card_le_card (t := {(t.castSucc, v₀), (t.succ, v₀)}) ?_).trans card_le_two
    intro c hc
    obtain ⟨hv, hs | hs⟩ := readout_of_chainBoundary_ne_zero (mem_filter.1 hc).2
    · rw [mem_insert]
      exact Or.inl (Prod.ext hs hv)
    · rw [mem_insert, mem_singleton]
      exact Or.inr (Prod.ext hs hv)

/-- **Check degree at most six** (arXiv:2505.13587v2, proof of Lemma *Reduced number of
syndrome rounds*, in the toric memory instance: four data-qubit errors and the two measurement
errors of the detector): every detector is triggered by at most six mechanisms. -/
theorem card_filter_mem_ends_le (c : Check L T) : #{i | c ∈ ends i} ≤ 6 := by
  obtain ⟨s, v⟩ := c
  set A : Finset (Fin T) := univ.filter fun t ↦ t.castSucc = s
  set B : Finset (Fin T) := univ.filter fun t ↦ t.succ = s
  have hA : #A ≤ 1 := card_le_one.2 fun a ha b hb ↦
    Fin.castSucc_injective _ (((mem_filter.1 ha).2).trans ((mem_filter.1 hb).2).symm)
  have hB : #B ≤ 1 := card_le_one.2 fun a ha b hb ↦
    Fin.succ_injective _ (((mem_filter.1 ha).2).trans ((mem_filter.1 hb).2).symm)
  have hsub : (univ.filter fun i : Mechanism L T ↦ (s, v) ∈ ends i) ⊆
      (A ×ˢ incident v).map Function.Embedding.inl ∪
        ((A ∪ B) ×ˢ {v}).map Function.Embedding.inr := by
    intro i hi
    have hi' := (mem_filter.1 (mem_filter.1 hi).2).2
    rcases i with ⟨t, e⟩ | ⟨t, v₀⟩
    · obtain ⟨hs, he⟩ := data_of_chainBoundary_ne_zero hi'
      refine mem_union_left _ (mem_map_of_mem _ (mem_product.2 ⟨?_, he⟩))
      exact mem_filter.2 ⟨mem_univ _, hs.symm⟩
    · obtain ⟨hv, hs | hs⟩ := readout_of_chainBoundary_ne_zero hi'
      · refine mem_union_right _ (mem_map_of_mem _ (mem_product.2 ⟨?_, mem_singleton.2 hv.symm⟩))
        exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hs.symm⟩)
      · refine mem_union_right _ (mem_map_of_mem _ (mem_product.2 ⟨?_, mem_singleton.2 hv.symm⟩))
        exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hs.symm⟩)
  calc #{i | (s, v) ∈ ends i} ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ = #A * #(incident v) + #(A ∪ B) * 1 := by
        rw [card_map, card_map, card_product, card_product, card_singleton]
    _ ≤ 1 * 4 + 2 * 1 := by
        gcongr
        · exact card_incident_le v
        · exact (card_union_le _ _).trans (by omega)
    _ = 6 := by norm_num

open scoped Classical in
/-- **Merged detectors of the toric spacetime decoding graph** (arXiv:2505.13587v2,
`lemma:fewer_se`, in the toric memory instance). Remove the mechanisms `R` (the removed
measurements) and merge the detectors they join; if the removed mechanisms meeting the merged
detector `C` are at most `r`, then `C` has degree at most `4 r + 6`, and every mechanism still
triggers at most two merged detectors. -/
theorem mergedDegree_le (R : Finset (Mechanism L T)) {r : ℕ}
    (C : (DecodingMerge.mergeGraph ends R).ConnectedComponent)
    (hr : #{i ∈ R | C ∈ DecodingMerge.mergedEnds ends R i} ≤ r) :
    DecodingMerge.mergedDegree ends R C ≤ 4 * r + 6 ∧
      ∀ i, #(DecodingMerge.mergedEnds ends R i) ≤ 2 :=
  ⟨by
    have h := DecodingMerge.mergedDegree_le ends R card_ends_le (D := 6) (by norm_num)
      (fun c ↦ by convert card_filter_mem_ends_le c) C hr
    omega,
    DecodingMerge.card_mergedEnds_le ends R card_ends_le⟩

open scoped Classical in
/-- **Lemma *Reduced number of syndrome rounds*** (arXiv:2505.13587v2, `lemma:fewer_se`) for the
toric spacetime decoding graph: edge degree at most two and merged check degree at most
`5 r + 7`, with both degree hypotheses of `DecodingMerge.mergedDegree_le_five_mul_add_seven`
derived from the model. The scope restriction of the module docstring applies. -/
theorem mergedDegree_le_five_mul_add_seven (R : Finset (Mechanism L T)) {r : ℕ}
    (C : (DecodingMerge.mergeGraph ends R).ConnectedComponent)
    (hr : #{i ∈ R | C ∈ DecodingMerge.mergedEnds ends R i} ≤ r) :
    DecodingMerge.mergedDegree ends R C ≤ 5 * r + 7 ∧
      ∀ i, #(DecodingMerge.mergedEnds ends R i) ≤ 2 :=
  ⟨DecodingMerge.mergedDegree_le_five_mul_add_seven ends R card_ends_le
    (fun c ↦ by convert (card_filter_mem_ends_le c).trans (by norm_num : 6 ≤ 7)) C hr,
    DecodingMerge.card_mergedEnds_le ends R card_ends_le⟩

end Toric.Spacetime.DecodingGraph
