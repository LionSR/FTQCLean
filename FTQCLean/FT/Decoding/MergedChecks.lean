/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

/-!
# Merging checks along removed measurements

Cain et al., arXiv:2505.13587v2, Appendix *Proof details*, Lemma *Reduced number of syndrome
rounds* (`lemma:fewer_se`). A decoding subgraph has checks `V` and error mechanisms `ι`; the
mechanism `i` flips the checks `ends i`, at most two of them (edge degree at most two, Lemma
*matchable decoding subgraph*). Removing a set `R` of stabilizer measurements replaces the checks
triggered by each removed measurement error by their product: the checks joined by removed
mechanisms are merged, the merged check is the connected component of the *merge graph*
(`DecodingMerge.mergeGraph`), and the remaining mechanisms keep the images of their checks. The
removed measurements meeting one merged check form one cluster of adjacent measurements.

The source states: if every check has degree at most seven and every cluster of removed adjacent
measurements has at most `r` members, the new decoding subgraph has edge degree at most two and
vertex degree at most `5 r + 7`. The proof is a count: a merged check of `|S|` old checks, joined
by `E ≥ |S| − 1` removed mechanisms (a connected graph has at least `|S| − 1` edges), meets at
most `7 |S| − 2 E ≤ 5 E + 7` remaining mechanisms.

## Main results

* `DecodingMerge.card_mergedEnds_le`: the merged subgraph has edge degree at most two.
* `DecodingMerge.mergedDegree_le`: for checks of degree at most `D ≥ 2` and clusters of at most
  `r` removed measurements, every merged check has degree at most `(D − 2) r + D`.
* `DecodingMerge.mergedDegree_le_five_mul_add_seven`: the printed bound `5 r + 7` (`D = 7`).

**Scope restriction (degree seven taken as a hypothesis):** the merge step is proved for any
decoding subgraph; that the unmerged decoding subgraph of a surface-code transversal Clifford
circuit with one round per operation has edge degree at most two and check degree at most seven
(the check convention of Appendix *Decoding hypergraph construction*) enters as the hypotheses
`h2` and `hD`. Documented in `docs/paper-gaps/cain25_reduced_rounds.tex`.
-/

open Finset

namespace DecodingMerge

variable {V ι : Type*} (ends : ι → Finset V) (R : Finset ι)

/-- **The merge graph** (arXiv:2505.13587v2, proof of Lemma *fewer_se*): two distinct checks are
adjacent when a removed measurement error triggers both. -/
def mergeGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i ∈ R, u ∈ ends i ∧ v ∈ ends i
  symm := ⟨fun _ _ ⟨h, i, hi, hu, hv⟩ => ⟨h.symm, i, hi, hv, hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The merged check containing the check `v`: its connected component in the merge graph. -/
abbrev merge (v : V) : (mergeGraph ends R).ConnectedComponent :=
  (mergeGraph ends R).connectedComponentMk v

open scoped Classical in
/-- The merged checks triggered by the mechanism `i`. -/
noncomputable def mergedEnds (i : ι) : Finset (mergeGraph ends R).ConnectedComponent :=
  (ends i).image (merge ends R)

open scoped Classical in
/-- The degree of the merged check `C` in the new decoding subgraph: the number of remaining
mechanisms that trigger it. -/
noncomputable def mergedDegree [Fintype ι] (C : (mergeGraph ends R).ConnectedComponent) : ℕ :=
  #{i | i ∉ R ∧ C ∈ mergedEnds ends R i}

open scoped Classical in
/-- **Edge degree at most two** after merging (arXiv:2505.13587v2, Lemma *fewer_se*). -/
theorem card_mergedEnds_le (h2 : ∀ i, #(ends i) ≤ 2) (i : ι) : #(mergedEnds ends R i) ≤ 2 :=
  card_image_le.trans (h2 i)

/-- A removed mechanism with two distinct checks `u`, `v` triggers exactly these two. -/
theorem ends_eq_pair [DecidableEq V] (h2 : ∀ i, #(ends i) ≤ 2) {i : ι} {u v : V} (huv : u ≠ v)
    (hu : u ∈ ends i) (hv : v ∈ ends i) : ends i = {u, v} := by
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hu
    · rw [mem_singleton.mp hx]; exact hv
  · rw [card_pair huv]; exact h2 i

open scoped Classical in
/-- The edges of a merged check, as a graph, are at most the removed mechanisms that trigger two
of its checks. -/
theorem card_edgeSet_le (h2 : ∀ i, #(ends i) ≤ 2) (C : (mergeGraph ends R).ConnectedComponent) :
    Nat.card C.toSimpleGraph.edgeSet ≤
      #{i ∈ R | 2 ≤ #{v ∈ ends i | merge ends R v = C}} := by
  classical
  set T := ({i ∈ R | 2 ≤ #{v ∈ ends i | merge ends R v = C}} : Finset ι)
  have hex : ∀ z : Sym2 C, z ∈ C.toSimpleGraph.edgeSet →
      ∃ i, i ∈ T ∧ ∀ x : C, x ∈ z ↔ x.val ∈ ends i := by
    intro z
    induction z using Sym2.ind with
    | mk u v =>
      intro hz
      rw [SimpleGraph.mem_edgeSet] at hz
      obtain ⟨huv, i, hi, hu, hv⟩ : (mergeGraph ends R).Adj u.val v.val := hz
      have hpair := ends_eq_pair ends h2 huv hu hv
      refine ⟨i, ?_, fun x => ?_⟩
      · refine mem_filter.mpr ⟨hi, ?_⟩
        have hsub : ({u.val, v.val} : Finset V) ⊆ {w ∈ ends i | merge ends R w = C} := by
          intro x hx
          refine mem_filter.mpr ⟨?_, ?_⟩
          · rw [hpair]; exact hx
          · rcases mem_insert.mp hx with rfl | hx
            · exact u.property
            · rw [mem_singleton.mp hx]; exact v.property
        exact (card_pair huv).symm.le.trans (card_le_card hsub)
      · rw [hpair, Sym2.mem_iff, mem_insert, mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
  let φ : C.toSimpleGraph.edgeSet → T := fun e =>
    ⟨Classical.choose (hex e.val e.property), (Classical.choose_spec (hex e.val e.property)).1⟩
  have hφ : Function.Injective φ := by
    intro e e' h
    have h' : Classical.choose (hex e.val e.property) = Classical.choose (hex e'.val e'.property) :=
      congrArg Subtype.val h
    apply Subtype.ext
    apply Sym2.ext
    intro x
    rw [(Classical.choose_spec (hex e.val e.property)).2 x,
      (Classical.choose_spec (hex e'.val e'.property)).2 x, h']
  calc Nat.card C.toSimpleGraph.edgeSet ≤ Nat.card T := Nat.card_le_card_of_injective φ hφ
    _ = #T := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

open scoped Classical in
/-- The number of old checks in a merged check. -/
theorem natCard_eq [Fintype V] (C : (mergeGraph ends R).ConnectedComponent) :
    Nat.card C = #{v | merge ends R v = C} := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype (fun v => v ∈ C)

open scoped Classical in
/-- **Degree of a merged check** (arXiv:2505.13587v2, Lemma *Reduced number of syndrome rounds*,
for any degree bound). If every mechanism triggers at most two checks, every check is triggered
by at most `D ≥ 2` mechanisms, and at most `r` removed measurements trigger checks of the merged
check `C` (the cluster of adjacent removed measurements at `C`), then `C` is triggered by at most
`(D − 2) r + D` remaining mechanisms. -/
theorem mergedDegree_le [Finite V] [Fintype ι] (h2 : ∀ i, #(ends i) ≤ 2) {D r : ℕ} (hD2 : 2 ≤ D)
    (hD : ∀ v, #{i | v ∈ ends i} ≤ D) (C : (mergeGraph ends R).ConnectedComponent)
    (hr : #{i ∈ R | C ∈ mergedEnds ends R i} ≤ r) :
    mergedDegree ends R C ≤ (D - 2) * r + D := by
  classical
  have := Fintype.ofFinite V
  set S : Finset V := {v | merge ends R v = C}
  set T : Finset ι := {i ∈ R | 2 ≤ #{v ∈ ends i | merge ends R v = C}}
  set A : Finset ι := {i | i ∉ R ∧ C ∈ mergedEnds ends R i}
  set f : ι → ℕ := fun i => #{v ∈ ends i | merge ends R v = C}
  -- the old checks of `C` are at most one more than the removed mechanisms joining them
  have hS : #S ≤ #T + 1 := by
    have h1 := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    rw [natCard_eq] at h1
    exact h1.trans (Nat.add_le_add_right (card_edgeSet_le ends R h2 C) 1)
  have hTr : #T ≤ r := by
    refine le_trans (card_le_card fun i hi => ?_) hr
    obtain ⟨hiR, hi2⟩ := mem_filter.mp hi
    obtain ⟨v, hv⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) hi2)
    obtain ⟨hv, hvC⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hiR, mem_image.mpr ⟨v, hv, hvC⟩⟩
  -- double counting of the incidences between the old checks of `C` and the mechanisms
  have hf : ∀ i, f i = #(S.filter (· ∈ ends i)) := fun i =>
    congrArg Finset.card (by ext v; simp [S, and_comm])
  have hcount : ∑ v ∈ S, #{i | v ∈ ends i} = ∑ i, f i := by
    rw [sum_congr rfl fun i _ => hf i]
    simp only [card_filter]
    exact sum_comm
  have hdeg : ∑ v ∈ S, #{i | v ∈ ends i} ≤ D * #S := by
    rw [mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun v _ => hD v
  have hdisj : Disjoint A T := by
    rw [disjoint_left]
    intro i hA hT
    exact (mem_filter.mp hA).2.1 (mem_filter.mp hT).1
  have hA1 : ∀ i ∈ A, 1 ≤ f i := by
    intro i hi
    obtain ⟨v, hv, hvC⟩ := mem_image.mp (mem_filter.mp hi).2.2
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hvC⟩⟩
  have hT2 : ∀ i ∈ T, 2 ≤ f i := fun i hi => (mem_filter.mp hi).2
  have hsum : #A + 2 * #T ≤ ∑ i, f i := by
    calc #A + 2 * #T = ∑ _i ∈ A, 1 + ∑ _i ∈ T, 2 := by
          rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
      _ ≤ ∑ i ∈ A, f i + ∑ i ∈ T, f i := add_le_add (sum_le_sum hA1) (sum_le_sum hT2)
      _ = ∑ i ∈ A ∪ T, f i := (sum_union hdisj).symm
      _ ≤ ∑ i, f i := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hmain : #A + 2 * #T ≤ D * (#T + 1) :=
    hsum.trans (hcount ▸ hdeg |>.trans (Nat.mul_le_mul_left D hS))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hD2
  have hdr : d * #T ≤ d * r := Nat.mul_le_mul_left d hTr
  have hAdeg : mergedDegree ends R C = #A := rfl
  rw [hAdeg, Nat.add_sub_cancel]
  nlinarith

open scoped Classical in
/-- **Lemma *Reduced number of syndrome rounds*** (arXiv:2505.13587v2, `lemma:fewer_se`): with
edge degree at most two and check degree at most seven before merging, and clusters of at most
`r` removed adjacent measurements, every merged check has degree at most `5 r + 7`. -/
theorem mergedDegree_le_five_mul_add_seven [Finite V] [Fintype ι] (h2 : ∀ i, #(ends i) ≤ 2)
    (hD : ∀ v, #{i | v ∈ ends i} ≤ 7) {r : ℕ} (C : (mergeGraph ends R).ConnectedComponent)
    (hr : #{i ∈ R | C ∈ mergedEnds ends R i} ≤ r) : mergedDegree ends R C ≤ 5 * r + 7 :=
  mergedDegree_le ends R h2 (by norm_num) hD C hr

end DecodingMerge
