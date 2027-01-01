/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.LocalSyndrome
import FTQCLean.Stabilizer.ErrorStructure.Erasure.CSSInformationSets

/-!
# Selecting single-site errors with independent syndromes

We select at most one error per site. First use repeated Pauli labels on sites of
degree at least four, then extend using any incident label. At a selected qubit keep
only the chosen direction, while retaining both directions at the other allowed sites.
No nonzero stabilizer of vanishing syndrome lies in this restricted space.

The first selection has a second use. On its syndrome span one can read a single
information set of rows. Their incidences control all repeated labels on sites missed
by the first selection.
-/

open Finset Module Submodule

namespace CheckWeight

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  (g : κ → Symp ι F2)

omit [Fintype κ] in
private theorem extend (ok : ι → Letter → Prop) {A : Finset ι} {a : ι → Letter}
    (hA : ∀ i ∈ A, ok i (a i))
    (h : LinearIndepOn F2 (fun i => column g i (a i)) A) :
    ∃ (P : Finset ι) (p : ι → Letter), A ⊆ P ∧ Set.EqOn a p A ∧
      (∀ i ∈ P, ok i (p i)) ∧ LinearIndepOn F2 (fun i => column g i (p i)) P ∧
      ∀ i ∉ P, ∀ c, ok i c →
        column g i c ∈ span F2 ((fun j => column g j (p j)) '' (P : Set ι)) := by
  classical
  let Good (P : Finset ι) := ∃ p : ι → Letter, A ⊆ P ∧ Set.EqOn a p A ∧
    (∀ i ∈ P, ok i (p i)) ∧ LinearIndepOn F2 (fun i => column g i (p i)) P
  have h₀ : Good A := ⟨a, Subset.rfl, fun _ _ => rfl, hA, h⟩
  obtain ⟨P, hP, hm⟩ := exists_max_image (univ.filter Good) Finset.card
    ⟨A, mem_filter.2 ⟨mem_univ _, h₀⟩⟩
  obtain ⟨p, hap, he, hp, hli⟩ := (mem_filter.1 hP).2
  refine ⟨P, p, hap, he, hp, hli, ?_⟩
  intro i hi c hc
  by_contra hn
  let p' := Function.update p i c
  have he' : Set.EqOn p p' P := fun j hj => (Function.update_of_ne
    (show j ≠ i from fun hji => hi (hji ▸ hj)) c p).symm
  have hf : Set.EqOn (fun j => column g j (p j)) (fun j => column g j (p' j)) P :=
    fun j hj => congrArg _ (he' hj)
  have hg : Good (insert i P) := by
    refine ⟨p', hap.trans (subset_insert _ _), he.trans (he'.mono hap), ?_, ?_⟩
    · intro j hj
      rcases mem_insert.1 hj with rfl | hj
      · simpa [p'] using hc
      · rw [← he' hj]
        exact hp j hj
    · rw [coe_insert]
      refine (hli.congr hf).insert ?_
      rw [← hf.image_eq]
      simpa [p'] using hn
  have hu := hm _ (mem_filter.2 ⟨mem_univ _, hg⟩)
  rw [card_insert_of_notMem hi] at hu
  omega

/-- The two stages of the selection. The first pass prioritizes sites where at least
one label is repeated and there are at least four incident rows. -/
structure Pivots (G : Finset ι) where
  first : Finset ι
  selected : Finset ι
  axis : ι → Letter
  subset : first ⊆ selected
  valid : ∀ i ∈ selected, i ∈ G ∧ axis i ≠ 0 ∧ 0 < frequency g i (axis i)
  repeated : ∀ i ∈ first, 4 ≤ degree g i ∧ 2 ≤ frequency g i (axis i)
  independent : LinearIndepOn F2 (fun i => column g i (axis i)) selected
  covers : ∀ i ∈ G, i ∉ selected → ∀ a, a ≠ 0 → 0 < frequency g i a →
    column g i a ∈ span F2 ((fun j => column g j (axis j)) '' (selected : Set ι))
  covers_repeated : ∀ i ∈ G, i ∉ first → 4 ≤ degree g i → ∀ a, a ≠ 0 →
    2 ≤ frequency g i a →
    column g i a ∈ span F2 ((fun j => column g j (axis j)) '' (first : Set ι))

theorem exists_pivots (G : Finset ι) : Nonempty (Pivots g G) := by
  let ok (i : ι) (c : Letter) := i ∈ G ∧ c ≠ 0 ∧ 0 < frequency g i c
  let many (i : ι) (c : Letter) := ok i c ∧ 4 ≤ degree g i ∧ 2 ≤ frequency g i c
  obtain ⟨A, a, _, _, ha, hli, hc⟩ := extend g many (A := ∅) (a := 0) (by simp) (by simp)
  obtain ⟨P, p, hap, he, hp, hp', hq⟩ := extend g ok (fun i hi => (ha i hi).1) hli
  refine ⟨⟨A, P, p, hap, hp, ?_, hp', ?_, ?_⟩⟩
  · intro i hi
    rw [← he hi]
    exact (ha i hi).2
  · exact fun i hi hni b hb hf => hq _ hni _ ⟨hi, hb, hf⟩
  · intro i hi hni hd b hb hf
    have he' : Set.EqOn (fun j => column g j (a j)) (fun j => column g j (p j)) A :=
      fun j hj => congrArg _ (he hj)
    rw [← he'.image_eq]
    exact hc _ hni b ⟨⟨hi, hb, by omega⟩, hd, hf⟩

namespace Pivots

variable {g} {G : Finset ι} (P : Pivots g G)

theorem card_le : P.selected.card ≤ Fintype.card κ := by
  have h := P.independent.linearIndependent.fintype_card_le_finrank
  rw [finrank_pi] at h
  exact (Fintype.card_coe _).symm.le.trans h

/-- A set of at most `first.card` checks distinguishing all syndromes in the span
of the first selection. -/
theorem exists_rows :
    ∃ J : Finset κ, J.card ≤ P.first.card ∧
      ∀ v ∈ span F2 ((fun j => column g j (P.axis j)) '' (P.first : Set ι)),
        (∀ j ∈ J, v j = 0) → v = 0 := by
  let f (j : ι) := column g j (P.axis j)
  let U := span F2 (f '' (P.first : Set ι))
  obtain ⟨J, _, hJ, hJ'⟩ := LinearCode.exists_infoSet U univ
    (fun v _ hv => funext fun j => hv j (mem_univ _))
  refine ⟨J, ?_, hJ⟩
  have he : Set.range (fun i : P.first => f i) = f '' (P.first : Set ι) :=
    (Set.range_comp f ((↑) : P.first → ι)).trans (by rw [Subtype.range_coe])
  rw [LinearCode.card_infoSet hJ hJ']
  unfold U
  rw [← he, ← Fintype.card_coe (s := P.first)]
  exact finrank_range_le_card _

/-- The local restriction used for counting. At a selected site the error must lie
along the selected direction. -/
def Allows (v : Symp ι F2) : Prop :=
  Symp.support v ⊆ G ∧ ∀ i ∈ P.selected, letter i v = 0 ∨ letter i v = P.axis i

theorem Allows.add {P : Pivots g G} {v w : Symp ι F2} (hv : P.Allows v) (hw : P.Allows w) :
    P.Allows (v + w) := by
  refine ⟨(Symp.support_add_subset _ _).trans (union_subset hv.1 hw.1), ?_⟩
  intro i hi
  have hh : ∀ a : Letter, a + a = 0 := by decide
  rw [map_add]
  rcases hv.2 i hi with h | h <;> rcases hw.2 i hi with h' | h' <;> simp [h, h', hh]

/-- **Removing stabilizer degeneracy.** On the retained directions no nontrivial
combination of checks can have zero syndrome. Unused sites outside `G` are harmless. -/
theorem eq_zero_of_mem_checks (hG : ∀ i ∈ G, Full g i)
    {v : Symp ι F2} (hv : P.Allows v) (hmem : v ∈ span F2 (Set.range g))
    (hz : syndrome g v = 0) : v = 0 := by
  obtain ⟨u, hu⟩ := (mem_span_range_iff_exists_fun F2).1 hmem
  let L : (κ → F2) →ₗ[F2] F2 := ∑ j, u j • LinearMap.proj j
  have he (w : Symp ι F2) : L (syndrome g w) = Symp.form v w := by
    rw [← hu, map_sum, LinearMap.sum_apply]
    simp [LinearMap.sum_apply]
  have hker : span F2 ((fun j => column g j (P.axis j)) '' (P.selected : Set ι)) ≤
      LinearMap.ker L := by
    refine span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    change L (column g i (P.axis i)) = 0
    rw [column, he]
    by_contra h
    obtain ⟨h₁, h₂⟩ := (form_atSite_ne (P.valid _ hi).2.1 v i).1 h
    exact (hv.2 i hi).elim h₁ h₂
  have hs : Symp.support v ⊆ P.selected := by
    intro i hi
    by_contra hn
    have hne := (letter_ne_iff _ _).2 hi
    obtain ⟨b, hb, hb', hf⟩ := (hG _ (hv.1 hi)).exists_letter_ne hne
    have h := LinearMap.mem_ker.1 (hker (P.covers _ (hv.1 hi) hn _ hb hf))
    rw [column, he] at h
    exact (form_atSite_ne hb v i).2 ⟨hne, hb'.symm⟩ h
  let f (i : P.selected) := atSite i.val (P.axis i)
  have hx : v ∈ span F2 (Set.range f) := by
    rw [← sum_atSite v]
    refine sum_mem fun i _ => ?_
    by_cases hi : letter i v = 0
    · simp [hi, atSite]
    have hm := hs ((letter_ne_iff _ _).1 hi)
    rw [(hv.2 _ hm).resolve_left hi]
    exact subset_span (Set.mem_range_self (f := f) ⟨i, hm⟩)
  obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun F2).1 hx
  have hi : LinearIndependent F2 (fun i : P.selected => syndrome g (f i)) :=
    P.independent.linearIndependent
  rw [← ha, map_sum] at hz
  simp only [map_smul] at hz
  have hzero := Fintype.linearIndependent_iff.1 hi a hz
  rw [← ha]
  simp [hzero]

end Pivots

end CheckWeight
