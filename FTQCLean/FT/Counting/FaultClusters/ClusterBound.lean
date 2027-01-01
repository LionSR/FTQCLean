/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.SignedNoise

/-!
# A union bound over clusters of faults with signed weights

For general local noise the weights of fault paths are operators, and a union bound over the reasons
for a failure is not possible (`SignedNoise.lean`). This file has a replacement for reasons that are
clusters of faults, with the small weight of a union bound.

* `IsDecomp`, `Irred`, `IsCluster`: let `c S T` say that the sets `S` and `T` are far enough from
  each other, a property that passes to subsets. Every set `Φ` has exactly one decomposition into
  pairwise far sets that cannot be decomposed further, its clusters (`exists_decomp`,
  `decomp_unique`).
* `expands_no_cluster`: the event that no cluster belongs to a family `Y` has an expansion of weight
  `exp (∑ S ∈ Y, w S)`, `w S = p^#S exp (a #S)`, if for every `S` the sets that are not far from `S`
  have total weight at most `a #S`. This is a condition of R. Kotecký and D. Preiss (1986).
* `expands_cluster`: **the event that some cluster belongs to `Y` has an expansion of weight
  `exp (∑ S ∈ Y, w S) - 1`.**
-/

open Finset SignedNoise

namespace ClusterBound

variable {Loc : Type*} {c : Finset Loc → Finset Loc → Prop}

/-- To be far from each other is symmetric and passes to subsets. -/
structure IsFar (c : Finset Loc → Finset Loc → Prop) : Prop where
  symm : ∀ {S T}, c S T → c T S
  mono : ∀ {S S' T}, S' ⊆ S → c S T → c S' T

/-- A decomposition of `Φ` into nonempty disjoint sets that are far from each other. -/
structure IsDecomp (c : Finset Loc → Finset Loc → Prop) (Φ : Finset Loc)
    (D : Finset (Finset Loc)) : Prop where
  nonempty : ∀ S ∈ D, S.Nonempty
  mem_iff : ∀ l, l ∈ Φ ↔ ∃ S ∈ D, l ∈ S
  disj : ∀ S ∈ D, ∀ T ∈ D, S ≠ T → Disjoint S T
  far : ∀ S ∈ D, ∀ T ∈ D, S ≠ T → c S T

/-- A nonempty set that cannot be decomposed further. -/
def Irred (c : Finset Loc → Finset Loc → Prop) (S : Finset Loc) : Prop :=
  S.Nonempty ∧ ∀ D, IsDecomp c S D → D = {S}

/-- `S` is a cluster of `Φ`. -/
def IsCluster (c : Finset Loc → Finset Loc → Prop) (Φ S : Finset Loc) : Prop :=
  ∃ D, IsDecomp c Φ D ∧ (∀ T ∈ D, Irred c T) ∧ S ∈ D

theorem IsDecomp.subset {Φ : Finset Loc} {D : Finset (Finset Loc)} (h : IsDecomp c Φ D)
    {S : Finset Loc} (hS : S ∈ D) : S ⊆ Φ := fun l hl => (h.mem_iff l).2 ⟨S, hS, hl⟩

theorem IsDecomp.card_le {Φ : Finset Loc} {D : Finset (Finset Loc)} (h : IsDecomp c Φ D) :
    #D ≤ #Φ := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | ⟨S₀, hS₀⟩
  · simp
  have : Nonempty Loc := ⟨(h.nonempty S₀ hS₀).choose⟩
  choose! f hf using h.nonempty
  refine card_le_card_of_injOn f (fun S hS => h.subset hS (hf S hS)) fun S hS T hT hST => ?_
  by_contra hne
  exact Finset.disjoint_left.1 (h.disj S hS T hT hne) (hf S hS) (hST ▸ hf T hT)

/-- **Every set has a decomposition into clusters.** -/
theorem exists_decomp (hc : IsFar c) (Φ : Finset Loc) :
    ∃ D, IsDecomp c Φ D ∧ ∀ T ∈ D, Irred c T := by
  classical
  have h0 : ∃ D, IsDecomp c Φ D := by
    rcases Φ.eq_empty_or_nonempty with rfl | h
    · exact ⟨∅, by simp, by simp, by simp, by simp⟩
    · refine ⟨{Φ}, by simpa using h, by simp, ?_, ?_⟩ <;>
      · intro S hS T hT hne
        exact absurd ((mem_singleton.1 hS).trans (mem_singleton.1 hT).symm) hne
  -- take a decomposition with the largest number of parts
  obtain ⟨D, hD, hmax⟩ : ∃ D, IsDecomp c Φ D ∧ ∀ D', IsDecomp c Φ D' → #D' ≤ #D := by
    by_contra hno
    push Not at hno
    have h1 : ∀ n, ∃ D, IsDecomp c Φ D ∧ n ≤ #D := by
      intro n
      induction n with
      | zero => exact h0.imp fun D h => ⟨h, Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨D, hD, h2⟩ := ih
        obtain ⟨D', hD', h3⟩ := hno D hD
        exact ⟨D', hD', by omega⟩
    obtain ⟨D, hD, h2⟩ := h1 (#Φ + 1)
    have := hD.card_le
    omega
  refine ⟨D, hD, fun S hS => ⟨hD.nonempty S hS, fun E hE => ?_⟩⟩
  -- refine the part `S`
  have hsub : ∀ A ∈ E, A ⊆ S := fun A hA => hE.subset hA
  have hdj : Disjoint (D.erase S) E := by
    refine Finset.disjoint_left.2 fun A hA hA' => ?_
    obtain ⟨hne, hAD⟩ := mem_erase.1 hA
    obtain ⟨l, hl⟩ := hD.nonempty A hAD
    exact Finset.disjoint_left.1 (hD.disj A hAD S hS hne) hl (hsub A hA' hl)
  have hnew : IsDecomp c Φ (D.erase S ∪ E) := by
    refine ⟨fun A hA => ?_, fun l => ?_, fun A hA B hB hne => ?_, fun A hA B hB hne => ?_⟩
    · rcases mem_union.1 hA with h | h
      exacts [hD.nonempty A (mem_of_mem_erase h), hE.nonempty A h]
    · rw [hD.mem_iff]
      constructor
      · rintro ⟨A, hA, hl⟩
        by_cases h : A = S
        · subst h
          obtain ⟨B, hB, hl'⟩ := (hE.mem_iff l).1 hl
          exact ⟨B, mem_union_right _ hB, hl'⟩
        · exact ⟨A, mem_union_left _ (mem_erase.2 ⟨h, hA⟩), hl⟩
      · rintro ⟨A, hA, hl⟩
        rcases mem_union.1 hA with h | h
        exacts [⟨A, mem_of_mem_erase h, hl⟩, ⟨S, hS, hsub A h hl⟩]
    · rcases mem_union.1 hA with h | h <;> rcases mem_union.1 hB with h' | h'
      · exact hD.disj A (mem_of_mem_erase h) B (mem_of_mem_erase h') hne
      · exact (hD.disj A (mem_of_mem_erase h) S hS (ne_of_mem_erase h)).mono_right (hsub B h')
      · exact ((hD.disj B (mem_of_mem_erase h') S hS (ne_of_mem_erase h')).mono_right
          (hsub A h)).symm
      · exact hE.disj A h B h' hne
    · rcases mem_union.1 hA with h | h <;> rcases mem_union.1 hB with h' | h'
      · exact hD.far A (mem_of_mem_erase h) B (mem_of_mem_erase h') hne
      · exact hc.symm (hc.mono (hsub B h')
          (hD.far S hS A (mem_of_mem_erase h) (ne_of_mem_erase h).symm))
      · exact hc.mono (hsub A h)
          (hD.far S hS B (mem_of_mem_erase h') (ne_of_mem_erase h').symm)
      · exact hE.far A h B h' hne
  have h2 := hmax _ hnew
  rw [card_union_of_disjoint hdj, card_erase_of_mem hS] at h2
  have h3 : 0 < #D := card_pos.2 ⟨S, hS⟩
  have h4 : #E = 1 := by
    have h5 : E.Nonempty := by
      obtain ⟨l, hl⟩ := hD.nonempty S hS
      obtain ⟨B, hB, -⟩ := (hE.mem_iff l).1 hl
      exact ⟨B, hB⟩
    have := card_pos.2 h5
    omega
  obtain ⟨B, rfl⟩ := card_eq_one.1 h4
  congr 1
  ext l
  rw [hE.mem_iff]
  simp

theorem decomp_subset (hc : IsFar c) {Φ : Finset Loc} {D D' : Finset (Finset Loc)}
    (hD : IsDecomp c Φ D) (hi : ∀ T ∈ D, Irred c T) (hD' : IsDecomp c Φ D') :
    ∀ S ∈ D, ∃ T ∈ D', S ⊆ T := by
  classical
  intro S hS
  have h1 : IsDecomp c S ((D'.image fun T => S ∩ T).filter Finset.Nonempty) := by
    refine ⟨fun A hA => (mem_filter.1 hA).2, fun l => ?_, fun A hA B hB hne => ?_,
      fun A hA B hB hne => ?_⟩
    · constructor
      · intro hl
        obtain ⟨T, hT, hl'⟩ := (hD'.mem_iff l).1 (hD.subset hS hl)
        have hl2 := mem_inter.2 ⟨hl, hl'⟩
        exact ⟨S ∩ T, mem_filter.2 ⟨mem_image_of_mem _ hT, l, hl2⟩, hl2⟩
      · rintro ⟨A, hA, hl⟩
        obtain ⟨T, -, rfl⟩ := mem_image.1 (mem_filter.1 hA).1
        exact (mem_inter.1 hl).1
    all_goals
      obtain ⟨T, hT, rfl⟩ := mem_image.1 (mem_filter.1 hA).1
      obtain ⟨T', hT', rfl⟩ := mem_image.1 (mem_filter.1 hB).1
      have hTT : T ≠ T' := fun h => hne (by rw [h])
    · exact (hD'.disj T hT T' hT' hTT).mono inter_subset_right inter_subset_right
    · exact hc.symm (hc.mono inter_subset_right (hc.symm (hc.mono inter_subset_right
        (hD'.far T hT T' hT' hTT))))
  have h2 := (hi S hS).2 _ h1
  have h3 : S ∈ (D'.image fun T => S ∩ T).filter Finset.Nonempty := by
    rw [h2]; exact mem_singleton_self S
  obtain ⟨T, hT, h4⟩ := mem_image.1 (mem_filter.1 h3).1
  exact ⟨T, hT, inter_eq_left.1 h4⟩

/-- **The decomposition into clusters is unique.** -/
theorem decomp_unique (hc : IsFar c) {Φ : Finset Loc} {D D' : Finset (Finset Loc)}
    (hD : IsDecomp c Φ D) (hi : ∀ T ∈ D, Irred c T) (hD' : IsDecomp c Φ D')
    (hi' : ∀ T ∈ D', Irred c T) : D = D' := by
  have key : ∀ {D D' : Finset (Finset Loc)}, IsDecomp c Φ D → (∀ T ∈ D, Irred c T) →
      IsDecomp c Φ D' → (∀ T ∈ D', Irred c T) → D ⊆ D' := by
    intro D D' hD hi hD' hi' S hS
    obtain ⟨T, hT, h1⟩ := decomp_subset hc hD hi hD' S hS
    obtain ⟨S', hS', h2⟩ := decomp_subset hc hD' hi' hD T hT
    have h3 : S = S' := by
      by_contra hne
      obtain ⟨l, hl⟩ := hD.nonempty S hS
      exact Finset.disjoint_left.1 (hD.disj S hS S' hS' hne) hl (h2 (h1 hl))
    rwa [Subset.antisymm h1 (h3 ▸ h2)]
  exact Subset.antisymm (key hD hi hD' hi') (key hD' hi' hD hi)

/-- The clusters after removing the cluster `S`. -/
theorem isCluster_sdiff [DecidableEq Loc] (hc : IsFar c) {Φ S : Finset Loc} (hS : IsCluster c Φ S)
    (T : Finset Loc) : IsCluster c Φ T ↔ T = S ∨ IsCluster c (Φ \ S) T := by
  obtain ⟨D, hD, hi, hSD⟩ := hS
  have h1 : IsDecomp c (Φ \ S) (D.erase S) := by
    refine ⟨fun A hA => hD.nonempty A (mem_of_mem_erase hA), fun l => ?_,
      fun A hA B hB => hD.disj A (mem_of_mem_erase hA) B (mem_of_mem_erase hB),
      fun A hA B hB => hD.far A (mem_of_mem_erase hA) B (mem_of_mem_erase hB)⟩
    rw [mem_sdiff, hD.mem_iff]
    constructor
    · rintro ⟨⟨A, hA, hl⟩, hlS⟩
      exact ⟨A, mem_erase.2 ⟨fun h => hlS (h ▸ hl), hA⟩, hl⟩
    · rintro ⟨A, hA, hl⟩
      obtain ⟨hne, hAD⟩ := mem_erase.1 hA
      exact ⟨⟨A, hAD, hl⟩, Finset.disjoint_left.1 (hD.disj A hAD S hSD hne) hl⟩
  have h2 : ∀ T ∈ D.erase S, Irred c T := fun T hT => hi T (mem_of_mem_erase hT)
  constructor
  · rintro ⟨D', hD', hi', hT⟩
    rw [decomp_unique hc hD' hi' hD hi] at hT
    by_cases h : T = S
    exacts [.inl h, .inr ⟨_, h1, h2, mem_erase.2 ⟨h, hT⟩⟩]
  · rintro (rfl | ⟨D', hD', hi', hT⟩)
    · exact ⟨D, hD, hi, hSD⟩
    · rw [decomp_unique hc hD' hi' h1 h2] at hT
      exact ⟨D, hD, hi, mem_of_mem_erase hT⟩

/-- **When `S` is a cluster**: it cannot be decomposed, and all clusters of the rest are far from
it. -/
theorem isCluster_iff [DecidableEq Loc] (hc : IsFar c) {Φ S : Finset Loc} : IsCluster c Φ S ↔
    S ⊆ Φ ∧ Irred c S ∧ ∀ T, IsCluster c (Φ \ S) T → c S T := by
  constructor
  · intro h
    obtain ⟨D, hD, hi, hS⟩ := id h
    refine ⟨hD.subset hS, hi S hS, fun T hT => ?_⟩
    obtain ⟨D', hD', hi', hT'⟩ := (isCluster_sdiff hc h T).2 (.inr hT)
    rw [decomp_unique hc hD' hi' hD hi] at hT'
    refine hD.far S hS T hT' fun e => ?_
    obtain ⟨E, hE, -, hTE⟩ := hT
    obtain ⟨l, hl⟩ := hE.nonempty T hTE
    exact (mem_sdiff.1 (hE.subset hTE hl)).2 (e ▸ hl)
  · rintro ⟨hsub, hirr, hfar⟩
    obtain ⟨E, hE, hi⟩ := exists_decomp hc (Φ \ S)
    have hdis : ∀ T ∈ E, Disjoint S T := fun T hT =>
      Finset.disjoint_left.2 fun l hl hl' => (mem_sdiff.1 (hE.subset hT hl')).2 hl
    have hf : ∀ T ∈ E, c S T := fun T hT => hfar T ⟨E, hE, hi, hT⟩
    refine ⟨insert S E, ⟨?_, fun l => ?_, ?_, ?_⟩, ?_, mem_insert_self _ _⟩
    · intro A hA
      rcases mem_insert.1 hA with rfl | hA
      exacts [hirr.1, hE.nonempty A hA]
    · constructor
      · intro hl
        by_cases h : l ∈ S
        · exact ⟨S, mem_insert_self _ _, h⟩
        · obtain ⟨T, hT, h'⟩ := (hE.mem_iff l).1 (mem_sdiff.2 ⟨hl, h⟩)
          exact ⟨T, mem_insert_of_mem hT, h'⟩
      · rintro ⟨A, hA, hl⟩
        rcases mem_insert.1 hA with rfl | hA
        exacts [hsub hl, (mem_sdiff.1 (hE.subset hA hl)).1]
    · intro A hA B hB hne
      rcases mem_insert.1 hA with hA | hA <;> rcases mem_insert.1 hB with hB | hB
      · exact absurd (hA.trans hB.symm) hne
      · exact hA ▸ hdis B hB
      · exact hB ▸ (hdis A hA).symm
      · exact hE.disj A hA B hB hne
    · intro A hA B hB hne
      rcases mem_insert.1 hA with hA | hA <;> rcases mem_insert.1 hB with hB | hB
      · exact absurd (hA.trans hB.symm) hne
      · exact hA ▸ hf B hB
      · exact hB ▸ hc.symm (hf A hA)
      · exact hE.far A hA B hB hne
    · intro A hA
      rcases mem_insert.1 hA with rfl | hA
      exacts [hirr, hi A hA]

/-! ### The expansion -/

variable {p a : ℝ}

/-- The weight of a cluster. -/
noncomputable def cw (p a : ℝ) (S : Finset Loc) : ℝ := p ^ #S * Real.exp (a * #S)

open Classical in
/-- The sets in `L` that cannot be decomposed and are not far from `S`. -/
noncomputable def near (c : Finset Loc → Finset Loc → Prop) (L S : Finset Loc) :
    Finset (Finset Loc) := L.powerset.filter fun T => Irred c T ∧ ¬ c S T

theorem mem_near {L S T : Finset Loc} : T ∈ near c L S ↔ T ⊆ L ∧ Irred c T ∧ ¬ c S T := by
  classical
  rw [near, mem_filter, mem_powerset]

theorem cw_nonneg (hp : 0 ≤ p) (S : Finset Loc) : 0 ≤ cw p a S := by unfold cw; positivity

/-- **The condition of Kotecký and Preiss**: the sets that are not far from `S` have total weight at
most `a #S`. -/
def SmallNear (c : Finset Loc → Finset Loc → Prop) (p a : ℝ) : Prop :=
  ∀ L S, Irred c S → ∑ T ∈ near c L S, cw p a T ≤ a * #S

open Classical in
/-- The members of the family `Y` that can be clusters of subsets of `L`. -/
noncomputable def inside (c : Finset Loc → Finset Loc → Prop) (L : Finset Loc)
    (Y : Finset (Finset Loc)) : Finset (Finset Loc) := Y.filter fun T => T ⊆ L ∧ Irred c T

theorem mem_inside {L T : Finset Loc} {Y : Finset (Finset Loc)} :
    T ∈ inside c L Y ↔ T ∈ Y ∧ T ⊆ L ∧ Irred c T := by
  classical
  rw [inside, mem_filter]

theorem expands_subset (S : Finset Loc) : Expands p (S : Set Loc) (fun Φ => ind (S ⊆ Φ))
    (p ^ #S) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => S, fun _ _ h => h, fun _ => by simp, by simp⟩

/-- The event that no cluster of `Φ ∩ L` belongs to `Y`. -/
def Avoids (c : Finset Loc → Finset Loc → Prop) [DecidableEq Loc] (L : Finset Loc)
    (Y : Finset (Finset Loc)) (Φ : Finset Loc) : Prop := ∀ T ∈ Y, ¬ IsCluster c (Φ ∩ L) T

open Classical in
/-- Adding one set to the family `Y`. -/
theorem ind_avoids_insert (hc : IsFar c) {L S : Finset Loc} {Y : Finset (Finset Loc)}
    (hSY : S ∉ Y) (hSL : S ⊆ L) (hS : Irred c S) (Φ : Finset Loc) :
    ind (Avoids c L (insert S Y) Φ) = ind (Avoids c L Y Φ) -
      ind (S ⊆ Φ) * ind (Avoids c (L \ S) (Y ∪ near c (L \ S) S) Φ) := by
  have hrest : (Φ ∩ L) \ S = Φ ∩ (L \ S) := (inter_sdiff_assoc _ _ _)
  by_cases hcl : IsCluster c (Φ ∩ L) S
  · -- `S` is a cluster
    obtain ⟨h1, -, h3⟩ := (isCluster_iff hc).1 hcl
    have h4 : ¬ Avoids c L (insert S Y) Φ := fun h => h S (mem_insert_self _ _) hcl
    have h5 : Avoids c (L \ S) (Y ∪ near c (L \ S) S) Φ ↔ Avoids c L Y Φ := by
      unfold Avoids
      constructor
      · intro h T hT hT'
        rcases (isCluster_sdiff hc hcl T).1 hT' with rfl | h6
        · exact hSY hT
        · exact h T (mem_union_left _ hT) (hrest ▸ h6)
      · intro h T hT hT'
        have h6 : IsCluster c ((Φ ∩ L) \ S) T := hrest.symm ▸ hT'
        rcases mem_union.1 hT with hT | hT
        · exact h T hT ((isCluster_sdiff hc hcl T).2 (.inr h6))
        · exact (mem_near.1 hT).2.2 (h3 T h6)
    rw [ind_false h4, ind_true (h1.trans inter_subset_left), ind_congr h5]
    ring
  · -- `S` is not a cluster
    have h4 : Avoids c L (insert S Y) Φ ↔ Avoids c L Y Φ := by
      unfold Avoids
      exact ⟨fun h T hT => h T (mem_insert_of_mem hT), fun h T hT => by
        rcases mem_insert.1 hT with rfl | hT
        exacts [hcl, h T hT]⟩
    have h5 : ind (S ⊆ Φ) * ind (Avoids c (L \ S) (Y ∪ near c (L \ S) S) Φ) = 0 := by
      by_cases h6 : S ⊆ Φ
      · rw [ind_false (P := Avoids _ _ _ _), mul_zero]
        intro h7
        refine hcl ((isCluster_iff hc).2 ⟨subset_inter h6 hSL, hS, fun T hT => ?_⟩)
        by_contra hno
        rw [hrest] at hT
        obtain ⟨D, hD, hi, hTD⟩ := id hT
        exact h7 T (mem_union_right _ (mem_near.2
          ⟨(hD.subset hTD).trans inter_subset_right, hi T hTD, hno⟩)) hT
      · rw [ind_false h6, zero_mul]
    rw [h5, sub_zero, ind_congr h4]

open Classical in
/-- **The event that no cluster belongs to `Y`** has an expansion of weight
`exp (∑ S ∈ Y, w S)`. -/
theorem expands_no_cluster (hc : IsFar c) (hp : 0 ≤ p) (hKP : SmallNear c p a) (n : ℕ) :
    ∀ (L : Finset Loc), #L = n → ∀ Y : Finset (Finset Loc),
      Expands p (L : Set Loc) (fun Φ => ind (Avoids c L Y Φ))
        (Real.exp (∑ T ∈ inside c L Y, cw p a T)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hL Y
    induction Y using Finset.induction_on with
    | empty =>
      refine ((expands_subset (p := p) ∅).mono (by simp) ?_).congr fun Φ => ?_
      · simp [inside]
      · rw [ind_true (by simp [Avoids]), ind_true (empty_subset _)]
    | insert S Y hSY ihY =>
      by_cases hS : S ⊆ L ∧ Irred c S
      · obtain ⟨hSL, hSi⟩ := hS
        have hlt : #(L \ S) < n := by
          rw [← hL]
          exact card_lt_card (sdiff_ssubset hSL hSi.1)
        have h1 := ih _ hlt (L \ S) rfl (Y ∪ near c (L \ S) S)
        have h2 := (expands_subset (p := p) S).mul hp h1 (by
          rw [Finset.disjoint_coe]; exact disjoint_sdiff)
        have h3 := ihY.add (h2.mono (V' := (L : Set Loc)) (by
          rw [← coe_union, union_sdiff_of_subset hSL]) le_rfl).neg
        refine (h3.congr fun Φ => ?_).mono Set.Subset.rfl ?_
        · rw [ind_avoids_insert hc hSY hSL hSi]; ring
        · set σ := ∑ T ∈ inside c L Y, cw p a T with hσ
          have h4 : ∑ T ∈ inside c (L \ S) (Y ∪ near c (L \ S) S), cw p a T ≤ σ + a * #S := by
            have hsub : inside c (L \ S) (Y ∪ near c (L \ S) S) ⊆
                inside c L Y ∪ near c (L \ S) S := by
              intro T hT
              obtain ⟨h5, h6, h7⟩ := mem_inside.1 hT
              rcases mem_union.1 h5 with h5 | h5
              · exact mem_union_left _ (mem_inside.2 ⟨h5, h6.trans sdiff_subset, h7⟩)
              · exact mem_union_right _ h5
            calc _ ≤ ∑ T ∈ inside c L Y ∪ near c (L \ S) S, cw p a T :=
                  sum_le_sum_of_subset_of_nonneg hsub fun T _ _ => cw_nonneg hp T
              _ ≤ σ + ∑ T ∈ near c (L \ S) S, cw p a T := by
                  rw [← sum_union_inter]
                  exact le_add_of_nonneg_right (sum_nonneg fun T _ => cw_nonneg hp T)
              _ ≤ _ := by gcongr; exact hKP _ _ hSi
          have h5 : inside c L (insert S Y) = insert S (inside c L Y) := by
            unfold inside
            rw [filter_insert, ite_eq_left ⟨hSL, hSi⟩]
          rw [h5, sum_insert fun h => hSY (mem_inside.1 h).1, ← hσ]
          calc Real.exp σ + p ^ #S * Real.exp _
              ≤ Real.exp σ + p ^ #S * Real.exp (σ + a * #S) := by gcongr
            _ = Real.exp σ * (cw p a S + 1) := by rw [Real.exp_add, cw]; ring
            _ ≤ Real.exp σ * Real.exp (cw p a S) := by gcongr; exact Real.add_one_le_exp _
            _ = _ := by rw [← Real.exp_add, add_comm]
      · -- `S` is never a cluster
        have h1 : inside c L (insert S Y) = inside c L Y := by
          unfold inside
          rw [filter_insert, ite_eq_right hS]
        rw [h1]
        refine ihY.congr fun Φ => ind_congr ⟨fun h T hT => h T (mem_insert_of_mem hT),
          fun h T hT => ?_⟩
        rcases mem_insert.1 hT with rfl | hT
        · rintro ⟨D, hD, hi, hTD⟩
          exact hS ⟨(hD.subset hTD).trans inter_subset_right, hi _ hTD⟩
        · exact h T hT

open Classical in
/-- **The signed union bound over clusters**: the event that some cluster belongs to `Y` has an
expansion of weight `exp (∑ S ∈ Y, w S) - 1`. -/
theorem expands_cluster (hc : IsFar c) (hp : 0 ≤ p) (hKP : SmallNear c p a) (L : Finset Loc)
    (Y : Finset (Finset Loc)) : Expands p (L : Set Loc)
      (fun Φ => ind (∃ T ∈ Y, IsCluster c (Φ ∩ L) T))
        (Real.exp (∑ T ∈ inside c L Y, cw p a T) - 1) := by
  have hcompl : ∀ Y Φ, ind (∃ T ∈ Y, IsCluster c (Φ ∩ L) T) = 1 - ind (Avoids c L Y Φ) := by
    intro Y Φ
    by_cases h : Avoids c L Y Φ
    · rw [ind_true h, ind_false fun ⟨T, hT, h'⟩ => h T hT h']; ring
    · rw [ind_false h, ind_true]
      · ring
      · unfold Avoids at h
        push Not at h
        exact h
  induction Y using Finset.induction_on with
  | empty =>
    refine (expands_zero.congr fun Φ => ind_false (by simp)).mono Set.Subset.rfl ?_
    simp [inside]
  | insert S Y hSY ihY =>
    by_cases hS : S ⊆ L ∧ Irred c S
    · obtain ⟨hSL, hSi⟩ := hS
      have h1 := expands_no_cluster hc hp hKP _ (L \ S) rfl (Y ∪ near c (L \ S) S)
      have h2 := (expands_subset (p := p) S).mul hp h1 (by
        rw [Finset.disjoint_coe]; exact disjoint_sdiff)
      have h3 := ihY.add (h2.mono (V' := (L : Set Loc)) (by
        rw [← coe_union, union_sdiff_of_subset hSL]) le_rfl)
      refine (h3.congr fun Φ => ?_).mono Set.Subset.rfl ?_
      · rw [hcompl, hcompl, ind_avoids_insert hc hSY hSL hSi]; ring
      · set σ := ∑ T ∈ inside c L Y, cw p a T with hσ
        have h4 : ∑ T ∈ inside c (L \ S) (Y ∪ near c (L \ S) S), cw p a T ≤ σ + a * #S := by
          have hsub : inside c (L \ S) (Y ∪ near c (L \ S) S) ⊆
              inside c L Y ∪ near c (L \ S) S := by
            intro T hT
            obtain ⟨h5, h6, h7⟩ := mem_inside.1 hT
            rcases mem_union.1 h5 with h5 | h5
            · exact mem_union_left _ (mem_inside.2 ⟨h5, h6.trans sdiff_subset, h7⟩)
            · exact mem_union_right _ h5
          calc _ ≤ ∑ T ∈ inside c L Y ∪ near c (L \ S) S, cw p a T :=
                sum_le_sum_of_subset_of_nonneg hsub fun T _ _ => cw_nonneg hp T
            _ ≤ σ + ∑ T ∈ near c (L \ S) S, cw p a T := by
                rw [← sum_union_inter]
                exact le_add_of_nonneg_right (sum_nonneg fun T _ => cw_nonneg hp T)
            _ ≤ _ := by gcongr; exact hKP _ _ hSi
        have h5 : inside c L (insert S Y) = insert S (inside c L Y) := by
          unfold inside
          rw [filter_insert, ite_eq_left ⟨hSL, hSi⟩]
        rw [h5, sum_insert fun h => hSY (mem_inside.1 h).1, ← hσ]
        have h6 : Real.exp σ * (cw p a S + 1) ≤ Real.exp (cw p a S + σ) := by
          rw [Real.exp_add, mul_comm (Real.exp (cw p a S))]
          gcongr
          exact Real.add_one_le_exp _
        have h7 : p ^ #S * Real.exp (∑ T ∈ inside c (L \ S) (Y ∪ near c (L \ S) S), cw p a T) ≤
            Real.exp σ * cw p a S := by
          calc _ ≤ p ^ #S * Real.exp (σ + a * #S) := by gcongr
            _ = _ := by rw [Real.exp_add, cw]; ring
        linarith
    · have h1 : inside c L (insert S Y) = inside c L Y := by
        unfold inside
        rw [filter_insert, ite_eq_right hS]
      rw [h1]
      refine ihY.congr fun Φ => ind_congr ⟨?_, fun ⟨T, hT, h⟩ => ⟨T, mem_insert_of_mem hT, h⟩⟩
      rintro ⟨T, hT, h⟩
      rcases mem_insert.1 hT with rfl | hT
      · obtain ⟨D, hD, hi, hTD⟩ := h
        exact absurd ⟨(hD.subset hTD).trans inter_subset_right, hi _ hTD⟩ hS
      · exact ⟨T, hT, h⟩

end ClusterBound
