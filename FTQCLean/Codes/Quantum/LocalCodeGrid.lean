/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Loss

/-!
# Local stabilizer codes on `D`-dimensional grids

A stabilizer code on a set of qubits with a distance function `dist` is *range-`r` local* when
it has a generating set whose elements have supports of diameter less than `r`. This file proves
the two union lemmas of Bravyi, Poulin and Terhal for such codes in an arbitrary distance:

* a union of pairwise `r`-separated correctable regions is correctable
  (`LocalCode.correctsErasure_biUnion_of_separated`);
* if `M₂` is a correctable collar of width `r` around a correctable region `M₁`, then `M₁ ∪ M₂` is
  correctable (`LocalCode.correctsErasure_union_of_collar`).

Both arguments only require that a normalizer supported on separated sets
splits into normalizers (`LocalCode.Splits`). This formulation also applies when the
separation comes from a measurement circuit. See C.-T. Chu and L. Jiang, arXiv:2609.39705,
Appendix E.7.

On the `D`-dimensional grid `Fin D → Fin L` with the `ℓ^∞` distance `LocalCode.gridDist`, growing
a cube shell by shell gives the cube lemma: a cube of side `2 T r` is correctable as soon as
`2 D r (2 T r)^(D - 1) < d` (`LocalCode.correctsErasure_cube`), since every shell is a union of
`2 D` slabs of thickness `r` and has fewer than `d` qubits.

The two union lemmas for the grid `Fin L × Fin L` are derived in the namespace `BPT` of
`FTQCLean.Codes.Quantum.Surface.SurfaceCodes`.

Source: S. Bravyi, D. Poulin and B. Terhal, *Tradeoffs for reliable quantum information storage
in 2D systems*, Phys. Rev. Lett. 104, 050503 (2010), Lemmas 1 and 2; S. Bravyi and R. König,
Phys. Rev. Lett. 110, 170503 (2013), for the `D`-dimensional cube lemma.
-/

open Finset

namespace LocalCode

/-! ### Locality in a distance -/

section Metric

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (dist : ι → ι → ℕ)

/-- A stabilizer code is range-`r` local for the distance `dist` when it has a generating set
whose elements have supports of diameter less than `r`. -/
def IsLocal (r : ℕ) (S : StabCode ι) : Prop :=
  ∃ G : Set (Pauli ι), Subgroup.closure G = S.toSubgroup ∧
    ∀ g ∈ G, ∀ p ∈ g.support, ∀ q ∈ g.support, dist p q < r

/-- Two regions are `r`-separated when all their points are at distance at least `r`. -/
def IsSeparated (r : ℕ) (U V : Finset ι) : Prop :=
  ∀ p ∈ U, ∀ q ∈ V, r ≤ dist p q

variable {dist}

omit [Fintype ι] [DecidableEq ι] in
theorem IsSeparated.disjoint (hrefl : ∀ p, dist p p = 0) {r : ℕ} (hr : 1 ≤ r)
    {U V : Finset ι} (h : IsSeparated dist r U V) : Disjoint U V := by
  rw [Finset.disjoint_left]
  intro p hpU hpV
  have := h p hpU p hpV
  rw [hrefl] at this
  omega

omit [DecidableEq ι] in
private theorem disjoint_or_disjoint {r : ℕ} {g : Pauli ι} {U V : Finset ι}
    (hg : ∀ p ∈ g.support, ∀ q ∈ g.support, dist p q < r) (hsep : IsSeparated dist r U V) :
    Disjoint g.support U ∨ Disjoint g.support V := by
  by_contra h
  rw [not_or, Finset.not_disjoint_iff, Finset.not_disjoint_iff] at h
  obtain ⟨⟨p, hpg, hpU⟩, ⟨q, hqg, hqV⟩⟩ := h
  exact absurd (hsep p hpU q hqV) (not_le.mpr (hg p hpg q hqg))

omit [DecidableEq ι] in
/-- The classes of a generating set span the classes of the stabilizer. -/
theorem hat_eq_span_of_closure {S : StabCode ι} {G : Set (Pauli ι)}
    (hG : Subgroup.closure G = S.toSubgroup) :
    S.hat = Submodule.span F2 (GenPauli.toSymp '' G) := by
  rw [StabCode.hat, ← hG]
  exact GenPauli.toZModSubmodule_closure 2 G

omit [DecidableEq ι] in
/-- Membership in `Symp.dual S.hat` can be checked against any generating set `G` of `S`. -/
theorem mem_dual_hat_of_closure {S : StabCode ι}
    {G : Set (Pauli ι)} (hG : Subgroup.closure G = S.toSubgroup) {v : Symp ι F2}
    (hv : ∀ g ∈ G, Symp.form g.toSymp v = 0) : v ∈ Symp.dual S.hat := by
  rw [hat_eq_span_of_closure hG]
  exact (Submodule.span_le (p := LinearMap.ker (Symp.form.flip v))).2 (Set.forall_mem_image.2 hv)

omit [DecidableEq ι] in
theorem correctsErasure_empty {S : StabCode ι} : S.CorrectsErasure ∅ := by
  rw [StabCode.correctsErasure_iff_symp]
  intro v ⟨_, hv⟩
  rw [Finset.coe_empty, Symp.supported_empty, SetLike.mem_coe, Submodule.mem_bot] at hv
  rw [hv]
  exact zero_mem _

omit [DecidableEq ι] in
theorem correctsErasure_of_subset {S : StabCode ι} {U V : Finset ι} (hUV : U ⊆ V)
    (hV : S.CorrectsErasure V) : S.CorrectsErasure U := by
  rw [StabCode.correctsErasure_iff] at hV ⊢
  exact fun P hP hPU => hV P hP (hPU.trans hUV)

omit [Fintype ι] in
/-- A vector supported on two disjoint regions is the sum of its two restrictions. -/
theorem eq_restrict_add_restrict {U V : Finset ι} (hUV : Disjoint U V) {s : Set ι}
    (hs : s ⊆ ((U ∪ V : Finset ι) : Set ι)) {v : Symp ι F2} (hv : v ∈ Symp.supported s) :
    v = Symp.restrict (U : Set ι) v + Symp.restrict (V : Set ι) v := by
  have h0 : ∀ p, p ∉ U → p ∉ V → v (Sum.inl p) = 0 ∧ v (Sum.inr p) = 0 := fun p hU hV =>
    hv p fun hp => by simpa [hU, hV] using hs hp
  have h1 : ∀ p ∈ U, p ∉ V := fun _ h => Finset.disjoint_left.1 hUV h
  apply Symp.ext_xz <;> funext p <;> by_cases hU : p ∈ U <;> by_cases hV : p ∈ V <;>
    simp_all

/-- **Cutting a logical operator along a gap.** If `v ∈ N(S)` is supported on two `r`-separated
regions, its restriction to either of them is in `N(S)`: no generator meets both. -/
theorem restrict_mem_dual_hat {r : ℕ} {S : StabCode ι} (hloc : IsLocal dist r S) {U V : Finset ι}
    (hsep : IsSeparated dist r U V) {v : Symp ι F2} (hv : v ∈ Symp.dual S.hat)
    (hUV : v = Symp.restrict (U : Set ι) v + Symp.restrict (V : Set ι) v) :
    Symp.restrict (U : Set ι) v ∈ Symp.dual S.hat := by
  obtain ⟨G, hG, hbox⟩ := hloc
  have hzero : ∀ (g : Pauli ι) (W : Finset ι), Disjoint g.support W →
      Symp.form g.toSymp (Symp.restrict (W : Set ι) v) = 0 := fun g W h =>
    Symp.form_eq_zero_of_disjoint (Finset.disjoint_coe.2 h) (Symp.mem_supported_iff.2 subset_rfl)
      (Symp.restrict_mem_supported _ _)
  refine mem_dual_hat_of_closure hG fun g hg => ?_
  have hgS : g ∈ S := by
    rw [← StabCode.mem_toSubgroup, ← hG]
    exact Subgroup.subset_closure hg
  rcases disjoint_or_disjoint (hbox g hg) hsep with h | h
  · exact hzero g U h
  · have hgv : Symp.form g.toSymp v = 0 := hv g.toSymp (StabCode.toSymp_mem_hat hgS)
    rwa [hUV, map_add, hzero g V h, add_zero] at hgv

/-- A normalizer supported on separated regions can be restricted to either component.
This property can be tested directly on the channel of a syndrome measurement. -/
def Splits (dist : ι → ι → ℕ) (r : ℕ) (S : StabCode ι) : Prop :=
  ∀ ⦃U V : Finset ι⦄, IsSeparated dist r U V → ∀ ⦃v : Symp ι F2⦄, v ∈ Symp.dual S.hat →
    v = Symp.restrict (U : Set ι) v + Symp.restrict (V : Set ι) v →
    Symp.restrict (U : Set ι) v ∈ Symp.dual S.hat

theorem IsLocal.splits {r : ℕ} {S : StabCode ι} (h : IsLocal dist r S) : Splits dist r S :=
  fun _ _ hsep _ hv he ↦ restrict_mem_dual_hat h hsep hv he

/-- **Separated union lemma.** The union of two `r`-separated correctable regions of a code
whose normalizers split across the gap is correctable. -/
theorem Splits.correctsErasure_union_of_separated (hrefl : ∀ p, dist p p = 0) {r : ℕ}
    {S : StabCode ι} (hloc : Splits dist r S) (hr : 1 ≤ r) {U V : Finset ι}
    (hU : S.CorrectsErasure U) (hV : S.CorrectsErasure V) (hsep : IsSeparated dist r U V) :
    S.CorrectsErasure (U ∪ V) := by
  rw [StabCode.correctsErasure_iff_symp]
  intro v ⟨hvD, hvUV⟩
  have hsplit := eq_restrict_add_restrict (hsep.disjoint hrefl hr) subset_rfl hvUV
  have hvU : Symp.restrict (U : Set ι) v ∈ S.hat := StabCode.correctsErasure_iff_symp.1 hU
    ⟨hloc hsep hvD hsplit, Symp.restrict_mem_supported _ _⟩
  have hvV : Symp.restrict (V : Set ι) v ∈ S.hat := by
    refine StabCode.correctsErasure_iff_symp.1 hV ⟨?_, Symp.restrict_mem_supported _ _⟩
    rw [eq_sub_iff_add_eq'.2 hsplit.symm]
    exact sub_mem hvD (S.hat_le_dual hvU)
  rw [hsplit]
  exact add_mem hvU hvV

/-- **Separated union lemma.** The union of two `r`-separated correctable regions of a range-`r`
local code is correctable. -/
theorem correctsErasure_union_of_separated (hrefl : ∀ p, dist p p = 0) {r : ℕ}
    {S : StabCode ι} (hloc : IsLocal dist r S) (hr : 1 ≤ r) {U V : Finset ι}
    (hU : S.CorrectsErasure U) (hV : S.CorrectsErasure V) (hsep : IsSeparated dist r U V) :
    S.CorrectsErasure (U ∪ V) :=
  Splits.correctsErasure_union_of_separated hrefl hloc.splits hr hU hV hsep

/-- **Separated union lemma, finite families.** -/
theorem Splits.correctsErasure_biUnion_of_separated (hrefl : ∀ p, dist p p = 0) {α : Type*} {r : ℕ}
    {S : StabCode ι} (hloc : Splits dist r S) (hr : 1 ≤ r)
    (I : Finset α) (F : α → Finset ι)
    (hcorr : ∀ i ∈ I, S.CorrectsErasure (F i))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → IsSeparated dist r (F i) (F j)) :
    S.CorrectsErasure (I.biUnion F) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty]
    exact correctsErasure_empty
  | insert a I ha ih =>
    rw [Finset.biUnion_insert]
    have hFa : S.CorrectsErasure (F a) := hcorr a (Finset.mem_insert_self a I)
    have hFI : S.CorrectsErasure (I.biUnion F) :=
      ih (fun i hi => hcorr i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hsep i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij)
    have hsep' : IsSeparated dist r (F a) (I.biUnion F) := by
      intro p hp q hq
      obtain ⟨j, hjI, hqj⟩ := Finset.mem_biUnion.1 hq
      exact hsep a (Finset.mem_insert_self a I) j (Finset.mem_insert_of_mem hjI)
        (fun h => ha (h ▸ hjI)) p hp q hqj
    exact Splits.correctsErasure_union_of_separated hrefl hloc hr hFa hFI hsep'

/-- **Separated union lemma, finite families.** -/
theorem correctsErasure_biUnion_of_separated (hrefl : ∀ p, dist p p = 0) {α : Type*} {r : ℕ}
    {S : StabCode ι} (hloc : IsLocal dist r S) (hr : 1 ≤ r)
    (I : Finset α) (F : α → Finset ι)
    (hcorr : ∀ i ∈ I, S.CorrectsErasure (F i))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → IsSeparated dist r (F i) (F j)) :
    S.CorrectsErasure (I.biUnion F) :=
  Splits.correctsErasure_biUnion_of_separated hrefl hloc.splits hr I F hcorr hsep

/-- **Expansion lemma.** If `M₁` and `M₂` are correctable and `M₂` is a collar of width `r`
separating `M₁` from the complement of `M₁ ∪ M₂`, then `M₁ ∪ M₂` is correctable. -/
theorem Splits.correctsErasure_union_of_collar {r : ℕ} {S : StabCode ι}
    (hloc : Splits dist r S) {M₁ M₂ : Finset ι}
    (hM₁ : S.CorrectsErasure M₁) (hM₂ : S.CorrectsErasure M₂)
    (hcollar : IsSeparated dist r M₁ (M₁ ∪ M₂)ᶜ) :
    S.CorrectsErasure (M₁ ∪ M₂) := by
  have hclean₂ : Symp.dual S.hat ≤ S.hat ⊔ Symp.supported (M₂ : Set ι)ᶜ := by
    have h1 := Symp.dual_le_dual (StabCode.correctsErasure_iff_symp.1 hM₂)
    rwa [Symp.dual_inf, Symp.dual_dual, Symp.dual_supported] at h1
  rw [StabCode.correctsErasure_iff_symp]
  intro v ⟨hvD, hvM⟩
  rw [← Symp.dual_dual S.hat]
  intro w hwD
  obtain ⟨s, hs, w', hw'M₂, hsw⟩ := Submodule.mem_sup.1 (hclean₂ hwD)
  have hw'D : w' ∈ Symp.dual S.hat := by
    have : w' = w - s := by rw [← hsw]; abel
    rw [this]
    exact sub_mem hwD (S.hat_le_dual hs)
  -- off the collar, `w'` splits into a part on `M₁` and a part outside `M₁ ∪ M₂`
  have hsplit := eq_restrict_add_restrict (U := M₁) (V := (M₁ ∪ M₂)ᶜ)
    (disjoint_compl_right.mono_left Finset.subset_union_left) (fun p hp => by
      by_cases h : p ∈ M₁ <;> simp_all) hw'M₂
  have hw₁ : Symp.restrict (M₁ : Set ι) w' ∈ S.hat := StabCode.correctsErasure_iff_symp.1 hM₁
    ⟨hloc hcollar hw'D hsplit, Symp.restrict_mem_supported _ _⟩
  have hout : Symp.form (Symp.restrict (((M₁ ∪ M₂)ᶜ : Finset ι) : Set ι) w') v = 0 :=
    Symp.form_eq_zero_of_disjoint (Finset.disjoint_coe.2 disjoint_compl_left)
      (Symp.restrict_mem_supported _ _) hvM
  rw [← hsw, map_add, LinearMap.add_apply, hvD s hs, zero_add, hsplit, map_add,
    LinearMap.add_apply, hvD _ hw₁, hout, add_zero]

/-- **Expansion lemma.** If `M₁` and `M₂` are correctable and `M₂` is a collar of width `r`
separating `M₁` from the complement of `M₁ ∪ M₂`, then `M₁ ∪ M₂` is correctable. -/
theorem correctsErasure_union_of_collar {r : ℕ} {S : StabCode ι}
    (hloc : IsLocal dist r S) {M₁ M₂ : Finset ι}
    (hM₁ : S.CorrectsErasure M₁) (hM₂ : S.CorrectsErasure M₂)
    (hcollar : IsSeparated dist r M₁ (M₁ ∪ M₂)ᶜ) :
    S.CorrectsErasure (M₁ ∪ M₂) :=
  Splits.correctsErasure_union_of_collar hloc.splits hM₁ hM₂ hcollar

end Metric

/-! ### The `D`-dimensional grid -/

section Grid

variable {D L : ℕ}

/-- The distance `|a - b|` of natural numbers. -/
def ad (a b : ℕ) : ℕ := a - b + (b - a)

theorem ad_triangle (a b c : ℕ) : ad a c ≤ ad a b + ad b c := by unfold ad; omega

theorem ad_comm (a b : ℕ) : ad a b = ad b a := by unfold ad; omega

@[simp] theorem ad_self (a : ℕ) : ad a a = 0 := by simp [ad]

/-- The `ℓ^∞` distance of the grid `Fin D → Fin L`. -/
def gridDist (p q : Fin D → Fin L) : ℕ := Finset.univ.sup fun i => ad (p i).val (q i).val

theorem ad_le_gridDist (p q : Fin D → Fin L) (i : Fin D) :
    ad (p i).val (q i).val ≤ gridDist p q :=
  Finset.le_sup (f := fun i => ad (p i).val (q i).val) (Finset.mem_univ i)

theorem gridDist_le_iff {p q : Fin D → Fin L} {t : ℕ} :
    gridDist p q ≤ t ↔ ∀ i, ad (p i).val (q i).val ≤ t := by
  simp [gridDist, Finset.sup_le_iff]

@[simp] theorem gridDist_self (p : Fin D → Fin L) : gridDist p p = 0 :=
  Nat.le_zero.mp (gridDist_le_iff.mpr fun i => by simp)

theorem gridDist_comm (p q : Fin D → Fin L) : gridDist p q = gridDist q p := by
  simp only [gridDist, ad_comm]

theorem gridDist_triangle (p q u : Fin D → Fin L) :
    gridDist p u ≤ gridDist p q + gridDist q u :=
  gridDist_le_iff.mpr fun i => (ad_triangle _ (q i).val _).trans
    (Nat.add_le_add (ad_le_gridDist p q i) (ad_le_gridDist q u i))

/-- If two points are `r` apart in some coordinate, they are `r` apart. -/
theorem le_gridDist_of_coord {p q : Fin D → Fin L} {r : ℕ} (i : Fin D)
    (h : r ≤ ad (p i).val (q i).val) : r ≤ gridDist p q :=
  h.trans (ad_le_gridDist p q i)

/-- The interval `[a, b)` of `Fin L`. -/
def ivl (L a b : ℕ) : Finset (Fin L) := Finset.univ.filter fun x => a ≤ x.val ∧ x.val < b

theorem mem_ivl {a b : ℕ} {x : Fin L} : x ∈ ivl L a b ↔ a ≤ x.val ∧ x.val < b := by
  simp [ivl]

theorem card_ivl_le (a b : ℕ) : (ivl L a b).card ≤ b - a := by
  have h : (ivl L a b).map Fin.valEmbedding ⊆ Finset.Ico a b := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    rw [mem_ivl] at hx
    exact Finset.mem_Ico.mpr hx
  have := Finset.card_le_card h
  rwa [Finset.card_map, Nat.card_Ico] at this

/-- The cube `∏ᵢ [x i, x i + w)` of the grid. -/
def cube (L : ℕ) (x : Fin D → ℕ) (w : ℕ) : Finset (Fin D → Fin L) :=
  Fintype.piFinset fun i => ivl L (x i) (x i + w)

theorem mem_cube {x : Fin D → ℕ} {w : ℕ} {p : Fin D → Fin L} :
    p ∈ cube L x w ↔ ∀ i, x i ≤ (p i).val ∧ (p i).val < x i + w := by
  simp only [cube, Fintype.mem_piFinset, mem_ivl]

theorem card_cube_le (x : Fin D → ℕ) (w : ℕ) : (cube L x w).card ≤ w ^ D := by
  rw [cube, Fintype.card_piFinset]
  calc ∏ i, (ivl L (x i) (x i + w)).card ≤ ∏ _i : Fin D, w :=
        Finset.prod_le_prod fun i _ => (card_ivl_le _ _).trans (by omega)
    _ = w ^ D := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A box with one side of width at most `a` and the others of width at most `w`. -/
theorem card_piFinset_le (t : Fin D → Finset (Fin L)) (i : Fin D) {a w : ℕ}
    (hi : (t i).card ≤ a) (hj : ∀ j, j ≠ i → (t j).card ≤ w) :
    (Fintype.piFinset t).card ≤ a * w ^ (D - 1) := by
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine Nat.mul_le_mul hi ?_
  calc ∏ j ∈ Finset.univ.erase i, (t j).card ≤ ∏ _j ∈ Finset.univ.erase i, w :=
        Finset.prod_le_prod fun j hj' => hj j (Finset.ne_of_mem_erase hj')
    _ = w ^ (D - 1) := by
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]

/-- **The shell bound.** The shell between a cube of side `w + 2 r` and the concentric cube of
side `w` is covered by `2 D` slabs of thickness `r` and has at most `2 D r (w + 2 r)^(D - 1)`
points. -/
theorem card_shell_le (lo : Fin D → ℕ) (r w : ℕ) :
    (cube L lo (w + 2 * r) \ cube L (fun i => lo i + r) w).card ≤
      2 * D * r * (w + 2 * r) ^ (D - 1) := by
  set W := w + 2 * r
  let slab : Fin D × Bool → Finset (Fin D → Fin L) := fun ib =>
    Fintype.piFinset fun j => if j = ib.1 then
      (if ib.2 then ivl L (lo j + r + w) (lo j + W) else ivl L (lo j) (lo j + r))
      else ivl L (lo j) (lo j + W)
  have hsub : cube L lo W \ cube L (fun i => lo i + r) w ⊆ Finset.univ.biUnion slab := by
    intro p hp
    rw [Finset.mem_sdiff, mem_cube, mem_cube] at hp
    obtain ⟨hB, hI⟩ := hp
    push Not at hI
    obtain ⟨i, hi⟩ := hI
    have hB' := hB i
    by_cases hlo : lo i + r ≤ (p i).val
    · refine Finset.mem_biUnion.mpr ⟨(i, true), Finset.mem_univ _, ?_⟩
      rw [Fintype.mem_piFinset]
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [ite_true, mem_ivl]
        have := hi hlo
        omega
      · simp only [hj, ite_false, mem_ivl]
        exact hB j
    · refine Finset.mem_biUnion.mpr ⟨(i, false), Finset.mem_univ _, ?_⟩
      rw [Fintype.mem_piFinset]
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [ite_true, Bool.false_eq_true, ite_false, mem_ivl]
        omega
      · simp only [hj, ite_false, mem_ivl]
        exact hB j
  have hslab : ∀ ib, (slab ib).card ≤ r * W ^ (D - 1) := by
    rintro ⟨i, b⟩
    refine card_piFinset_le _ i ?_ fun j hj => ?_
    · cases b
      · simp only [ite_true, Bool.false_eq_true, ite_false]
        exact (card_ivl_le _ _).trans (by omega)
      · simp only [ite_true]
        exact (card_ivl_le _ _).trans (by omega)
    · simp only [hj, ite_false]
      exact (card_ivl_le _ _).trans (by omega)
  calc (cube L lo W \ cube L (fun i => lo i + r) w).card
      ≤ (Finset.univ.biUnion slab).card := Finset.card_le_card hsub
    _ ≤ ∑ ib, (slab ib).card := Finset.card_biUnion_le
    _ ≤ ∑ _ib : Fin D × Bool, r * W ^ (D - 1) := Finset.sum_le_sum fun ib _ => hslab ib
    _ = 2 * D * r * W ^ (D - 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, smul_eq_mul]
      ring

/-- **The cube lemma.** On a range-`r` local code on the `D`-dimensional grid (`D ≥ 1`) with
distance at least `d`, a cube of side `2 T r` is correctable when `2 D r (2 T r)^(D - 1) < d`. -/
theorem correctsErasure_cube (hD : 1 ≤ D) {r d T : ℕ} {S : StabCode (Fin D → Fin L)}
    (hloc : IsLocal gridDist r S) (hd : S.DistGE d)
    (hTr : 2 * D * r * (2 * T * r) ^ (D - 1) < d) (x₀ : Fin D → ℕ) :
    S.CorrectsErasure (cube L x₀ (2 * T * r)) := by
  let M : ℕ → Finset (Fin D → Fin L) := fun t => cube L (fun i => x₀ i + (T - t) * r) (2 * t * r)
  have hM : ∀ t ≤ T, S.CorrectsErasure (M t) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hempty : M 0 = ∅ := by
        ext p
        simp only [M, mem_cube, Finset.notMem_empty, iff_false, not_forall]
        exact ⟨⟨0, hD⟩, by omega⟩
      rw [hempty]
      exact correctsErasure_empty
    | succ t ih =>
      intro ht
      have hMt : S.CorrectsErasure (M t) := ih (by omega)
      set lo : Fin D → ℕ := fun i => x₀ i + (T - (t + 1)) * r
      have e1 : M (t + 1) = cube L lo (2 * t * r + 2 * r) := by
        simp only [M, lo]
        congr 1
        ring
      have e2 : M t = cube L (fun i => lo i + r) (2 * t * r) := by
        simp only [M, lo]
        congr 1
        funext i
        rw [show T - t = (T - (t + 1)) + 1 by omega, add_mul, one_mul, add_assoc]
      have hsub : M t ⊆ M (t + 1) := by
        intro p hp
        rw [e2, mem_cube] at hp
        rw [e1, mem_cube]
        intro i
        have := hp i
        constructor <;> omega
      have hshell : S.CorrectsErasure (M (t + 1) \ M t) := by
        refine StabCode.correctsErasure_of_card_lt hd (lt_of_le_of_lt ?_ hTr)
        rw [e1, e2]
        refine (card_shell_le lo r (2 * t * r)).trans ?_
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
        have := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 ht)
        nlinarith
      have hunion : M (t + 1) = M t ∪ (M (t + 1) \ M t) := (Finset.union_sdiff_of_subset hsub).symm
      rw [hunion]
      refine correctsErasure_union_of_collar hloc hMt hshell ?_
      rw [← hunion]
      intro p hp q hq
      rw [e2, mem_cube] at hp
      rw [Finset.mem_compl, e1, mem_cube] at hq
      push Not at hq
      obtain ⟨i, hi⟩ := hq
      refine le_gridDist_of_coord i ?_
      have := hp i
      unfold ad
      by_cases h : lo i ≤ (q i).val
      · have := hi h
        omega
      · omega
  have := hM T le_rfl
  simpa [M] using this

/-- A region inside a cube of side `w ≤ 2 T r` is correctable. -/
theorem correctsErasure_of_subset_cube (hD : 1 ≤ D) {r d T : ℕ} {S : StabCode (Fin D → Fin L)}
    (hloc : IsLocal gridDist r S) (hd : S.DistGE d)
    (hTr : 2 * D * r * (2 * T * r) ^ (D - 1) < d) {U : Finset (Fin D → Fin L)}
    (x₀ : Fin D → ℕ) (w : ℕ) (hw : w ≤ 2 * T * r)
    (hU : ∀ p ∈ U, ∀ i, x₀ i ≤ (p i).val ∧ (p i).val < x₀ i + w) :
    S.CorrectsErasure U := by
  refine correctsErasure_of_subset (fun p hp => ?_) (correctsErasure_cube hD hloc hd hTr x₀)
  rw [mem_cube]
  intro i
  have := hU p hp i
  omega

end Grid

end LocalCode
