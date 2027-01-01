/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Noise.LocallyCorrelatedNoise
import FTQCLean.FT.Threshold.Postselection.PostselectedClusters

/-!
# Removing a union of clusters under locally correlated noise

Under the locally correlated stochastic noise of P. Aliferis, D. Gottesman and J. Preskill
(arXiv:quant-ph/0703264, §4.2, `CSSTower.Circuit.IsLocallyCorrelated`), the faults of different
clusters are chosen independently. This file removes a union `C` of clusters from a fault path:

* `DagExRec.Wiring.sameCluster_mem_of_linked`: a set of bad locations closed under *linking*
  (two bad locations adjacent or with a common neighbour) is a union of clusters.
* `DagExRec.Wiring.filter_sameCluster_eq`: the clusters of a union of clusters `A ⊆ Φ` are the
  clusters of `Φ` inside it.
* `CSSTower.Circuit.faultsWeight_mul_pow_eq`: the probability of a fault path and its faults is
  the product of the probabilities of its part in `C` and of its part outside `C`, divided by
  `(1 - ε) ^ L`.
* `CSSTower.Circuit.sum_faultsWeight_peel_le` (**peeling**): the probability that the faults
  outside a fixed union of clusters `C` are accepted, whatever the faults of `C`, is at most
  `(ε / (1 - ε)) ^ |C|` times the probability of acceptance. This is the isolation step of
  AGP-PS, eqs. (10)–(11), in the form that locally correlated noise gives.

## Main statements

* `CSSTower.Circuit.sum_faultsWeight_peel_le`: peeling a union of clusters.
* `CSSTower.Circuit.sum_out_eq_sum_faultsWeight`: the outcome distribution as a sum over fault
  paths and faults.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§4.2, 6, 11.2, eqs. (1)–(11); D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), L8909–8921.
-/

open Finset

namespace DagExRec.Wiring

variable {Loc Lk : Type*} (W : Wiring Loc Lk)

/-- The locations `a` and `b` are **linked**: one immediately precedes the other, or they have a
common neighbour. -/
def Linked (a b : Loc) : Prop :=
  W.Precedes a b ∨ W.Precedes b a ∨
    ∃ m, (W.Precedes a m ∨ W.Precedes m a) ∧ (W.Precedes b m ∨ W.Precedes m b)

variable {W} {bm : Loc → Prop}

theorem talks_symm {Φ : Finset Loc} {a b : Loc} (h : W.Talks bm Φ a b) : W.Talks bm Φ b a := by
  rcases h with ⟨hp, hΦ, ha, hb⟩ | ⟨ha, hb, c, hc, hca, hcb⟩
  · exact Or.inl ⟨hp.symm, hΦ.symm, hb, ha⟩
  · exact Or.inr ⟨hb, ha, c, hc, hcb, hca⟩

/-- **A set of bad locations closed under linking is a union of clusters.** -/
theorem sameCluster_mem_of_linked {Φ A : Finset Loc}
    (hcl : ∀ a ∈ A, ∀ b ∈ Φ, W.Linked a b → b ∈ A) {a b : Loc} (ha : a ∈ A) (hb : b ∈ Φ)
    (hab : W.SameCluster bm Φ a b) : b ∈ A := by
  -- the locations of `A` and the good locations next to one of them
  let P : Loc → Prop := fun x => x ∈ A ∨ (x ∉ Φ ∧ ∃ a ∈ A, W.Precedes a x ∨ W.Precedes x a)
  have hstep : ∀ x y, W.Talks bm Φ x y → P x → P y := by
    rintro x y hxy (hx | ⟨hxΦ, a, ha, hax⟩)
    · rcases hxy with ⟨hp, -, -, -⟩ | ⟨-, hy, c, hc, hcx, hcy⟩
      · by_cases hy : y ∈ Φ
        · exact Or.inl (hcl x hx y hy (hp.elim (fun h => Or.inl h) fun h => Or.inr (Or.inl h)))
        · exact Or.inr ⟨hy, x, hx, hp⟩
      · exact Or.inl (hcl x hx y hy (Or.inr (Or.inr ⟨c, Or.inr hcx, Or.inr hcy⟩)))
    · rcases hxy with ⟨hp, hΦ, -, -⟩ | ⟨hx', -⟩
      · have hy : y ∈ Φ := hΦ.resolve_left hxΦ
        exact Or.inl (hcl a ha y hy (Or.inr (Or.inr ⟨x, hax, hp.symm⟩)))
      · exact absurd hx' hxΦ
  have hiff : ∀ x y, W.SameCluster bm Φ x y → (P x ↔ P y) := by
    intro x y h
    induction h with
    | rel x y h => exact ⟨hstep x y h, hstep y x (talks_symm h)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rcases (hiff a b hab).mp (Or.inl ha) with h | ⟨h, -⟩
  · exact h
  · exact absurd hb h

theorem passes_mono {Φ Ψ : Finset Loc} (h : Φ ⊆ Ψ) {m : Loc} (hm : W.Passes bm Φ m) :
    W.Passes bm Ψ m := by
  rcases hm with hm | hm | hm
  · exact Or.inl (h hm)
  · exact Or.inr (Or.inl hm)
  · exact Or.inr (Or.inr fun a ha => h (hm a ha))

/-- The clusters of a part `A ⊆ Φ` lie inside the clusters of `Φ`. -/
theorem sameCluster_of_subset {Φ A : Finset Loc} (hA : A ⊆ Φ) {x y : Loc}
    (h : W.SameCluster bm A x y) : W.SameCluster bm Φ x y := by
  induction h with
  | rel x y h =>
    rcases h with ⟨hp, hΦ, hx, hy⟩ | ⟨hx, hy, c, hc, hcx, hcy⟩
    · exact .rel _ _ (Or.inl ⟨hp, hΦ.imp (fun h => hA h) fun h => hA h, passes_mono hA hx,
        passes_mono hA hy⟩)
    · by_cases hcΦ : c ∈ Φ
      · have htx : W.Talks bm Φ c x :=
          Or.inl ⟨Or.inl hcx, Or.inl hcΦ, Or.inl hcΦ, Or.inl (hA hx)⟩
        have hty : W.Talks bm Φ c y :=
          Or.inl ⟨Or.inl hcy, Or.inl hcΦ, Or.inl hcΦ, Or.inl (hA hy)⟩
        exact .trans _ _ _ (.symm _ _ (.rel _ _ htx)) (.rel _ _ hty)
      · exact .rel _ _ (Or.inr ⟨hA hx, hA hy, c, hcΦ, hcx, hcy⟩)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Inside the cluster of a location of a union of clusters `A ⊆ Φ`, communication with the
bad locations `Φ` is communication with the bad locations `A`. -/
theorem talks_of_sameCluster {Φ A : Finset Loc} (hA : A ⊆ Φ)
    (hcl : ∀ a ∈ A, ∀ b ∈ Φ, W.SameCluster bm Φ a b → b ∈ A) {l x y : Loc} (hl : l ∈ A)
    (hx : W.SameCluster bm Φ l x) (h : W.Talks bm Φ x y) : W.Talks bm A x y := by
  have hy : W.SameCluster bm Φ l y := .trans _ _ _ hx (.rel _ _ h)
  have hmem : ∀ z, W.SameCluster bm Φ l z → z ∈ Φ → z ∈ A := fun z hz hzΦ => hcl l hl z hzΦ hz
  -- a good location of the cluster passes messages for `A` as it does for `Φ`
  have hpass : ∀ z, W.SameCluster bm Φ l z → W.Passes bm Φ z → W.Passes bm A z := by
    intro z hz hp
    rcases hp with hp | hp | hp
    · exact Or.inl (hmem z hz hp)
    · exact Or.inr (Or.inl hp)
    · refine Or.inr (Or.inr fun a ha => ?_)
      have haΦ := hp a ha
      have hta : W.Talks bm Φ a z :=
        Or.inl ⟨Or.inl ha, Or.inl haΦ, Or.inl haΦ, Or.inr (Or.inr hp)⟩
      exact hmem a (.trans _ _ _ hz (.symm _ _ (.rel _ _ hta))) haΦ
  rcases h with ⟨hp, hΦ, hpx, hpy⟩ | ⟨hxΦ, hyΦ, c, hc, hcx, hcy⟩
  · refine Or.inl ⟨hp, hΦ.imp (hmem x hx) (hmem y hy), hpass x hx hpx, hpass y hy hpy⟩
  · exact Or.inr ⟨hmem x hx hxΦ, hmem y hy hyΦ, c, fun h => hc (hA h), hcx, hcy⟩

/-- **The clusters of a union of clusters.** If `A ⊆ Φ` is a union of clusters of `Φ`, the
cluster of a location of `A` is the same for the bad locations `A` as for the bad locations `Φ`. -/
theorem filter_sameCluster_eq {Φ A : Finset Loc} (hA : A ⊆ Φ)
    (hcl : ∀ a ∈ A, ∀ b ∈ Φ, W.SameCluster bm Φ a b → b ∈ A) {l : Loc} (hl : l ∈ A)
    [DecidablePred (W.SameCluster bm Φ l)] [DecidablePred (W.SameCluster bm A l)] :
    Φ.filter (W.SameCluster bm Φ l) = A.filter (W.SameCluster bm A l) := by
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨hxΦ, hx⟩
    refine ⟨hcl l hl x hxΦ hx, ?_⟩
    have key : ∀ y z, W.SameCluster bm Φ y z → W.SameCluster bm Φ l y →
        W.SameCluster bm A y z := by
      intro y z h
      induction h with
      | rel y z h => exact fun hy => .rel _ _ (talks_of_sameCluster hA hcl hl hy h)
      | refl => exact fun _ => .refl _
      | symm y z h ih => exact fun hz => .symm _ _ (ih (.trans _ _ _ hz (.symm _ _ h)))
      | trans y z w h₁ _ ih₁ ih₂ =>
        exact fun hy => .trans _ _ _ (ih₁ hy) (ih₂ (.trans _ _ _ hy h₁))
    exact key l x hx (.refl _)
  · rintro ⟨hxA, hx⟩
    exact ⟨hA hxA, sameCluster_of_subset hA hx⟩

end DagExRec.Wiring

namespace CSSTower.Circuit

variable {Out : Type} {C : Circuit Out}

/-- The complement of a union of clusters in `Φ` is a union of clusters. -/
theorem sdiff_closed {bm : C.L → Prop} {Φ A : Finset C.L}
    (hcl : ∀ a ∈ A, ∀ b ∈ Φ, C.wiring.SameCluster bm Φ a b → b ∈ A) :
    ∀ a ∈ Φ \ A, ∀ b ∈ Φ, C.wiring.SameCluster bm Φ a b → b ∈ Φ \ A := by
  intro a ha b hb hab
  refine mem_sdiff.mpr ⟨hb, fun hbA => (mem_sdiff.mp ha).2 ?_⟩
  exact hcl b hbA a (mem_sdiff.mp ha).1 (.symm _ _ hab)

open scoped Classical in
/-- **The clusters of `Φ` are those of a union of clusters `A` and those of the rest.** -/
theorem clusters_eq_union {bm : C.L → Prop} {Φ A : Finset C.L} (hA : A ⊆ Φ)
    (hcl : ∀ a ∈ A, ∀ b ∈ Φ, C.wiring.SameCluster bm Φ a b → b ∈ A) :
    C.clusters bm Φ = C.clusters bm A ∪ C.clusters bm (Φ \ A) := by
  have hΦ : Φ = A ∪ (Φ \ A) := (union_sdiff_of_subset hA).symm
  unfold clusters
  conv_lhs => rw [hΦ, image_union]
  congr 1
  · refine image_congr fun l hl => ?_
    rw [← hΦ]
    exact C.wiring.filter_sameCluster_eq hA hcl hl
  · refine image_congr fun l hl => ?_
    rw [← hΦ]
    exact C.wiring.filter_sameCluster_eq sdiff_subset (sdiff_closed hcl) hl

open scoped Classical in
theorem mem_clusters_subset {bm : C.L → Prop} {Φ K : Finset C.L}
    (hK : K ∈ C.clusters bm Φ) : K ⊆ Φ := by
  obtain ⟨l, -, rfl⟩ := mem_image.mp hK
  exact filter_subset _ _

open scoped Classical in
theorem mem_clusters_nonempty {bm : C.L → Prop} {Φ K : Finset C.L}
    (hK : K ∈ C.clusters bm Φ) : K.Nonempty := by
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hK
  exact ⟨l, mem_filter.mpr ⟨hl, .refl _⟩⟩

theorem restrictFaults_restrictFaults {K A : Finset C.L} (h : K ⊆ A) (F : C.L → Fault) :
    C.restrictFaults K (C.restrictFaults A F) = C.restrictFaults K F := by
  funext l
  unfold restrictFaults
  by_cases hl : l ∈ K
  · simp [hl, h hl]
  · simp [hl]

/-- Independent bad locations of rate `ε`: the weight of `Φ` times `(1 - ε) ^ L` is the product
of the weights of `A ⊆ Φ` and `Φ \ A`. -/
theorem faultWeight_mul_faultWeight_sdiff {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
    (ε : ℝ) {Φ A : Finset Loc} (hA : A ⊆ Φ) :
    faultWeight (fun _ => ε) A * faultWeight (fun _ => ε) (Φ \ A) =
      faultWeight (fun _ => ε) Φ * (1 - ε) ^ Fintype.card Loc := by
  unfold faultWeight
  simp only [prod_const, card_compl, card_sdiff_of_subset hA]
  have h1 : A.card ≤ Φ.card := card_le_card hA
  have h2 : Φ.card ≤ Fintype.card Loc := card_le_univ Φ
  have e1 : Fintype.card Loc - A.card + (Fintype.card Loc - (Φ.card - A.card)) =
      Fintype.card Loc - Φ.card + Fintype.card Loc := by omega
  have e2 : A.card + (Φ.card - A.card) = Φ.card := by omega
  calc ε ^ A.card * (1 - ε) ^ (Fintype.card Loc - A.card) *
        (ε ^ (Φ.card - A.card) * (1 - ε) ^ (Fintype.card Loc - (Φ.card - A.card)))
      = ε ^ (A.card + (Φ.card - A.card)) *
          (1 - ε) ^ (Fintype.card Loc - A.card + (Fintype.card Loc - (Φ.card - A.card))) := by
        rw [pow_add, pow_add]
        ring
    _ = _ := by rw [e1, e2, pow_add, mul_assoc]

variable [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I] {ν : AdvNoise (noisy C) I}
  {bm : C.L → Prop} {ε : ℝ}

/-- **The faults of a union of clusters are independent of the rest** under locally correlated
noise: the weight of the fault path `Φ` with the faults `F`, times `(1 - ε) ^ L`, is the product
of the weight of `A` with the faults of `F` in `A` and that of `Φ \ A` with the other faults. -/
theorem faultsWeight_mul_pow_eq (h : IsLocallyCorrelated ν bm ε) {Φ A : Finset C.L}
    (hA : A ⊆ Φ) (hcl : ∀ a ∈ A, ∀ b ∈ Φ, C.wiring.SameCluster bm Φ a b → b ∈ A)
    {F : C.L → Fault} (hF : ∀ l, l ∉ Φ → F l = 0) :
    faultsWeight ν Φ F * (1 - ε) ^ Fintype.card C.L =
      faultsWeight ν A (C.restrictFaults A F) *
        faultsWeight ν (Φ \ A) (C.restrictFaults (Φ \ A) F) := by
  classical
  obtain ⟨σ, -, hσ⟩ := h.factors
  have hsA : ∀ l, l ∉ A → C.restrictFaults A F l = 0 := fun l hl => by
    simp [restrictFaults, hl]
  have hsB : ∀ l, l ∉ Φ \ A → C.restrictFaults (Φ \ A) F l = 0 := fun l hl => by
    simp [restrictFaults, hl]
  rw [hσ Φ F hF, hσ A _ hsA, hσ (Φ \ A) _ hsB, clusters_eq_union hA hcl]
  have hdisj : Disjoint (C.clusters bm A) (C.clusters bm (Φ \ A)) := by
    refine disjoint_left.mpr fun K hK hK' => ?_
    obtain ⟨l, hl⟩ := mem_clusters_nonempty hK
    exact (mem_sdiff.mp (mem_clusters_subset hK' hl)).2 (mem_clusters_subset hK hl)
  rw [prod_union hdisj]
  have hpA : ∏ K ∈ C.clusters bm A, σ K (C.restrictFaults K F) =
      ∏ K ∈ C.clusters bm A, σ K (C.restrictFaults K (C.restrictFaults A F)) :=
    prod_congr rfl fun K hK => by rw [restrictFaults_restrictFaults (mem_clusters_subset hK)]
  have hpB : ∏ K ∈ C.clusters bm (Φ \ A), σ K (C.restrictFaults K F) =
      ∏ K ∈ C.clusters bm (Φ \ A), σ K (C.restrictFaults K (C.restrictFaults (Φ \ A) F)) :=
    prod_congr rfl fun K hK => by rw [restrictFaults_restrictFaults (mem_clusters_subset hK)]
  rw [hpA, hpB, h.pathWeight_eq, h.pathWeight_eq, h.pathWeight_eq,
    mul_right_comm (faultWeight (fun _ => ε) Φ), ← faultWeight_mul_faultWeight_sdiff ε hA]
  ring

theorem faultsWeight_nonneg (ν : AdvNoise (noisy C) I) (Φ : Finset C.L) (F : C.L → Fault) :
    0 ≤ faultsWeight ν Φ F :=
  sum_nonneg fun i _ => ν.w_nonneg i

/-- Summed over the faults, the weight of a fault path with its faults is the weight of the
fault path. -/
theorem sum_faultsWeight (ν : AdvNoise (noisy C) I) (Φ : Finset C.L) :
    ∑ F, faultsWeight ν Φ F = ν.pathWeight Φ := by
  unfold faultsWeight AdvNoise.pathWeight
  rw [← sum_fiberwise_of_maps_to (g := fun i => (ν.real i).val) (s := univ.filter
    fun i => ν.path i = Φ) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun F _ => sum_congr ?_ fun _ _ => rfl
  ext i
  simp

/-- The weight of faults outside their fault path is zero. -/
theorem faultsWeight_eq_zero (ν : AdvNoise (noisy C) I) {Φ : Finset C.L} {F : C.L → Fault}
    (hF : ¬∀ l, l ∉ Φ → F l = 0) : faultsWeight ν Φ F = 0 := by
  refine sum_eq_zero fun i hi => absurd (fun l hl => ?_) hF
  obtain ⟨h1, h2⟩ := (mem_filter.mp hi).2
  rw [← h2]
  exact (ν.real i).property l (h1 ▸ hl)

open scoped Classical in
/-- **Peeling a union of clusters** (the isolation step of AGP-PS, eqs. (10)–(11), under locally
correlated noise). Let `A` be a set of locations and `acc` a property of faults. Sum the weights
of the fault paths `Φ ⊇ A` of which `A` is a union of clusters, with faults `F` whose part
outside `A` has the property `acc`, whatever the faults inside `A`. The sum is at most
`(ε / (1 - ε)) ^ |A|` times the probability that the faults have the property `acc`. -/
theorem sum_faultsWeight_peel_le (h : IsLocallyCorrelated ν bm ε) (hε1 : ε < 1)
    (A : Finset C.L) (acc : (C.L → Fault) → Prop) :
    ∑ p : Finset C.L × (C.L → Fault) with A ⊆ p.1 ∧
        (∀ a ∈ A, ∀ b ∈ p.1, C.wiring.SameCluster bm p.1 a b → b ∈ A) ∧
        (∀ l, l ∉ p.1 → p.2 l = 0) ∧ acc (C.restrictFaults (p.1 \ A) p.2),
      faultsWeight ν p.1 p.2 ≤
    (ε / (1 - ε)) ^ A.card * ∑ p : Finset C.L × (C.L → Fault) with acc p.2,
      faultsWeight ν p.1 p.2 := by
  set S := univ.filter fun p : Finset C.L × (C.L → Fault) => A ⊆ p.1 ∧
    (∀ a ∈ A, ∀ b ∈ p.1, C.wiring.SameCluster bm p.1 a b → b ∈ A) ∧
    (∀ l, l ∉ p.1 → p.2 l = 0) ∧ acc (C.restrictFaults (p.1 \ A) p.2)
  have hpos : 0 < (1 - ε) ^ Fintype.card C.L := pow_pos (sub_pos.mpr hε1) _
  -- the map to the faults of `A` and the rest
  let g : Finset C.L × (C.L → Fault) → (C.L → Fault) × (Finset C.L × (C.L → Fault)) :=
    fun p => (C.restrictFaults A p.2, (p.1 \ A, C.restrictFaults (p.1 \ A) p.2))
  have hg : Set.InjOn g S := by
    intro p hp q hq he
    obtain ⟨hpA, -, hpF, -⟩ := (mem_filter.mp hp).2
    obtain ⟨hqA, -, hqF, -⟩ := (mem_filter.mp hq).2
    simp only [g, Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3⟩ := he
    have hΦ : p.1 = q.1 := by
      rw [← union_sdiff_of_subset hpA, ← union_sdiff_of_subset hqA, h2]
    refine Prod.ext hΦ (funext fun l => ?_)
    have e1 := congrFun h1 l
    have e3 := congrFun h3 l
    simp only [restrictFaults] at e1 e3
    by_cases hlA : l ∈ A
    · simpa [hlA] using e1
    · by_cases hl : l ∈ p.1
      · have hl' : l ∈ q.1 := hΦ ▸ hl
        simpa [hlA, hl, hl'] using e3
      · have hl' : l ∉ q.1 := hΦ ▸ hl
        rw [hpF l hl, hqF l hl']
  have hterm : ∀ p ∈ S, faultsWeight ν p.1 p.2 * (1 - ε) ^ Fintype.card C.L =
      faultsWeight ν A (g p).1 * faultsWeight ν (g p).2.1 (g p).2.2 := fun p hp => by
    obtain ⟨hpA, hcl, hpF, -⟩ := (mem_filter.mp hp).2
    exact faultsWeight_mul_pow_eq h hpA hcl hpF
  set T := univ.filter fun p : Finset C.L × (C.L → Fault) => acc p.2
  have hsum : (∑ p ∈ S, faultsWeight ν p.1 p.2) * (1 - ε) ^ Fintype.card C.L ≤
      ν.pathWeight A * ∑ p ∈ T, faultsWeight ν p.1 p.2 := by
    have himg := sum_image (f := fun y : (C.L → Fault) × (Finset C.L × (C.L → Fault)) =>
      faultsWeight ν A y.1 * faultsWeight ν y.2.1 y.2.2) hg
    beta_reduce at himg
    rw [sum_mul, sum_congr rfl hterm, ← himg]
    calc ∑ y ∈ S.image g, faultsWeight ν A y.1 * faultsWeight ν y.2.1 y.2.2
        ≤ ∑ y ∈ (univ : Finset (C.L → Fault)) ×ˢ T,
            faultsWeight ν A y.1 * faultsWeight ν y.2.1 y.2.2 := by
          refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ =>
            mul_nonneg (faultsWeight_nonneg ν _ _) (faultsWeight_nonneg ν _ _)
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
          exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp hp).2.2.2.2⟩⟩
      _ = ν.pathWeight A * ∑ p ∈ T, faultsWeight ν p.1 p.2 := by
          rw [sum_product, ← sum_faultsWeight ν A, sum_mul]
          exact sum_congr rfl fun G _ => by rw [mul_sum]
  have hpw : ν.pathWeight A = (ε / (1 - ε)) ^ A.card * (1 - ε) ^ Fintype.card C.L := by
    rw [h.pathWeight_eq, faultWeight]
    simp only [prod_const, card_compl]
    have h1 : 0 < 1 - ε := sub_pos.mpr hε1
    have hle : A.card ≤ Fintype.card C.L := card_le_univ A
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_pos h1 _).ne', mul_assoc, ← pow_add,
      Nat.sub_add_cancel hle]
  refine le_of_mul_le_mul_right (hsum.trans_eq ?_) hpos
  rw [hpw]
  ring

/-- **The outcome distribution as a sum over fault paths and faults.** -/
theorem sum_out_eq_sum_faultsWeight (ν : AdvNoise (noisy C) I) (s : Finset Out) :
    ∑ x ∈ s, ν.out x = ∑ p : Finset C.L × (C.L → Fault),
      faultsWeight ν p.1 p.2 * ∑ x ∈ s, lawOf (C.outcome p.2) x := by
  classical
  unfold AdvNoise.out faultsWeight
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [← sum_fiberwise_of_maps_to (g := fun i => ((ν.path i), (ν.real i).val)) (s := univ)
    (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_mul]
  refine sum_congr (by ext i; simp [Prod.ext_iff]) fun i hi => ?_
  rw [← (mem_filter.mp hi).2.2, noisy_out]

end CSSTower.Circuit
