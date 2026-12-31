/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotPercolation

/-!
# The residual error of single-shot decoding is local stochastic

`SingleShotPerc.decodes_of_noFracCluster`: if no connected set of at least `t` vertices of the
cluster graph contains a fraction `1/M` of faults, `M = (1 + 2 K)(1 + Δ)`, and
`(1 + 2 K (Δ + 1)) t ≤ W`, every stopped run leaves a residual within `20 K |D|` of the
stabilizers, whatever the total number of faults. Under local stochastic noise,
`SingleShotPerc.prob_fails_le` bounds the probability that the noisy-syndrome small-set-flip
decoder leaves a residual heavier than `20 K |D|` (up to stabilizers). To decode over many rounds,
Fawzi–Grospellier–Leverrier need more (Theorem 13 of arXiv:1808.03821): up to stabilizers, the
residual error is *local stochastic*, with a parameter that depends only on the rate of syndrome
errors. This file proves that statement.

The argument follows their witnesses (Definitions 23–24, Lemmas 25–26). Fix a stopped run whose
support has only small clusters. On each cluster `C`, take a reduced representative `x_C` of the
cluster's residual. Let `T` be a set of qubits in the support of `x_C`, and `A` the union of the
components of `supp x_C` (in the cluster graph) that meet `T`. The restriction of `x_C` to `A` is
reduced, and the decoder stops on it, so `|A| ≤ 20 K |B|`, where `B` is the set of syndrome
errors of `C` among the checks of `A`. The set `A ∪ B` is a **cluster cover** of `T`: each of its
components meets `T`. It contains a fraction `1/(20 K + 1)` of syndrome errors. Summing over
clusters, the representative `x = ∑ x_C` has a witness of this kind for every `T ⊆ supp x`.

Covers of `T` of size `s` number at most `e^{|T| - 1} (e Δ)^{s - |T|}`. If syndrome errors have
rate at most `q^{20 K + 1}`, a cover of size `s` contains a fraction `1/(20 K + 1)` of syndrome
errors with probability at most `(2 q)^s`. Summing gives the local stochastic bound.

## Main statements

* `SingleShotPerc.le_of_terminal`: a reduced vector below `W` on which the decoder stops weighs at
  most `20 K` times the syndrome error (Fawzi–Grospellier–Leverrier, Corollary 16).
* `SingleShotPerc.witnessed_of_terminal`: witnesses for one cluster (their Lemma 25).
* `SingleShotPerc.witnessed_of_noFracCluster`: witnesses for the whole residual (their Lemma 26).
* `SingleShotPerc.decodes_of_noFracCluster`: the residual weighs at most `20 K` times the syndrome
  error, up to stabilizers.
* `SingleShotPerc.prob_not_noFrac_le`, `SingleShotPerc.prob_fails_le`: the probabilities that a
  large cluster has a fraction `1/M` of faults, and that the decoder fails.
* `SingleShotPerc.prob_good_le`: the probability that a set `T` has a witness.
* `SingleShotPerc.exists_residual_localStochastic`: the residual is local stochastic up to
  stabilizers (their Theorem 13).
-/

open Finset Matrix Relation SingleShot
open SimpleGraph (componentOf componentOf_subset self_mem_componentOf isConnectedFinset_componentOf)

namespace SingleShotPerc

variable {κ Q ι : Type*}

/-! ### Generic facts -/

section Generic

variable {V : Type*} {Γ : SimpleGraph V}

theorem reachable_induce_mono {s t : Set V} (h : s ⊆ t) {a b : V} {ha : a ∈ s} {hb : b ∈ s}
    (hr : (Γ.induce s).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    (Γ.induce t).Reachable ⟨a, h ha⟩ ⟨b, h hb⟩ :=
  hr.map (⟨fun x => ⟨x.val, h x.property⟩, fun hadj => hadj⟩ : Γ.induce s →g Γ.induce t)

/-- The union of a cover of `R₁` and a cover of `R₂` is a cover of `R₁ ∪ R₂`. -/
theorem isClusterCover_union [DecidableEq V] {R₁ R₂ S₁ S₂ : Finset V}
    (h₁ : Γ.IsClusterCover R₁ S₁) (h₂ : Γ.IsClusterCover R₂ S₂) :
    Γ.IsClusterCover (R₁ ∪ R₂) (S₁ ∪ S₂) := by
  obtain ⟨h₁s, h₁r⟩ := h₁
  obtain ⟨h₂s, h₂r⟩ := h₂
  refine ⟨union_subset_union h₁s h₂s, fun v hv => ?_⟩
  rcases mem_union.1 hv with hv | hv
  · obtain ⟨r, hr, hreach⟩ := h₁r v hv
    exact ⟨r, mem_union_left _ hr,
      reachable_induce_mono (coe_subset.2 subset_union_left) hreach⟩
  · obtain ⟨r, hr, hreach⟩ := h₂r v hv
    exact ⟨r, mem_union_right _ hr,
      reachable_induce_mono (coe_subset.2 subset_union_right) hreach⟩

end Generic

/-! ### The core estimate -/

section Core

variable [Fintype κ] [Fintype Q] {HX : Matrix κ Q F2} {G : ι → Finset Q} {K : ℕ}

/-- **Restrictions of reduced vectors are reduced** (Fawzi–Grospellier–Leverrier, Lemma 17). -/
theorem red_res [DecidableEq Q] {S : Submodule F2 (Q → F2)} {x : Q → F2} (hx : Red S x)
    (A : Finset Q) : Red S (F2.restrict A x) := by
  intro z hz
  have h1 := hx z hz
  have h2 : x + z = (F2.restrict A x + z) + F2.restrict Aᶜ x := by
    conv_lhs => rw [← res_add_res_compl A x]
    abel
  have h3 := hammingNorm_add_le (F2.restrict A x + z) (F2.restrict Aᶜ x)
  have h4 : hammingNorm x = hammingNorm (F2.restrict A x) + hammingNorm (F2.restrict Aᶜ x) := by
    rw [← hammingNorm_res_union disjoint_compl_right, union_compl,
      res_eq_self fun _ _ => mem_univ _]
  rw [h2] at h1
  omega

/-- **A stopped reduced vector weighs at most `20 K` times the syndrome error**
(Fawzi–Grospellier–Leverrier, Corollary 16). If `x` is reduced, `|x| < W`, and the decoder stops
at the observed syndrome `HX x + D`, then `|x| ≤ 20 K |D|`. -/
theorem le_of_terminal {S : Submodule F2 (Q → F2)} {W : ℕ}
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    {x : Q → F2} {D : κ → F2} {C : Q → F2} (hred : Red S x) (hW : hammingNorm x < W)
    (hterm : Terminal HX G K (HX *ᵥ x + D, C)) :
    hammingNorm x ≤ 20 * K * hammingNorm D := by
  obtain ⟨T, h1, h2, h3⟩ := claim hdist hkey (HX *ᵥ x + D) x hred hW fun F _ hF => hterm F hF
  have h4 := hammingNorm_le_ov_add (HX *ᵥ x) D
  have h5 : hammingNorm (HX *ᵥ x) ≤ 16 * hammingNorm D := by omega
  have h6 := Nat.mul_le_mul_left (5 * K) h5
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4 by norm_num)
  calc 4 * hammingNorm x ≤ 5 * K * hammingNorm (HX *ᵥ x) := h3
    _ ≤ 5 * K * (16 * hammingNorm D) := h6
    _ = 4 * (20 * K * hammingNorm D) := by ring

/-- The state of a stopped run from a small error: a reduced representative of the residual lies
below `W`, and the observed syndrome is its syndrome plus the syndrome error. -/
theorem round_red {S : Submodule F2 (Q → F2)} {W : ℕ} (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    {e : Q → F2} {D : κ → F2}
    (hsmall : hammingNorm e + K * (2 * hammingNorm (HX *ᵥ e + D)) < W)
    {s : (κ → F2) × (Q → F2)} (hrun : ReflTransGen (Step HX G K) (HX *ᵥ e + D, 0) s) :
    ∃ y ∈ S, Red S (e + s.2 + y) ∧ hammingNorm (e + s.2 + y) < W ∧
      s.1 = HX *ᵥ (e + s.2 + y) + D := by
  obtain ⟨hσ, hC⟩ := inv_of_reflTransGen hrun
  obtain ⟨y, hy, hred, hle⟩ := exists_red S (e + s.2)
  refine ⟨y, hy, hred, ?_, ?_⟩
  · have := hammingNorm_add_le e s.2
    omega
  · rw [hσ, mulVec_add HX (e + s.2) y, hS0 y hy, add_zero]

end Core

/-! ### Witnesses -/

section Witness

variable [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K : ℕ}

variable (HX G) in
/-- `T` has a **witness** for the faults `Φ`: a cluster cover `P` of `T` whose checks are faulty
and make up a fraction `1/M` of it. -/
def Good (M : ℕ) (Φ : Finset (Q ⊕ κ)) (T : Finset Q) : Prop :=
  ∃ P : Finset (Q ⊕ κ), (clusterGraph HX G).IsClusterCover (T.disjSum ∅) P ∧
    P.toRight ⊆ Φ.toRight ∧ #P ≤ M * #P.toRight

noncomputable instance (M : ℕ) (T : Finset Q) : DecidablePred fun Φ => Good HX G M Φ T :=
  Classical.decPred _

variable (HX G) in
/-- Every set of qubits in the support of `x` has a witness whose checks lie in `Y`. -/
def Witnessed (M : ℕ) (Φ Y : Finset (Q ⊕ κ)) (x : Q → F2) : Prop :=
  ∀ T : Finset Q, (∀ t ∈ T, x t ≠ 0) → ∃ P : Finset (Q ⊕ κ),
    (clusterGraph HX G).IsClusterCover (T.disjSum ∅) P ∧
      P.toRight ⊆ Y.toRight ∩ Φ.toRight ∧ #P ≤ M * #P.toRight

omit [Fintype κ] [Fintype Q] [DecidableEq Q] in
theorem witnessed_zero {M : ℕ} (Φ Y : Finset (Q ⊕ κ)) : Witnessed HX G M Φ Y 0 := by
  intro T hT
  have hT0 : T = ∅ := eq_empty_of_forall_notMem fun t ht => hT t ht rfl
  subst hT0
  exact ⟨∅, ⟨fun v hv => by simp at hv, fun v hv => absurd hv (notMem_empty v)⟩,
    fun k hk => by simp [mem_toRight] at hk, Nat.zero_le _⟩

omit [Fintype κ] [Fintype Q] in
/-- Witnesses for two vectors with checks in disjoint sets combine into witnesses for the sum. -/
theorem Witnessed.add {M : ℕ} {Φ Y₁ Y₂ : Finset (Q ⊕ κ)} {x₁ x₂ : Q → F2}
    (h₁ : Witnessed HX G M Φ Y₁ x₁) (h₂ : Witnessed HX G M Φ Y₂ x₂) (hY : Disjoint Y₁ Y₂) :
    Witnessed HX G M Φ (Y₁ ∪ Y₂) (x₁ + x₂) := by
  intro T hT
  obtain ⟨P₁, hc₁, hr₁, hn₁⟩ := h₁ (T.filter fun t => x₁ t ≠ 0) fun t ht => (mem_filter.1 ht).2
  obtain ⟨P₂, hc₂, hr₂, hn₂⟩ := h₂ (T.filter fun t => x₂ t ≠ 0) fun t ht => (mem_filter.1 ht).2
  have hT' : T.disjSum (∅ : Finset κ) =
      (T.filter fun t => x₁ t ≠ 0).disjSum ∅ ∪ (T.filter fun t => x₂ t ≠ 0).disjSum ∅ := by
    ext v
    rcases v with t | k
    · simp only [inl_mem_disjSum, mem_union, mem_filter]
      constructor
      · intro ht
        by_cases h : x₁ t = 0
        · refine Or.inr ⟨ht, fun h' => hT t ht ?_⟩
          simp [h, h']
        · exact Or.inl ⟨ht, h⟩
      · rintro (⟨ht, -⟩ | ⟨ht, -⟩) <;> exact ht
    · simp
  have hdR : Disjoint P₁.toRight P₂.toRight := by
    refine disjoint_left.2 fun k hk1 hk2 => ?_
    exact disjoint_left.1 hY (mem_toRight.1 (mem_inter.1 (hr₁ hk1)).1)
      (mem_toRight.1 (mem_inter.1 (hr₂ hk2)).1)
  refine ⟨P₁ ∪ P₂, hT' ▸ isClusterCover_union hc₁ hc₂, ?_, ?_⟩
  · rw [toRight_union, toRight_union]
    intro k hk
    rcases mem_union.1 hk with hk | hk
    · obtain ⟨h1, h2⟩ := mem_inter.1 (hr₁ hk)
      exact mem_inter.2 ⟨mem_union_left _ h1, h2⟩
    · obtain ⟨h1, h2⟩ := mem_inter.1 (hr₂ hk)
      exact mem_inter.2 ⟨mem_union_right _ h1, h2⟩
  · rw [toRight_union, card_union_of_disjoint hdR, mul_add]
    exact (card_union_le _ _).trans (Nat.add_le_add hn₁ hn₂)

/-- The support of a vector, as a fault set without syndrome errors. -/
def qfs (x : Q → F2) : Finset (Q ⊕ κ) := (univ.filter fun q => x q ≠ 0).disjSum ∅

omit [DecidableEq κ] [Fintype κ] in
theorem errQ_qfs (x : Q → F2) : errQ (qfs (κ := κ) x) = x := by
  funext q
  simp only [errQ, qfs, toLeft_disjSum, mem_filter, mem_univ, true_and]
  generalize x q = a
  revert a
  decide

omit [Fintype κ] [DecidableEq κ] in
theorem supp_qfs (x : Q → F2) : supp (qfs (κ := κ) x) [] = qfs x := by
  ext v
  rcases v with q | k
  · simp [inl_mem_supp]
  · simp [inr_mem_supp]

omit [Fintype κ] [Fintype Q] [DecidableEq Q] in
theorem res_res_toRight (N : Finset κ) (C : Finset (Q ⊕ κ)) (D : κ → F2) :
    F2.restrict N (F2.restrict C.toRight D) = F2.restrict ((∅ : Finset Q).disjSum (N ∩
      C.toRight)).toRight D := by
  funext k
  by_cases h1 : k ∈ N <;> by_cases h2 : Sum.inr k ∈ C <;> simp [F2.restrict, mem_toRight, h1, h2]

omit [DecidableEq Q] in
/-- **Witnesses for one cluster** (Fawzi–Grospellier–Leverrier, Lemma 25). Let `x` be reduced
with `|x| < W`, and let the decoder stop at the observed syndrome `HX x + D_C`, where `D_C` is
the syndrome error of the cluster `C`. Then every set `T ⊆ supp x` has a witness: a cluster
cover of `T`, a fraction `1/(20 K + 1)` of whose vertices are syndrome errors of `C`. -/
theorem witnessed_of_terminal [Finite ι] {S : Submodule F2 (Q → F2)} {W : ℕ}
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    {Φ C : Finset (Q ⊕ κ)} {x : Q → F2} (hred : Red S x) (hW : hammingNorm x < W)
    (hterm : Terminal HX G K (HX *ᵥ x + F2.restrict C.toRight (errC Φ), (0 : Q → F2))) :
    Witnessed HX G (20 * K + 1) Φ C x := by
  classical
  intro T hT
  set Γ := clusterGraph HX G
  set X : Finset (Q ⊕ κ) := qfs x with hXdef
  have hXs : supp X [] = X := supp_qfs x
  have hx : errQ X = x := errQ_qfs x
  have hTX : ∀ t ∈ T, (.inl t : Q ⊕ κ) ∈ X := fun t ht => by
    simp [hXdef, qfs, hT t ht]
  have hXr : ∀ k, (.inr k : Q ⊕ κ) ∉ X := fun k => by simp [hXdef, qfs]
  set A := X.filter fun v => ∃ t ∈ T, v ∈ componentOf Γ X (.inl t) with hAdef
  have hAX : A ⊆ X := filter_subset _ _
  have hsep : Sep Γ (supp X []) A := by
    rw [hXs]
    refine ⟨hAX, fun u hu v hv hvA hadj => hvA ?_⟩
    obtain ⟨-, t, ht, hut⟩ := mem_filter.1 hu
    exact mem_filter.2 ⟨hv, t, ht, (sep_componentOf X (.inl t)).mem hut hv hadj⟩
  set N := nbhd HX A
  set Ry : Finset (Q ⊕ κ) := (∅ : Finset Q).disjSum (N ∩ C.toRight)
  set B := Ry ∩ Φ
  -- The decoder stops on the part of `x` in `A`.
  have heR' := heR (HX := HX) (Φ := X) (Y := A)
  have heRc' := heRc hsep
  rw [hx] at heR' heRc'
  have h0 : F2.restrict N (HX *ᵥ x + F2.restrict C.toRight (errC Φ)) =
      HX *ᵥ F2.restrict A.toLeft x + F2.restrict Ry.toRight (errC Φ) := by
    have hsplit : HX *ᵥ x = HX *ᵥ F2.restrict A.toLeft x + HX *ᵥ F2.restrict A.toLeftᶜ x := by
      rw [← mulVec_add, res_add_res_compl]
    rw [res_add, hsplit, res_add, res_eq_self heR', res_eq_zero heRc', add_zero,
      res_res_toRight]
  have hterm' : Terminal HX G K (HX *ᵥ F2.restrict A.toLeft x + F2.restrict Ry.toRight (errC Φ),
      (0 : Q → F2)) := by
    rw [← h0]
    exact terminal_res hterm 0
  have hle := le_of_terminal hdist hkey (red_res hred _)
    ((hammingNorm_res_le _ _).trans_lt hW) hterm'
  -- Counting.
  have hAr : A.toRight = ∅ := by
    refine eq_empty_of_forall_notMem fun k hk => hXr k (hAX (mem_toRight.1 hk))
  have hcardA : hammingNorm (F2.restrict A.toLeft x) = #A := by
    have h1 := hammingNorm_res_errQ (Φ := X) A
    rw [hx] at h1
    rw [h1, inter_eq_left.2 hAX, ← card_toLeft_add_card_toRight (u := A), hAr, card_empty,
      add_zero]
  have hcardB : hammingNorm (F2.restrict Ry.toRight (errC Φ)) = #B.toRight :=
    hammingNorm_res_errC Ry
  have hPr : (A ∪ B).toRight = B.toRight := by rw [toRight_union, hAr, empty_union]
  have hBl : B.toLeft = ∅ := by
    refine eq_empty_of_forall_notMem fun q hq => ?_
    have := (mem_inter.1 (mem_toLeft.1 hq)).1
    simp [Ry] at this
  have hcardB' : #B = #B.toRight := by
    rw [← card_toLeft_add_card_toRight (u := B), hBl, card_empty, zero_add]
  -- The cover.
  have hTP : ∀ t ∈ T, (.inl t : Q ⊕ κ) ∈ A ∪ B := fun t ht =>
    mem_union_left _ (mem_filter.2 ⟨hTX t ht, t, ht, self_mem_componentOf (hTX t ht)⟩)
  have hreachA : ∀ v (hv : v ∈ A ∪ B), v ∈ A → ∃ t, ∃ ht : t ∈ T,
      (Γ.induce ((A ∪ B : Finset (Q ⊕ κ)) : Set (Q ⊕ κ))).Reachable
        ⟨.inl t, hTP t ht⟩ ⟨v, hv⟩ := by
    intro v hv hvA
    obtain ⟨-, t, ht, hvt⟩ := mem_filter.1 hvA
    have hcomp : componentOf Γ X (.inl t) ⊆ A ∪ B := fun u hu =>
      mem_union_left _ (mem_filter.2 ⟨componentOf_subset Γ X _ hu, t, ht, hu⟩)
    have hconn := isConnectedFinset_componentOf (G := Γ) (hTX t ht)
    exact ⟨t, ht, reachable_induce_mono (coe_subset.2 hcomp)
      (hconn.preconnected ⟨.inl t, self_mem_componentOf (hTX t ht)⟩ ⟨v, hvt⟩)⟩
  refine ⟨A ∪ B, ⟨fun v hv => ?_, fun v hv => ?_⟩, ?_, ?_⟩
  · rcases v with t | k
    · exact hTP t (inl_mem_disjSum.1 hv)
    · simp at hv
  · by_cases hvA : v ∈ A
    · obtain ⟨t, ht, hr⟩ := hreachA v hv hvA
      exact ⟨.inl t, inl_mem_disjSum.2 ht, hr⟩
    · have hvB : v ∈ B := (mem_union.1 hv).resolve_left hvA
      have hvRy := (mem_inter.1 hvB).1
      rcases v with q | k
      · simp [Ry] at hvRy
      · have hkN : k ∈ N := (mem_inter.1 (inr_mem_disjSum.1 hvRy)).1
        rcases mem_nbhd.1 hkN with hk | ⟨q, hqA, hkq⟩
        · exact absurd (hAX hk) (hXr k)
        · obtain ⟨t, ht, hr⟩ := hreachA (.inl q) (mem_union_left _ hqA) hqA
          have hadj : (Γ.induce ((A ∪ B : Finset (Q ⊕ κ)) : Set (Q ⊕ κ))).Adj
              ⟨.inl q, mem_union_left _ hqA⟩ ⟨.inr k, hv⟩ := adj_inl_inr (G := G) hkq
          exact ⟨.inl t, inl_mem_disjSum.2 ht, hr.trans hadj.reachable⟩
  · rw [hPr]
    intro k hk
    rw [mem_toRight, mem_inter] at hk
    have h1 := mem_inter.1 (inr_mem_disjSum.1 hk.1)
    exact mem_inter.2 ⟨h1.2, mem_toRight.2 hk.2⟩
  · rw [hPr]
    have := card_union_le A B
    rw [hcardA, hcardB] at hle
    nlinarith
end Witness

/-! ### Witnesses for the whole residual -/

section Residual

variable [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K Δ : ℕ} {Φ : Finset (Q ⊕ κ)}
  {L : List (Q → F2)}

/-- **The residual of a small cluster** has a reduced representative below `W` at which the
decoder stops, given the cluster's syndrome error. -/
theorem cluster_red {S : Submodule F2 (Q → F2)} {W : ℕ} (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) {Y : Finset (Q ⊕ κ)}
    (hY : Sep (clusterGraph HX G) (supp Φ L) Y) (hrun : Run HX G K (HX *ᵥ errQ Φ + errC Φ) L)
    (hterm : Terminal HX G K (HX *ᵥ errQ Φ + errC Φ + HX *ᵥ L.sum, (0 : Q → F2)))
    (hsmall : (1 + 2 * K * (Δ + 1)) * #Y < W) :
    ∃ y ∈ S, Red S (F2.restrict Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + y) ∧
      hammingNorm (F2.restrict Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + y) < W ∧
      Terminal HX G K (HX *ᵥ (F2.restrict Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + y) +
        F2.restrict Y.toRight (errC Φ), (0 : Q → F2)) := by
  have ha := hammingNorm_res_errQ (Φ := Φ) Y
  have hb := hammingNorm_res_errC (Φ := Φ) Y
  set e := F2.restrict Y.toLeft (errQ Φ)
  set D := F2.restrict Y.toRight (errC Φ)
  have hab : #(Y ∩ Φ).toLeft + #(Y ∩ Φ).toRight ≤ #Y :=
    card_toLeft_add_card_toRight.trans_le (card_le_card inter_subset_left)
  have hs : hammingNorm (HX *ᵥ e + D) ≤ Δ * #(Y ∩ Φ).toLeft + #(Y ∩ Φ).toRight := by
    refine (hammingNorm_add_le _ _).trans (Nat.add_le_add ?_ hb.le)
    exact (FlipDecoder.hammingNorm_mulVec_le hcol _).trans (Nat.mul_le_mul_left Δ ha.le)
  have hsm : hammingNorm e + K * (2 * hammingNorm (HX *ᵥ e + D)) < W := by
    refine lt_of_le_of_lt ?_ hsmall
    have h2 := Nat.mul_le_mul_left K (Nat.mul_le_mul_left 2 hs)
    have h3 := Nat.mul_le_mul_left (1 + 2 * K * (Δ + 1)) hab
    have key : (1 + 2 * K * (Δ + 1)) * (#(Y ∩ Φ).toLeft + #(Y ∩ Φ).toRight) =
        #(Y ∩ Φ).toLeft + K * (2 * (Δ * #(Y ∩ Φ).toLeft + #(Y ∩ Φ).toRight)) +
          (#(Y ∩ Φ).toRight + 2 * K * #(Y ∩ Φ).toLeft + 2 * K * Δ * #(Y ∩ Φ).toRight) := by
      ring
    rw [key] at h3
    omega
  have hrun' := run_res hY hrun
  have h0 : F2.restrict (nbhd HX Y) (HX *ᵥ errQ Φ + errC Φ) = HX *ᵥ e + D := by
    conv_lhs => rw [← res_add_res_compl Y.toLeft (errQ Φ)]
    rw [mulVec_add, res_add, res_add, res_eq_self heR, res_eq_zero (heRc hY), add_zero,
      res_nbhd_errC hY]
  have hfin := res_add_mulVec_sum (PY Y) (HX *ᵥ errQ Φ + errC Φ) L (hP hY hrun.small) (hnP hY)
  rw [h0] at hfin
  have hterm' : Terminal HX G K (HX *ᵥ e + D + HX *ᵥ (L.filter (PY Y)).sum,
      (0 : Q → F2) + (L.filter (PY Y)).sum) := by
    rw [← hfin]
    exact terminal_res hterm _
  obtain ⟨y, hy, hred, hW, hσ⟩ := round_red (G := G) hS0 hsm (hrun'.reflTransGen 0)
  dsimp only at hred hW hσ
  rw [zero_add] at hred hW hσ
  refine ⟨y, hy, hred, hW, fun F hF => hterm' F ?_⟩
  rw [← hσ] at hF
  exact hF

/-- **Combining the witnesses of the clusters.** If every component of the support of a stopped
run is small, every union `Y` of components has a representative of its residual with witnesses
whose checks lie in `Y`. -/
theorem witnessed_combine [Finite ι] {S : Submodule F2 (Q → F2)} {W : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ)
    (hrun : Run HX G K (HX *ᵥ errQ Φ + errC Φ) L)
    (hterm : Terminal HX G K (HX *ᵥ errQ Φ + errC Φ + HX *ᵥ L.sum, (0 : Q → F2)))
    (hcomp : ∀ v ∈ supp Φ L,
      (1 + 2 * K * (Δ + 1)) * #(componentOf (clusterGraph HX G) (supp Φ L) v) < W)
    (Y : Finset (Q ⊕ κ)) (hY : Sep (clusterGraph HX G) (supp Φ L) Y) :
    ∃ y ∈ S, Witnessed HX G (20 * K + 1) Φ Y
      (F2.restrict Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + y) := by
  refine exists_mem_of_components (R := fun Y x => Witnessed HX G (20 * K + 1) Φ Y x) hrun
    (witnessed_zero Φ ∅) (fun A B x y hAB hx hy => hx.add hy hAB) (fun v hv => ?_) Y hY
  obtain ⟨y, hy, hred, hW, hT⟩ :=
    cluster_red hS0 hcol (sep_componentOf _ _) hrun hterm (hcomp v hv)
  exact ⟨y, hy, witnessed_of_terminal hdist hkey hred hW hT⟩

/-- **Witnesses for the residual** (Fawzi–Grospellier–Leverrier, Lemma 26). Let `Δ` bound the
column weights and `M = (1 + 2 K)(1 + Δ)`. Suppose no connected set of at least `t` vertices of
the cluster graph contains a fraction `1/M` of faults, and `(1 + 2 K (Δ + 1)) t ≤ W`. Then every
stopped run of the decoder leaves a residual with a representative `x` (up to `S`) such that
every set `T ⊆ supp x` has a witness: a cluster cover of `T`, a fraction `1/(20 K + 1)` of whose
vertices are syndrome errors. -/
theorem witnessed_of_noFracCluster [Finite ι] {S : Submodule F2 (Q → F2)} {W t : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W)
    (hΦ : ∀ C : Finset (Q ⊕ κ), t ≤ #C → (clusterGraph HX G).IsConnectedFinset C →
      (1 + 2 * K) * (1 + Δ) * #(C ∩ Φ) < #C)
    (s : (κ → F2) × (Q → F2))
    (hrun : ReflTransGen (Step HX G K) (HX *ᵥ errQ Φ + errC Φ, 0) s)
    (hterm : Terminal HX G K s) :
    ∃ y ∈ S, ∀ T : Finset Q, (∀ q ∈ T, (errQ Φ + s.2 + y) q ≠ 0) →
      Good HX G (20 * K + 1) Φ T := by
  obtain ⟨L, hL, rfl⟩ := exists_run_of_reflTransGen hrun
  have hterm' : Terminal HX G K (HX *ᵥ errQ Φ + errC Φ + HX *ᵥ L.sum, (0 : Q → F2)) :=
    fun F hF => hterm F hF
  have hcomp : ∀ v ∈ supp Φ L,
      (1 + 2 * K * (Δ + 1)) * #(componentOf (clusterGraph HX G) (supp Φ L) v) < W := by
    intro v hv
    have hle := card_le_of_sep hcol (sep_componentOf (Γ := clusterGraph HX G) (supp Φ L) v) hL
    have hlt : #(componentOf (clusterGraph HX G) (supp Φ L) v) < t := by
      by_contra h
      push Not at h
      have := hΦ _ h (isConnectedFinset_componentOf hv)
      omega
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt (by positivity)) ht
  obtain ⟨y, hy, hw⟩ := witnessed_combine hS0 hdist hkey hcol hL hterm' hcomp (supp Φ L)
    (sep_self _)
  have h1 : F2.restrict (supp Φ L).toLeft (errQ Φ) = errQ Φ :=
    res_eq_self fun q hq => mem_toLeft.2 ((subset_supp Φ L) (errQ_ne_zero.1 hq))
  have h3 : L.filter (PY (supp Φ L)) = L := by
    refine List.filter_eq_self.2 fun F hFL => ?_
    obtain ⟨q, hq⟩ : ∃ q, F q ≠ 0 := by
      by_contra h
      push Not at h
      exact (hL.small F hFL).1 (funext h)
    simpa using ⟨q, mem_toLeft.2 (inl_mem_supp.2 (Or.inr ⟨F, hFL, hq⟩)), hq⟩
  rw [h1, h3] at hw
  refine ⟨y, hy, fun T hT => ?_⟩
  obtain ⟨P, hc, hr, hn⟩ := hw T fun q hq => by simpa using hT q hq
  exact ⟨P, hc, fun k hk => (mem_inter.1 (hr hk)).2, hn⟩

/-- **Single-shot decoding of errors with small clusters.** Let `Δ` bound the column weights and
`M = (1 + 2 K)(1 + Δ)`. Suppose no connected set `C` of at least `t` vertices of the cluster
graph contains a fraction `1/M` of faults (`M |C ∩ Φ| < |C|`), and `(1 + 2 K (Δ + 1)) t ≤ W`.
Then every stopped run of the decoder from the noisy syndrome of the faults leaves a residual
within `20 K |D|` of `S`, however many faults there are. -/
theorem decodes_of_noFracCluster [Finite ι] {S : Submodule F2 (Q → F2)} {W t : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W)
    (hΦ : ∀ C : Finset (Q ⊕ κ), t ≤ #C → (clusterGraph HX G).IsConnectedFinset C →
      (1 + 2 * K) * (1 + Δ) * #(C ∩ Φ) < #C)
    (s : (κ → F2) × (Q → F2))
    (hrun : ReflTransGen (Step HX G K) (HX *ᵥ errQ Φ + errC Φ, 0) s)
    (hterm : Terminal HX G K s) :
    ∃ y ∈ S, hammingNorm (errQ Φ + s.2 + y) ≤ 20 * K * hammingNorm (errC Φ) := by
  obtain ⟨y, hy, hgood⟩ := witnessed_of_noFracCluster hS0 hdist hkey hcol ht hΦ s hrun hterm
  refine ⟨y, hy, ?_⟩
  set T : Finset Q := univ.filter fun q => (errQ Φ + s.2 + y) q ≠ 0
  obtain ⟨P, hc, hr, hn⟩ := hgood T fun q hq => (mem_filter.1 hq).2
  have hT : hammingNorm (errQ Φ + s.2 + y) = #T := rfl
  have hTP : #T ≤ #P.toLeft := card_le_card fun q hq =>
    mem_toLeft.2 (hc.1 (inl_mem_disjSum.2 hq))
  have hD : hammingNorm (errC Φ) = #Φ.toRight := by
    unfold hammingNorm
    congr 1
    ext k
    simp [errC_ne_zero]
  have hPD : #P.toRight ≤ #Φ.toRight := card_le_card hr
  have hP := card_toLeft_add_card_toRight (u := P)
  rw [hT, hD]
  have h1 : #T ≤ 20 * K * #P.toRight := by
    rw [add_mul, one_mul] at hn
    omega
  exact h1.trans (Nat.mul_le_mul_left _ hPD)

end Residual

/-! ### The local stochastic bound -/

section Probability

variable [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q}

/-- **Witnesses are rare.** Let the faults follow a local stochastic distribution whose syndrome
errors have rate at most `q^M`, in a cluster graph of degree at most `Δ_G ≥ 1`, with
`2 e Δ_G q < 1`. The probability that a nonempty set `T` of qubits has a witness (a cluster cover
of `T` a fraction `1/M` of whose vertices are syndrome errors) is at most
`e^{|T| - 1} (2 q)^{|T|} / (1 - 2 e Δ_G q)`. Only the rate of syndrome errors enters. -/
theorem prob_good_le [DecidableRel (clusterGraph HX G).Adj] {ΔG M : ℕ}
    (hΔG : ∀ v, ((clusterGraph HX G).neighborFinset v).card ≤ ΔG) (hΔG1 : 1 ≤ ΔG) (hM : 1 ≤ M)
    {w : Finset (Q ⊕ κ) → ℝ} {p : Q ⊕ κ → ℝ} (h : IsLocalStochastic w p) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : ∀ k, p (.inr k) ≤ q ^ M)
    (hr : 2 * Real.exp 1 * (ΔG : ℝ) * q < 1) (T : Finset Q) (hT : T.Nonempty) :
    ∑ Φ with Good HX G M Φ T, w Φ ≤
      Real.exp ((#T : ℝ) - 1) * (2 * q) ^ #T / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) := by
  classical
  set R : Finset (Q ⊕ κ) := T.disjSum ∅ with hRdef
  obtain ⟨t₀, ht₀⟩ := hT
  have hR : R.Nonempty := ⟨.inl t₀, inl_mem_disjSum.2 ht₀⟩
  have hRc : #R = #T := by simp [hRdef]
  set 𝒞 : Finset (Finset (Q ⊕ κ)) :=
    univ.filter fun P => (clusterGraph HX G).IsClusterCover R P with h𝒞
  set sel : Finset (Q ⊕ κ) → Finset (Q ⊕ κ) := fun P => P.toRight.map Function.Embedding.inr
  set 𝓑 : BadFamily (Q ⊕ κ) := 𝒞.biUnion fun P => (sel P).powersetCard ((#P + M - 1) / M)
  have hsub : ∀ Φ, Good HX G M Φ T → ¬ 𝓑.Avoiding Φ := by
    rintro Φ ⟨P, hc, hr, hn⟩
    rw [BadFamily.not_avoiding_iff]
    have hk : (#P + M - 1) / M ≤ #(sel P) := by
      rw [card_map]
      exact (BadFamily.ceil_div_le_iff hM).2 hn
    obtain ⟨f, hf, hfc⟩ := exists_subset_card_eq hk
    refine ⟨f, mem_biUnion.2 ⟨P, mem_filter.2 ⟨mem_univ _, hc⟩, mem_powersetCard.2 ⟨hf, hfc⟩⟩, ?_⟩
    intro v hv
    obtain ⟨k, hk, rfl⟩ := mem_map.1 (hf hv)
    exact mem_toRight.1 (hr hk)
  set lam : ℝ := Real.exp 1 * (ΔG : ℝ) with hlamdef
  have hlam0 : 0 < lam := by
    have : (0 : ℝ) < ΔG := by exact_mod_cast hΔG1
    positivity
  have hlamq : lam * (2 * q) = 2 * Real.exp 1 * (ΔG : ℝ) * q := by rw [hlamdef]; ring
  set A : ℝ := Real.exp ((#T : ℝ) - 1) / lam ^ #T with hAdef
  clear_value lam A
  have hf : ∀ P ∈ 𝒞, BadFamily.enumerator ((sel P).powersetCard ((#P + M - 1) / M)) p ≤
      (2 * q) ^ #P := by
    intro P _
    set k := (#P + M - 1) / M
    have hprod : ∀ f ∈ (sel P).powersetCard k, ∏ i ∈ f, p i ≤ (q ^ M) ^ k := by
      intro f hf
      obtain ⟨hfs, hfc⟩ := mem_powersetCard.1 hf
      calc ∏ i ∈ f, p i ≤ ∏ _i ∈ f, q ^ M := by
            refine prod_le_prod₀ (fun i _ => h.rate_nonneg i) fun i hi => ?_
            obtain ⟨k', -, rfl⟩ := mem_map.1 (hfs hi)
            exact hpq k'
        _ = (q ^ M) ^ k := by rw [prod_const, hfc]
    have hsel : #(sel P) ≤ #P := by
      rw [card_map]
      have := card_toLeft_add_card_toRight (u := P)
      omega
    calc BadFamily.enumerator ((sel P).powersetCard k) p
        ≤ ∑ _f ∈ (sel P).powersetCard k, (q ^ M) ^ k := sum_le_sum hprod
      _ = ((#(sel P)).choose k : ℝ) * (q ^ M) ^ k := by
          rw [sum_const, card_powersetCard, nsmul_eq_mul]
      _ ≤ ((#P).choose k : ℝ) * (q ^ M) ^ k := by
          gcongr
      _ ≤ (2 * q) ^ #P :=
          BadFamily.choose_ceil_mul_pow_le hM #P (pow_nonneg hq0 _) hq0 hq1 le_rfl
  have hcount : ∀ s, #T ≤ s → (#(𝒞.filter fun C => C.card = s) : ℝ) ≤ A * lam ^ s := by
    intro s hs
    have hfilt : #(𝒞.filter fun C => C.card = s) = #(univ.filter fun C : Finset (Q ⊕ κ) =>
        C.card = s ∧ (clusterGraph HX G).IsClusterCover R C) := by
      congr 1
      ext C
      simp only [h𝒞, mem_filter, mem_univ, true_and]
      tauto
    rw [hfilt]
    refine (SimpleGraph.card_clusterCover_le (clusterGraph HX G) hΔG R hR s).trans_eq ?_
    rw [hRc, hAdef, ← hlamdef, pow_sub₀ _ hlam0.ne' hs]
    field_simp
  have hd : ∀ C ∈ 𝒞, #T ≤ C.card := by
    intro C hC
    rw [← hRc]
    exact card_le_card (mem_filter.1 hC).2.1
  calc ∑ Φ with Good HX G M Φ T, w Φ ≤ ∑ Φ with ¬ 𝓑.Avoiding Φ, w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun _ _ _ => h.nonneg _
        rw [mem_filter] at hΦ ⊢
        exact ⟨hΦ.1, hsub Φ hΦ.2⟩
    _ ≤ 𝓑.enumerator p := BadFamily.prob_not_avoiding_le h 𝓑
    _ ≤ ∑ P ∈ 𝒞, BadFamily.enumerator ((sel P).powersetCard ((#P + M - 1) / M)) p :=
        BadFamily.enumerator_biUnion_le 𝒞 _ h.rate_nonneg
    _ ≤ A * (lam * (2 * q)) ^ #T / (1 - lam * (2 * q)) :=
        BadFamily.sum_cluster_le_geom 𝒞 (by positivity) (by rw [hAdef]; positivity) hlam0.le
          (hlamq ▸ hr) hf hcount hd
    _ = Real.exp ((#T : ℝ) - 1) * (2 * q) ^ #T / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) := by
        have hnum : A * (lam * (2 * q)) ^ #T = Real.exp ((#T : ℝ) - 1) * (2 * q) ^ #T := by
          rw [hAdef, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hlam0.ne')]
        rw [hnum, hlamq]

end Probability

/-! ### The residual is local stochastic -/

section Main

variable [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K Δ : ℕ}

variable (HX G) in
/-- No connected set of at least `t` vertices of the cluster graph contains a fraction `1/M` of
the faults `Φ`. -/
def NoFrac (M t : ℕ) (Φ : Finset (Q ⊕ κ)) : Prop :=
  ∀ C : Finset (Q ⊕ κ), t ≤ #C → (clusterGraph HX G).IsConnectedFinset C → M * #(C ∩ Φ) < #C

noncomputable instance (M t : ℕ) : DecidablePred (NoFrac HX G M t) := Classical.decPred _

/-- **Large clusters with a fraction `1/M` of faults are rare.** Under local stochastic noise of
rate `q₀^M` in a cluster graph of degree at most `Δ_G ≥ 1`, with `2 e Δ_G q₀ < 1`, the event
`NoFrac M t` fails with probability at most
`(|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`. -/
theorem prob_not_noFrac_le [DecidableRel (clusterGraph HX G).Adj] {M t ΔG : ℕ} (hM : 1 ≤ M)
    (hΔG : ∀ v, ((clusterGraph HX G).neighborFinset v).card ≤ ΔG) (hΔG1 : 1 ≤ ΔG) (ht1 : 1 ≤ t)
    {w : Finset (Q ⊕ κ) → ℝ} {q₀ : ℝ} (h : IsLocalStochastic w fun _ => q₀ ^ M)
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hr₀ : 2 * Real.exp 1 * (ΔG : ℝ) * q₀ < 1) :
    ∑ Φ with ¬ NoFrac HX G M t Φ, w Φ ≤
      (Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
        (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀) := by
  classical
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => h.nonneg _)
    (SimpleGraph.prob_exists_fracFaulty_connected_le (clusterGraph HX G) hM hΔG hΔG1 ht1 h
      (pow_nonneg hq₀0 _) hq₀0 hq₀1 le_rfl hr₀)
  intro Φ hΦ
  simp only [mem_filter, mem_univ, true_and, NoFrac, not_forall, not_lt] at hΦ ⊢
  obtain ⟨C, h1, h2, h3⟩ := hΦ
  exact ⟨C, h1, h2, h3⟩

theorem one_le_fraction (K Δ : ℕ) : 1 ≤ (1 + 2 * K) * (1 + Δ) :=
  Nat.mul_pos (by omega) (by omega)

variable (HX G K) in
/-- **Failure of the decoder** on the faults `Φ`: some stopped run from their noisy syndrome
leaves a residual farther than `20 K |D|` from `S`. -/
def Fails (S : Submodule F2 (Q → F2)) (Φ : Finset (Q ⊕ κ)) : Prop :=
  ∃ s, ReflTransGen (Step HX G K) (HX *ᵥ errQ Φ + errC Φ, 0) s ∧ Terminal HX G K s ∧
    ∀ y ∈ S, 20 * K * hammingNorm (errC Φ) < hammingNorm (errQ Φ + s.2 + y)

noncomputable instance (S : Submodule F2 (Q → F2)) : DecidablePred (Fails HX G K S) :=
  Classical.decPred _

/-- **Single-shot decoding of random errors** (Fawzi–Grospellier–Leverrier, Section 5, with the
residual bounded in weight). Faults `Φ` (qubit errors and syndrome errors) follow a local
stochastic distribution `w` of rate `p ≤ q^M`, `M = (1 + 2 K)(1 + Δ)`, where `Δ` bounds the
column weights and `Δ_G ≥ 1` the degrees of the cluster graph, with `2 e Δ_G q < 1`. Let
`1 ≤ t` and `(1 + 2 K (Δ + 1)) t ≤ W`. Then the probability that the decoder fails, i.e. some
stopped run leaves a residual farther than `20 K |D|` from `S`, is at most
`(|V| / (e Δ_G)) (2 e Δ_G q)^t / (1 - 2 e Δ_G q)`. -/
theorem prob_fails_le [Finite ι] {S : Submodule F2 (Q → F2)} {W t ΔG : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W) (ht1 : 1 ≤ t)
    [DecidableRel (clusterGraph HX G).Adj]
    (hΔG : ∀ v, ((clusterGraph HX G).neighborFinset v).card ≤ ΔG) (hΔG1 : 1 ≤ ΔG)
    {w : Finset (Q ⊕ κ) → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ ((1 + 2 * K) * (1 + Δ)))
    (hr : 2 * Real.exp 1 * (ΔG : ℝ) * q < 1) :
    ∑ Φ with Fails HX G K S Φ, w Φ ≤
      (Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
        (2 * Real.exp 1 * (ΔG : ℝ) * q) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) := by
  classical
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => h.nonneg _)
    (prob_not_noFrac_le (one_le_fraction K Δ) hΔG hΔG1 ht1 (h.mono fun _ => hpq) hq0 hq1 hr)
  intro Φ hΦ
  simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
  obtain ⟨s, hrun, hterm, hfar⟩ := hΦ
  intro hno
  obtain ⟨y, hy, hle⟩ := decodes_of_noFracCluster hS0 hdist hkey hcol ht hno s hrun hterm
  exact absurd (hfar y hy) (not_lt.2 hle)

/-- **The residual of single-shot decoding is local stochastic** (Fawzi–Grospellier–Leverrier,
Theorem 13). Let `Δ` bound the column weights, `M = (1 + 2 K)(1 + Δ)`, `Δ_G ≥ 1` the degrees of
the cluster graph, `1 ≤ t` and `(1 + 2 K (Δ + 1)) t ≤ W`. Let the faults follow a local stochastic
distribution `w` with all rates at most `q₀^M` and syndrome-error rates at most `q^{20 K + 1}`,
where `2 e Δ_G q₀ < 1` and `2 e Δ_G q < 1`. Fix any choice `dec` of a stopped run for each fault
set. Then:

* the event `good` (no connected cluster of at least `t` vertices with a fraction `1/M` of
  faults) fails with probability at most `(|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`;
* there is a representative `rep` of the residual, equal to it up to `S`, such that for every
  nonempty set `T` of qubits, `P[good and T ⊆ supp rep] ≤ e^{|T| - 1} (2 q)^{|T|} /
  (1 - 2 e Δ_G q)`.

The second bound involves only the syndrome-error rate, so over many rounds the residual stays
local stochastic with a parameter of order `q`.

The paper conditions on the event; here the bound is on the joint probability. The good flips
are a hypothesis `Key` here, where the paper assumes expansion with `δ < 1/16`. -/
theorem exists_residual_localStochastic [Finite ι] [DecidableRel (clusterGraph HX G).Adj]
    {S : Submodule F2 (Q → F2)} {W t ΔG : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W) (ht1 : 1 ≤ t)
    (hΔG : ∀ v, ((clusterGraph HX G).neighborFinset v).card ≤ ΔG) (hΔG1 : 1 ≤ ΔG)
    {w : Finset (Q ⊕ κ) → ℝ} {p : Q ⊕ κ → ℝ} (h : IsLocalStochastic w p) {q₀ q : ℝ}
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hp₀ : ∀ l, p l ≤ q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hr₀ : 2 * Real.exp 1 * (ΔG : ℝ) * q₀ < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : ∀ k, p (.inr k) ≤ q ^ (20 * K + 1))
    (hr : 2 * Real.exp 1 * (ΔG : ℝ) * q < 1)
    (dec : Finset (Q ⊕ κ) → (κ → F2) × (Q → F2))
    (hdec : ∀ Φ, ReflTransGen (Step HX G K) (HX *ᵥ errQ Φ + errC Φ, 0) (dec Φ) ∧
      Terminal HX G K (dec Φ)) :
    (∑ Φ with ¬ NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t Φ, w Φ ≤
      (Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
        (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)) ∧
    ∃ rep : Finset (Q ⊕ κ) → Q → F2, (∀ Φ, rep Φ + (errQ Φ + (dec Φ).2) ∈ S) ∧
      ∀ T : Finset Q, T.Nonempty →
        ∑ Φ with NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t Φ ∧ ∀ x ∈ T, rep Φ x ≠ 0, w Φ ≤
          Real.exp ((#T : ℝ) - 1) * (2 * q) ^ #T / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) := by
  classical
  refine ⟨prob_not_noFrac_le (one_le_fraction K Δ) hΔG hΔG1 ht1 (h.mono hp₀) hq₀0 hq₀1 hr₀, ?_⟩
  have hW : ∀ Φ, NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t Φ → ∃ y ∈ S, ∀ T : Finset Q,
      (∀ x ∈ T, (errQ Φ + (dec Φ).2 + y) x ≠ 0) → Good HX G (20 * K + 1) Φ T :=
    fun Φ hΦ => witnessed_of_noFracCluster hS0 hdist hkey hcol ht (fun C h1 h2 => hΦ C h1 h2)
      (dec Φ) (hdec Φ).1 (hdec Φ).2
  choose! y hyS hyW using hW
  set y' : Finset (Q ⊕ κ) → Q → F2 :=
    fun Φ => if NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t Φ then y Φ else 0
  refine ⟨fun Φ => errQ Φ + (dec Φ).2 + y' Φ, fun Φ => ?_, fun T hT => ?_⟩
  · have : errQ Φ + (dec Φ).2 + y' Φ + (errQ Φ + (dec Φ).2) = y' Φ := by
      rw [add_comm (errQ Φ + (dec Φ).2) (y' Φ), add_assoc, F2.vec_add_self, add_zero]
    rw [this]
    by_cases hΦ : NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t Φ
    · simpa [y', hΦ] using hyS Φ hΦ
    · simp [y', hΦ]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun _ _ _ => h.nonneg _)
    (prob_good_le hΔG hΔG1 (by omega) h hq0 hq1 hpq hr T hT)
  simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
  obtain ⟨hΦ, hT'⟩ := hΦ
  exact hyW Φ hΦ T fun x hx => by simpa [y', hΦ] using hT' x hx

end Main

end SingleShotPerc
