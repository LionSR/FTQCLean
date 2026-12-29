/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.RandomRobustPuncture
import FTQCLean.ForMathlib.Probability.IndependentSampling
import FTQCLean.Quantum.Code.LogicalTests
import FTQCLean.Quantum.Code.SpreadOverlap
import FTQCLean.Quantum.Code.Workspace

/-!
# Overlap of a shallow preparation with a logical subsystem

Sample compatible input tests and always test every input that commutes
with every output check. A word far from the input is accepted rarely.
The span of the remaining words is small, with dimension bounded by a
Hamming volume on the active input sites alone.

After compression to the code this average still commutes with all
protected logical actions. Thus a low-dimensional exceptional span,
smaller than the logical dimension, costs nothing in the upper bound.
The result applies to systems with arbitrary unconstrained workspace.
-/

open Finset Matrix

namespace QCode

variable {ι X κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {U : Matrix (ι → X) (ι → X) ℂ}

private def exceptions (A : Finset ι) (x : ι → X) (b : ℕ) : Finset (ι → X) :=
  univ.filter fun y => (∀ i ∈ Aᶜ, y i = x i) ∧
    hammingDist (fun i : ↥A => x i) (fun i : ↥A => y i) ≤ b

private theorem card_exceptions_le (A : Finset ι) (x : ι → X) (b : ℕ) :
    (exceptions A x b).card ≤ hammingBallCard (Fintype.card X) A.card b := by
  let f (y : ι → X) (i : ↥A) := y i
  have hinj : Set.InjOn f (exceptions A x b) := by
    intro y hy z hz he
    funext i
    by_cases hi : i ∈ A
    · exact congrFun he ⟨i, hi⟩
    · exact ((mem_filter.1 hy).2.1 i (mem_compl.2 hi)).trans
        ((mem_filter.1 hz).2.1 i (mem_compl.2 hi)).symm
  have hl := card_le_card_of_injOn (t := univ.filter fun u => hammingDist (f x) u ≤ b)
    f (fun _ hy => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2.2⟩) hinj
  rwa [card_hammingDist_le, Fintype.card_coe] at hl

private theorem weighted_input_bound (hU : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X)
    (A : Finset ι) (w : Finset ι → ℝ) (r b : ℕ)
    (hw : ∀ T ⊆ A, b < A.card - T.card → 2 ^ r * (∑ I ∈ T.powerset, w I) ≤ 1)
    (v : (ι → X) → ℂ) (hv : ∀ y ∈ exceptions A x b, (Uᴴ *ᵥ v) y = 0) :
    2 ^ r * (∑ I ∈ A.powerset, w I * (inputTests hU x).mass v (I ∪ Aᶜ)) ≤
      ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [← (inputTests hU x).mass_empty v]
  simp_rw [inputTests_mass, Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : y ∈ exceptions A x b
  · simp [hv y hy]
  by_cases ho : ∀ i ∈ Aᶜ, y i = x i
  · let T := A.filter fun i => y i = x i
    have ht : T ⊆ A := filter_subset _ _
    have hm : b < hammingDist (fun i : ↥A => x i) (fun i : ↥A => y i) :=
      lt_of_not_ge fun h => hy (mem_filter.2 ⟨mem_univ _, ho, h⟩)
    have hc : b < A.card - T.card := by
      rw [← card_sdiff_of_subset ht]
      refine hm.trans_le (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
      exact fun i hi => mem_sdiff.2 ⟨i.property, fun he =>
        (mem_filter.1 hi).2 (mem_filter.1 he).2.symm⟩
    have he : (A.powerset.filter fun I => ∀ i ∈ I ∪ Aᶜ, y i = x i) = T.powerset := by
      ext I
      rw [mem_filter, mem_powerset, mem_powerset, forall_mem_union]
      exact ⟨fun h i hi => mem_filter.2 ⟨h.1 hi, h.2.1 i hi⟩, fun h =>
        ⟨h.trans ht, (fun i hi => (mem_filter.1 (h hi)).2), ho⟩⟩
    have hh := mul_le_of_le_one_left (sq_nonneg ‖(Uᴴ *ᵥ v) y‖) (hw T ht hc)
    rw [← he, mul_assoc, sum_mul, Finset.mul_sum, sum_filter] at hh
    simpa only [notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte,
      mul_ite, mul_zero] using hh
  · have hn (I : Finset ι) : ¬ ∀ i ∈ I ∪ Aᶜ, y i = x i :=
      fun h => ho fun i hi => h i (mem_union_right I hi)
    simp only [hn, ↓reduceIte, mul_zero, sum_const_zero]
    simp

variable [Fintype κ] {s t w δ K r b : ℕ} {C : κ → Matrix (ι → X) (ι → X) ℂ}
    {Q : QCode (ι → X)} {L : Set (Matrix (ι → X) (ι → X) ℂ)}

/-- **Subsystem preparation converse.** A unitary of bounded operator
spread has squared overlap at most `2^(-r)` with a code protecting a logical
system of dimension `K`. A Hamming ball of radius `b ≥ 3Dr-1` on the active
inputs must have volume less than `K`. Single-site input tests need only
preserve the logical information after compression. The workspace may
have arbitrary size. -/
theorem CheckedBy.mul_prepared_le_of_logicalDimensionGE (hQ : Q.CheckedBy C)
    (hL : Q.LogicalDimensionGE L K) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) (h : Spread U s t)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    (hvol : hammingBallCard (Fintype.card X)
      (min (Fintype.card ι) (t * (univ.biUnion A).card)) b < K)
    (hr : 3 * (1 + s * δ * (t * w - 1)) * r ≤ b + 1) (x : ι → X) :
    2 ^ r * ‖toEuclideanLin Q.projMatrix (prepared U x)‖ ^ 2 ≤ 1 := by
  classical
  let P := inputTests h.unitary x
  let R (i j : ι) := ∀ a, Commute (C a) (P.joint {i}) ∨ Commute (C a) (P.joint {j})
  obtain ⟨V, N, hv, he, hiN, hn, hsep⟩ := h.exists_active x A hs hw hδ
  obtain ⟨u, hu⟩ := exists_compatible_sampling V R N (by omega) hiN hn
    (fun i j hij => ⟨hsep i j hij, fun a => (hsep i j hij a).symm⟩)
  let Y := exceptions V x b
  let T := Uᴴ.submatrix (fun y : ↥Y => y.val) id
  have ht : T.rank < K := by
    refine lt_of_le_of_lt (rank_le_card_height T) ?_
    rw [Fintype.card_coe]
    refine (card_exceptions_le V x b).trans_lt ?_
    exact (LinearCode.hammingBallCard_mono_length _ _
      (le_min (card_le_univ _) hv)).trans_lt hvol
  have hm : ∀ v ∈ Q, 2 ^ r * P.mass v univ ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
    refine hL.mass_le_of_average P V.powerset (fun I => I ∪ Vᶜ) u
      (fun I _ => hu.nonneg I) hu.total ?_ T ht (by positivity) ?_
    · intro I _ hw' B hb
      apply hQ.commute_compress_joint (P := P) (hL.commute B hb)
        (fun i => hd _ (h.inputTest_weight x i) B hb)
      intro i hi j hj hij a
      rcases mem_union.1 hi with hi | hi
      · rcases mem_union.1 hj with hj | hj
        · exact hu.pairwise I hw' hi hj hij a
        · exact Or.inr (he j (mem_compl.1 hj) a)
      · exact Or.inl (he i (mem_compl.1 hi) a)
    · intro v hv'
      exact weighted_input_bound h.unitary x V u r b
        (fun W hW hB => hu.miss (by omega) W hW r (hr.trans hB)) v
        (fun y hy => congrFun hv' ⟨y, hy⟩)
  have ho := P.mul_projector_le_of_mass_le (by positivity) hm (prepared U x)
    (inputTests_apply h.unitary x)
  simpa only [norm_prepared h.unitary, one_pow] using ho

variable {η : Type*} [Fintype η] [DecidableEq η]

/-- **Arbitrary discarded workspace.** Test the code on the data register
only after unitary preparation on the joint input. No dimension or entropy
penalty for the workspace appears. For `n` data sites, the ball is on at
most `t n` input sites, regardless of the number of auxiliary sites. -/
theorem CheckedBy.mul_prepared_dataOp_le (hQ : Q.CheckedBy C) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ)
    {W : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ} (h : Spread W s t)
    (hd : QCode.DistGE (X := fun _ => X) Q (s + 1))
    (hvol : hammingBallCard (Fintype.card X) (t * Fintype.card ι) b < Module.finrank ℂ Q)
    (hr : 3 * (1 + s * δ * (t * w - 1)) * r ≤ b + 1) (x : ι ⊕ η → X) :
    2 ^ r * ‖toEuclideanLin (dataOp η Q.projMatrix) (prepared W x)‖ ^ 2 ≤ 1 := by
  let A' (a : κ) : Finset (ι ⊕ η) := (A a).image Sum.inl
  have hw' (a : κ) : (A' a).card ≤ w := card_image_le.trans (hw a)
  have hδ' (i : ι ⊕ η) : #{a | i ∈ A' a} ≤ δ := by
    cases i with
    | inl i => simpa [A'] using hδ i
    | inr j => simp [A']
  have hcard : (univ.biUnion A').card ≤ Fintype.card ι := by
    have hs' : univ.biUnion A' ⊆ (univ : Finset ι).image Sum.inl := by
      intro i hi
      obtain ⟨a, _, ha⟩ := mem_biUnion.1 hi
      obtain ⟨j, _, rfl⟩ := mem_image.1 ha
      exact mem_image_of_mem _ (mem_univ j)
    exact (card_le_card hs').trans (card_image_le.trans_eq card_univ)
  rw [← projMatrix_withWorkspace]
  exact hQ.withWorkspace.mul_prepared_le_of_logicalDimensionGE
    Q.logicalDimensionGE_withWorkspace A' (fun a => (hs a).dataOp) hw' hδ' h
    hd.commute_withWorkspace ((LinearCode.hammingBallCard_mono_length _ _
      ((min_le_right _ _).trans (Nat.mul_le_mul_left _ hcard))).trans_lt hvol) hr x

end QCode
