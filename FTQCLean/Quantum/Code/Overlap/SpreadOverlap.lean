/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Locality.CommutingChecks
import FTQCLean.Quantum.Code.Distance
import FTQCLean.Quantum.Register.CommonSupport
import QICLean.Analysis.Isometry.UnitaryMulVecInner

/-!
# Preparation by unitaries of bounded operator spread

Conjugate the input basis tests through the preparing unitary. A single test
meets few checks by forward spread. Each of those checks meets few input
tests by backward spread. This controls the conflict neighborhoods needed
for the rank bound on commuting-projector codes. No Clifford assumption is
made on the preparing unitary.
-/

open Finset Matrix Module

namespace QCode

variable {ι X κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

/-- Input sites where the measured word differs from a reference. -/
def failures (x y : ι → X) : Finset ι := univ.filter fun i => x i ≠ y i

/-- Projection onto register words agreeing with the specified word on a region. -/
def basisProjector (x : ι → X) (S : Finset ι) : Matrix (ι → X) (ι → X) ℂ :=
  diagonal fun y => if ∀ i ∈ S, y i = x i then 1 else 0

omit [Fintype X] in
theorem basisProjector_supported (x : ι → X) (S : Finset ι) :
    (basisProjector x S).IsSupportedOn S := by
  constructor
  · rintro y z ⟨i, _, hi⟩
    have hyz : y ≠ z := fun h => hi (congrFun h i)
    simp [basisProjector, hyz]
  · intro y z y' z' hy hz hout hout'
    have he : y = z ↔ y' = z' := by
      constructor
      · rintro rfl
        exact funext fun i => if hi : i ∈ S then (hy i hi).symm.trans (hz i hi) else hout' i hi
      · rintro rfl
        exact funext fun i => if hi : i ∈ S then (hy i hi).trans (hz i hi).symm else hout i hi
    have hus : (∀ i ∈ S, y i = x i) ↔ ∀ i ∈ S, y' i = x i :=
      ⟨fun h i hi => (hy i hi).symm.trans (h i hi), fun h i hi => (hy i hi).trans (h i hi)⟩
    simp only [basisProjector, diagonal_apply, he, hus]

private theorem rank_basisProjector_le (x : ι → X) (S : Finset ι) :
    (basisProjector x S).rank ≤ Fintype.card X ^ Sᶜ.card := by
  classical
  let Y := {y : ι → X // (if ∀ i ∈ S, y i = x i then (1 : ℂ) else 0) ≠ 0}
  let r (y : Y) (i : ↥(Sᶜ)) := y.val i
  have fix (y : Y) : ∀ i ∈ S, y.val i = x i := by simpa using y.property
  have hr : Function.Injective r := by
    intro y z h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · exact (fix y i hi).trans (fix z i hi).symm
    · exact congrFun h ⟨i, mem_compl.2 hi⟩
  rw [basisProjector, rank_diagonal]
  simpa only [Fintype.card_fun, Fintype.card_coe] using Fintype.card_le_of_injective r hr

variable {U : Matrix (ι → X) (ι → X) ℂ}

/-- Tests of the input word `x` transported to the output register by `U`. -/
noncomputable def inputTests (hU : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X) :
    JointTests ι (ι → X) where
  joint S := U * basisProjector x S * Uᴴ
  empty := by
    rw [show basisProjector x ∅ = 1 by simp [basisProjector], Matrix.mul_one]
    exact Unitary.mul_star_self_of_mem hU
  union S T := by
    have hu : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
    have he : basisProjector x S * basisProjector x T = basisProjector x (S ∪ T) := by
      rw [basisProjector, basisProjector, basisProjector, diagonal_mul_diagonal]
      congr 1
      funext y
      simp only [Finset.forall_mem_union]
      split_ifs <;> simp <;> tauto
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc _ U, Matrix.mul_assoc _ Uᴴ U,
      hu, Matrix.mul_one, Matrix.mul_assoc U, he]
  hermitian S := by
    have he : (basisProjector x S)ᴴ = basisProjector x S := by
      rw [basisProjector, diagonal_conjTranspose]
      congr 1
      funext y
      by_cases h : ∀ i ∈ S, y i = x i <;> simp [h]
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, he,
      Matrix.mul_assoc]

private theorem rank_inputTests_le (hU : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X)
    {b : ℕ} (hb : Fintype.card X ≤ 2 ^ b) (S : Finset ι) :
    ((inputTests hU x).joint S).rank ≤ 2 ^ (b * Sᶜ.card) := by
  rw [pow_mul]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
    ((rank_basisProjector_le x S).trans (Nat.pow_le_pow_left hb _)))

/-- Joint input tests accept exactly the input-basis outcomes that agree
with the prescribed word on the tested coordinates. -/
theorem inputTests_mass (hU : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X)
    (v : (ι → X) → ℂ) (I : Finset ι) :
    (inputTests hU x).mass v I =
      ∑ y, if ∀ i ∈ I, y i = x i then ‖(Uᴴ *ᵥ v) y‖ ^ 2 else 0 := by
  let w := basisProjector x I *ᵥ (Uᴴ *ᵥ v)
  have he : ‖WithLp.toLp 2 (U *ᵥ w)‖ = ‖WithLp.toLp 2 w‖ :=
    Matrix.norm_eq_of_mulVec_eq hU rfl
  change ‖WithLp.toLp 2 ((U * basisProjector x I * Uᴴ) *ᵥ v)‖ ^ 2 = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, he, EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun y _ => ?_
  simp only [w, basisProjector, mulVec_diagonal]
  split <;> simp

/-- A prepared basis word passes every transported input test. -/
theorem inputTests_apply (hU : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X) :
    (inputTests hU x).joint univ *ᵥ U.col x = U.col x := by
  have hu : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  change (U * basisProjector x univ * Uᴴ) *ᵥ _ = _
  rw [← mulVec_single_one, mulVec_mulVec, Matrix.mul_assoc _ Uᴴ U, hu, Matrix.mul_one,
    ← mulVec_mulVec, basisProjector, diagonal_mulVec_single]
  simp

/-- The normalized output on a computational basis input. -/
noncomputable abbrev prepared (U : Matrix (ι → X) (ι → X) ℂ) (x : ι → X) :
    EuclideanSpace ℂ (ι → X) := WithLp.toLp 2 (U.col x)

theorem norm_prepared (hU : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X) :
    ‖prepared U x‖ = 1 := by
  let v : EuclideanSpace ℂ (ι → X) := PiLp.single 2 x 1
  have he : ‖prepared U x‖ = ‖v‖ := by
    apply Matrix.norm_eq_of_mulVec_eq hU
    exact (mulVec_single_one U x).symm
  rw [he]
  simp [v, PiLp.norm_single]

/-- A test on the input commutes with all output observables whose
backward support is disjoint from its support. -/
theorem commute_conjugate (hU : U ∈ unitaryGroup (ι → X) ℂ)
    {A E : Matrix (ι → X) (ι → X) ℂ} (hc : Commute (Uᴴ * A * U) E) :
    Commute A (U * E * Uᴴ) := by
  have hu : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  change A * (U * E * Uᴴ) = U * E * Uᴴ * A
  calc
    _ = U * (Uᴴ * A * U * E) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hu, Matrix.one_mul]
    _ = U * (E * (Uᴴ * A * U)) * Uᴴ := by rw [hc.eq]
    _ = _ := by simp only [Matrix.mul_assoc, hu, Matrix.mul_one]

private theorem commute_inputTests (hU : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X)
    (A : Matrix (ι → X) (ι → X) ℂ) (i : ι) (hi : i ∉ (Uᴴ * A * U).opSupport) :
    Commute A ((inputTests hU x).joint {i}) :=
  commute_conjugate hU ((isSupportedOn_opSupport (Uᴴ * A * U)).commute_of_disjoint
    (basisProjector_supported x {i}) (by simpa))

/-- A preparation spreads any operator by at most `s` sites per site forward
and by at most `t` sites per site backward. -/
structure Spread (U : Matrix (ι → X) (ι → X) ℂ) (s t : ℕ) : Prop where
  unitary : U ∈ unitaryGroup (ι → X) ℂ
  forward : ∀ E, (U * E * Uᴴ).opWeight ≤ s * E.opWeight
  backward : ∀ E, (Uᴴ * E * U).opWeight ≤ t * E.opWeight

/-- Locality bounds multiply in temporal order, and in reverse order on adjoints. -/
theorem Spread.mul {V : Matrix (ι → X) (ι → X) ℂ} {s t u v : ℕ}
    (h : Spread U s t) (g : Spread V u v) : Spread (U * V) (s * u) (v * t) where
  unitary := mul_mem h.unitary g.unitary
  forward E := by
    have he := (h.forward (V * E * Vᴴ)).trans (Nat.mul_le_mul_left _ (g.forward E))
    simpa only [conjTranspose_mul, Matrix.mul_assoc, Nat.mul_assoc] using he
  backward E := by
    have he := (g.backward (Uᴴ * E * U)).trans (Nat.mul_le_mul_left _ (h.backward E))
    simpa only [conjTranspose_mul, Matrix.mul_assoc, Nat.mul_assoc] using he

/-- The identity has unit spread in both directions. -/
theorem Spread.one : Spread (1 : Matrix (ι → X) (ι → X) ℂ) 1 1 :=
  ⟨one_mem _, fun E => by simp, fun E => by simp⟩

/-- A transported singleton test has weight at most the forward spread. -/
theorem Spread.inputTest_weight {s t : ℕ} (h : Spread U s t) (x : ι → X) (i : ι) :
    ((inputTests h.unitary x).joint {i}).opWeight ≤ s :=
  (h.forward (basisProjector x {i})).trans (by
    simpa using Nat.mul_le_mul_left s (basisProjector_supported x {i}).opWeight_le)

variable [Fintype κ] {s t w δ : ℕ} {C : κ → Matrix (ι → X) (ι → X) ℂ}

/-- Passing from a bipartite conflict graph to closed neighborhoods
on one part. The same estimate applies with the two parts exchanged. -/
theorem exists_conflict_neighborhoods {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) [DecidableRel R] {a b : ℕ}
    (hf : ∀ i, #{j | ¬ R i j} ≤ a) (hb' : ∀ j, #{i | ¬ R i j} ≤ b) :
    ∃ N : α → Finset α, (∀ i, i ∈ N i) ∧ (∀ i, (N i).card ≤ 1 + a * (b - 1)) ∧
      ∀ i j, j ∉ N i → ∀ k, R i k ∨ R j k := by
  classical
  let F (i : α) := univ.filter fun j => ¬ R i j
  let B (j : β) := univ.filter fun i => ¬ R i j
  have hb (i : α) (k : β) (hk : k ∈ F i) : i ∈ B k :=
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 hk).2⟩
  refine ⟨fun i => insert i ((F i).biUnion fun a => (B a).erase i),
    fun i => mem_insert_self _ _, ?_, ?_⟩
  · intro i
    refine (card_insert_le _ _).trans ?_
    rw [Nat.add_comm 1]
    refine Nat.add_le_add_right (card_biUnion_le.trans ?_) _
    calc
      _ ≤ ∑ _a ∈ F i, (b - 1) := sum_le_sum fun a ha => by
        rw [card_erase_of_mem (hb i a ha)]
        exact Nat.sub_le_sub_right (hb' a) _
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (hf i)
  · intro i j hij a
    by_contra! hn
    exact hij (mem_insert_of_mem (mem_biUnion.2 ⟨a, mem_filter.2 ⟨mem_univ _, hn.1⟩,
      mem_erase.2 ⟨fun he => hij (mem_insert.2 (Or.inl he)),
        hb j a (mem_filter.2 ⟨mem_univ _, hn.2⟩)⟩⟩))

open scoped Classical in
/-- One input test conflicts with at most `sδ` checks by forward spread,
and one check conflicts with at most `t` inputs per site of its support. -/
theorem Spread.conflicts (h : Spread U s t) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a))
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) :
    (∀ i, #{a | ¬ ∀ x, Commute (C a) ((inputTests h.unitary x).joint {i})} ≤ s * δ) ∧
      ∀ a, #{i | ¬ ∀ x, Commute (C a) ((inputTests h.unitary x).joint {i})} ≤ t * (A a).card := by
  classical
  let E (i : ι) (x : ι → X) := (inputTests h.unitary x).joint {i}
  let F (i : ι) := univ.filter fun a => ¬ ∀ x, Commute (C a) (E i x)
  let L : Matrix (ι → X) (ι → X) ℂ →ₗ[ℂ] Matrix (ι → X) (ι → X) ℂ :=
    { toFun := fun E => U * E * Uᴴ
      map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c E => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  let B (a : κ) := (Uᴴ * C a * U).opSupport
  have hF (i : ι) : (F i).card ≤ s * δ := by
    let J (q : ι) := univ.filter fun a => q ∈ A a
    obtain ⟨T, ht, ht'⟩ := Matrix.exists_support_image_of_opWeight_le L h.forward {i}
    rw [card_singleton, mul_one] at ht
    have hsub : F i ⊆ T.biUnion J := by
      intro a ha
      by_contra h'
      apply (mem_filter.1 ha).2
      intro x
      apply (hs a).commute_of_disjoint (ht' _ (basisProjector_supported x {i}))
      exact disjoint_left.2 fun q hq hq' =>
        h' (mem_biUnion.2 ⟨q, hq', mem_filter.2 ⟨mem_univ _, hq⟩⟩)
    refine ((card_le_card hsub).trans card_biUnion_le).trans ?_
    calc
      _ ≤ ∑ _q ∈ T, δ := sum_le_sum fun q _ => hδ q
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right δ ht
  have hB (a : κ) : (B a).card ≤ t * (A a).card :=
    (h.backward (C a)).trans (Nat.mul_le_mul_left _ (hs a).opWeight_le)
  refine ⟨hF, fun a => le_trans (card_le_card ?_) (hB a)⟩
  intro i hi
  exact by_contra fun hn => (mem_filter.1 hi).2 (fun x => commute_inputTests h.unitary x (C a) i hn)

/-- Pulling a whole operator algebra back through the preparation requires
at most `t` input sites per output site. The same set works for every
observable of the given output region. -/
theorem Spread.backward_support (h : Spread U s t) (S : Finset ι) :
    ∃ T : Finset ι, T.card ≤ t * S.card ∧
      ∀ E : Matrix (ι → X) (ι → X) ℂ, E.IsSupportedOn S → (Uᴴ * E * U).IsSupportedOn T := by
  let L : Matrix (ι → X) (ι → X) ℂ →ₗ[ℂ] Matrix (ι → X) (ι → X) ℂ :=
    { toFun := fun E => Uᴴ * E * U
      map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c E => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  exact Matrix.exists_support_image_of_opWeight_le L h.backward S

/-- The inputs that can disturb a check are confined to the backward cone
of the checked sites. The bound charges neither extra checks on the same
sites nor unused workspace. The conflict graph works for all input words. -/
theorem Spread.exists_active (h : Spread U s t) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) :
    let R (i a) := ∀ x, Commute (C a) ((inputTests h.unitary x).joint {i})
    ∃ (V : Finset ι) (N : ι → Finset ι), V.card ≤ t * (univ.biUnion A).card ∧
      (∀ i, i ∉ V → ∀ a, R i a) ∧ (∀ i, i ∈ N i) ∧
      (∀ i, (N i).card ≤ 1 + s * δ * (t * w - 1)) ∧
      ∀ i j, j ∉ N i → ∀ a, R i a ∨ R j a := by
  classical
  intro R
  obtain ⟨hf, hb'⟩ := h.conflicts A hs hδ
  have hb (a) := (hb' a).trans (Nat.mul_le_mul_left t (hw a))
  obtain ⟨N, hi, hn, hsep⟩ := exists_conflict_neighborhoods R hf hb
  obtain ⟨V, hv, hv'⟩ := h.backward_support (univ.biUnion A)
  refine ⟨V, N, hv, ?_, hi, hn, hsep⟩
  intro i hi' a x
  have ha := (hs a).mono (show A a ⊆ univ.biUnion A from
    fun _ ha => mem_biUnion.2 ⟨a, mem_univ _, ha⟩)
  exact commute_inputTests h.unitary x (C a) i fun him =>
    hi' (opSupport_subset_iff.2 (hv' (C a) ha) him)

/-- **Reverse local dependence.** Measuring commuting tests of bounded
weight and degree on a prepared state gives small dependency neighborhoods.
Their sizes use the same bipartite conflicts in the opposite direction. -/
theorem Spread.localAvoidance [DecidableEq κ] (h : Spread U s t) (x : ι → X)
    (P : JointTests κ (ι → X)) (A : κ → Finset ι)
    (hs : ∀ a, (P.joint {a}).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) :
    ∃ N : κ → Finset κ, (∀ i, i ∈ N i) ∧ (∀ i, (N i).card ≤ 1 + t * w * (s * δ - 1)) ∧
      ∃ p : κ → ℝ, Finset.LocalAvoidance (P.mass (U.col x)) N p := by
  classical
  let E := inputTests h.unitary x
  obtain ⟨hf, hb'⟩ := h.conflicts A (C := fun a => P.joint {a}) hs hδ
  have hb (a) := (hb' a).trans (Nat.mul_le_mul_left t (hw a))
  obtain ⟨N, hi, hn, hsep⟩ := exists_conflict_neighborhoods
    (fun a i => ∀ z, Commute (P.joint {a}) ((inputTests h.unitary z).joint {i})) hb hf
  have hr : finrank ℂ (LinearMap.range (E.joint univ).mulVecLin) ≤ 1 := by
    rw [finrank_range_mulVecLin]
    apply (rank_mul_le_left _ _).trans
    apply (rank_mul_le_right _ _).trans
    exact (rank_basisProjector_le x univ).trans (by simp)
  obtain ⟨p, hp⟩ := E.checkedBy.localAvoidance (P := P) (N := N)
    (fun i => mem_detectable_of_finrank_le_one hr _) (fun a b hab i =>
      (hsep a b hab i).imp (fun e => (e x).symm) (fun e => (e x).symm))
  exact ⟨N, hi, hn, p, hp _ ⟨U.col x, inputTests_apply h.unitary x⟩⟩

/-- **Geometric entanglement from the code dimension.** A commuting-projector
code with check weight `w` and degree `δ` has exponentially small overlap with
any basis input evolved by a unitary of forward spread `s` and backward spread
`t`, provided the distance exceeds `s`. A site may have dimension up to `2^b`.
For qubits set `b = 1`. The exponent is independent of the number of checks. -/
theorem CheckedBy.finrank_mul_prepared_pow_le {Q : QCode (ι → X)} (hQ : Q.CheckedBy C)
    (A : κ → Finset ι) (hs : ∀ a, (C a).IsSupportedOn (A a))
    (hw : ∀ a, (A a).card ≤ w) (hδ : ∀ i, #{a | i ∈ A a} ≤ δ)
    (h : Spread U s t) (hd : QCode.DistGE (X := fun _ => X) Q (s + 1))
    {b : ℕ} (hb : 0 < b) (hX : Fintype.card X ≤ 2 ^ b) (x : ι → X) :
    let D := 1 + s * δ * (t * w - 1)
    (finrank ℂ Q : ℝ) * (‖toEuclideanLin Q.projMatrix (prepared U x)‖ ^ 2) ^
      (4 * D * D * b) ≤ 1 := by
  obtain ⟨_, N, _, _, hi, hn, hsep⟩ := h.exists_active A hs hw hδ
  have hdet (i : ι) : (inputTests h.unitary x).joint {i} ∈ Q.detectable := by
    apply (distGE_iff_opWeight.1 hd) _
    exact Nat.lt_succ_of_le (h.inputTest_weight x i)
  have hmain := hQ.finrank_mul_projector_pow_le hdet
    (fun i j hij a => (hsep i j hij a).imp (· x) (· x)) (by omega) hn hi hb
    (rank_inputTests_le h.unitary x hX) (prepared U x) (inputTests_apply h.unitary x)
  simpa only [norm_prepared h.unitary, one_pow] using hmain

end QCode
