/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.HammingFilter
import FTQCLean.Quantum.Code.Preparation.DiagonalConverse
import FTQCLean.Quantum.Code.Preparation.HammingOperator
import FTQCLean.Quantum.Code.Preparation.SubsystemOverlap

/-!
# A polynomial method for preparation lower bounds

Consider the backward support of the data and fix any values of the
remaining inputs. Hamming balls on the active inputs that are smaller
than the protected dimension cost nothing in a diagonal upper bound.
This follows from logical degeneracy, provided the degree times the
forward spread is smaller than the distance. Summing over the fixed
values removes any restriction on the inactive inputs.

This argument needs no presentation by local generators or commuting
checks. Both the input and the workspace may be coherent.
-/

open Finset Matrix Module

namespace QCode

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {Q : QCode (ι → X)} {L : Set (Matrix (ι → X) (ι → X) ℂ)} {K s t b N : ℕ}
    {U : Matrix (ι → X) (ι → X) ℂ} {A : Finset ι}

private theorem commute_pinned_filter {R : Finset ι} (h : Spread U s t) (x z : ι → X)
    (p : Polynomial ℝ) {B : Matrix (ι → X) (ι → X) ℂ}
    (hq : (Uᴴ * Q.projMatrix * U).IsSupportedOn R) (hb : (Uᴴ * B * U).IsSupportedOn R)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ((R \ A).card + p.natDegree) →
      Commute B (Q.projMatrix * E * Q.projMatrix)) :
    let f := fun y => if ∀ i ∈ Aᶜ, y i = z i then p.eval (hammingOn A x y : ℝ) else 0
    Commute B (Q.projMatrix * (U * diagonal (fun y => (f y : ℂ)) * Uᴴ) * Q.projMatrix) := by
  intro f
  let J := basisProjector z (Aᶜ \ R)
  let M := basisProjector z (R \ A)
  let H := diagonal (fun y => ((p.eval (hammingOn A x y : ℝ) : ℝ) : ℂ))
  have he : diagonal (fun y => (f y : ℂ)) = J * (M * H) := by
    unfold J M H basisProjector
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext y
    have hp : (∀ i ∈ Aᶜ, y i = z i) ↔
        (∀ i ∈ Aᶜ \ R, y i = z i) ∧ (∀ i ∈ R \ A, y i = z i) := by
      constructor
      · exact fun h => ⟨fun i hi => h i (mem_sdiff.mp hi).1,
          fun i hi => h i (mem_compl.mpr (mem_sdiff.mp hi).2)⟩
      · intro h i hi
        by_cases hr : i ∈ R
        · exact h.2 i (mem_sdiff.mpr ⟨hr, mem_compl.mp hi⟩)
        · exact h.1 i (mem_sdiff.mpr ⟨hi, hr⟩)
    simp only [f, hp, ite_and]
    split_ifs <;> simp
  have hj := basisProjector_supported z (Aᶜ \ R)
  have h₁ : Commute Q.projMatrix (U * J * Uᴴ) :=
    commute_conjugate h.unitary (hq.commute_of_disjoint hj disjoint_sdiff)
  have h₂ : Commute B (U * J * Uᴴ) :=
    commute_conjugate h.unitary (hb.commute_of_disjoint hj disjoint_sdiff)
  have h₃ : Commute B (Q.projMatrix * (U * (M * H) * Uᴴ) * Q.projMatrix) :=
    commute_compress_of_siteErrors hd
      (h.conjugate_mem_siteErrors (mul_mem_siteErrors
        ((basisProjector_supported z (R \ A)).mem_siteErrors le_rfl)
        (diagonal_hammingOn_eval_mem A x p)))
  have hu : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem h.unitary
  have hu' : U * (J * (M * H)) * Uᴴ = (U * J * Uᴴ) * (U * (M * H) * Uᴴ) := by
    rw [Matrix.mul_assoc (U * J) Uᴴ, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ,
      hu, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [he, hu', ← Matrix.mul_assoc Q.projMatrix, h₁.eq]
  simpa only [Matrix.mul_assoc] using h₂.mul_right h₃

/-- A polynomial in Hamming distance with nonpositive values outside
a small Hamming ball has nonpositive expectation on every codeword.
Test only the words that disagree on each omitted active site.
Pinning each such site costs one additional unit of degree. -/
theorem LogicalDimensionGE.sum_hamming_nonpos_on {R : Finset ι} (hL : Q.LogicalDimensionGE L K)
    (h : Spread U s t) (hq : (Uᴴ * Q.projMatrix * U).IsSupportedOn R)
    (ha : ∀ B ∈ L, (Uᴴ * B * U).IsSupportedOn R)
    (hvol : hammingBallCard (Fintype.card X) A.card b < K)
    (p : Polynomial ℝ)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ((R \ A).card + p.natDegree) → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    (hp : ∀ r : ℕ, b < r → r ≤ A.card → p.eval (r : ℝ) ≤ 0) (x : ι → X)
    (v : (ι → X) → ℂ) (hv : v ∈ Q) :
    ∑ y with ∀ i ∈ R \ A, x i ≠ y i, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * p.eval (hammingOn A x y : ℝ) ≤ 0 := by
  let e := Register.cut (fun _ : ι => X) A
  let Z := {i // i ∉ A} → X
  let word (z : Z) := e.symm ((e x).1, z)
  have hz (z : Z) : e (word z) = ((e x).1, z) := e.apply_symm_apply _
  let g (y : ι → X) := p.eval (hammingOn A x y : ℝ)
  have hsum (z : Z) :
      ∑ y, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * (if (e y).2 = z then g y else 0) ≤ 0 := by
    have hiff (y : ι → X) : (∀ i ∈ Aᶜ, y i = word z i) ↔ (e y).2 = z := by
      simp only [mem_compl, ← Register.cut_snd_eq_iff]
      change (e y).2 = (e (word z)).2 ↔ _
      rw [hz]
    have hh (y : ι → X) : hammingOn A (word z) y = hammingOn A x y := by
      change hammingDist (e (word z)).1 (e y).1 = hammingDist (e x).1 (e y).1
      rw [hz]
    have hc (B : Matrix (ι → X) (ι → X) ℂ) (hb : B ∈ L) :=
      commute_pinned_filter (A := A) h x (word z) p hq (ha B hb) (fun E he => hd E he B hb)
    simp only [hiff] at hc
    refine hL.sum_nonpos_of_exceptions U (fun y => if (e y).2 = z then g y else 0)
      hc (pinnedBall A (word z) b) ((card_pinnedBall_le _ _ _).trans_lt hvol) ?_ v hv
    intro y hy
    split
    · rename_i he
      refine hp _ (lt_of_not_ge fun hle => hy ?_) (hammingOn_le _ _ _)
      exact mem_filter.mpr ⟨mem_univ _, (hiff y).mpr he, (hh y).le.trans hle⟩
    · exact le_rfl
  let T := univ.filter fun z : Z => ∀ i ∈ R \ A, x i ≠ word z i
  have ht := sum_nonpos (s := T) fun z _ => hsum z
  rw [sum_comm] at ht
  have iff_mem (y : ι → X) : (e y).2 ∈ T ↔ ∀ i ∈ R \ A, x i ≠ y i := by
    have hh : ∀ i ∉ A, y i = word (e y).2 i := by
      rw [← Register.cut_snd_eq_iff]
      change (e y).2 = (e (word (e y).2)).2
      rw [hz]
    unfold T
    rw [mem_filter, and_iff_right (mem_univ _)]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [← hh i (mem_sdiff.mp hi).2]
  simp only [sum_ite_eq, iff_mem, mul_ite, mul_zero, ← sum_filter] at ht
  exact ht

/-- A polynomial in Hamming distance with nonpositive values outside
a small Hamming ball has nonpositive expectation on every codeword.
The active inputs need only support the backward images of the code
projector and protected actions. -/
theorem LogicalDimensionGE.sum_hamming_nonpos (hL : Q.LogicalDimensionGE L K)
    (h : Spread U s t) (hq : (Uᴴ * Q.projMatrix * U).IsSupportedOn A)
    (ha : ∀ B ∈ L, (Uᴴ * B * U).IsSupportedOn A)
    (hvol : hammingBallCard (Fintype.card X) A.card b < K)
    (p : Polynomial ℝ)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * p.natDegree → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    (hp : ∀ r : ℕ, b < r → r ≤ A.card → p.eval (r : ℝ) ≤ 0) (x : ι → X)
    (v : (ι → X) → ℂ) (hv : v ∈ Q) :
    ∑ y, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * p.eval (hammingOn A x y : ℝ) ≤ 0 := by
  simpa using hL.sum_hamming_nonpos_on h hq ha hvol p (by simpa using hd) hp x v hv

/-- Bound the overlap of any superposition on which the polynomial
test takes values at least `a`. The test must be nonnegative on the
integer interval and at most `c` beyond the exceptional Hamming ball. -/
theorem LogicalDimensionGE.mul_projector_hamming (hL : Q.LogicalDimensionGE L K)
    (h : Spread U s t) (hq : (Uᴴ * Q.projMatrix * U).IsSupportedOn A)
    (ha : ∀ B ∈ L, (Uᴴ * B * U).IsSupportedOn A)
    (hvol : hammingBallCard (Fintype.card X) A.card b < K)
    (p : Polynomial ℝ)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * p.natDegree → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    {a c : ℝ} (ha₀ : 0 ≤ a) (hc : 0 ≤ c)
    (hn : ∀ r : ℕ, r ≤ A.card → 0 ≤ p.eval (r : ℝ))
    (hp : ∀ r : ℕ, b < r → r ≤ A.card → p.eval (r : ℝ) ≤ c)
    (x : ι → X) (ψ : EuclideanSpace ℂ (ι → X))
    (hψ : ∀ y, ψ y ≠ 0 → a ≤ p.eval (hammingOn A x y : ℝ)) :
    a * ‖toEuclideanLin Q.projMatrix (toEuclideanLin U ψ)‖ ^ 2 ≤ c * ‖ψ‖ ^ 2 := by
  refine mul_projector_le_of_diagonal Q U (fun y => p.eval (hammingOn A x y : ℝ))
    (fun y => hn _ (hammingOn_le _ _ _)) ha₀ hc ?_ ψ hψ
  intro v hv
  have hh := hL.sum_hamming_nonpos h hq ha hvol (p - Polynomial.C c)
    (by rwa [Polynomial.natDegree_sub_C])
    (fun r hr hr' => by simpa using sub_nonpos.mpr (hp r hr hr')) x v hv
  have he : ‖WithLp.toLp 2 (Uᴴ *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ :=
    Matrix.norm_eq_of_mulVec_eq (show Uᴴ ∈ unitaryGroup (ι → X) ℂ from
      Unitary.star_mem h.unitary) rfl
  simp only [Polynomial.eval_sub, Polynomial.eval_C, mul_sub, sum_sub_distrib, ← sum_mul,
    sub_nonpos] at hh
  rw [← he, EuclideanSpace.norm_sq_eq, mul_comm c]
  exact hh

variable {r ℓ : ℕ} {a c : ℝ}

omit [Fintype X] [DecidableEq ι] in
theorem hammingOn_le_dist (A : Finset ι) (x y : ι → X) :
    hammingOn A x y ≤ hammingDist x y := by
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  exact fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩

/-- A polynomial filter bounds every superposition in an input Hamming
ball, with length charged only for the backward support of the protected
actions and code. -/
theorem LogicalDimensionGE.mul_projector_le_filter (hL : Q.LogicalDimensionGE L K)
    (h : Spread U s t) (hq : (Uᴴ * Q.projMatrix * U).IsSupportedOn A)
    (ha : ∀ B ∈ L, (Uᴴ * B * U).IsSupportedOn A)
    (hN : A.card ≤ N) (hvol : hammingBallCard (Fintype.card X) N b < K)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ℓ → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    (F : Polynomial.HammingFilter N b r ℓ a c) (x : ι → X)
    (ψ : EuclideanSpace ℂ (ι → X)) (hψ : ∀ y, ψ y ≠ 0 → hammingOn A x y ≤ r) :
    a * ‖toEuclideanLin Q.projMatrix (toEuclideanLin U ψ)‖ ^ 2 ≤ c * ‖ψ‖ ^ 2 :=
  hL.mul_projector_hamming h hq ha
    ((LinearCode.hammingBallCard_mono_length _ _ hN).trans_lt hvol) F.poly
    (fun E he => hd E (he.trans (Nat.mul_le_mul_left _ F.degree))) F.left_nonneg F.right_nonneg
    (fun i hi => F.nonneg i (hi.trans hN)) (fun i hi hi' => F.far i hi (hi'.trans hN)) x ψ
    (fun y hy => F.near _ (hψ y hy))

/-- Filter bound without workspace. Only the forward spread enters.
In particular, no assumption on the checks of the code is required. -/
theorem DistGE.mul_projector_le_filter (hd : Q.DistGE (s * ℓ + 1)) (h : Spread U s t)
    (hvol : hammingBallCard (Fintype.card X) (Fintype.card ι) b < finrank ℂ Q)
    (F : Polynomial.HammingFilter (Fintype.card ι) b r ℓ a c) (x : ι → X)
    (ψ : EuclideanSpace ℂ (ι → X)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ r) :
    a * ‖toEuclideanLin Q.projMatrix (toEuclideanLin U ψ)‖ ^ 2 ≤ c * ‖ψ‖ ^ 2 := by
  refine Q.logicalDimensionGE_self.mul_projector_le_filter h (isSupportedOn_univ _)
    (fun _ _ => isSupportedOn_univ _) card_univ.le hvol hd.commute_logical F x ψ
    (fun y hy => (hammingOn_le_dist _ _ _).trans (hψ y hy))

variable {η : Type*} [Fintype η] [DecidableEq η]
    {W : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ}

/-- Maximum number of input sites needed to support the backward
image of every data observable under a unitary of backward spread `t`. -/
def activeWidth (ι η : Type*) [Fintype ι] [Fintype η] (t : ℕ) : ℕ :=
  min (Fintype.card (ι ⊕ η)) (t * Fintype.card ι)

theorem card_le_activeWidth (ι η : Type*) [Fintype ι] [Fintype η] (ht : 0 < t) :
    Fintype.card ι ≤ activeWidth ι η t := by
  unfold activeWidth
  rw [Fintype.card_sum]
  exact le_min (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ ht)

/-- The backward support of the whole logical algebra on the data
can be chosen simultaneously. Its size is bounded both by total
input width and by backward spread times data width. -/
theorem Spread.data_support (h : Spread W s t) (Q : QCode (ι → X))
    (L : Set (Matrix (ι → X) (ι → X) ℂ)) :
    ∃ V : Finset (ι ⊕ η),
      V.card ≤ activeWidth ι η t ∧
      (Wᴴ * (Q.withWorkspace η).projMatrix * W).IsSupportedOn V ∧
      ∀ B ∈ dataOp η '' L, (Wᴴ * B * W).IsSupportedOn V := by
  let S : Finset (ι ⊕ η) := univ.image Sum.inl
  obtain ⟨V, hv, hs⟩ := h.backward_support S
  have he (B : Matrix (ι → X) (ι → X) ℂ) :
      (Wᴴ * dataOp η B * W).IsSupportedOn V :=
    hs _ (isSupportedOn_univ B).dataOp
  have hn : V.card ≤ t * Fintype.card ι :=
    hv.trans (Nat.mul_le_mul_left _ (card_image_le.trans_eq card_univ))
  refine ⟨V, le_min (card_le_univ _) hn, ?_, ?_⟩
  · rw [projMatrix_withWorkspace]
    exact he _
  · rintro _ ⟨B, _, rfl⟩
    exact he _

/-- **Polynomial preparation bound with discarded workspace.**
For `n` data sites, length `t n` suffices, even if the number of
workspace inputs is much larger. -/
theorem LogicalDimensionGE.mul_dataOp_le_filter (hL : Q.LogicalDimensionGE L K)
    (h : Spread W s t)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ℓ → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    (hvol : hammingBallCard (Fintype.card X) (activeWidth ι η t) b < K)
    (F : Polynomial.HammingFilter (activeWidth ι η t) b r ℓ a c) (x : ι ⊕ η → X)
    (ψ : EuclideanSpace ℂ (ι ⊕ η → X)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ r) :
    a * ‖toEuclideanLin (dataOp η Q.projMatrix) (toEuclideanLin W ψ)‖ ^ 2 ≤ c * ‖ψ‖ ^ 2 := by
  obtain ⟨V, hv, hq, ha⟩ := h.data_support Q L
  rw [← projMatrix_withWorkspace]
  exact hL.withWorkspace.mul_projector_le_filter h hq ha
    hv hvol (commute_dataOp_compress hd) F x ψ
    (fun y hy => (hammingOn_le_dist _ _ _).trans (hψ y hy))

/-- Specialization to a data code with ordinary distance. -/
theorem DistGE.mul_dataOp_le_filter (hd : Q.DistGE (s * ℓ + 1)) (h : Spread W s t)
    (hvol : hammingBallCard (Fintype.card X) (activeWidth ι η t) b < finrank ℂ Q)
    (F : Polynomial.HammingFilter (activeWidth ι η t) b r ℓ a c) (x : ι ⊕ η → X)
    (ψ : EuclideanSpace ℂ (ι ⊕ η → X)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ r) :
    a * ‖toEuclideanLin (dataOp η Q.projMatrix) (toEuclideanLin W ψ)‖ ^ 2 ≤ c * ‖ψ‖ ^ 2 :=
  Q.logicalDimensionGE_self.mul_dataOp_le_filter h hd.commute_logical hvol F x ψ hψ

/-- A homogeneous radius-zero estimate applied to one prepared basis input. -/
theorem prepared_le_of_radius_zero (B : Matrix (ι → X) (ι → X) ℂ) (x : ι → X)
    (hh : ∀ ψ : EuclideanSpace ℂ (ι → X), (∀ y, ψ y ≠ 0 → hammingDist x y ≤ 0) →
      a * ‖toEuclideanLin B (toEuclideanLin U ψ)‖ ^ 2 ≤ c * ‖ψ‖ ^ 2) :
    a * ‖toEuclideanLin B (prepared U x)‖ ^ 2 ≤ c := by
  let ψ : EuclideanSpace ℂ (ι → X) := PiLp.single 2 x 1
  have hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ 0 := by
    intro y hy
    by_cases he : y = x
    · simp [he]
    · exact (hy (by simp [ψ, he])).elim
  have he : toEuclideanLin U ψ = prepared U x :=
    congrArg (WithLp.toLp 2) (mulVec_single_one U x)
  simpa [← he, ψ, PiLp.norm_single] using hh ψ hψ

/-- The filter bound for a single computational basis input. -/
theorem DistGE.mul_prepared_le_filter (hd : Q.DistGE (s * ℓ + 1)) (h : Spread U s t)
    (hvol : hammingBallCard (Fintype.card X) (Fintype.card ι) b < finrank ℂ Q)
    (F : Polynomial.HammingFilter (Fintype.card ι) b 0 ℓ a c) (x : ι → X) :
    a * ‖toEuclideanLin Q.projMatrix (prepared U x)‖ ^ 2 ≤ c :=
  prepared_le_of_radius_zero _ x (hd.mul_projector_le_filter h hvol F x)

/-- The same single-input bound when only the data register is tested. -/
theorem DistGE.mul_prepared_dataOp_le_filter (hd : Q.DistGE (s * ℓ + 1)) (h : Spread W s t)
    (hvol : hammingBallCard (Fintype.card X) (activeWidth ι η t) b < finrank ℂ Q)
    (F : Polynomial.HammingFilter (activeWidth ι η t) b 0 ℓ a c) (x : ι ⊕ η → X) :
    a * ‖toEuclideanLin (dataOp η Q.projMatrix) (prepared W x)‖ ^ 2 ≤ c :=
  prepared_le_of_radius_zero _ x (hd.mul_dataOp_le_filter h hvol F x)

end QCode
