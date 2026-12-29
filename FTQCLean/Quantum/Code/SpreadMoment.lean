/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.CompressedMoment
import FTQCLean.Quantum.Code.DiagonalConverse
import FTQCLean.Quantum.Code.SpreadOverlap
import FTQCLean.ForMathlib.Probability.ColoredMoment
import Mathlib.InformationTheory.Hamming

/-!
# Hamming tails of a pulled-back code projection

Start with a basis input, run a bounded-spread unitary, apply the
commuting code projector, and undo the unitary. Measure in the input
basis. Even if the code contains arbitrary unprotected space, the
unnormalized outcome distribution satisfies a dimension-independent
exponential moment bound in the Hamming distance to the input.

For arbitrary coherent input the bound compares weighted norms before
and after projection, without assuming distance or detectability.
-/

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QCode

variable {ι X κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {U : Matrix (ι → X) (ι → X) ℂ}
    {Q : QCode (ι → X)} {C : κ → Matrix (ι → X) (ι → X) ℂ}

/-- Input sites where the measured word differs from a reference. -/
def failures (x y : ι → X) : Finset ι := univ.filter fun i => x i ≠ y i

private noncomputable def tilt (U : Matrix (ι → X) (ι → X) ℂ) (x : ι → X)
    (a : ℝ) (S : Finset ι) : Matrix (ι → X) (ι → X) ℂ :=
  U * diagonal (fun y => (a : ℂ) ^ (failures x y ∩ S).card) * Uᴴ

private theorem tilt_projection (hu : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X)
    (S : Finset ι) : tilt U x 0 S = (inputTests hu x).joint S := by
  change _ = U * basisProjector x S * Uᴴ
  unfold tilt basisProjector
  congr 3
  funext y
  have he : (failures x y ∩ S).card = 0 ↔ ∀ i ∈ S, y i = x i := by
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, disjoint_iff_ne]
    simp [failures]
    grind
  rw [Complex.ofReal_zero, zero_pow_eq, if_congr he rfl rfl]

private theorem tilt_one (hu : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X) (S : Finset ι) :
    tilt U x 1 S = 1 := by
  simpa [tilt, diagonal_one] using (show U * Uᴴ = 1 from Unitary.mul_star_self_of_mem hu)

private theorem tilt_prod (hu : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X)
    (a b : ℝ) (S T : Finset ι) :
    tilt U x a S * tilt U x b T = U * diagonal
      (fun y => (a : ℂ) ^ (failures x y ∩ S).card * (b : ℂ) ^ (failures x y ∩ T).card) * Uᴴ := by
  have he : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hu
  unfold tilt
  rw [Matrix.mul_assoc (_ * _) Uᴴ, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ,
    he, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U _ (diagonal _),
    diagonal_mul_diagonal]

private theorem tilt_insert (hu : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X) (a : ℝ)
    (i : ι) (S : Finset ι) (hi : i ∉ S) :
    tilt U x a (insert i S) = tilt U x a {i} * tilt U x a S := by
  rw [tilt_prod hu, tilt]
  congr 3
  funext y
  rw [← pow_add]
  congr 1
  rw [← singleton_union, inter_union_distrib_left, card_union_of_disjoint]
  exact disjoint_of_subset_left inter_subset_right
    (disjoint_of_subset_right inter_subset_right (disjoint_singleton_left.mpr hi))

private theorem tilt_singleton (hu : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X) (a : ℝ)
    (i : ι) : tilt U x a {i} =
      (a : ℂ) • (1 - (inputTests hu x).joint {i}) + (inputTests hu x).joint {i} := by
  change _ = (a : ℂ) • (1 - U * basisProjector x {i} * Uᴴ) + U * basisProjector x {i} * Uᴴ
  have he : diagonal (fun y => (a : ℂ) ^ (failures x y ∩ {i}).card) =
      (a : ℂ) • (1 - basisProjector x {i}) + basisProjector x {i} := by
    unfold basisProjector
    rw [← diagonal_one, diagonal_sub, ← diagonal_smul, diagonal_add]
    congr 1
    funext y
    by_cases h : x i = y i
    · simp [inter_singleton_of_notMem, failures, h]
    · simp [failures, h, Ne.symm h]
  rw [tilt, he]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, show U * Uᴴ = 1 from Unitary.mul_star_self_of_mem hu]

/-- The product of singleton input rewards is diagonal in the prepared
basis, with one factor for each disagreement in the selected set. -/
theorem noncommProd_inputTests (hu : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X)
    (u : ℝ) (f : ι → Matrix (ι → X) (ι → X) ℂ)
    (hf : ∀ i, f i = 1 + u • (1 - (inputTests hu x).joint {i}))
    (S : Finset ι) (hs : (S : Set ι).Pairwise (Function.onFun Commute f)) :
    S.noncommProd f hs = U * diagonal
      (fun y => ((1 + u : ℝ) : ℂ) ^ (failures x y ∩ S).card) * Uᴴ := by
  change _ = tilt U x (1 + u) S
  induction S using Finset.induction_on with
  | empty =>
    simp [tilt, diagonal_one, show U * Uᴴ = 1 from Unitary.mul_star_self_of_mem hu]
  | insert i S hi ih =>
    rw [noncommProd_insert_of_notMem _ _ _ _ hi, ih, tilt_insert hu x _ i S hi, tilt_singleton hu,
      hf, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul,
      Complex.coe_smul]
    abel_nf

private theorem tilt_pair (hu : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2) :
    PairedMoment (tilt U x a) (tilt U x (2 - a)) where
  empty := by
    simp [tilt, diagonal_one, show U * Uᴴ = 1 from Unitary.mul_star_self_of_mem hu]
  nonneg S := by
    have hp {b : ℝ} (hb : 0 ≤ b) : 0 ≤ tilt U x b S := by
      have h₀ : 0 ≤ fun y => (b : ℂ) ^ (failures x y ∩ S).card :=
        fun _ => pow_nonneg (Complex.nonneg_iff.mpr ⟨hb, rfl⟩) _
      exact ((PosSemidef.diagonal h₀).mul_mul_conjTranspose_same U).nonneg
    exact ⟨hp ha, hp (sub_nonneg.mpr ha')⟩
  insert i S hi := by
    refine ⟨tilt_insert hu x a i S hi, ?_⟩
    have he : tilt U x (2 - a) {i} = 1 + 1 - tilt U x a {i} := by
      rw [tilt_singleton hu, tilt_singleton hu, Complex.ofReal_sub, Complex.ofReal_ofNat,
        sub_smul, two_smul]
      abel
    rw [tilt_insert hu x _ i S hi, he, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul]

variable [Finite κ]

private theorem CheckedBy.tilt_le (hQ : Q.CheckedBy C) (hu : U ∈ unitaryGroup (ι → X) ℂ)
    (x : ι → X) (S : Finset ι) (hs : (S : Set ι).Pairwise fun i j => ∀ a,
      Commute (C a) ((inputTests hu x).joint {i}) ∨
      Commute (C a) ((inputTests hu x).joint {j})) :
    ∑ y, ‖(Uᴴ *ᵥ (Q.projMatrix *ᵥ U.col x)) y‖ ^ 2 *
      2 ^ (failures x y ∩ S).card ≤ 1 := by
  let J := (inputTests hu x).joint S
  have hfix : J *ᵥ U.col x = U.col x := by
    conv_lhs => rhs; rw [← inputTests_apply hu x]
    rw [mulVec_mulVec, show J = _ from rfl, (inputTests hu x).union,
      union_eq_right.mpr (subset_univ _), inputTests_apply]
  have hh : J.IsHermitian := (inputTests hu x).hermitian _
  have hle := hQ.pairedMoment_le (tilt_pair hu x (a := 0) le_rfl (by norm_num)) S
    (by simpa only [tilt_projection hu] using hs)
  simp only [tilt_projection hu, sub_zero] at hle
  have h₀ : (J - J * (Q.projMatrix * tilt U x 2 S * Q.projMatrix) * J).PosSemidef :=
    (sub_nonneg.mpr hle).posSemidef
  have hv : (star (U.col x) ⬝ᵥ U.col x).re = 1 := by
    calc
      _ = ‖prepared U x‖ ^ 2 := re_star_dotProduct_self_eq_norm_sq _
      _ = 1 := by rw [norm_prepared hu, one_pow]
  have he := h₀.re_dotProduct_nonneg (U.col x)
  change 0 ≤ Complex.re (star (U.col x) ⬝ᵥ _ *ᵥ U.col x) at he
  rw [sub_mulVec, hfix, dotProduct_sub, Complex.sub_re, hv, sub_nonneg,
    ← mulVec_mulVec, hfix, ← mulVec_mulVec, Matrix.star_dotProduct_mulVec, hh.eq, hfix,
    QCode.star_dotProduct_projMatrix_mul_mul_mulVec] at he
  have hm := re_dotProduct_diagonal U
    (fun y => (2 : ℝ) ^ (failures x y ∩ S).card) (Q.projMatrix *ᵥ U.col x)
  simp only [Complex.ofReal_pow] at hm
  rwa [← hm]

private theorem tilt_mul_inverse (hu : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X)
    {a b : ℝ} (hab : a * b = 1) (S : Finset ι) :
    tilt U x a S * tilt U x b S = 1 := by
  rw [tilt_prod hu, ← tilt_one hu x S]
  simp only [← mul_pow, ← Complex.ofReal_mul, hab, tilt]

/-- **Compatible moment comparison.** No pair of sites may disturb
the same check. A weight of `2−a` per failure after projection is
bounded by weight `1/a` per failure before it. -/
private theorem CheckedBy.compatible_moment_le (hQ : Q.CheckedBy C)
    (hu : U ∈ unitaryGroup (ι → X) ℂ) (x : ι → X)
    (S : Finset ι) (hs : (S : Set ι).Pairwise fun i j => ∀ k,
      Commute (C k) ((inputTests hu x).joint {i}) ∨
      Commute (C k) ((inputTests hu x).joint {j})) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 2)
    (v : (ι → X) → ℂ) :
    ∑ y, ‖(Uᴴ *ᵥ (Q.projMatrix *ᵥ v)) y‖ ^ 2 * (2 - a) ^ (failures x y ∩ S).card ≤
      ∑ y, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * a⁻¹ ^ (failures x y ∩ S).card := by
  have hc (k : κ) (i : ι) (h : Commute (C k) ((inputTests hu x).joint {i})) :
      Commute (C k) (tilt U x a {i}) := by
    rw [tilt_singleton hu]
    exact (((Commute.one_right _).sub_right h).smul_right _).add_right h
  have he := hQ.pairedMoment_le (tilt_pair hu x ha.le ha') S
    (fun i hi j hj hij k => (hs hi hj hij k).imp (hc k i) (hc k j))
  let T := tilt U x a⁻¹ S
  have ht : T.IsHermitian := by
    simp only [T, tilt, IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose, Pi.star_def, Complex.star_def, map_pow,
      Complex.conj_ofReal, Matrix.mul_assoc]
  have ht₁ : T * tilt U x a S = 1 := tilt_mul_inverse hu x (inv_mul_cancel₀ ha.ne') S
  have ht₂ : tilt U x a S * T = 1 := tilt_mul_inverse hu x (mul_inv_cancel₀ ha.ne') S
  have hm := (sub_nonneg.mpr he).posSemidef.mul_mul_conjTranspose_same T
  rw [ht.eq, Matrix.mul_sub, Matrix.sub_mul, ht₁, Matrix.one_mul, ← Matrix.mul_assoc T,
    ← Matrix.mul_assoc T, ht₁, Matrix.one_mul, Matrix.mul_assoc _ (tilt U x a S),
    ht₂, Matrix.mul_one] at hm
  have hq := hm.re_dotProduct_nonneg v
  change 0 ≤ Complex.re (star v ⬝ᵥ _ *ᵥ v) at hq
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg,
    QCode.star_dotProduct_projMatrix_mul_mul_mulVec] at hq
  simp only [T, tilt] at hq
  have hdiag (b : ℝ) (u : (ι → X) → ℂ) := re_dotProduct_diagonal U
    (fun y => b ^ (failures x y ∩ S).card) u
  simp only [Complex.ofReal_pow] at hdiag
  rw [← hdiag, ← hdiag]
  exact hq

variable [Fintype κ] {s t w δ : ℕ}

omit [Finite κ] in
theorem Spread.color_bound (h : Spread U s t) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) (x : ι → X)
    {q : ℕ} {a M : ℝ} (ha : 1 ≤ a) (hq : 2 ≤ a ^ q) (v : (ι → X) → ℂ)
    (hp : ∀ S : Finset ι, (S : Set ι).Pairwise (fun i j => ∀ k,
      Commute (C k) ((inputTests h.unitary x).joint {i}) ∨
      Commute (C k) ((inputTests h.unitary x).joint {j})) →
      ∑ y, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * a ^ (failures x y ∩ S).card ≤ M) :
    let D := 1 + s * δ * (t * w - 1)
    ∑ y, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * 2 ^ (hammingDist x y / (q * D)) ≤ M := by
  intro D
  let E (i : ι) (a : κ) := Commute (C a) ((inputTests h.unitary x).joint {i})
  let R (i j : ι) := ∀ a, E i a ∨ E j a
  obtain ⟨_, N, _, _, hi, hn, hsep⟩ := h.exists_active A hs hw hδ
  exact sum_pow_two_card_div_le (D := D) ha hq (by unfold D; omega) R
    (fun _ _ h a => (h a).symm) N hi hn
    (fun i j hij a => (hsep i j hij a).imp (· x) (· x)) (failures x)
    (fun y => ‖(Uᴴ *ᵥ v) y‖ ^ 2) (fun _ => sq_nonneg _) hp

/-- **Backwards Hamming moment.** The coefficient of a basis
outcome `y` is its joint probability with passing the code test.
The exponential rate depends on spread, weight and degree alone. -/
theorem CheckedBy.sum_pow_hammingDist_le (hQ : Q.CheckedBy C) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) (h : Spread U s t) (x : ι → X) :
    let D := 1 + s * δ * (t * w - 1)
    ∑ y, ‖(Uᴴ *ᵥ (Q.projMatrix *ᵥ U.col x)) y‖ ^ 2 * 2 ^ (hammingDist x y / D) ≤ 1 := by
  simpa only [Nat.one_mul] using h.color_bound A hs hw hδ x (q := 1) (a := 2)
    (by norm_num) (by norm_num) _ (hQ.tilt_le h.unitary x)

/-- **Weighted Hamming transfer for arbitrary coherent inputs.** In
particular `a = 1/2` and `q = 2` give an input cost of two per excitation
and an output reward of two per `2D` excitations. The unnormalized output
includes the probability of passing the code test. -/
theorem CheckedBy.weighted_hammingDist_le (hQ : Q.CheckedBy C) (A : κ → Finset ι)
    (hs : ∀ k, (C k).IsSupportedOn (A k)) (hw : ∀ k, (A k).card ≤ w)
    (hδ : ∀ i, #{k | i ∈ A k} ≤ δ) (h : Spread U s t) (x : ι → X)
    {a : ℝ} {q : ℕ} (ha : 0 < a) (ha' : a ≤ 1) (hq : 2 ≤ (2 - a) ^ q)
    (v : (ι → X) → ℂ) :
    let D := 1 + s * δ * (t * w - 1)
    ∑ y, ‖(Uᴴ *ᵥ (Q.projMatrix *ᵥ (U *ᵥ v))) y‖ ^ 2 * 2 ^ (hammingDist x y / (q * D)) ≤
      ∑ y, ‖v y‖ ^ 2 * a⁻¹ ^ hammingDist x y := by
  refine h.color_bound A hs hw hδ x (by linarith : 1 ≤ 2 - a) hq _ ?_
  intro S hS
  have hh := hQ.compatible_moment_le h.unitary x S hS ha (by linarith) (U *ᵥ v)
  have hu : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem h.unitary
  have hv : Uᴴ *ᵥ (U *ᵥ v) = v := by rw [mulVec_mulVec, hu, one_mulVec]
  rw [hv] at hh
  refine hh.trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact pow_le_pow_right₀ ((one_le_inv₀ ha).mpr ha') (card_le_card inter_subset_left)

end QCode
