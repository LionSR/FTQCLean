/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.CollisionBound
import FTQCLean.ForMathlib.Probability.CollisionSampling
import FTQCLean.Quantum.Code.Preparation.ConditionalOverlap

/-!
# Two-copy bounds for the distribution of check outcomes

A test that fixes the input cannot have small acceptance after
dephasing in the check sectors unless two independent outcomes are
unlikely to agree on the checks disturbed by the test. Indeed, within
each such agreement class, distinct sectors stay orthogonal under the
test, so the sum of the acceptance masses dominates the square of the
total probability of the class.

Average over *the same* compatible partial input tests in each sector.
The logical dimension pays for this average, while its operational
lower bound counts only input sites incident to different outcomes.
-/

open Finset Matrix
open scoped InnerProductSpace

namespace QCode

private theorem collision_le {Y B H : Type*} [Fintype Y] [Finite B] [DecidableEq B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {φ : H} (hφ : ‖φ‖ = 1)
    (v : Y → H) (μ : Y → ℝ) (k : Y → B)
    (he : ∀ y, ⟪v y, φ⟫_ℂ = (μ y : ℂ))
    (ho : ∀ y z, y ≠ z → k y = k z → ⟪v y, v z⟫_ℂ = 0) :
    ∑ y, μ y * ∑ z with k z = k y, μ z ≤ ∑ y, ‖v y‖ ^ 2 := by
  let := Fintype.ofFinite B
  rw [← sum_fiberwise univ k, ← sum_fiberwise univ k (fun y => ‖v y‖ ^ 2)]
  refine sum_le_sum fun b _ => ?_
  let T := univ.filter fun y => k y = b
  have ht : ∑ y ∈ T, μ y * ∑ z with k z = k y, μ z = (∑ y ∈ T, μ y) ^ 2 := by
    rw [sq, Finset.sum_mul]
    exact sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2]
  rw [ht]
  have hs : ‖∑ y ∈ T, v y‖ ^ 2 = ∑ y ∈ T, ‖v y‖ ^ 2 := by
    have hk (x : H) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    apply Complex.ofReal_injective
    rw [← hk, sum_inner, Complex.ofReal_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [inner_sum, sum_eq_single_of_mem y hy, hk]
    exact fun z hz hne => ho y z hne.symm
      ((mem_filter.1 hy).2.trans (mem_filter.1 hz).2.symm)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ)
    (∑ y ∈ T, v y) φ) 2
  rw [sum_inner, sum_congr rfl (fun y _ => he y), ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, hφ, mul_one, hs] at h
  exact h

variable {ι n κ Y : Type*} [DecidableEq ι] [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] [Fintype Y] [DecidableEq Y]
    {Q : (κ → Y) → QCode n} {C : κ → Y → Matrix n n ℂ}

/-- Dephase a state in the joint check sectors. The acceptance
probability of a test fixing the original state dominates the probability
that two independent outcomes agree on all checks disturbed by the test.
Here `F a` lists the single tests that can disturb check `a`. -/
theorem JointTests.sector_collision (P : JointTests ι n) (I : Finset ι)
    (φ : EuclideanSpace ℂ n) (hφ : ‖φ‖ = 1) (hp : P.joint I *ᵥ φ.ofLp = φ.ofLp)
    (hQ : ∀ y, (Q y).CheckedBy (fun a => C a (y a)))
    (ho : ∀ a b c, b ≠ c → C a b * C a c = 0)
    {f : (κ → Y) → ℝ} (hf : ∀ y, 0 ≤ f y)
    (F : κ → Finset ι) (hc : ∀ i a, i ∉ F a → ∀ b, Commute (C a b) (P.joint {i})) :
    let u y := toEuclideanLin (Q y).projMatrix φ
    (∑ y, (f y * ‖u y‖ ^ 2) * ∑ z with Disjoint I (diffSites F y z), f z * ‖u z‖ ^ 2) ≤
      ∑ y, f y ^ 2 * P.mass (u y).ofLp I := by
  intro u
  let J := univ.filter fun a => ¬Disjoint I (F a)
  let k (y : κ → Y) (a : ↥J) := y a
  let v (y : κ → Y) := WithLp.toLp 2 (P.joint I *ᵥ (u y).ofLp)
  have he (y : κ → Y) : ⟪v y, φ⟫_ℂ = ((‖u y‖ ^ 2 : ℝ) : ℂ) := by
    have hh : ⟪v y, φ⟫_ℂ = ⟪u y, u y⟫_ℂ := inner_joint_projection (Q y) φ hp
    rw [hh, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have orth (y z : κ → Y) (hne : y ≠ z) (heq : k y = k z) : ⟪v y, v z⟫_ℂ = 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
    have hd : Disjoint I (F a) :=
      by_contra fun h => ha (congrFun heq ⟨a, mem_filter.2 ⟨mem_univ _, h⟩⟩)
    have fix (x : κ → Y) : C a (x a) *ᵥ (v x).ofLp = (v x).ofLp := by
      have hcomm : Commute (C a (x a)) (P.joint I) :=
        CheckedBy.commute_joint I fun i hi => hc i a (disjoint_left.1 hd hi) _
      change C a (x a) *ᵥ (P.joint I *ᵥ ((Q x).projMatrix *ᵥ φ.ofLp)) = _
      rw [mulVec_mulVec, hcomm.eq, ← mulVec_mulVec,
        ((hQ x).mem _).1 ((Q x).projMatrix_mulVec_mem φ.ofLp) a]
      rfl
    have hz : C a (y a) *ᵥ (v z).ofLp = 0 := by
      rw [← fix z, mulVec_mulVec, ho a _ _ ha, zero_mulVec]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, ← fix y,
      ← star_dotProduct_conjTranspose_mulVec, ((hQ y).hermitian a).eq, hz, dotProduct_zero]
  let u' (y : κ → Y) := (f y : ℂ) • v y
  have he' (y) : ⟪u' y, φ⟫_ℂ = ((f y * ‖u y‖ ^ 2 : ℝ) : ℂ) := by
    unfold u'
    rw [inner_smul_left, he, Complex.conj_ofReal, Complex.ofReal_mul]
  have ho' (y z : κ → Y) (hne : y ≠ z) (heq : k y = k z) : ⟪u' y, u' z⟫_ℂ = 0 := by
    simp only [u', inner_smul_left, inner_smul_right, orth y z hne heq, mul_zero]
  have hn (y) : ‖u' y‖ ^ 2 = f y ^ 2 * P.mass (u y).ofLp I := by
    simp [u', norm_smul, mul_pow, sq_abs, v, JointTests.mass]
  refine le_trans ?_ ((collision_le hφ u' _ k he' ho').trans_eq (sum_congr rfl fun y _ => hn y))
  refine sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hf y) (sq_nonneg _))
  refine sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => mul_nonneg (hf z) (sq_nonneg _)
  intro z hz
  have h := (disjoint_biUnion_right _ _ F).1 (mem_filter.1 hz).2
  refine mem_filter.2 ⟨mem_univ _, funext fun a => ?_⟩
  exact by_contra fun hne => (mem_filter.1 a.property).2
    (h a (mem_filter.2 ⟨mem_univ _, Ne.symm hne⟩))

variable [Fintype ι] {X : Type*} [Fintype X] [DecidableEq X] {s t K a b p q : ℕ}
    {U : Matrix (ι → X) (ι → X) ℂ}

/-- **Two-copy strong converse.** In each nonempty sector, low-weight
observables must commute after compression with actions protecting at
least `K` dimensions. No relation between the actions in different
sectors is assumed. For the conflict relation `¬E`, at most `a` checks are
disturbed per input site and at most `b` sites disturb a given check.
The test function `f` can bias the pair toward any region of interest.
In particular one can restrict both copies to a list, paying for the
list probability just once after cancellation. -/
theorem Spread.sector_collision (h : Spread U s t)
    {Q : (κ → Y) → QCode (ι → X)} {C : κ → Y → Matrix (ι → X) (ι → X) ℂ}
    (hQ : ∀ y, (Q y).CheckedBy (fun j => C j (y j)))
    (ho : ∀ j y z, y ≠ z → C j y * C j z = 0)
    (hL : ∀ y, Q y ≠ ⊥ → ∃ L, (Q y).LogicalDimensionGE L K ∧
      ∀ A : Matrix (ι → X) (ι → X) ℂ, A.opWeight ≤ s → ∀ B ∈ L,
        Commute B ((Q y).projMatrix * A * (Q y).projMatrix))
    (E : ι → κ → Prop) [DecidableRel E]
    (hc : ∀ i j, E i j → ∀ u x, Commute (C j u) ((inputTests h.unitary x).joint {i}))
    (ha : ∀ i, #{j | ¬ E i j} ≤ a) (hb : ∀ j, #{i | ¬ E i j} ≤ b)
    (hX : Fintype.card X ≤ q) (hq : 2 ≤ q) (hp : 3 * (1 + a * (b - 1)) * q ≤ 2 ^ p)
    (x : ι → X) :
    let μ y := ‖toEuclideanLin (Q y).projMatrix (prepared U x)‖ ^ 2
    let F j := univ.filter fun i => ¬ E i j
    let D := 1 + a * (b - 1)
    CollisionBound μ (fun y z => ((diffSites F y z).card : ℝ) / D) K (3 * D * p) := by
  intro μ F D f hf
  simp only [← neg_div]
  let R (i k : ι) := ∀ j, E i j ∨ E k j
  obtain ⟨N, hi, hn, hsep⟩ := exists_conflict_neighborhoods E ha hb
  have hs (i k : ι) (hk : k ∉ N i) : R i k ∧ R k i :=
    ⟨hsep i k hk, fun j => (hsep i k hk j).symm⟩
  have hd : 0 < D := by unfold D; omega
  obtain ⟨w, hw⟩ := exists_compatible_sampling univ R N hd hi hn hs
  let P := inputTests h.unitary x
  let φ := prepared U x
  let v y := toEuclideanLin (Q y).projMatrix φ
  have hμ (y) : 0 ≤ μ y := sq_nonneg _
  have lower (I : Finset ι) :
      (∑ y, (f y * μ y) * ∑ z with Disjoint I (diffSites F y z), f z * μ z) ≤
        ∑ y, f y ^ 2 * P.mass (v y).ofLp I := by
    have hfix : P.joint univ *ᵥ φ.ofLp = φ.ofLp := inputTests_apply h.unitary x
    have hI : P.joint I *ᵥ φ.ofLp = φ.ofLp := by
      nth_rw 1 [← hfix]
      rw [mulVec_mulVec, P.union, union_eq_right.2 (subset_univ _), hfix]
    exact P.sector_collision I φ (norm_prepared h.unitary x) hI hQ ho hf F fun i j hij u =>
      hc i j (by_contra fun he => hij (mem_filter.2 ⟨mem_univ _, he⟩)) u x
  let m := 3 * D * p
  have hm : m ≠ 0 := sampling_power_pos hd hq hp
  let c := (K : ℝ) ^ (m : ℝ)⁻¹
  have hpow : c ^ m = (K : ℝ) := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hm
  have upper (y : κ → Y) :
      c * ∑ I ∈ univ.powerset, w I * P.mass (v y).ofLp I ≤ μ y := by
    by_cases hy : Q y = ⊥
    · have hz : v y = 0 := by simp [v, hy]
      simp [hz, JointTests.mass, hμ]
    obtain ⟨L, hl, hl'⟩ := hL y hy
    refine le_of_pow_le_pow_left₀ hm (hμ y) ?_
    rw [mul_pow, hpow]
    have hv : (v y).ofLp ∈ Q y := (Q y).projMatrix_mulVec_mem _
    refine hl.mul_average_mass_pow_le h.unitary hw hd hi hn hs hX hq ?_ hp x hv
    intro I hI z B hB
    exact (hQ y).commute_compress_joint (hl.commute B hB)
      (fun i => hl' _ (h.inputTest_weight z i) B hB) I fun i hi k hk hik j =>
        (hI hi hk hik j).imp (fun he => hc _ _ he _ _) (fun he => hc _ _ he _ _)
  rw [← hpow, ← mul_pow]
  have hc' : 0 ≤ c := by unfold c; positivity
  have hf' (y) : 0 ≤ f y * μ y := mul_nonneg (hf y) (hμ y)
  refine pow_le_pow_left₀ (mul_nonneg hc' (sum_nonneg fun y _ => mul_nonneg (hf' y)
    (sum_nonneg fun z _ => mul_nonneg (hf' z) (Real.exp_pos _).le))) ?_ _
  refine (mul_le_mul_of_nonneg_left ((hw.pair_exp_le hf' F).trans
    (sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (lower I) (hw.nonneg I)))
      hc').trans ?_
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun y _ => le_trans ?_ (mul_le_mul_of_nonneg_left (upper y) (sq_nonneg _))
  rw [Finset.mul_sum, Finset.mul_sum]
  exact sum_le_sum fun I _ => le_of_eq (by ring)

end QCode
