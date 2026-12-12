/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Instances.Matrix

/-!
# Spectral radius less than one: convergence of powers and Lyapunov stability

In a complex Banach algebra `A`, Gelfand's formula `ρ(a) = lim ‖aⁿ‖^{1/n}` turns the spectral
condition `ρ(a) < 1` into quantitative decay of powers.

* `SpectralRadiusPow.eventually_norm_pow_le` : `ρ(a) < r ⟹ ‖aⁿ‖ ≤ rⁿ` eventually.
* `SpectralRadiusPow.summable_norm_pow`, `tendsto_pow_zero` : `ρ(a) < 1 ⟹ ∑ ‖aⁿ‖ < ∞`, `aⁿ → 0`.
* `SpectralRadiusPow.one_sub_mul_tsum` : the Neumann series `∑ aⁿ` inverts `1 - a` whenever
  `ρ(a) < 1` (no norm condition).
* `SpectralRadiusPow.tendsto_pow_zero_iff` : `aⁿ → 0 ↔ ρ(a) < 1`.

For complex matrices (with the Frobenius norm, whose topology is the usual one):

* `matrix_tendsto_pow_zero_iff` : `Aᵏ → 0` iff all eigenvalues satisfy `|λ| < 1`.
* `stein_sub`, `posDef_stein` : for such `A`, `X = ∑ₖ (Aᴴ)ᵏ Q Aᵏ` solves the Stein (discrete
  Lyapunov) equation `X - Aᴴ X A = Q`, and `X ≻ 0` when `Q ≻ 0`.
* `stable_iff_exists_stein` : **Lyapunov's criterion**, `ρ(A) < 1` iff `X - Aᴴ X A = 1` has a
  positive definite solution.
* `re_neg_of_lyapunov` : continuous time, `Aᴴ X + X A = -Q` with `X, Q ≻ 0` forces
  `Re λ < 0` for all eigenvalues.

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., CUP (2013), §5.6 and §2.2.
* P. Lancaster, M. Tismenetsky, *The Theory of Matrices*, Academic Press (1985), Chapter 13.
-/

open Filter Topology NNReal ENNReal

namespace SpectralRadiusPow

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Gelfand's formula, quantitatively: if `ρ(a) < r`, then eventually `‖aⁿ‖ < rⁿ`. -/
theorem eventually_nnnorm_pow_lt {a : A} {r : ℝ≥0} (h : spectralRadius ℂ a < r) :
    ∀ᶠ n : ℕ in atTop, ‖a ^ n‖₊ < r ^ n := by
  have := (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius a).eventually
    (gt_mem_nhds h)
  filter_upwards [this, eventually_gt_atTop 0] with n hn hn0
  have hz : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [one_div, ENNReal.rpow_inv_lt_iff hz, ENNReal.rpow_natCast] at hn
  exact_mod_cast hn

theorem eventually_norm_pow_le {a : A} {r : ℝ≥0} (h : spectralRadius ℂ a < r) :
    ∀ᶠ n : ℕ in atTop, ‖a ^ n‖ ≤ (r : ℝ) ^ n := by
  filter_upwards [eventually_nnnorm_pow_lt h] with n hn
  exact_mod_cast hn.le

/-- If `ρ(a) < 1`, then `∑ ‖aⁿ‖` converges. -/
theorem summable_norm_pow {a : A} (h : spectralRadius ℂ a < 1) :
    Summable fun n : ℕ => ‖a ^ n‖ := by
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hr : (r : ℝ) < 1 := by exact_mod_cast hr2
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one r.coe_nonneg hr) ?_
  filter_upwards [eventually_norm_pow_le hr1] with n hn
  rwa [norm_norm]

theorem summable_pow {a : A} (h : spectralRadius ℂ a < 1) : Summable fun n : ℕ => a ^ n :=
  (summable_norm_pow h).of_norm

/-- If `ρ(a) < 1`, then `aⁿ → 0`. -/
theorem tendsto_pow_zero {a : A} (h : spectralRadius ℂ a < 1) :
    Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0) :=
  (summable_pow h).tendsto_atTop_zero

/-- **Neumann series** beyond the norm condition: if `ρ(a) < 1` then
`(1 - a) ∑ aⁿ = (∑ aⁿ)(1 - a) = 1`. -/
theorem one_sub_mul_tsum {a : A} (h : spectralRadius ℂ a < 1) :
    (1 - a) * ∑' n : ℕ, a ^ n = 1 :=
  (summable_pow h).one_sub_mul_tsum_pow

theorem tsum_mul_one_sub {a : A} (h : spectralRadius ℂ a < 1) :
    (∑' n : ℕ, a ^ n) * (1 - a) = 1 :=
  (summable_pow h).tsum_pow_mul_one_sub

/-- Conversely, if `aⁿ → 0` then every spectral value has modulus `< 1`. -/
theorem norm_lt_one_of_tendsto {a : A} (h : Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0))
    {z : ℂ} (hz : z ∈ spectrum ℂ a) : ‖z‖ < 1 := by
  by_contra hc
  push Not at hc
  have hlim : Tendsto (fun n : ℕ => ‖a ^ n‖ * ‖(1 : A)‖) atTop (𝓝 0) := by
    simpa using (h.norm.mul_const ‖(1 : A)‖)
  have hge : ∀ n : ℕ, 1 ≤ ‖a ^ n‖ * ‖(1 : A)‖ := fun n => by
    have hmem : z ^ n ∈ spectrum ℂ (a ^ n) := spectrum.pow_mem_pow a n hz
    have := spectrum.norm_le_norm_mul_of_mem hmem
    rw [norm_pow] at this
    exact (one_le_pow₀ hc).trans this
  have := ge_of_tendsto' hlim hge
  norm_num at this

/-- **Characterisation of power-convergent elements**: in a nontrivial complex Banach algebra,
`aⁿ → 0` iff `ρ(a) < 1`. -/
theorem tendsto_pow_zero_iff [Nontrivial A] (a : A) :
    Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0) ↔ spectralRadius ℂ a < 1 := by
  refine ⟨fun h => ?_, tendsto_pow_zero⟩
  have := spectrum.spectralRadius_lt_of_forall_lt a (r := 1) fun z hz => by
    have := norm_lt_one_of_tendsto h hz
    exact_mod_cast this
  exact_mod_cast this

/-! ### Matrices -/

section Matrix

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra

example : (inferInstance : TopologicalSpace (Matrix n n ℂ)) =
    (Matrix.frobeniusNormedRing (α := ℂ) (m := n)).toUniformSpace.toTopologicalSpace := rfl

/-- A spectral value of a matrix is an eigenvalue. -/
theorem exists_eigvec {A : Matrix n n ℂ} {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    ∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  refine ⟨v, hv, ?_⟩
  rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_eq_zero] at hAv
  exact hAv.symm

/-- For a matrix over `ℂ`: `Aᵏ → 0` iff every eigenvalue has modulus `< 1`. -/
theorem matrix_tendsto_pow_zero_iff [Nonempty n] (A : Matrix n n ℂ) :
    Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 0) ↔ ∀ z ∈ spectrum ℂ A, ‖z‖ < 1 := by
  refine ⟨fun h z hz => norm_lt_one_of_tendsto h hz, fun h => tendsto_pow_zero ?_⟩
  have := spectrum.spectralRadius_lt_of_forall_lt A (r := 1) fun z hz => by
    have := h z hz
    exact_mod_cast this
  exact_mod_cast this

/-- **Lyapunov's stability criterion** (discrete time, easy direction): if the Stein equation
`X - Aᴴ X A = Q` has a solution with `X, Q ≻ 0`, then every eigenvalue of `A` has modulus `< 1`. -/
theorem norm_lt_one_of_stein {A X Q : Matrix n n ℂ} (hX : X.PosDef) (hQ : Q.PosDef)
    (h : X - Aᴴ * X * A = Q) {z : ℂ} (hz : z ∈ spectrum ℂ A) : ‖z‖ < 1 := by
  obtain ⟨v, hv, hAv⟩ := exists_eigvec hz
  have hq := hQ.dotProduct_mulVec_pos hv
  have hp := hX.dotProduct_mulVec_pos hv
  have key : star v ⬝ᵥ (Q *ᵥ v) =
      (1 - starRingEnd ℂ z * z) * (star v ⬝ᵥ (X *ᵥ v)) := by
    have e1 : (Aᴴ * X * A) *ᵥ v = Aᴴ *ᵥ (X *ᵥ (z • v)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hAv]
    have e2 : ∀ w, star v ⬝ᵥ (Aᴴ *ᵥ w) = star (A *ᵥ v) ⬝ᵥ w := fun w => by
      rw [dotProduct_mulVec, star_mulVec]
    rw [← h, sub_mulVec, dotProduct_sub, e1, e2, hAv, star_smul, mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    simp only [RCLike.star_def]
    ring
  rw [← Complex.normSq_eq_conj_mul_self] at key
  rw [key, Complex.pos_iff] at hq
  rw [Complex.pos_iff] at hp
  have hre : 0 < ((1 - (Complex.normSq z : ℂ)) * (star v ⬝ᵥ (X *ᵥ v))).re := hq.1
  rw [Complex.mul_re, hp.2] at hre
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.sub_im,
    Complex.one_im, Complex.ofReal_im, sub_zero] at hre
  have h1 : 0 < 1 - Complex.normSq z := by
    by_contra hc; push Not at hc; nlinarith [hp.1]
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg z]

/-- **Lyapunov's stability criterion** (continuous time, easy direction): if
`Aᴴ X + X A = -Q` with `X, Q ≻ 0`, then every eigenvalue of `A` has negative real part. -/
theorem re_neg_of_lyapunov {A X Q : Matrix n n ℂ} (hX : X.PosDef) (hQ : Q.PosDef)
    (h : Aᴴ * X + X * A = -Q) {z : ℂ} (hz : z ∈ spectrum ℂ A) : z.re < 0 := by
  obtain ⟨v, hv, hAv⟩ := exists_eigvec hz
  have hq := hQ.dotProduct_mulVec_pos hv
  have hp := hX.dotProduct_mulVec_pos hv
  have key : star v ⬝ᵥ (Q *ᵥ v) = -(starRingEnd ℂ z + z) * (star v ⬝ᵥ (X *ᵥ v)) := by
    have hQ' : Q = -(Aᴴ * X + X * A) := by rw [h, neg_neg]
    have e2 : ∀ w, star v ⬝ᵥ (Aᴴ *ᵥ w) = star (A *ᵥ v) ⬝ᵥ w := fun w => by
      rw [dotProduct_mulVec, star_mulVec]
    rw [hQ', neg_mulVec, add_mulVec, dotProduct_neg, dotProduct_add, ← mulVec_mulVec,
      ← mulVec_mulVec, e2, hAv, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    simp only [RCLike.star_def]
    ring
  rw [key, Complex.pos_iff] at hq
  rw [Complex.pos_iff] at hp
  have hre : 0 < (-(starRingEnd ℂ z + z) * (star v ⬝ᵥ (X *ᵥ v))).re := hq.1
  rw [Complex.mul_re, hp.2] at hre
  simp only [Complex.neg_re, Complex.add_re, Complex.conj_re, Complex.neg_im, Complex.add_im,
    Complex.conj_im] at hre
  nlinarith [hp.1]

/-- The terms `(Aᴴ)ᵏ Q Aᵏ` of the Stein series. -/
noncomputable def steinTerm (A Q : Matrix n n ℂ) (k : ℕ) : Matrix n n ℂ := Aᴴ ^ k * Q * A ^ k

theorem summable_steinTerm [Nonempty n] {A : Matrix n n ℂ} (hA : ∀ z ∈ spectrum ℂ A, ‖z‖ < 1)
    (Q : Matrix n n ℂ) : Summable (steinTerm A Q) := by
  have hρ : spectralRadius ℂ A < 1 := by
    have := spectrum.spectralRadius_lt_of_forall_lt A (r := 1) fun z hz => by
      have := hA z hz
      exact_mod_cast this
    exact_mod_cast this
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hρ
  have hr : (r : ℝ) < 1 := by exact_mod_cast hr2
  have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (by positivity) (by nlinarith : (r : ℝ) ^ 2 < 1)).mul_left
      ‖Q‖) ?_
  filter_upwards [eventually_norm_pow_le hr1] with k hk
  unfold steinTerm
  rw [← conjTranspose_pow]
  calc ‖(A ^ k)ᴴ * Q * A ^ k‖ ≤ ‖(A ^ k)ᴴ‖ * ‖Q‖ * ‖A ^ k‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖Q‖ * (‖A ^ k‖ * ‖A ^ k‖) := by rw [frobenius_norm_conjTranspose]; ring
    _ ≤ ‖Q‖ * ((r : ℝ) ^ k * (r : ℝ) ^ k) := by gcongr
    _ = ‖Q‖ * ((r : ℝ) ^ 2) ^ k := by ring

/-- The Stein series `X = ∑ₖ (Aᴴ)ᵏ Q Aᵏ`. -/
noncomputable def stein (A Q : Matrix n n ℂ) : Matrix n n ℂ := ∑' k, steinTerm A Q k

/-- **The Stein (discrete Lyapunov) equation** `X - Aᴴ X A = Q` is solved by the Stein series
whenever every eigenvalue of `A` has modulus `< 1`. -/
theorem stein_sub [Nonempty n] {A : Matrix n n ℂ} (hA : ∀ z ∈ spectrum ℂ A, ‖z‖ < 1)
    (Q : Matrix n n ℂ) : stein A Q - Aᴴ * stein A Q * A = Q := by
  have hs := summable_steinTerm hA Q
  have e : Aᴴ * stein A Q * A = ∑' k, steinTerm A Q (k + 1) := by
    unfold stein
    rw [← hs.tsum_mul_left, ← (hs.mul_left _).tsum_mul_right]
    congr 1
    funext k
    simp only [steinTerm]
    rw [pow_succ' Aᴴ, pow_succ A]
    simp only [Matrix.mul_assoc]
  rw [e, stein, hs.tsum_eq_zero_add]
  simp [steinTerm]

/-- With `Q ≻ 0`, the Stein solution is positive definite. -/
theorem posDef_stein [Nonempty n] {A : Matrix n n ℂ} (hA : ∀ z ∈ spectrum ℂ A, ‖z‖ < 1)
    {Q : Matrix n n ℂ} (hQ : Q.PosDef) : (stein A Q).PosDef := by
  have hs := summable_steinTerm hA Q
  have hterm : ∀ k, (steinTerm A Q k).PosSemidef := fun k => by
    unfold steinTerm
    rw [← conjTranspose_pow]
    exact hQ.posSemidef.conjTranspose_mul_mul_same _
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · unfold stein IsHermitian
    rw [conjTranspose_tsum]
    exact congrArg tsum (funext fun k => (hterm k).1)
  · let g : Matrix n n ℂ →+ ℂ :=
      { toFun := fun M => star x ⬝ᵥ (M *ᵥ x)
        map_zero' := by simp
        map_add' := fun M N => by simp [add_mulVec, dotProduct_add] }
    have hg : Continuous g := by
      change Continuous fun M : Matrix n n ℂ => star x ⬝ᵥ (M *ᵥ x)
      fun_prop
    have hsum := hs.hasSum.map g hg
    have hre := Complex.hasSum_re hsum
    have him := Complex.hasSum_im hsum
    have hnn : ∀ k, 0 ≤ g (steinTerm A Q k) := fun k => (hterm k).dotProduct_mulVec_nonneg x
    have h0 : 0 < g (steinTerm A Q 0) := by
      change 0 < star x ⬝ᵥ (steinTerm A Q 0 *ᵥ x)
      simpa [steinTerm] using hQ.dotProduct_mulVec_pos hx
    rw [Complex.pos_iff]
    constructor
    · refine lt_of_lt_of_le (Complex.pos_iff.mp h0).1 ?_
      exact le_hasSum hre 0 fun k _ => (Complex.nonneg_iff.mp (hnn k)).1
    · have : (fun k => (g (steinTerm A Q k)).im) = fun _ => 0 :=
        funext fun k => (Complex.nonneg_iff.mp (hnn k)).2.symm
      rw [Function.comp_def, this] at him
      exact (him.unique hasSum_zero).symm

/-- **Lyapunov's stability criterion** (discrete time): all eigenvalues of `A` have modulus `< 1`
iff the Stein equation `X - Aᴴ X A = 1` has a positive definite solution. -/
theorem stable_iff_exists_stein [Nonempty n] (A : Matrix n n ℂ) :
    (∀ z ∈ spectrum ℂ A, ‖z‖ < 1) ↔ ∃ X : Matrix n n ℂ, X.PosDef ∧ X - Aᴴ * X * A = 1 :=
  ⟨fun hA => ⟨stein A 1, posDef_stein hA PosDef.one, stein_sub hA 1⟩,
    fun ⟨_, hX, h⟩ _ hz => norm_lt_one_of_stein hX PosDef.one h hz⟩

end Matrix

end SpectralRadiusPow
