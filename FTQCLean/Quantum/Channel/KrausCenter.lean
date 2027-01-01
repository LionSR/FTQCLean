/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Diamond.IndependentNoise
import QICLean.Analysis.FunctionalCalculus.ShiftedDensityPowers
import FTQCLean.Quantum.Register.MatrixIdentities

/-!
# Centering a Kraus family at a scalar vector

For a trace-preserving family `K` the least `a` for which
`∑ j, (K j - c j • 1)ᴴ * (K j - c j • 1) ≤ a • 1` for some vector `c` is exactly
the worst-input entanglement infidelity. Project the origin onto the convex set of
vectors of Kraus expectations. The same vector works for every input, with no
dimensional penalty or change of Kraus representation. Compare Fung and Chau,
[arXiv:1404.3309, Eq. (12) and Lemma 3](https://arxiv.org/abs/1404.3309), in the
square-root fidelity convention. The projection argument also includes zero fidelity.

The same vector determines an exact two-branch realization. Compare
[Gottesman, Lemma 1.3](https://www.cs.umd.edu/~dgottesm/QECCbook-2024.pdf) and
[Carignan-Dugas et al., Definition 2](https://arxiv.org/abs/1904.08897). We retain
both branches. The complementary branch is controlled by the operator sum of squares,
which can be smaller than a sum of squared operator norms. The unmarked component is
selected by the minimizing input, independently of any eigenbasis of the Choi matrix.
-/

open Finset Matrix IndependentNoise
open scoped ComplexOrder MatrixOrder InnerProductSpace Matrix.Norms.L2Operator Kronecker

namespace KrausCenter

variable {k J : Type} [Fintype k] [Fintype J]

/-- The vector of Kraus expectations. Its squared norm is entanglement fidelity. -/
noncomputable def center (K : J → Matrix k k ℂ) (ρ : Matrix k k ℂ) : EuclideanSpace ℂ J :=
  WithLp.toLp 2 (fun j => (ρ * K j).trace)

/-- A single vector of expectations supporting the whole convex set. -/
theorem exists_center [Nonempty k] (K : J → Matrix k k ℂ) :
    ∃ ρ : Matrix k k ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ σ : Matrix k k ℂ, σ.PosSemidef → σ.trace = 1 →
        ‖center K ρ‖ ^ 2 ≤ ⟪center K ρ, center K σ⟫_ℝ := by
  let S := {ρ : Matrix k k ℂ | ρ.PosSemidef ∧ ρ.trace = 1}
  have hcont : Continuous (center K) := by
    unfold center
    fun_prop
  have hconv : Convex ℝ (center K '' S) := by
    rintro _ ⟨ρ, ⟨hρ, htr⟩, rfl⟩ _ ⟨σ, ⟨hσ, hts⟩, rfl⟩ a b ha hb hab
    refine ⟨a • ρ + b • σ, ⟨(hρ.smul ha).add (hσ.smul hb), ?_⟩, ?_⟩
    · rw [trace_add, trace_smul, trace_smul, htr, hts, ← add_smul, hab, one_smul]
    · ext j
      simp only [center, WithLp.ofLp_toLp, Matrix.add_mul, Matrix.smul_mul, trace_add,
        trace_smul, PiLp.add_apply, PiLp.smul_apply]
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (setOf_posSemidef_trace_eq_one_nonempty.image (center K))
    (isCompact_setOf_posSemidef_trace_eq_one.image hcont).isComplete hconv 0
  have h := (norm_eq_iInf_iff_real_inner_le_zero hconv hv).mp hmin
  obtain ⟨ρ, ⟨hρ, htr⟩, rfl⟩ := hv
  refine ⟨ρ, hρ, htr, fun σ hσ hts => ?_⟩
  have h' := h _ ⟨σ, ⟨hσ, hts⟩, rfl⟩
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h'
  linarith

variable [DecidableEq k]

/-- The squared remainder, as an operator on the input register. -/
noncomputable def residual (K : J → Matrix k k ℂ) (c : J → ℂ) : Matrix k k ℂ :=
  ∑ j, (K j - c j • 1)ᴴ * (K j - c j • 1)

theorem residual_nonneg (K : J → Matrix k k ℂ) (c : J → ℂ) :
    0 ≤ residual K c :=
  sum_nonneg fun _ _ => (posSemidef_conjTranspose_mul_self _).nonneg

/-- Testing the matrix order against normalized states suffices. -/
theorem le_smul_one_iff {A : Matrix k k ℂ} (hA : A.IsHermitian) {a : ℝ} :
    A ≤ a • (1 : Matrix k k ℂ) ↔ ∀ ρ : Matrix k k ℂ, ρ.PosSemidef → ρ.trace = 1 →
      (ρ * A).trace.re ≤ a := by
  have aux (ρ : Matrix k k ℂ) (ht : ρ.trace = 1) :
      (ρ * (a • (1 : Matrix k k ℂ) - A)).trace.re = a - (ρ * A).trace.re := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, ht]
    simp
  rw [Matrix.le_iff]
  constructor
  · intro h ρ hρ ht
    exact sub_nonneg.mp ((aux ρ ht) ▸ hρ.re_trace_mul_nonneg h)
  intro h
  have hH : (a • (1 : Matrix k k ℂ) - A).IsHermitian :=
    (isHermitian_one.smul (show IsSelfAdjoint a from rfl)).sub hA
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro i
  let x := hH.eigenvectorBasis i
  have ht : (vecMulVec x.ofLp (star x.ofLp)).trace = 1 := by
    rw [trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, show ‖x‖ = 1 from hH.eigenvectorBasis.orthonormal.1 i]
    simp
  have hx := sub_nonneg.mpr (h _ (posSemidef_vecMulVec_self_star _) ht)
  rw [← aux _ ht, vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec] at hx
  rw [hH.eigenvalues_eq]
  exact hx

variable {K : J → Matrix k k ℂ} {ρ : Matrix k k ℂ}

/-- Expected squared size after subtracting a fixed vector of scalars. -/
theorem trace_residual (hK : ∑ j, (K j)ᴴ * K j = 1) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (c : EuclideanSpace ℂ J) :
    (ρ * residual K c.ofLp).trace.re = 1 + ‖c‖ ^ 2 - 2 * ⟪c, center K ρ⟫_ℝ := by
  have h₁ : ∑ j, (ρ * ((K j)ᴴ * K j)).trace.re = 1 := by
    rw [← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, hK, Matrix.mul_one, ht, Complex.one_re]
  rw [residual, Matrix.mul_sum, trace_sum, Complex.re_sum, PiLp.inner_apply,
    EuclideanSpace.norm_sq_eq,
    ← h₁, ← sum_add_distrib, Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hc : (ρ * (K j)ᴴ).trace = star (ρ * K j).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hρ.isHermitian.eq, trace_mul_comm]
  simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    trace_sub, trace_smul, hc, ht, center, WithLp.ofLp_toLp, smul_eq_mul,
    real_inner_eq_re_inner ℂ, RCLike.inner_apply, RCLike.re_to_complex, Complex.star_def,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.sq_norm, Complex.normSq_apply, mul_one]
  ring

/-- The cost at each test state is the entanglement infidelity plus a squared distance. -/
theorem trace_residual_eq (hK : ∑ j, (K j)ᴴ * K j = 1) (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) (c : EuclideanSpace ℂ J) :
    (ρ * residual K c.ofLp).trace.re = 1 - ‖center K ρ‖ ^ 2 + ‖c - center K ρ‖ ^ 2 := by
  rw [trace_residual hK hρ ht, norm_sub_sq_real]
  ring

/-- The center can be chosen as the Kraus expectations of a single state.
This keeps the center accessible through a purification of that state. -/
theorem exists_state_residual_le [Nonempty k] (hK : ∑ j, (K j)ᴴ * K j = 1) {a : ℝ}
    (h : ∀ ρ : Matrix k k ℂ, ρ.PosSemidef → ρ.trace = 1 → 1 - ‖center K ρ‖ ^ 2 ≤ a) :
    ∃ ρ : Matrix k k ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ‖center K ρ‖ ^ 2 ≤ 1 ∧ 1 - ‖center K ρ‖ ^ 2 ≤ a ∧
      residual K (center K ρ).ofLp ≤ a • (1 : Matrix k k ℂ) := by
  obtain ⟨ρ, hρ, ht, hmin⟩ := exists_center K
  have hp := nonneg_iff_posSemidef.mp (residual_nonneg K (center K ρ).ofLp)
  refine ⟨ρ, hρ, ht, ?_, h ρ hρ ht, (le_smul_one_iff hp.isHermitian).mpr ?_⟩
  · have h₀ := hρ.re_trace_mul_nonneg hp
    rw [trace_residual_eq hK hρ ht, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero] at h₀
    exact sub_nonneg.mp h₀
  · intro σ hσ hs
    rw [trace_residual hK hσ hs]
    linarith [h ρ hρ ht, hmin σ hσ hs]

/-- A scalar split achieving the worst-case infidelity bound while retaining
at least `1 - a` of the scalar probability. This controls the difference between
the scalar channel and the identity in addition to controlling the residual. -/
theorem exists_centered_residual_le [Nonempty k] (hK : ∑ j, (K j)ᴴ * K j = 1) {a : ℝ}
    (h : ∀ ρ : Matrix k k ℂ, ρ.PosSemidef → ρ.trace = 1 → 1 - ‖center K ρ‖ ^ 2 ≤ a) :
    ∃ c : J → ℂ, ∑ j, ‖c j‖ ^ 2 ≤ 1 ∧ 1 - ∑ j, ‖c j‖ ^ 2 ≤ a ∧
      residual K c ≤ a • (1 : Matrix k k ℂ) := by
  obtain ⟨ρ, -, -, hc, hf, he⟩ := exists_state_residual_le hK h
  exact ⟨(center K ρ).ofLp, by rwa [← EuclideanSpace.norm_sq_eq],
    by rwa [← EuclideanSpace.norm_sq_eq], he⟩

/-- **Optimal simultaneous scalar approximation.** Any Kraus representation admits a
scalar split with squared operator error `a` iff entanglement infidelity is bounded by
`a` on all inputs (mixed inputs included). -/
theorem exists_residual_le_iff [Nonempty k] (hK : ∑ j, (K j)ᴴ * K j = 1) {a : ℝ} :
    (∃ c : J → ℂ, ∑ j, ‖c j‖ ^ 2 ≤ 1 ∧ residual K c ≤ a • (1 : Matrix k k ℂ)) ↔
      ∀ ρ : Matrix k k ℂ, ρ.PosSemidef → ρ.trace = 1 → 1 - ‖center K ρ‖ ^ 2 ≤ a := by
  constructor
  · rintro ⟨c, -, hc⟩ ρ hρ ht
    have h := (le_smul_one_iff (nonneg_iff_posSemidef.mp (residual_nonneg K c)).isHermitian).mp
      hc ρ hρ ht
    let v : EuclideanSpace ℂ J := WithLp.toLp 2 c
    change (ρ * residual K v.ofLp).trace.re ≤ a at h
    rw [trace_residual_eq hK hρ ht] at h
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) h
  intro h
  obtain ⟨c, hc, -, he⟩ := exists_centered_residual_le hK h
  exact ⟨c, hc, he⟩

/-- A purification with the reference on the right, as in `blockExt`. -/
theorem exists_vector (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ x : k × k → ℂ, star x ⬝ᵥ x = 1 ∧
      ∀ A : Matrix k k ℂ, star x ⬝ᵥ ((A ⊗ₖ (1 : Matrix k k ℂ)) *ᵥ x) = (ρ * A).trace := by
  let B := CFC.sqrt ρ
  have hB : B * Bᴴ = ρ := by
    rw [(show B.IsHermitian from (CFC.sqrt_nonneg ρ).isSelfAdjoint).eq]
    exact CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  let x : k × k → ℂ := fun p => B p.1 p.2
  have h (A : Matrix k k ℂ) :
      star x ⬝ᵥ ((A ⊗ₖ (1 : Matrix k k ℂ)) *ᵥ x) = (ρ * A).trace := by
    have hmul (i a : k) : ((A ⊗ₖ (1 : Matrix k k ℂ)) *ᵥ x) (i, a) = (A * B) i a := by
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
        Matrix.one_apply,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, x,
        Matrix.mul_apply]
    rw [← hB, trace_mul_cycle]
    simp only [dotProduct, Fintype.sum_prod_type, hmul, Matrix.trace, diag_apply, Matrix.mul_apply,
      conjTranspose_apply, Pi.star_apply, x]
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => mul_comm _ _
  refine ⟨x, ?_, h⟩
  simpa only [one_kronecker_one, one_mulVec, Matrix.mul_one, ht] using h 1

/-- Probability of passing the rank-one input test, after a Kraus sandwich. -/
theorem trace_projector_mul_sandwich {n : Type} [Fintype n] (x : n → ℂ) (A : Matrix n n ℂ) :
    (vecMulVec x (star x) * (A * vecMulVec x (star x) * Aᴴ)).trace.re =
      ‖star x ⬝ᵥ (A *ᵥ x)‖ ^ 2 := by
  rw [mul_vecMulVec, vecMulVec_mul (A *ᵥ x), ← star_mulVec, vecMulVec_mul_vecMulVec,
    trace_vecMulVec, dotProduct_smul, smul_eq_mul]
  have h : x ⬝ᵥ star (A *ᵥ x) = star (star x ⬝ᵥ (A *ᵥ x)) := by
    simp [dotProduct, mul_comm]
  rw [h, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

/-- Test on any density matrix with a same-size reference. -/
theorem traceDistance_le_half_diamondNorm (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ)
    {P : Matrix (k × k) (k × k) ℂ} (hp : P.PosSemidef) (htP : P.trace = 1) :
    traceDistance P (blockExt Φ k P) ≤ diamondNorm (Φ - LinearMap.id) / 2 := by
  rw [traceDistance_comm, traceDistance, ← rectangularTraceNorm_eq_re_trace_abs]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  have htest := le_diamondNorm (Φ - LinearMap.id)
    (show rectangularTraceNorm P ≤ 1 by
      rw [rectangularTraceNorm_eq_re_trace_of_posSemidef hp, htP, Complex.one_re])
  rwa [blockExt_sub_map, blockExt_id] at htest

omit [DecidableEq k] in
/-- A single rank-one test for the entanglement fidelities of every channel
on a given input. -/
theorem purified_test (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ P : Matrix (k × k) (k × k) ℂ, IsStarProjection P ∧ P.trace = 1 ∧
      ∀ E : KrausFamily k k, (P * blockExt E.map k P).trace.re = ‖center E.op ρ‖ ^ 2 := by
  classical
  obtain ⟨x, hx, htest⟩ := exists_vector hρ ht
  let P := vecMulVec x (star x)
  have hp : P.PosSemidef := posSemidef_vecMulVec_self_star x
  have htP : P.trace = 1 := by rw [trace_vecMulVec, dotProduct_comm, hx]
  have hi : P * P = P := by
    unfold P
    rw [vecMulVec_mul_vecMulVec, hx, one_smul]
  have hproj : IsStarProjection P := ⟨hi, hp.isHermitian⟩
  refine ⟨P, hproj, htP, fun E => ?_⟩
  rw [blockExt_kraus, Matrix.mul_sum, trace_sum, Complex.re_sum, EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [trace_projector_mul_sandwich, htest]
  rfl

/-- Testing the amplified channel against the input purification gives the exact
factor `1/2` for a trace-preserving map. -/
theorem one_sub_center_sq_le_diamondNorm {E : KrausFamily k k} (hE : E.IsTP)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    1 - ‖center E.op ρ‖ ^ 2 ≤ diamondNorm (E.map - LinearMap.id) / 2 := by
  obtain ⟨P, hproj, htP, htest⟩ := purified_test hρ ht
  have hp := nonneg_iff_posSemidef.mp hproj.nonneg
  have hi : P * P = P := hproj.isIdempotentElem
  have he := htest E
  have htr : P.trace = (blockExt E.map k P).trace := by
    rw [← KrausFamily.map_ampl, KrausFamily.trace_map (hE.ampl k)]
  have h := re_trace_mul_sub_le_traceDistance hp.isHermitian
    (posSemidef_blockExt E hp).isHermitian htr hproj.nonneg hproj.le_one
  rw [hi, he, htP, Complex.one_re] at h
  exact h.trans (traceDistance_le_half_diamondNorm E.map hp htP)

/-- The bound for any Kraus representation, including Kraus families on an entire
register obtained by tensoring a small channel with the identity. -/
theorem exists_residual_le_of_diamond [Nonempty k] (hK : ∑ j, (K j)ᴴ * K j = 1)
    {a : ℝ} (h : diamondNorm ((KrausFamily.mk J K).map - LinearMap.id) / 2 ≤ a) :
    ∃ c : J → ℂ, ∑ j, ‖c j‖ ^ 2 ≤ 1 ∧ residual K c ≤ a • (1 : Matrix k k ℂ) :=
  (exists_residual_le_iff hK).mpr fun _ hρ ht =>
    (one_sub_center_sq_le_diamondNorm (E := KrausFamily.mk J K) hK hρ ht).trans h

omit [DecidableEq k] in
private theorem unit_of_dot {k : Type} [Fintype k] {x : k → ℂ}
    (hx : star x ⬝ᵥ x = 1) : ‖WithLp.toLp 2 x‖ = 1 := by
  have h : ‖WithLp.toLp 2 x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp, Matrix.sum_norm_sq_eq_re_dotProduct,
      hx, Complex.one_re]
  nlinarith [norm_nonneg (WithLp.toLp 2 x)]

/-- For a coherent error the *square* of the half-diamond error suffices as the
infidelity bound. The estimate is invariant under a global phase on `U`. -/
theorem one_sub_norm_trace_sq_le_diamond_sq {U : Matrix k k ℂ} (hU : Uᴴ * U = 1)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    1 - ‖(ρ * U).trace‖ ^ 2 ≤ (diamondNorm (sandwich U U - LinearMap.id) / 2) ^ 2 := by
  obtain ⟨x, hx, htest⟩ := exists_vector hρ ht
  let P := vecMulVec x (star x)
  have hp : P.PosSemidef := posSemidef_vecMulVec_self_star x
  have htP : P.trace = 1 := by rw [trace_vecMulVec, dotProduct_comm, hx]
  let A := U ⊗ₖ (1 : Matrix k k ℂ)
  have hA : Aᴴ * A = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hU, Matrix.one_mul,
      one_kronecker_one]
  let u : EuclideanSpace ℂ (k × k) := WithLp.toLp 2 x
  let v : EuclideanSpace ℂ (k × k) := WithLp.toLp 2 (A *ᵥ x)
  have hu : ‖u‖ = 1 := unit_of_dot hx
  have hv : ‖v‖ = 1 := by
    apply unit_of_dot (x := v.ofLp)
    change star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = 1
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hA, one_mulVec, hx]
  have he : ⟪u, v⟫_ℂ = (ρ * U).trace := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact htest U
  have h := traceDistance_le_half_diamondNorm (sandwich U U) hp htP
  have h' : blockExt (sandwich U U) k P = vecMulVec v.ofLp (star v.ofLp) := by
    rw [blockExt_sandwich, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
  rw [h'] at h
  change traceDistance (vecMulVec u.ofLp (star u.ofLp)) _ ≤ _ at h
  rw [traceDistance_vecMulVec_eq hu hv, he] at h
  exact (Real.sqrt_le_iff.mp h).2

/-- The simultaneous scalar approximation at coherent strength. -/
theorem exists_residual_le_of_unitary [Nonempty k] {U : Matrix k k ℂ} (hU : Uᴴ * U = 1)
    {η : ℝ} (h : diamondNorm (sandwich U U - LinearMap.id) / 2 ≤ η) :
    ∃ c : Unit → ℂ, ∑ j, ‖c j‖ ^ 2 ≤ 1 ∧
      residual (fun _ : Unit => U) c ≤ η ^ 2 • (1 : Matrix k k ℂ) := by
  refine (exists_residual_le_iff (K := fun _ : Unit => U) (by simpa using hU)).mpr
    fun ρ hρ ht => ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_unique]
  exact (one_sub_norm_trace_sq_le_diamond_sq hU hρ ht).trans
    (pow_le_pow_left₀ (div_nonneg (diamondNorm_nonneg _) zero_le_two) h 2)

section Branch

/-- Unnormalized Kraus operator selected by the vector `c` in the environment. -/
def average (K : J → Matrix k k ℂ) (c : J → ℂ) : Matrix k k ℂ :=
  ∑ j, star (c j) • K j

private theorem applied_dyad (K : J → Matrix k k ℂ) (c : J → ℂ)
    {u : k × k → ℂ} (hu : star u ⬝ᵥ u = 1)
    (hc : ∀ j, star u ⬝ᵥ ((K j ⊗ₖ (1 : Matrix k k ℂ)) *ᵥ u) = c j)
    (v : k × k → ℂ) (t : ℂ) :
    blockExt ((KrausFamily.mk J K).map - t • LinearMap.id) k
        (vecMulVec v (star u)) *ᵥ u =
      ((average K c - t • 1) ⊗ₖ (1 : Matrix k k ℂ)) *ᵥ v := by
  have h1 (A : Matrix (k × k) (k × k) ℂ) :
      (A * vecMulVec v (star u) * Aᴴ) *ᵥ u =
        star (star u ⬝ᵥ (A *ᵥ u)) • (A *ᵥ v) := by
    rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, vecMulVec_mulVec]
    have h : star (A *ᵥ u) ⬝ᵥ u = star (star u ⬝ᵥ (A *ᵥ u)) := by
      simp [dotProduct, mul_comm]
    rw [h]
    ext i
    exact mul_comm _ _
  have h2 : (average K c - t • 1) ⊗ₖ (1 : Matrix k k ℂ) =
      (∑ j, star (c j) • (K j ⊗ₖ (1 : Matrix k k ℂ))) - t • 1 := by
    have hd : ∀ A B : Matrix k k ℂ, (A - B) ⊗ₖ (1 : Matrix k k ℂ) =
        A ⊗ₖ (1 : Matrix k k ℂ) - B ⊗ₖ (1 : Matrix k k ℂ) := by
      intro A B
      ext i j
      simp only [kroneckerMap_apply, Matrix.sub_apply, sub_mul]
    rw [hd, smul_kronecker, one_kronecker_one]
    congr 1
    ext i j
    simp only [average, kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, sum_mul,
      smul_eq_mul, mul_assoc]
  rw [blockExt_sub_map, blockExt_smul_map, blockExt_id, sub_mulVec, smul_mulVec,
    vecMulVec_mulVec, hu, MulOpposite.op_one, one_smul, blockExt_kraus, sum_mulVec, h2,
    sub_mulVec, sum_mulVec, smul_mulVec, one_mulVec]
  exact congrArg (· - t • v) (sum_congr rfl fun j _ => by rw [h1, hc, smul_mulVec])

/-- A dimension-independent bound on the environment component chosen by an
arbitrary input `ρ`. Use a rank-one operator between two different purifications,
then contract its image on the right with the purification of `ρ`. -/
theorem average_le (K : J → Matrix k k ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (t : ℂ) :
    let A := average K (center K ρ).ofLp - t • 1
    Aᴴ * A ≤ diamondNorm ((KrausFamily.mk J K).map - t • LinearMap.id) ^ 2 •
      (1 : Matrix k k ℂ) := by
  obtain ⟨u, hu, hc⟩ := exists_vector hρ ht
  intro A
  refine (le_smul_one_iff (isHermitian_conjTranspose_mul_self A)).mpr ?_
  intro σ hσ hs
  obtain ⟨v, hv, htest⟩ := exists_vector hσ hs
  let L := vecMulVec v (star u)
  have hL : rectangularTraceNorm L = 1 :=
    rectangularTraceNorm_euclideanOuterProduct_of_unit (WithLp.toLp 2 v) (WithLp.toLp 2 u)
      (unit_of_dot hv) (unit_of_dot hu)
  let Φ := (KrausFamily.mk J K).map - t • LinearMap.id
  have h := sum_norm_sq_mulVec_le_traceNorm (blockExt Φ k L) u
  have hv' : blockExt Φ k L *ᵥ u = (A ⊗ₖ (1 : Matrix k k ℂ)) *ᵥ v :=
    applied_dyad K _ hu (fun j => hc (K j)) v t
  rw [hv', Matrix.sum_norm_sq_eq_re_dotProduct, Matrix.sum_norm_sq_eq_re_dotProduct, hu,
    Complex.one_re, mul_one, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    htest] at h
  exact h.trans (pow_le_pow_left₀ (rectangularTraceNorm_nonneg _) (le_diamondNorm Φ hL.le) 2)

/-- Two Kraus branches from orthogonally projecting the environment onto a
direction `c`. Using two copies of the index avoids choosing a basis of the
orthogonal complement. -/
def branch (K : J → Matrix k k ℂ) (c : J → ℂ) (H : Matrix k k ℂ)
    (i : Bool × J) : Matrix k k ℂ :=
  if i.1 then c i.2 • H else K i.2 - c i.2 • H

/-- The scalar vector after the environmental projection. -/
def branchCenter (c : J → ℂ) (i : Bool × J) : ℂ := if i.1 then c i.2 else 0

theorem branchCenter_sq (c : J → ℂ) :
    ∑ i, ‖branchCenter c i‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  simp [Fintype.sum_prod_type, branchCenter]

omit [DecidableEq k] [Fintype k] in
theorem average_sub (K : J → Matrix k k ℂ) (c : J → ℂ) (H : Matrix k k ℂ) :
    average (fun j => K j - c j • H) c =
      average K c - ((∑ j, ‖c j‖ ^ 2 : ℝ) : ℂ) • H := by
  simp only [average, smul_sub, sum_sub_distrib, smul_smul, ← sum_smul,
    Complex.star_def, Complex.normSq_eq_conj_mul_self.symm, Complex.sq_norm, Complex.ofReal_sum]

omit [DecidableEq k] in
private theorem split_sandwich {B : J → Matrix k k ℂ} {c : J → ℂ}
    (hb : average B c = 0) (H X : Matrix k k ℂ) :
    ∑ j, (B j + c j • H)ᴴ * X * (B j + c j • H) =
      (∑ j, (B j)ᴴ * X * B j) + ∑ j, (c j • H)ᴴ * X * (c j • H) := by
  have ha : ∑ j, (c j • H)ᴴ * X * B j = 0 := by
    calc
      _ = Hᴴ * X * average B c := by
        rw [average, Matrix.mul_sum]
        simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
      _ = _ := by rw [hb, Matrix.mul_zero]
  have hh : ∑ j, (B j)ᴴ * X * (c j • H) = 0 := by
    have hc : ∑ j, c j • (B j)ᴴ = 0 := by
      simpa only [average, conjTranspose_sum, conjTranspose_smul, star_star, conjTranspose_zero]
        using congrArg Matrix.conjTranspose hb
    simp only [Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.sum_mul, hc, Matrix.zero_mul]
  simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, sum_add_distrib,
    ha, hh, zero_add, add_zero]

variable {c : J → ℂ} {H : Matrix k k ℂ}

omit [DecidableEq k] in
/-- Projection in the environment leaves the channel unchanged. -/
theorem map_branch (h : average (fun j => K j - c j • H) c = 0) :
    (KrausFamily.mk (Bool × J) (branch K c H)).map = (KrausFamily.mk J K).map := by
  let B := fun j => K j - c j • H
  have ha : average (fun j => (B j)ᴴ) (star c) = 0 := by
    simpa only [average, Pi.star_apply, star_star, conjTranspose_sum, conjTranspose_smul,
      conjTranspose_zero, B] using congrArg Matrix.conjTranspose h
  apply LinearMap.ext
  intro X
  have he := split_sandwich ha Hᴴ X
  have hi (j : J) : (B j)ᴴ + star (c j) • Hᴴ = (K j)ᴴ := by
    simp [B]
  change ∑ i, branch K c H i * X * (branch K c H i)ᴴ = ∑ j, K j * X * (K j)ᴴ
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp only [Pi.star_apply, hi, conjTranspose_smul, conjTranspose_conjTranspose, star_star] at he
  simpa only [branch, Bool.false_eq_true, ite_false, ite_true, B, conjTranspose_smul] using he.symm

omit [DecidableEq k] in
theorem complete_branch (h : average (fun j => K j - c j • H) c = 0) :
    ∑ i, (branch K c H i)ᴴ * branch K c H i = ∑ j, (K j)ᴴ * K j := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simpa only [branch, Bool.false_eq_true, ite_false, ite_true, Matrix.mul_one,
    sub_add_cancel] using (split_sandwich h H 1).symm

/-- The original residual is exactly the sum of the marked branch energy
and the remaining unmarked energy. -/
theorem residual_branch (h : average (fun j => K j - c j • H) c = 0) :
    residual (branch K c H) (branchCenter c) = residual K c := by
  have he := split_sandwich h (H - 1) 1
  have hi (j : J) : K j - c j • H + c j • (H - 1) = K j - c j • 1 := by
    rw [smul_sub]; abel
  rw [residual, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp only [hi, Matrix.mul_one] at he
  simp only [smul_sub] at he
  simpa only [branch, branchCenter, Bool.false_eq_true, ite_false, ite_true, zero_smul,
    sub_zero, residual] using he.symm

theorem unmarked_energy (K : J → Matrix k k ℂ) (c : J → ℂ) (H : Matrix k k ℂ) :
    ∑ j, (branch K c H (true, j) - c j • 1)ᴴ * (branch K c H (true, j) - c j • 1) =
      (∑ j, ‖c j‖ ^ 2) • ((H - 1)ᴴ * (H - 1)) := by
  rw [sum_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [branch, ite_eq_left rfl, ← smul_sub, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
  ext i l
  simp [Complex.real_smul]

/-- The Kraus regression coefficient along a nonzero environmental vector. -/
noncomputable def principal (K : J → Matrix k k ℂ) (c : J → ℂ) : Matrix k k ℂ :=
  (∑ j, ‖c j‖ ^ 2)⁻¹ • average K c

omit [Fintype k] [DecidableEq k] in
theorem average_principal (K : J → Matrix k k ℂ) (c : J → ℂ) (hc : 0 < ∑ j, ‖c j‖ ^ 2) :
    average (fun j => K j - c j • principal K c) c = 0 := by
  rw [average_sub, Complex.coe_smul, principal, smul_inv_smul₀ hc.ne', sub_self]

private theorem diamond_sub_scalar (K : J → Matrix k k ℂ) (f : ℝ) (hf : f ≤ 1) :
    diamondNorm ((KrausFamily.mk J K).map - (f : ℂ) • LinearMap.id) ≤
      diamondNorm ((KrausFamily.mk J K).map - LinearMap.id) + (1 - f) := by
  have he : (KrausFamily.mk J K).map - (f : ℂ) • LinearMap.id =
      ((KrausFamily.mk J K).map - LinearMap.id) + ((1 - f : ℝ) : ℂ) • LinearMap.id := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  rw [he]
  refine (diamondNorm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [diamondNorm_smul, Complex.norm_of_nonneg (sub_nonneg.mpr hf)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hf) diamondNorm_id_le

theorem principal_energy (K : J → Matrix k k ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hf : ‖center K ρ‖ ^ 2 ≤ 1) (hf' : 0 < ‖center K ρ‖ ^ 2) :
    let c := (center K ρ).ofLp
    let f := ‖center K ρ‖ ^ 2
    let L := branch K c (principal K c)
    ∑ j, (L (true, j) - c j • 1)ᴴ * (L (true, j) - c j • 1) ≤
      (f⁻¹ * (diamondNorm ((KrausFamily.mk J K).map - LinearMap.id) + (1 - f)) ^ 2) •
        (1 : Matrix k k ℂ) := by
  intro c f L
  have hcf : ∑ j, ‖c j‖ ^ 2 = f := (EuclideanSpace.norm_sq_eq _).symm
  have he : principal K c - 1 = f⁻¹ • (average K c - (f : ℂ) • 1) := by
    rw [principal, hcf, smul_sub, Complex.coe_smul, inv_smul_smul₀ hf'.ne']
  rw [unmarked_energy, hcf, he, conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_inv_smul₀ hf'.ne', mul_smul]
  refine smul_le_smul_of_nonneg_left ((average_le K hρ ht (f : ℂ)).trans ?_)
    (inv_nonneg.mpr hf'.le)
  exact smul_le_smul_of_nonneg_right
    (pow_le_pow_left₀ (diamondNorm_nonneg _) (diamond_sub_scalar K _ hf) 2)
    (nonneg_iff_posSemidef.mpr PosSemidef.one)

/-- A site without an environmental mark can be charged either its full
infidelity or a quadratic function of the errors. -/
noncomputable def quietEnergy (δ ε : ℝ) : ℝ := min ε ((1 - ε)⁻¹ * (2 * δ + ε) ^ 2)

theorem quietEnergy_nonneg {δ ε : ℝ} (hε : 0 ≤ ε) (hs : ε < 1) :
    0 ≤ quietEnergy δ ε :=
  le_min hε (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hs.le)) (sq_nonneg _))

theorem unmarked_le_residual (h : average (fun j => K j - c j • H) c = 0) :
    ∑ j, (branch K c H (true, j) - c j • 1)ᴴ * (branch K c H (true, j) - c j • 1) ≤
      residual K c := by
  rw [← residual_branch h, residual, Fintype.sum_prod_type, Fintype.sum_bool]
  refine le_add_of_le_of_nonneg ?_
    (sum_nonneg fun _ _ => (posSemidef_conjTranspose_mul_self _).nonneg)
  simp [branchCenter]

/-- **Two simultaneous Kraus bounds.** For half-diamond error at most `δ`
and worst-case entanglement infidelity at most `ε < 1`, choose a single
orthogonal splitting of the environment. The total centered residual has
energy at most `ε`, and its unmarked part has energy at most `min ε ((2δ+ε)²/(1−ε))`.
Both are matrix inequalities with no dimension or Kraus-rank factor.
The branch map and support are obtained from `branch` using linear combinations
of the original Kraus operators. -/
theorem exists_principal [Nonempty k] (hK : ∑ j, (K j)ᴴ * K j = 1) {δ ε : ℝ}
    (hδ : diamondNorm ((KrausFamily.mk J K).map - LinearMap.id) / 2 ≤ δ)
    (hε : ∀ ρ : Matrix k k ℂ, ρ.PosSemidef → ρ.trace = 1 → 1 - ‖center K ρ‖ ^ 2 ≤ ε)
    (hε' : ε < 1) :
    ∃ c : J → ℂ, 0 < ∑ j, ‖c j‖ ^ 2 ∧ ∑ j, ‖c j‖ ^ 2 ≤ 1 ∧
      residual K c ≤ ε • (1 : Matrix k k ℂ) ∧
      let L := branch K c (principal K c)
      ∑ j, (L (true, j) - c j • 1)ᴴ * (L (true, j) - c j • 1) ≤
        quietEnergy δ ε • (1 : Matrix k k ℂ) := by
  obtain ⟨ρ, hρ, ht, hf, hf', hr⟩ := exists_state_residual_le hK hε
  have hpos : 0 < ‖center K ρ‖ ^ 2 := by linarith
  refine ⟨(center K ρ).ofLp, by rwa [← EuclideanSpace.norm_sq_eq],
    by rwa [← EuclideanSpace.norm_sq_eq], hr, ?_⟩
  have hp : 0 < ∑ j, ‖(center K ρ).ofLp j‖ ^ 2 := by rwa [← EuclideanSpace.norm_sq_eq]
  unfold quietEnergy
  rcases le_total ε ((1 - ε)⁻¹ * (2 * δ + ε) ^ 2) with h | h
  · rw [min_eq_left h]
    exact (unmarked_le_residual (average_principal K _ hp)).trans hr
  rw [min_eq_right h]
  refine (principal_energy K hρ ht hf hpos).trans ?_
  refine smul_le_smul_of_nonneg_right ?_ (nonneg_iff_posSemidef.mpr PosSemidef.one)
  simp only [← one_div]
  exact mul_le_mul (one_div_le_one_div_of_le (sub_pos.mpr hε')
    (show 1 - ε ≤ ‖center K ρ‖ ^ 2 by linarith))
    (pow_le_pow_left₀ (add_nonneg (diamondNorm_nonneg _) (sub_nonneg.mpr hf)) (by linarith) 2)
    (sq_nonneg _) (one_div_nonneg.mpr (sub_nonneg.mpr hε'.le))

end Branch

section Composition

variable {n : ℕ}

/-- A contractive product differs from its linear expansion by at most the sum
of pairwise products of the individual errors. All higher-order interactions
are included, without any smallness hypothesis or additional exponential. -/
theorem diamondNorm_linear_remainder (F : Fin n → Module.End ℂ (Matrix k k ℂ))
    {δ : Fin n → ℝ} (hc : ∀ i, diamondNorm (F i) ≤ 1)
    (h : ∀ i, diamondNorm (F i - 1) / 2 ≤ δ i) :
    diamondNorm ((List.ofFn F).prod - 1 - ∑ i, (F i - 1)) / 2 ≤
      (∑ i, δ i) ^ 2 - ∑ i, (δ i) ^ 2 := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, sub_self, Fin.sum_univ_zero,
      diamondNorm_zero, zero_div, zero_pow (by decide : 2 ≠ 0), le_refl]
  | succ n ih =>
    let G := fun i : Fin n => F i.succ
    let X := (List.ofFn G).prod
    let Y := ∑ i, (G i - 1)
    let B := ∑ i : Fin n, δ i.succ
    have hδ (i) : 0 ≤ δ i := (div_nonneg (diamondNorm_nonneg _) zero_le_two).trans (h i)
    have ih' : diamondNorm (X - 1 - Y) / 2 ≤ B ^ 2 - ∑ i : Fin n, δ i.succ ^ 2 :=
      ih G (fun i => hc i.succ) fun i => h i.succ
    have hY : diamondNorm Y ≤ 2 * B := by
      refine (diamondNorm_sum_le _ _).trans ?_
      rw [show B = ∑ i : Fin n, δ i.succ from rfl, mul_sum]
      exact sum_le_sum fun i _ => by change diamondNorm (F i.succ - 1) ≤ _; linarith [h i.succ]
    have h₁ : diamondNorm (F 0 * (X - 1 - Y)) ≤ diamondNorm (X - 1 - Y) :=
      (diamondNorm_comp_le (F 0) _).trans
        (mul_le_of_le_one_left (diamondNorm_nonneg _) (hc 0))
    have h₂ : diamondNorm ((F 0 - 1) * Y) ≤ (2 * δ 0) * (2 * B) :=
      (diamondNorm_comp_le (F 0 - 1) Y).trans (mul_le_mul (by linarith [h 0]) hY
        (diamondNorm_nonneg _) (mul_nonneg zero_le_two (hδ 0)))
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ]
    change diamondNorm (F 0 * X - 1 - (F 0 - 1 + Y)) / 2 ≤
      (δ 0 + B) ^ 2 - (δ 0 ^ 2 + ∑ i : Fin n, δ i.succ ^ 2)
    rw [show F 0 * X - 1 - (F 0 - 1 + Y) =
        F 0 * (X - 1 - Y) + (F 0 - 1) * Y by noncomm_ring]
    refine (div_le_div_of_nonneg_right
      ((diamondNorm_add_le _ _).trans (add_le_add h₁ h₂)) zero_le_two).trans ?_
    linarith

private theorem abs_re_trace_le {X P : Matrix k k ℂ} (hX : X.IsHermitian)
    (ht : X.trace = 0) (hP : IsStarProjection P) :
    |(P * X).trace.re| ≤ rectangularTraceNorm X / 2 := by
  have he : X.trace = (0 : Matrix k k ℂ).trace := ht.trans (trace_zero _ _).symm
  have h₁ := re_trace_mul_sub_le_traceDistance hX isHermitian_zero he hP.nonneg hP.le_one
  have h₂ := re_trace_mul_sub_le_traceDistance isHermitian_zero hX he.symm hP.nonneg hP.le_one
  rw [traceDistance_comm] at h₂
  simp only [Matrix.mul_zero, trace_zero, Complex.zero_re, traceDistance, sub_zero,
    ← rectangularTraceNorm_eq_re_trace_abs] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

/-- **Nonasymptotic infidelity composition law.** At any input the discrepancy
between the entanglement infidelity of a serial composition and the sum of the
individual infidelities is at most twice the sum of pairwise products of
half-diamond distances. No commutation or common eigenbasis is required. -/
theorem abs_infidelity_sub_sum_le (E : Fin n → KrausFamily k k) (A : KrausFamily k k)
    (hE : ∀ i, (E i).IsTP) (hA : A.IsTP)
    (he : A.map = (List.ofFn fun i => (E i).map).prod)
    {δ : Fin n → ℝ} (hδ : ∀ i, diamondNorm ((E i).map - LinearMap.id) / 2 ≤ δ i)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    |(1 - ‖center A.op ρ‖ ^ 2) - ∑ i, (1 - ‖center (E i).op ρ‖ ^ 2)| ≤
      (∑ i, δ i) ^ 2 - ∑ i, δ i ^ 2 := by
  obtain ⟨P, hP, htP, htest⟩ := purified_test hρ ht
  have hp := nonneg_iff_posSemidef.mp hP.nonneg
  let X (F : KrausFamily k k) := blockExt F.map k P - P
  have hX (F) : (X F).IsHermitian :=
    (posSemidef_blockExt F hp).isHermitian.sub hp.isHermitian
  have htX (F : KrausFamily k k) (h : F.IsTP) : (X F).trace = 0 := by
    unfold X
    rw [trace_sub, ← KrausFamily.map_ampl, KrausFamily.trace_map (h.ampl k), sub_self]
  have hx (F) : (P * X F).trace.re = ‖center F.op ρ‖ ^ 2 - 1 := by
    unfold X
    rw [Matrix.mul_sub, show P * P = P from hP.isIdempotentElem, trace_sub, htP,
      Complex.sub_re, htest, Complex.one_re]
  let Z := X A - ∑ i, X (E i)
  have hZ : Z.IsHermitian := by
    refine (hX A).sub ?_
    rw [IsHermitian, conjTranspose_sum]
    exact sum_congr rfl fun i _ => (hX (E i)).eq
  have htZ : Z.trace = 0 := by
    simp only [Z, trace_sub, trace_sum, htX A hA, fun i => htX (E i) (hE i),
      sum_const_zero, sub_zero]
  have hz := abs_re_trace_le hZ htZ hP
  have hz' : (P * Z).trace.re = -((1 - ‖center A.op ρ‖ ^ 2) -
      ∑ i, (1 - ‖center (E i).op ρ‖ ^ 2)) := by
    unfold Z
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re, hx, Matrix.mul_sum, trace_sum,
      Complex.re_sum]
    simp only [hx, sum_sub_distrib]
    ring
  rw [hz', abs_neg] at hz
  have hb := diamondNorm_linear_remainder (fun i => (E i).map)
    (fun i => diamondNorm_map_le_one (hE i)) hδ
  rw [← he] at hb
  refine hz.trans (le_trans ?_ hb)
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  have htest' := le_diamondNorm (A.map - LinearMap.id - ∑ i, ((E i).map - LinearMap.id))
    (show rectangularTraceNorm P ≤ 1 by
      rw [rectangularTraceNorm_eq_re_trace_of_posSemidef hp, htP, Complex.one_re])
  simp only [blockExt_sub_map, blockExt_sum_map, blockExt_id] at htest'
  exact htest'

/-- Uniform version. At most `n ε + n(n-1) δ²` entanglement infidelity for
`n` operations with individual infidelity at most `ε` and half-diamond distance
at most `δ`. The infidelity hypotheses need only hold at the tested input. -/
theorem infidelity_prod_le (E : Fin n → KrausFamily k k) (A : KrausFamily k k)
    (hE : ∀ i, (E i).IsTP) (hA : A.IsTP)
    (he : A.map = (List.ofFn fun i => (E i).map).prod)
    {δ ε : ℝ} (hδ : ∀ i, diamondNorm ((E i).map - LinearMap.id) / 2 ≤ δ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hε : ∀ i, 1 - ‖center (E i).op ρ‖ ^ 2 ≤ ε) :
    1 - ‖center A.op ρ‖ ^ 2 ≤ n * ε + (n : ℝ) * (n - 1 : ℝ) * δ ^ 2 := by
  have h := (le_abs_self _).trans
    (abs_infidelity_sub_sum_le E A hE hA he (δ := fun _ => δ) hδ hρ ht)
  have hs := sum_le_sum (s := univ) fun i _ => hε i
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at h hs
  linarith

end Composition

end KrausCenter
