/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Exact.Approximation
import FTQCLean.FT.Synthesis.Exact.GridProblem

/-!
# Exact approximation of `z`-rotations and the reduction of Theorem 15.2 to the norm equation

`FTQCLean.FT.Synthesis.Exact.Approximation` reduces the length statement of Gottesman's
Theorem 15.2 (every `U ∈ SU(2)` is within `ε` of a Clifford + `T` word of length
`O(log 1/ε)`) to the existence of *exact nets*: exact points of `SU(2)` with denominator
exponent `k = O(log 1/ε)` forming an `ε`-net (`CliffordTExact.isNet_log_of_exactNet`, hypothesis
`hnet`). This file reduces `hnet` further, following Ross–Selinger, to a single number-theoretic
statement about the norm equation, and proves every other ingredient.

1. **Exact matrices from `u, t ∈ ℤ[ω]`.** For `u, t ∈ ℤ[ω]` the matrix
   `(1/√2^k) [[u, -t†], [t, u†]]` is the image of the quaternion `exactQuat u t k` under
   `Universality.quatMat`; it has denominator exponent `k` (`hasDenom_exactQuat`), and lies in
   `SU(2)` when `|u|² + |t|² = 2^k` in `ℤ[ω]` (`exactSU`).

2. **The error formula.** If `|u|² + |t|² = 2^k`, the operator-norm distance to the rotation
   `R_z(θ) = diag(e^{-iθ}, e^{iθ})` (`Universality.rotAxis ez θ`) is
   `‖U - R_z(θ)‖² = 2 - 2 Re (u e^{iθ}) / √2^k` (`norm_exactSU_sub_rz_sq`). Consequently the
   exact matrix is within `ε` of `R_z(θ)` **if and only if** `u` is a candidate in the sense of
   `GridProblem.IsRzCandidate` (`norm_exactSU_sub_rz_le`, `isRzCandidate_of_norm_le`): the
   candidate conditions of the grid problem are exactly the right ones.

3. **Euler angles.** Every `V ∈ SU(2)` is `R_z(α) R_y(β) R_z(γ)` (`Universality.su2EulerZYZ`) and
   `R_y(β) = W R_z(-β) W⁻¹` for the exact Clifford element `W = (1 - i X)/√2`
   (`rotAxisSU_ey_eq`). So exact `ε`-approximations of all `z`-rotations with exponent `k` give an
   exact `3ε`-net of `SU(2)` with exponent `3k + 2` (`isExactNet_of_rz`).

4. **The reduction.** `NormEquationHyp A B` says: for every `θ` and `0 < ε ≤ 1/2` some candidate
   `u` at an exponent `k ≤ A log (1/ε) + B` has a solvable norm equation
   `|t|² = 2^k - |u|²`. It implies `hnet` (`hnet_of_normEquationHyp`) and hence the
   `O(log 1/ε)` length bound of Theorem 15.2 (`isNet_log_of_normEquationHyp`). Everything in
   `NormEquationHyp` except the solvability of the norm equation is proved unconditionally:
   candidates exist at every exponent `k ≤ 2 log₂ (1/ε) + 7`
   (`exists_isRzCandidate_log`), and the conditions are necessary (point 2).

5. **The converse.** Every exact point of `SU(2)` is an `exactSU`
   (`exists_exactSU_of_hasDenom`), so exact nets with exponent `A log (1/ε) + B` give
   `NormEquationHyp A B` (`normEquationHyp_of_hnet`). Hence `NormEquationHyp` holds for some
   constants **iff** `hnet` does (`exists_normEquationHyp_iff`): the hypothesis isolates exactly
   the arithmetic content of Theorem 15.2, neither more nor less.

## The arithmetic input

The norm equation `|t|² = ξ` is solvable only for some doubly positive `ξ ∈ ℤ[√2]`
(`ZOmega.not_exists_normSq_eq_seven`), and the solvability is not a property of candidates:
`u = 181` is a candidate for `R_z(0)` within `ε = 1/50` at exponent `k = 15`, but
`2^15 - 181² = 7` is not a norm (`candidate_with_unsolvable_normEquation`). The remaining
statement is therefore genuinely arithmetic: among the many candidates for a target at
exponents `O(log 1/ε)` (at least `m²` of them once `2^k ε² ≥ 192 m`,
`GridProblem.exists_injective_candidates`), one must have `2^k - |u|²` a norm. Ross–Selinger's
analysis of this rests on a hypothesis on the distribution of primes in `ℤ[√2]`, and
Parzanchevski–Sarnak derive `O(log 1/ε)` bounds from the Ramanujan-type estimates for the
corresponding quaternion algebra. The library proves `∃ A B, NormEquationHyp A B` by the circle
method with Kloosterman sums over `ℤ[√2]` (`CliffordTExact.exists_normEquationHyp`, in
`FTQCLean.FT.Synthesis.Kloosterman.CircleMethod`). For particular targets it holds trivially
(`normEquationHyp_at_zero`).

Sources: N. J. Ross, P. Selinger, *Optimal ancilla-free Clifford+T approximation of
z-rotations*, Quantum Inf. Comput. 16 (2016) 901–953 (`arXiv:1403.2975`); O. Parzanchevski,
P. Sarnak, *Super-Golden-Gates for PU(2)*, Adv. Math. 327 (2018) 869–901; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 15.1.2,
Theorem 15.2.

## Main definitions

* `CliffordTExact.exactQuat u t k`, `CliffordTExact.exactSU`: the exact matrix
  `(1/√2^k) [[u, -t†], [t, u†]]`.
* `CliffordTExact.rzPhase θ = e^{-iθ}`: the phase of `R_z(θ)`.
* `CliffordTExact.NormEquationHyp A B`: the number-theoretic statement, proved for some
  constants in `FTQCLean.FT.Synthesis.Kloosterman.CircleMethod`.

## Main statements

* `CliffordTExact.norm_exactSU_sub_rz_sq`, `CliffordTExact.norm_exactSU_sub_rz_le`,
  `CliffordTExact.isRzCandidate_of_norm_le`: the error formula.
* `CliffordTExact.isExactNet_of_rz`: Euler reduction from `z`-rotations to `SU(2)`.
* `CliffordTExact.exists_isRzCandidate_log`: candidates at exponent `2 log₂ (1/ε) + 7`.
* `CliffordTExact.hnet_of_normEquationHyp`, `CliffordTExact.isNet_log_of_normEquationHyp`.
* `CliffordTExact.exists_exactSU_of_hasDenom`, `CliffordTExact.normEquationHyp_of_hnet`,
  `CliffordTExact.exists_normEquationHyp_iff`: the converse and the equivalence with `hnet`.
* `CliffordTExact.candidate_with_unsolvable_normEquation`.
-/

open Matrix Universality SolovayKitaev
open scoped Matrix.Norms.L2Operator Quaternion

namespace CliffordTExact

open ZOmega GridProblem

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

/-! ### Exact matrices from `u, t ∈ ℤ[ω]` -/

/-- The quaternion of `(1/√2^k) [[u, -t†], [t, u†]]` under `Universality.quatMat`. -/
noncomputable def exactQuat (u t : ZOmega) (k : ℕ) : ℍ :=
  ⟨(toC u).re / Real.sqrt 2 ^ k, -(toC t).im / Real.sqrt 2 ^ k, (toC t).re / Real.sqrt 2 ^ k,
    -(toC u).im / Real.sqrt 2 ^ k⟩

theorem ofF2_mul (A B : Matrix F2 F2 ℂ) : ofF2 (A * B) = ofF2 A * ofF2 B :=
  (toF2_mul (ofF2 A) (ofF2 B)).symm

theorem sqrt2_pow_eq (k : ℕ) : sqrt2 ^ k = ((Real.sqrt 2 ^ k : ℝ) : ℂ) := by
  rw [sqrt2, Complex.ofReal_pow]

/-- The matrix of `exactQuat u t k` has entries `u, -t†, t, u†` over `√2^k`. -/
theorem hasDenom_exactQuat (u t : ZOmega) (k : ℕ) :
    HasDenom (ofF2 (quatMat (exactQuat u t k))) k := by
  let M : Matrix F2 F2 ZOmega := Matrix.of fun a b =>
    if a = 0 then (if b = 0 then u else -conj t) else (if b = 0 then t else conj u)
  have key : ∀ a b : F2,
      quatMat (exactQuat u t k) a b = toC (M a b) / ((Real.sqrt 2 ^ k : ℝ) : ℂ) := by
    intro a b
    simp only [quatMat, exactQuat]
    generalize Real.sqrt 2 ^ k = S
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> apply Complex.ext <;>
      simp [M, su2OfAxis, Complex.div_ofReal_re, Complex.div_ofReal_im, toC_neg, toC_conj,
        neg_div]
  refine ⟨M, fun i j => ?_⟩
  rw [sqrt2_pow_eq]
  exact key i j

/-- `toC (normSq x) = |toC x|²` as real numbers. -/
theorem re_toC_normSq (x : ZOmega) : (toC (normSq x)).re = Complex.normSq (toC x) := by
  rw [toC_normSq_eq, Complex.ofReal_re]

/-- The real form of `|u|² + |t|² = 2^k`. -/
theorem normSq_add_of_eq {u t : ZOmega} {k : ℕ} (h : normSq u + normSq t = 2 ^ k) :
    Complex.normSq (toC u) + Complex.normSq (toC t) = 2 ^ k := by
  have h1 := congrArg (fun x => (toC x).re) h
  simp only [toC_add, Complex.add_re, toC_pow] at h1
  rw [re_toC_normSq, re_toC_normSq] at h1
  rw [h1]
  have : toC 2 = 2 := toC_natCast 2
  rw [this, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem normSq_exactQuat (u t : ZOmega) (k : ℕ) :
    Quaternion.normSq (exactQuat u t k) =
      (Complex.normSq (toC u) + Complex.normSq (toC t)) / 2 ^ k := by
  rw [Quaternion.normSq_def', ← sqrt_two_pow_sq k]
  simp only [exactQuat, Complex.normSq_apply]
  have : Real.sqrt 2 ^ k ≠ 0 := by positivity
  field_simp
  ring

theorem exactQuat_mem_unitary {u t : ZOmega} {k : ℕ} (h : normSq u + normSq t = 2 ^ k) :
    exactQuat u t k ∈ unitary ℍ := by
  apply quat_mem_unitary_of_normSq_eq_one
  rw [normSq_exactQuat, normSq_add_of_eq h]
  exact div_self (by positivity)

/-- The exact unitary `(1/√2^k) [[u, -t†], [t, u†]] ∈ SU(2)`, for `|u|² + |t|² = 2^k`. -/
noncomputable def exactSU {u t : ZOmega} {k : ℕ} (h : normSq u + normSq t = 2 ^ k) : SU[F2] :=
  quatToSU (exactQuat_mem_unitary h)

theorem coe_exactSU {u t : ZOmega} {k : ℕ} (h : normSq u + normSq t = 2 ^ k) :
    (exactSU h : Matrix F2 F2 ℂ) = quatMat (exactQuat u t k) := rfl

theorem hasDenom_exactSU {u t : ZOmega} {k : ℕ} (h : normSq u + normSq t = 2 ^ k) :
    HasDenom (ofF2 (exactSU h : Matrix F2 F2 ℂ)) k :=
  hasDenom_exactQuat u t k

/-! ### The error formula -/

/-- The phase `e^{-iθ} = cos θ - i sin θ` of `R_z(θ) = diag(e^{-iθ}, e^{iθ})`. -/
noncomputable def rzPhase (θ : ℝ) : ℂ := ⟨Real.cos θ, -Real.sin θ⟩

theorem norm_rzPhase (θ : ℝ) : ‖rzPhase θ‖ = 1 := by
  have h2 : ‖rzPhase θ‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, rzPhase]
    linear_combination Real.cos_sq_add_sin_sq θ
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h2

theorem rotAxis_ez_eq (θ : ℝ) : rotAxis ez θ = quatMat ⟨Real.cos θ, 0, 0, Real.sin θ⟩ := by
  simp [rotAxis, quatMat, ez]

theorem rotAxis_ey_eq (θ : ℝ) : rotAxis ey θ = quatMat ⟨Real.cos θ, 0, Real.sin θ, 0⟩ := by
  simp [rotAxis, quatMat, ey]

/-- **Error formula**: for `|u|² + |t|² = 2^k`,
`‖U - R_z(θ)‖² = 2 - 2 Re (u e^{iθ}) / √2^k`. -/
theorem norm_exactSU_sub_rz_sq {u t : ZOmega} {k : ℕ} (h : normSq u + normSq t = 2 ^ k)
    (θ : ℝ) :
    ‖(exactSU h : Matrix F2 F2 ℂ) - rotAxis ez θ‖ ^ 2 =
      2 - 2 * (toC u * (starRingEnd ℂ) (rzPhase θ)).re / Real.sqrt 2 ^ k := by
  rw [coe_exactSU, rotAxis_ez_eq, ← quatMat_sub, norm_quatMat, sq_norm_quat,
    Quaternion.normSq_def']
  have hN := normSq_add_of_eq h
  rw [← sqrt_two_pow_sq k, Complex.normSq_apply, Complex.normSq_apply] at hN
  have hS : Real.sqrt 2 ^ k ≠ 0 := by positivity
  have hcs := Real.cos_sq_add_sin_sq θ
  simp only [exactQuat, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub, rzPhase, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  field_simp
  linear_combination hN + (Real.sqrt 2 ^ k) ^ 2 * hcs

/-- **Sufficiency of the candidate conditions**: if `u` is a candidate for `R_z(θ)` within `ε`
and the norm equation `|t|² = 2^k - |u|²` holds, the exact matrix is within `ε` of `R_z(θ)`. -/
theorem norm_exactSU_sub_rz_le {u t : ZOmega} {k : ℕ} (h : normSq u + normSq t = 2 ^ k)
    {θ ε : ℝ} (hε : 0 ≤ ε) (hc : IsRzCandidate (rzPhase θ) ε k u) :
    ‖(exactSU h : Matrix F2 F2 ℂ) - rotAxis ez θ‖ ≤ ε := by
  have hsq := norm_exactSU_sub_rz_sq h θ
  have hS : 0 < Real.sqrt 2 ^ k := by positivity
  have h3 := hc.2.2
  have : ‖(exactSU h : Matrix F2 F2 ℂ) - rotAxis ez θ‖ ^ 2 ≤ ε ^ 2 := by
    rw [hsq, sub_le_iff_le_add, mul_div_assoc]
    have : 1 - ε ^ 2 / 2 ≤ (toC u * (starRingEnd ℂ) (rzPhase θ)).re / Real.sqrt 2 ^ k := by
      rw [le_div_iff₀ hS]; exact h3
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε (by norm_num)).mp this

/-- **Necessity of the candidate conditions**: if the exact matrix of `u, t` is within `ε` of
`R_z(θ)`, then `u` is a candidate. -/
theorem isRzCandidate_of_norm_le {u t : ZOmega} {k : ℕ} (h : normSq u + normSq t = 2 ^ k)
    {θ ε : ℝ} (hle : ‖(exactSU h : Matrix F2 F2 ℂ) - rotAxis ez θ‖ ≤ ε) :
    IsRzCandidate (rzPhase θ) ε k u := by
  have hS : 0 < Real.sqrt 2 ^ k := by positivity
  have hS2 := sqrt_two_pow_sq k
  refine ⟨?_, ?_, ?_⟩
  · have hN := normSq_add_of_eq h
    rw [← hS2] at hN
    have h1 : ‖toC u‖ ^ 2 ≤ (Real.sqrt 2 ^ k) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      linarith [Complex.normSq_nonneg (toC t)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hS.le (by norm_num)).mp h1
  · have h' : normSq (bul u) + normSq (bul t) = 2 ^ k := by
      rw [← bul_normSq, ← bul_normSq, ← bul_add, h, bul_two_pow]
    have hN := normSq_add_of_eq h'
    rw [← hS2] at hN
    have h1 : ‖toC (bul u)‖ ^ 2 ≤ (Real.sqrt 2 ^ k) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      linarith [Complex.normSq_nonneg (toC (bul t))]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hS.le (by norm_num)).mp h1
  · have hsq := norm_exactSU_sub_rz_sq h θ
    have hε : ‖(exactSU h : Matrix F2 F2 ℂ) - rotAxis ez θ‖ ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hsq] at hε
    have : 1 - ε ^ 2 / 2 ≤ (toC u * (starRingEnd ℂ) (rzPhase θ)).re / Real.sqrt 2 ^ k := by
      rw [mul_div_assoc] at hε
      linarith
    rwa [le_div_iff₀ hS] at this

/-! ### Euler angles with exact Cliffords -/

/-- The unit quaternion of `W = (1 - i X)/√2`, a rotation by `π/2` about the `x` axis. -/
noncomputable def wQuat : ℍ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0, 0⟩

theorem wQuat_eq : wQuat = exactQuat 1 ⟨0, 0, -1, 0⟩ 1 := by
  have hI : toC (⟨0, 0, -1, 0⟩ : ZOmega) = -Complex.I := by
    simp [toC, zeta_sq]
  ext <;> simp [wQuat, exactQuat, hI]

theorem star_wQuat_eq : star wQuat = exactQuat 1 ⟨0, 0, 1, 0⟩ 1 := by
  have hI : toC (⟨0, 0, 1, 0⟩ : ZOmega) = Complex.I := by
    simp [toC, zeta_sq]
  ext <;> simp [wQuat, exactQuat, hI, neg_div, one_div]

theorem wQuat_mem_unitary : wQuat ∈ unitary ℍ := by
  apply quat_mem_unitary_of_normSq_eq_one
  rw [Quaternion.normSq_def']
  simp only [wQuat]
  have : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [this]
  norm_num

/-- `W = (1 - i X)/√2 ∈ SU(2)`. -/
noncomputable def wSU : SU[F2] := quatToSU wQuat_mem_unitary

theorem hasDenom_wSU : HasDenom (ofF2 (wSU : Matrix F2 F2 ℂ)) 1 := by
  change HasDenom (ofF2 (quatMat wQuat)) 1
  rw [wQuat_eq]
  exact hasDenom_exactQuat _ _ _

theorem hasDenom_wSU_inv : HasDenom (ofF2 ((wSU⁻¹ : SU[F2]) : Matrix F2 F2 ℂ)) 1 := by
  change HasDenom (ofF2 (star (quatMat wQuat))) 1
  rw [star_eq_conjTranspose, ← quatMat_star, star_wQuat_eq]
  exact hasDenom_exactQuat _ _ _

/-- `W R_z(-β) W⁻¹ = R_y(β)`. -/
theorem rotAxisSU_ey_eq (β : ℝ) :
    rotAxisSU ey normSq3_ey β = wSU * rotAxisSU ez normSq3_ez (-β) * wSU⁻¹ := by
  apply Subtype.ext
  change rotAxis ey β = quatMat wQuat * rotAxis ez (-β) * star (quatMat wQuat)
  rw [rotAxis_ey_eq, rotAxis_ez_eq, star_eq_conjTranspose, ← quatMat_star, ← quatMat_mul,
    ← quatMat_mul]
  congr 1
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  ext <;> simp [wQuat, Real.cos_neg, Real.sin_neg] <;> field_simp <;>
    first
    | linear_combination (-Real.cos β) * hs
    | linear_combination (Real.cos β) * hs
    | linear_combination (Real.sin β) * hs

/-- Products in `SU(2)` are `1`-Lipschitz in each factor. -/
theorem norm_coe_mul_sub_le (A A' B B' : SU[F2]) :
    ‖((A * B : SU[F2]) : Matrix F2 F2 ℂ) - ((A' * B' : SU[F2]) : Matrix F2 F2 ℂ)‖ ≤
      ‖(A : Matrix F2 F2 ℂ) - A'‖ + ‖(B : Matrix F2 F2 ℂ) - B'‖ :=
  norm_mul_sub_mul_le_of_unitary (coe_mem_unitary A) (coe_mem_unitary B')

/-- **Euler reduction**: exact `ε`-approximations of every `z`-rotation with denominator
exponent `k` give an exact `3ε`-net of `SU(2)` with exponent `3k + 2`. -/
theorem isExactNet_of_rz {k : ℕ} {ε : ℝ}
    (h : ∀ θ : ℝ, ∃ U : SU[F2], HasDenom (ofF2 (U : Matrix F2 F2 ℂ)) k ∧
      ‖(U : Matrix F2 F2 ℂ) - rotAxis ez θ‖ ≤ ε) :
    IsExactNet (3 * k + 2) (3 * ε) := by
  intro V
  obtain ⟨α, β, γ, hV⟩ := su2EulerZYZ V
  obtain ⟨U₁, hU₁, e₁⟩ := h α
  obtain ⟨U₂, hU₂, e₂⟩ := h (-β)
  obtain ⟨U₃, hU₃, e₃⟩ := h γ
  refine ⟨U₁ * wSU * U₂ * wSU⁻¹ * U₃, ?_, ?_⟩
  · have hd := ((((hU₁.mul hasDenom_wSU).mul hU₂).mul hasDenom_wSU_inv).mul hU₃)
    have he : k + 1 + k + 1 + k = 3 * k + 2 := by ring
    rw [he] at hd
    simpa only [MulMemClass.coe_mul, ofF2_mul] using hd
  · rw [hV, rotAxisSU_ey_eq]
    set R₁ := rotAxisSU ez normSq3_ez α
    set R₂ := rotAxisSU ez normSq3_ez (-β)
    set R₃ := rotAxisSU ez normSq3_ez γ
    have h₁ : ‖(U₁ : Matrix F2 F2 ℂ) - R₁‖ ≤ ε := e₁
    have h₂ : ‖(U₂ : Matrix F2 F2 ℂ) - R₂‖ ≤ ε := e₂
    have h₃ : ‖(U₃ : Matrix F2 F2 ℂ) - R₃‖ ≤ ε := e₃
    have hR : R₁ * (wSU * R₂ * wSU⁻¹) * R₃ = R₁ * wSU * R₂ * wSU⁻¹ * R₃ := by group
    rw [hR]
    have s1 := norm_coe_mul_sub_le (U₁ * wSU * U₂ * wSU⁻¹) (R₁ * wSU * R₂ * wSU⁻¹) U₃ R₃
    have s2 := norm_coe_mul_sub_le (U₁ * wSU * U₂) (R₁ * wSU * R₂) wSU⁻¹ wSU⁻¹
    have s3 := norm_coe_mul_sub_le (U₁ * wSU) (R₁ * wSU) U₂ R₂
    have s4 := norm_coe_mul_sub_le U₁ R₁ wSU wSU
    simp only [sub_self, norm_zero, add_zero] at s2 s4
    linarith

/-! ### Candidates at logarithmic exponent -/

/-- An exponent `k ≤ 2 log₂ (1/ε) + 7` with `2^k ε² ≥ 64`. -/
theorem exists_exponent {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ k : ℕ, 64 ≤ 2 ^ k * ε ^ 2 ∧ (k : ℝ) ≤ 2 * Real.log (1 / ε) / Real.log 2 + 7 := by
  set x := 2 * Real.log (1 / ε) / Real.log 2 with hx
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hx0 : 0 ≤ x := by positivity
  refine ⟨⌈x⌉₊ + 6, ?_, ?_⟩
  · have h2x : (2 : ℝ) ^ x = 1 / ε ^ 2 := by
      rw [Real.rpow_def_of_pos (by norm_num), hx]
      field_simp
      rw [show 2 * Real.log (1 / ε) = Real.log ((1 / ε) ^ 2) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
      field_simp
    have hmono : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ ((⌈x⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil x)
    rw [Real.rpow_natCast, h2x] at hmono
    rw [pow_add]
    have hε2 : 0 < ε ^ 2 := by positivity
    rw [div_le_iff₀ hε2] at hmono
    nlinarith
  · push_cast
    have := Nat.ceil_lt_add_one hx0
    linarith

/-- **Candidates exist at logarithmic exponent**: for every `θ` and `0 < ε ≤ 1` there is an
exponent `k ≤ 2 log₂ (1/ε) + 7` and a candidate `u` for `R_z(θ)` within `ε`. Only the norm
equation `|t|² = 2^k - |u|²` separates this from an exact approximation. -/
theorem exists_isRzCandidate_log (θ : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ k : ℕ, (k : ℝ) ≤ 2 * Real.log (1 / ε) / Real.log 2 + 7 ∧
      ∃ u : ZOmega, IsRzCandidate (rzPhase θ) ε k u := by
  obtain ⟨k, hk, hkle⟩ := exists_exponent hε hε1
  exact ⟨k, hkle, exists_isRzCandidate (norm_rzPhase θ) hε hε1 hk⟩

/-! ### The reduction of Theorem 15.2 to the norm equation -/

/-- **The number-theoretic statement**: for every rotation angle `θ` and
`0 < ε ≤ 1/2` there are an exponent `k ≤ A log (1/ε) + B` and a candidate `u` for `R_z(θ)`
within `ε` whose norm equation `|t|² = 2^k - |u|²` has a solution `t ∈ ℤ[ω]`. It holds for some
constants `A, B` (`exists_normEquationHyp`, by the circle method in
`FTQCLean.FT.Synthesis.Kloosterman.CircleMethod`). -/
def NormEquationHyp (A B : ℝ) : Prop :=
  ∀ θ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ k : ℕ, (k : ℝ) ≤ A * Real.log (1 / ε) + B ∧
    ∃ u t : ZOmega, IsRzCandidate (rzPhase θ) ε k u ∧ normSq u + normSq t = 2 ^ k

/-- A solved norm equation for a candidate gives an exact approximation of `R_z(θ)`. -/
theorem exists_exact_rz_of_candidate {u t : ZOmega} {k : ℕ} (h : normSq u + normSq t = 2 ^ k)
    {θ ε : ℝ} (hε : 0 ≤ ε) (hc : IsRzCandidate (rzPhase θ) ε k u) :
    ∃ U : SU[F2], HasDenom (ofF2 (U : Matrix F2 F2 ℂ)) k ∧
      ‖(U : Matrix F2 F2 ℂ) - rotAxis ez θ‖ ≤ ε :=
  ⟨exactSU h, hasDenom_exactSU h, norm_exactSU_sub_rz_le h hε hc⟩

/-- **`hnet` from the norm-equation hypothesis**: exact `ε`-nets of `SU(2)` exist with
denominator exponent at most `3A log (1/ε) + 3 (A log 3 + B) + 2`. -/
theorem hnet_of_normEquationHyp {A B : ℝ} (h : NormEquationHyp A B) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ k : ℕ,
      (k : ℝ) ≤ 3 * A * Real.log (1 / ε) + (3 * (A * Real.log 3 + B) + 2) ∧
      IsExactNet k ε := by
  intro ε hε hε2
  have hε3 : 0 < ε / 3 := by positivity
  have hε32 : ε / 3 ≤ 1 / 2 := by linarith
  set M := A * Real.log (1 / (ε / 3)) + B with hM
  have hlog : Real.log (1 / (ε / 3)) = Real.log 3 + Real.log (1 / ε) := by
    rw [show 1 / (ε / 3) = 3 * (1 / ε) by field_simp, Real.log_mul (by norm_num)
      (by positivity)]
  -- every `z`-rotation has an exact approximation at exponent `⌊M⌋₊`
  have hM0 : 0 ≤ M := by
    obtain ⟨k, hk, -⟩ := h 0 (ε / 3) hε3 hε32
    exact le_trans (Nat.cast_nonneg k) hk
  have hrz : ∀ θ : ℝ, ∃ U : SU[F2], HasDenom (ofF2 (U : Matrix F2 F2 ℂ)) ⌊M⌋₊ ∧
      ‖(U : Matrix F2 F2 ℂ) - rotAxis ez θ‖ ≤ ε / 3 := by
    intro θ
    obtain ⟨k, hk, u, t, hc, ht⟩ := h θ (ε / 3) hε3 hε32
    obtain ⟨U, hU, hUe⟩ := exists_exact_rz_of_candidate ht hε3.le hc
    exact ⟨U, hU.mono (Nat.le_floor hk), hUe⟩
  refine ⟨3 * ⌊M⌋₊ + 2, ?_, ?_⟩
  · have := Nat.floor_le hM0
    have hM' : M = A * Real.log 3 + A * Real.log (1 / ε) + B := by rw [hM, hlog]; ring
    push_cast
    linarith
  · have := isExactNet_of_rz hrz
    rwa [show 3 * (ε / 3) = ε by ring] at this

/-- **Theorem 15.2 from the norm-equation hypothesis**: every `U ∈ SU(2)` is within `ε` of a
word over `{H', H'^†, R_{π/8}, R_{π/8}^†}` of length `O(log 1/ε)`. -/
theorem isNet_log_of_normEquationHyp {A B : ℝ} (h : NormEquationHyp A B)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ L : ℕ, (L : ℝ) ≤
        216 * (3 * A * Real.log (1 / ε) + (3 * (A * Real.log 3 + B) + 2)) + 353 ∧
      IsNet cliffordTGateSet L ε :=
  isNet_log_of_exactNet (hnet_of_normEquationHyp h) hε hε2

/-! ### The converse: exact nets give solved norm equations -/

/-- Every exact point of `SU(2)` with denominator exponent `k` is `exactSU h` for some
`u, t ∈ ℤ[ω]` with `|u|² + |t|² = 2^k`. -/
theorem exists_exactSU_of_hasDenom (U : SU[F2]) {k : ℕ}
    (hU : HasDenom (ofF2 (U : Matrix F2 F2 ℂ)) k) :
    ∃ (u t : ZOmega) (h : ZOmega.normSq u + ZOmega.normSq t = 2 ^ k), U = exactSU h := by
  obtain ⟨M, hM⟩ := hU
  obtain ⟨c, x, y, z, hn, hUeq⟩ := exists_su2OfAxis_of_mem_specialUnitaryGroup U.property
  set S : ℝ := Real.sqrt 2 ^ k with hS_def
  have hS : S ≠ 0 := by positivity
  have hSC : ((S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS
  have hS2 : S ^ 2 = 2 ^ k := sqrt_two_pow_sq k
  have h00 : toC (M 0 0) = (S : ℂ) * ⟨c, -z⟩ := by
    have h := hM 0 0
    have e : ofF2 (U : Matrix F2 F2 ℂ) 0 0 = ⟨c, -z⟩ := by
      change (U : Matrix F2 F2 ℂ) 0 0 = _
      rw [hUeq, su2OfAxis_00]
    rw [e, sqrt2_pow_eq, eq_div_iff hSC] at h
    rw [← h, mul_comm]
  have h10 : toC (M 1 0) = (S : ℂ) * ⟨y, -x⟩ := by
    have h := hM 1 0
    have e : ofF2 (U : Matrix F2 F2 ℂ) 1 0 = ⟨y, -x⟩ := by
      change (U : Matrix F2 F2 ℂ) 1 0 = _
      rw [hUeq, su2OfAxis_10]
    rw [e, sqrt2_pow_eq, eq_div_iff hSC] at h
    rw [← h, mul_comm]
  have hN : ZOmega.normSq (M 0 0) + ZOmega.normSq (M 1 0) = 2 ^ k := by
    apply toC_injective
    rw [toC_add, toC_normSq_eq, toC_normSq_eq, h00, h10, toC_pow,
      show toC 2 = 2 from toC_natCast 2, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_mk, Complex.normSq_mk]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← hS2]
    push_cast
    linear_combination (S : ℂ) ^ 2 * (by exact_mod_cast hn : (c : ℂ) ^ 2 + x ^ 2 + y ^ 2 +
      z ^ 2 = 1)
  refine ⟨M 0 0, M 1 0, hN, Subtype.ext ?_⟩
  rw [coe_exactSU, hUeq]
  simp only [quatMat, exactQuat, h00, h10, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, ← hS_def]
  congr 1 <;> field_simp

/-- **The converse reduction**: exact `ε`-nets with exponent `k ≤ A log (1/ε) + B` (the
hypothesis `hnet` of `isNet_log_of_exactNet`) give `NormEquationHyp A B` with the same
constants. So `NormEquationHyp` is equivalent to `hnet` up to the constants: it isolates exactly
the number-theoretic content of Theorem 15.2. -/
theorem normEquationHyp_of_hnet {A B : ℝ}
    (hnet : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ k : ℕ, (k : ℝ) ≤ A * Real.log (1 / ε) + B ∧
      IsExactNet k ε) :
    NormEquationHyp A B := by
  intro θ ε hε hε2
  obtain ⟨k, hk, hnetk⟩ := hnet ε hε hε2
  obtain ⟨U, hU, hUV⟩ := hnetk (rotAxisSU ez normSq3_ez θ)
  obtain ⟨u, t, h, rfl⟩ := exists_exactSU_of_hasDenom U hU
  exact ⟨k, hk, u, t, isRzCandidate_of_norm_le h hUV, h⟩

/-- **`NormEquationHyp` is equivalent to the existence of logarithmic exact nets.** -/
theorem exists_normEquationHyp_iff :
    (∃ A B : ℝ, NormEquationHyp A B) ↔
      ∃ A B : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ k : ℕ,
        (k : ℝ) ≤ A * Real.log (1 / ε) + B ∧ IsExactNet k ε := by
  constructor
  · rintro ⟨A, B, h⟩
    exact ⟨3 * A, 3 * (A * Real.log 3 + B) + 2, hnet_of_normEquationHyp h⟩
  · rintro ⟨A, B, h⟩
    exact ⟨A, B, normEquationHyp_of_hnet h⟩

/-! ### Instances and the gap -/

/-- The hypothesis holds for the target `R_z(0) = 1` at every `ε`: `u = 1`, `t = 0`, `k = 0`. -/
theorem normEquationHyp_at_zero (ε : ℝ) :
    ∃ u t : ZOmega, IsRzCandidate (rzPhase 0) ε 0 u ∧ normSq u + normSq t = 2 ^ 0 := by
  refine ⟨1, 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp
  · have : bul 1 = 1 := by ext <;> rfl
    simp [this]
  · simp only [rzPhase, Real.cos_zero, Real.sin_zero, neg_zero, pow_zero, mul_one, toC_one,
      one_mul]
    change 1 - ε ^ 2 / 2 ≤ (1 : ℝ)
    nlinarith
  · rw [normSq_eq, normSq_eq]
    rfl

/-- **The norm equation is the real obstruction**: `u = 181` is a candidate for `R_z(0)` within
`ε = 1/50` at exponent `k = 15`, but `2^15 - 181² = 7` is not a norm, so no `t` completes it to
an exact unitary. -/
theorem candidate_with_unsolvable_normEquation :
    IsRzCandidate (rzPhase 0) (1 / 50) 15 181 ∧ ¬ ∃ t : ZOmega, normSq 181 + normSq t = 2 ^ 15 := by
  have hs := Real.mul_self_sqrt zero_le_two
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hpow : Real.sqrt 2 ^ 15 = 128 * Real.sqrt 2 := by
    have : Real.sqrt 2 ^ 15 = (Real.sqrt 2 * Real.sqrt 2) ^ 7 * Real.sqrt 2 := by ring
    rw [this, hs]
    norm_num
  have h181 : toC (181 : ZOmega) = 181 := toC_natCast 181
  have hb : bul (181 : ZOmega) = 181 := by ext <;> rfl
  have hlow : 181 ≤ 128 * Real.sqrt 2 := by nlinarith
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [h181, hpow]; norm_num; linarith
  · rw [hb, h181, hpow]; norm_num; linarith
  · rw [h181, hpow]
    simp only [rzPhase, Real.cos_zero, Real.sin_zero, neg_zero]
    change (1 - (1 / 50 : ℝ) ^ 2 / 2) * (128 * Real.sqrt 2) ≤ (181 * 1 - 0 * (-0) : ℝ)
    nlinarith
  · rintro ⟨t, ht⟩
    apply not_exists_normSq_eq_seven
    refine ⟨t, ?_⟩
    have h1 : normSq (181 : ZOmega) = 32761 := by rw [normSq_eq]; rfl
    rw [h1, two_pow_eq] at ht
    have : normSq t = ⟨2 ^ 15, 0, 0, 0⟩ - 32761 := eq_sub_of_add_eq' ht
    rw [this]
    rfl

end CliffordTExact
