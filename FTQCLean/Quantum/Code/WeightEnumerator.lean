/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ShadowEnumerator
import FTQCLean.Stabilizer.Hilbert.PauliBridge
import FTQCLean.Quantum.Code.Conditions

/-!
# Weight enumerators, MacWilliams identities and shadow inequalities for general quantum codes

Let `Q` be a quantum code on `n` qubits: any subspace of the state space `(ι → F2) → ℂ`, not
necessarily a stabilizer code, with orthogonal projector `Π` and dimension `K`. Writing `σ_v`
for the Hermitian Pauli matrix (tensor product of `I`, `X`, `Y`, `Z`) above the binary
symplectic vector `v`, the Shor–Laflamme weight enumerator coefficients of `Q` are

* `A_j = K⁻² ∑_{wt v = j} |tr (σ_v Π)|²` (Definition 7.1),
* `B_j = K⁻¹ ∑_{wt v = j} tr (σ_v Π σ_v† Π)` (Definition 7.2),

and the Rains shadow enumerator coefficients are
`Sh_j = K⁻¹ ∑_{wt v = j} tr (σ_v Π σ_v† Y^{⊗n} Π^* Y^{⊗n})` (Definition 7.4), where `Π^*` is the
entrywise complex conjugate in the computational basis.

This file proves the general (non-stabilizer) theory of Section 7.4:

* **Theorem 7.7.** `A_0 = B_0 = 1`, `0 ≤ A_j ≤ B_j`, and `Q` has distance at least `d` if and
  only if `A_j = B_j` for all `j < d`. The proof is the Cauchy–Schwarz argument of the book in
  matrix form: for `N = K Π E Π - tr (E Π) Π` one has
  `tr (Nᴴ N) = K (K tr (E Π E Π) - tr (E Π)²)`, and `N = 0` exactly when `Π E Π` is a multiple
  of `Π`, that is, when `E` is detectable.
* **Definition 7.3.** Pure codes, with their characterization `Π E Π = 0` for the Pauli errors
  of weight `0 < wt E < d`.
* **Theorem 7.8** (quantum MacWilliams identity). `2ⁿ B_j = K ∑_i A_i K_j(i)` with the
  quaternary Krawtchouk polynomials, `2ⁿ B(x, y) = K A(x + 3 y, x - y)`, the book's form
  `B(x) = K 2⁻ⁿ (1 + 3x)ⁿ A((1 - x)/(1 + 3x))`, and the inverse identity
  `2ⁿ K A_j = ∑_i B_i K_j(i)`.
* **Theorem 7.9.** `Sh_j ≥ 0` and `2ⁿ Sh(x, y) = K A(x + 3 y, y - x)`.

The MacWilliams identities rest on two facts. The *twirl identity*
`tr (σ_v M σ_v N) = 2⁻ⁿ ∑_u (-1)^⟨v,u⟩ tr (σ_u M) tr (σ_u N)` comes from the Pauli expansion
of `M` and `σ_v σ_u σ_v = (-1)^⟨v,u⟩ σ_u`. The *commutation character sum*
`∑_{wt v = j} (-1)^⟨v,u⟩ = K_j (wt u)` is `sum_prod_eq_krawtchouk`. For the shadow, the spin flip
`M ↦ Y^{⊗n} M^* Y^{⊗n}` multiplies the Pauli coefficient of `σ_u` by `(-1)^(wt u)` and takes it
to its complex conjugate (eqs. (7.95)-(7.96)).

The agreement with the stabilizer counts of `FTQCLean.Stabilizer.MacWilliams` and
`FTQCLean.Stabilizer.ShadowEnumerator` (Propositions 7.5 and 7.6) and the linear programming
bounds (Section 7.4.4) are in `FTQCLean.Quantum.Code.LinearProgramming`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 7.4: Definitions 7.1-7.4, Theorems 7.7-7.9, eqs. (7.24)-(7.102).

## Main definitions

* `Pauli.sigma v`: the Hermitian Pauli matrix above `v : Symp ι F2`.
* `Pauli.spinFlip M`: `Y^{⊗n} M^* Y^{⊗n}`.
* `QCode.weightCoeff Q j`, `QCode.dualWeightCoeff Q j`, `QCode.shadowCoeff Q j`: `A_j`, `B_j`,
  `Sh_j` (Definitions 7.1, 7.2, 7.4).
* `QCode.weightEnumerator`, `QCode.dualWeightEnumerator`, `QCode.shadowEnumerator`: the
  homogeneous enumerators `A(x, y)`, `B(x, y)`, `Sh(x, y)`.
* `QCode.IsPure Q d`: purity (Definition 7.3).

## Main statements

* `QCode.weightCoeff_zero`, `QCode.dualWeightCoeff_zero`: `A_0 = B_0 = 1` (Theorem 7.7 (a)).
* `QCode.weightCoeff_nonneg`, `QCode.weightCoeff_le_dualWeightCoeff`: `0 ≤ A_j ≤ B_j`
  (Theorem 7.7 (b)).
* `QCode.distGE_iff_weightCoeff_eq_dualWeightCoeff`: distance at least `d` iff `A_j = B_j` for
  `j < d` (Theorem 7.7 (c)).
* `QCode.isPure_iff_projMatrix_mul_sigma_mul_projMatrix`, `QCode.IsPure.distGE`,
  `QCode.not_isPure_of_trace_ne_zero`: purity (Definition 7.3 and the discussion after it).
* `QCode.macWilliams`, `QCode.macWilliams_enumerator`, `QCode.macWilliams_univariate`,
  `QCode.dualWeightEnumerator_eq_mul_weightEnumerator_half`: Theorem 7.8.
* `QCode.macWilliams_dual`, `QCode.macWilliams_dual_enumerator`: the inverse identity, from
  `krawtchouk_orthogonality`.
* `QCode.shadowCoeff_nonneg`: the shadow inequalities (Theorem 7.9 (a)).
* `QCode.shadow_macWilliams`, `QCode.shadow_macWilliams_enumerator`,
  `QCode.shadow_macWilliams_univariate`: the shadow identity (Theorem 7.9 (b)).
* `QCode.sum_weightCoeff`, `QCode.sum_dualWeightCoeff`, `QCode.sum_shadowCoeff`:
  `A(1, 1) = 2ⁿ / K`, `B(1, 1) = Sh(1, 1) = 2ⁿ K`.

## Implementation notes

The coefficients are real numbers. The traces in `B_j` and `Sh_j` are shown to be nonnegative
reals (`QCode.trace_dualTerm_nonneg`, `QCode.trace_shadowTerm_nonneg`); the definitions record
their real parts and `QCode.ofReal_dualWeightCoeff`, `QCode.ofReal_shadowCoeff` give back the
complex forms of eqs. (7.33) and (7.86). The zero code has all coefficients zero, so
statements that need `A_0 = 1` assume `Q ≠ ⊥`.
-/

open Matrix Finset Module
open scoped ComplexOrder

namespace Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign character `a ↦ (-1) ^ a` of `F2`, with values in `ℤ`. -/
def f2Sign : AddChar F2 ℤ where
  toFun a := if a = 0 then 1 else -1
  map_zero_eq_one' := by decide
  map_add_eq_mul' := by decide

theorem f2Sign_apply (a : F2) : f2Sign a = if a = 0 then 1 else -1 := rfl

@[simp] theorem f2Sign_zero : f2Sign 0 = 1 := rfl

@[simp] theorem f2Sign_one : f2Sign 1 = -1 := rfl

theorem f2Sign_mul_self (a : F2) : f2Sign a * f2Sign a = 1 := by
  revert a; decide

/-- The phase `i ^ (2 a)` of a bit is its sign. -/
theorem phaseChar_toPhase_eq_f2Sign (a : F2) :
    phaseChar (F2.toPhase a) = (f2Sign a : ℂ) := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp

/-- The sign of the weight of a natural number in `F2`: `(-1) ^ (m : F2) = (-1) ^ m`. -/
theorem f2Sign_natCast (m : ℕ) : (f2Sign (m : F2) : ℤ) = (-1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, AddChar.map_add_eq_mul, ih, pow_succ, f2Sign_one]

/-- The Hermitian Pauli matrix `σ_v` above a binary symplectic vector `v`: the tensor product of
`I`, `X`, `Y`, `Z` given by `v`. -/
noncomputable abbrev sigma (v : Symp ι F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  toMatrix (herm v)

theorem sigma_isHermitian (v : Symp ι F2) : (sigma v).IsHermitian :=
  isHermitian_toMatrix_herm v

theorem conjTranspose_sigma (v : Symp ι F2) : (sigma v)ᴴ = sigma v :=
  (sigma_isHermitian v).eq

@[simp] theorem sigma_mul_self (v : Symp ι F2) : sigma v * sigma v = 1 :=
  toMatrix_mul_self_of_isHermitian (isHermitian_herm v)

/-- Commuting two Hermitian Pauli matrices costs the sign of the symplectic form. -/
theorem sigma_mul_comm (v w : Symp ι F2) :
    sigma v * sigma w = (f2Sign (Symp.form v w) : ℂ) • (sigma w * sigma v) := by
  rw [sigma, sigma, GenPauli.toMatrix_mul_comm, toSymp_herm, toSymp_herm,
    phaseChar_toPhase_eq_f2Sign]

/-- Conjugating a Hermitian Pauli matrix by another one gives the sign of the symplectic form:
`σ_v σ_w σ_v = (-1) ^ ⟨v, w⟩ σ_w` (Gottesman, eq. (7.37)). -/
theorem sigma_mul_sigma_mul_sigma (v w : Symp ι F2) :
    sigma v * sigma w * sigma v = (f2Sign (Symp.form v w) : ℂ) • sigma w := by
  rw [sigma_mul_comm, Matrix.smul_mul, Matrix.mul_assoc, sigma_mul_self, Matrix.mul_one]

/-- The trace of a product of two Hermitian Pauli matrices. -/
theorem trace_sigma_mul_sigma (v w : Symp ι F2) :
    (sigma v * sigma w).trace = if v = w then (2 : ℂ) ^ Fintype.card ι else 0 :=
  trace_toMatrix_herm_mul v w

/-- The Pauli expansion of a matrix with the Hermitian Pauli matrices. -/
theorem eq_sum_trace_smul_sigma (M : Matrix (ι → F2) (ι → F2) ℂ) :
    M = ∑ u : Symp ι F2, (((2 : ℂ) ^ Fintype.card ι)⁻¹ * (sigma u * M).trace) • sigma u :=
  eq_sum_trace_smul_toMatrix_herm M

/-- Conjugating a matrix by `σ_v` multiplies its Pauli coefficients by the commutation signs. -/
theorem sigma_mul_mul_sigma (v : Symp ι F2) (M : Matrix (ι → F2) (ι → F2) ℂ) :
    sigma v * M * sigma v = ∑ u : Symp ι F2,
      (((2 : ℂ) ^ Fintype.card ι)⁻¹ * (sigma u * M).trace * (f2Sign (Symp.form v u) : ℂ)) •
        sigma u := by
  conv_lhs => rw [eq_sum_trace_smul_sigma M]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, sigma_mul_sigma_mul_sigma, smul_smul]

/-- **The twirl identity.** `tr (σ_v M σ_v N) = 2⁻ⁿ ∑_u (-1) ^ ⟨v, u⟩ tr (σ_u M) tr (σ_u N)`
(Gottesman, proof of Theorem 7.8, eqs. (7.63)-(7.65)). -/
theorem trace_sigma_mul_mul_sigma_mul (v : Symp ι F2) (M N : Matrix (ι → F2) (ι → F2) ℂ) :
    (sigma v * M * sigma v * N).trace = ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ u : Symp ι F2, (f2Sign (Symp.form v u) : ℂ) * (sigma u * M).trace *
        (sigma u * N).trace := by
  rw [sigma_mul_mul_sigma, Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

/-! ### Character sums over the Pauli operators of a given weight -/

/-- The identification of a binary symplectic vector `(x | z)` with the word `i ↦ (x i, z i)`
over the four-letter alphabet `F2 × F2`. -/
def sympWord (ι : Type*) : Symp ι F2 ≃ (ι → F2 × F2) where
  toFun v i := (v (Sum.inl i), v (Sum.inr i))
  invFun f := Symp.mk (fun i => (f i).1) (fun i => (f i).2)
  left_inv v := funext fun x => by cases x <;> rfl
  right_inv _ := funext fun _ => rfl

omit [DecidableEq ι] in
/-- The weight of a symplectic vector is the Hamming weight of its word. -/
theorem hammingNorm_sympWord (v : Symp ι F2) : hammingNorm (sympWord ι v) = Symp.weight v := by
  simp only [hammingNorm, Symp.weight, Symp.support]
  congr 1
  ext i
  by_cases h1 : v (Sum.inl i) = 0 <;> simp [sympWord, h1]

/-- The one-qubit commutation sign on `F2 × F2`. -/
private def commKernel (a b : F2 × F2) : ℤ := f2Sign (a.1 * b.2 + a.2 * b.1)

/-- **The commutation character sum.** Summing the commutation sign `(-1) ^ ⟨v, u⟩` over the
Pauli operators `v` of weight `j` gives the quaternary Krawtchouk polynomial `K_j (wt u)`
(Gottesman, proof of Theorem 7.8, eqs. (7.66)-(7.77)). -/
theorem sum_f2Sign_form (u : Symp ι F2) (j : ℕ) :
    ∑ v : Symp ι F2 with Symp.weight v = j, f2Sign (Symp.form v u) =
      krawtchouk 3 (Fintype.card ι) j (Symp.weight u) := by
  have h := sum_prod_eq_krawtchouk (R := ℤ) commKernel (by decide) (by decide)
    (fun a ha => by revert a ha; decide) (sympWord ι u) j
  have hc : Fintype.card (F2 × F2) - 1 = 3 := rfl
  rw [hc, hammingNorm_sympWord, Int.cast_id] at h
  rw [← h]
  refine Finset.sum_equiv (sympWord ι) (fun v => by simp [hammingNorm_sympWord]) fun v _ => ?_
  simp only [commKernel, ← AddChar.map_sum_eq_prod]
  congr 1
  rw [Symp.form_eq_add, dotProduct, dotProduct, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [sympWord, Equiv.coe_fn_mk, Symp.x_apply, Symp.z_apply]
  ring

/-- Splitting a sum over the Pauli operators according to the weight. -/
theorem sum_eq_sum_range_sum_weight {M : Type*} [AddCommMonoid M] (g : Symp ι F2 → M) :
    ∑ u, g u = ∑ i ∈ range (Fintype.card ι + 1), ∑ u : Symp ι F2 with Symp.weight u = i, g u :=
  (Finset.sum_fiberwise_of_maps_to
    (fun u _ => mem_range.2 (Nat.lt_succ_of_le (Symp.weight_le_card u))) g).symm

/-- **The weight-`j` twirl.**
`∑_{wt v = j} tr (σ_v M σ_v N) = 2⁻ⁿ ∑_u K_j (wt u) tr (σ_u M) tr (σ_u N)`
(Gottesman, proof of Theorem 7.8, eqs. (7.63)-(7.77)). -/
theorem sum_weight_trace_sigma_mul_mul_sigma_mul (j : ℕ) (M N : Matrix (ι → F2) (ι → F2) ℂ) :
    ∑ v : Symp ι F2 with Symp.weight v = j, (sigma v * M * sigma v * N).trace =
      ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ u : Symp ι F2,
        (krawtchouk 3 (Fintype.card ι) j (Symp.weight u) : ℂ) * (sigma u * M).trace *
          (sigma u * N).trace := by
  simp_rw [trace_sigma_mul_mul_sigma_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Int.cast_sum, sum_f2Sign_form]

/-! ### Complex conjugation and the spin flip -/

/-- The trace of the entrywise complex conjugate. -/
theorem trace_map_star {n : Type*} [Fintype n] (M : Matrix n n ℂ) :
    (M.map star).trace = star M.trace := by
  simp [Matrix.trace, star_sum]

/-- Entrywise complex conjugation is multiplicative. -/
theorem map_star_mul {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply]

/-- The complex conjugate of a Hermitian Pauli matrix: `σ_v^* = (-1) ^ (number of Y) σ_v`, since
`X^* = X`, `Z^* = Z` and `Y^* = -Y` (Gottesman, proof of Theorem 7.9). -/
theorem map_star_sigma (v : Symp ι F2) :
    (sigma v).map star = (f2Sign (numY v : F2) : ℂ) • sigma v := by
  have hreal : (toMatrix (GenPauli.ofSymp v : Pauli ι)).map star =
      toMatrix (GenPauli.ofSymp v : Pauli ι) := by
    ext t s
    simp only [Matrix.map_apply, GenPauli.toMatrix_apply]
    split_ifs
    · simp only [GenPauli.ofSymp, phaseChar_toPhase_eq_f2Sign, star_mul', star_intCast,
        AddChar.map_zero_eq_one, star_one]
    · simp
  have hphase : star (phaseChar (numY v : ZMod 4)) =
      (f2Sign (numY v : F2) : ℂ) * phaseChar (numY v : ZMod 4) := by
    rw [GenPauli.star_addChar, ← phaseChar_toPhase_eq_f2Sign, ← AddChar.map_add_eq_mul]
    congr 1
    have h := numY_add_numY v
    rw [← natCast_numY] at h
    rw [← h]
    have h4 : (4 : ZMod 4) = 0 := rfl
    linear_combination (-(numY v : ZMod 4)) * h4
  ext t s
  have h := congrFun (congrFun hreal t) s
  simp only [Matrix.map_apply] at h ⊢
  rw [sigma, toMatrix_herm]
  simp only [Matrix.smul_apply, smul_eq_mul, star_mul', h, hphase]
  ring

/-- The symplectic vector of `Y^{⊗n}`. -/
def allY : Symp ι F2 := Symp.mk 1 1

omit [DecidableEq ι] in
/-- The parity of the weight: `⟨Y^{⊗n}, v⟩ + (number of Y in v) = wt v` modulo two
(Gottesman, proof of Theorem 7.9, after eq. (7.96)). -/
theorem form_allY_add_numY (v : Symp ι F2) :
    Symp.form allY v + (numY v : F2) = (Symp.weight v : F2) := by
  rw [← Symp.weightMod2_eq_natCast_weight, Symp.weightMod2, Symp.form_eq_add, natCast_numY,
    dotProduct, dotProduct, dotProduct, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [allY, Symp.x_mk, Symp.z_mk, Pi.one_apply]
  ring

/-- The spin flip `M ↦ Y^{⊗n} M^* Y^{⊗n}` of Gottesman, Definition 7.4, eq. (7.86), where `M^*`
is the entrywise complex conjugate in the computational basis. -/
noncomputable def spinFlip (M : Matrix (ι → F2) (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ :=
  sigma allY * M.map star * sigma allY

/-- The Pauli coefficients of the spin flip: `tr (σ_u Ỹ(M)) = (-1) ^ wt u conj (tr (σ_u M))`
(Gottesman, eqs. (7.95)-(7.96)). -/
theorem trace_sigma_mul_spinFlip (u : Symp ι F2) (M : Matrix (ι → F2) (ι → F2) ℂ) :
    (sigma u * spinFlip M).trace =
      (f2Sign (Symp.weight u : F2) : ℂ) * star (sigma u * M).trace := by
  have h1 : (sigma u * spinFlip M).trace =
      (sigma allY * sigma u * sigma allY * M.map star).trace := by
    rw [spinFlip, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
  have h2 : sigma u * M.map star = ((sigma u).map star * M).map star := by
    rw [map_star_mul, Matrix.map_map]
    congr 1
    ext i j
    simp
  rw [h1, sigma_mul_sigma_mul_sigma, Matrix.smul_mul, Matrix.trace_smul, h2, trace_map_star,
    map_star_sigma, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, star_mul',
    star_intCast, ← form_allY_add_numY, AddChar.map_add_eq_mul, Int.cast_mul]
  ring

/-- The spin flip of a Hermitian matrix is Hermitian. -/
theorem spinFlip_isHermitian {M : Matrix (ι → F2) (ι → F2) ℂ} (hM : M.IsHermitian) :
    (spinFlip M).IsHermitian := by
  have hstar : (M.map star)ᴴ = M.map star := by
    ext i j
    have := congrFun (congrFun hM j) i
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply] at this ⊢
    rw [← this]
    simp
  rw [Matrix.IsHermitian, spinFlip, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hstar,
    conjTranspose_sigma, Matrix.mul_assoc]

/-- The spin flip of an idempotent matrix is idempotent. -/
theorem spinFlip_mul_self {M : Matrix (ι → F2) (ι → F2) ℂ} (hM : M * M = M) :
    spinFlip M * spinFlip M = spinFlip M := by
  have h : M.map star * M.map star = M.map star := by rw [← map_star_mul, hM]
  rw [spinFlip]
  calc sigma allY * M.map star * sigma allY * (sigma allY * M.map star * sigma allY)
      = sigma allY * (M.map star * (sigma allY * sigma allY) * M.map star) * sigma allY := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [sigma_mul_self, Matrix.mul_one, h, Matrix.mul_assoc]

end Pauli

/-! ### Two trace identities for projectors -/

namespace Matrix

variable {n : Type*} [Fintype n]

/-- The trace of `Aᴴ A` is a nonnegative real number. -/
theorem trace_conjTranspose_mul_self_nonneg' (A : Matrix n n ℂ) : 0 ≤ (Aᴴ * A).trace :=
  (posSemidef_conjTranspose_mul_self A).trace_nonneg

/-- For Hermitian idempotents `P`, `R` and a Hermitian `E`,
`tr (E P E R) = tr ((P E R)ᴴ (P E R))`; in particular it is a nonnegative real number
(Gottesman, proof of Theorem 7.9 (a), eqs. (7.89)-(7.91)). -/
theorem trace_mul_mul_mul_eq_conjTranspose {P R E : Matrix n n ℂ} (hP : Pᴴ = P)
    (hP2 : P * P = P) (hR : Rᴴ = R) (hR2 : R * R = R) (hE : Eᴴ = E) :
    (E * P * E * R).trace = ((P * E * R)ᴴ * (P * E * R)).trace := by
  rw [conjTranspose_mul, conjTranspose_mul, hP, hR, hE]
  calc (E * P * E * R).trace = (E * P * E * R * R).trace := by
        rw [Matrix.mul_assoc _ R R, hR2]
    _ = (R * (E * P * E * R)).trace := Matrix.trace_mul_comm _ _
    _ = (R * (E * P) * (P * E * R)).trace := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P P, hP2]

/-- **The Cauchy–Schwarz identity** behind `A_j ≤ B_j`. For a Hermitian idempotent `P` of trace
`K` and a Hermitian `E`, put `t = tr (E P)` and `N = K (P E P) - t P`. Then
`tr (Nᴴ N) = K (K tr (E P E P) - t²)`. Since `tr (Nᴴ N) ≥ 0`, this is the inequality
`|tr (E P)|² ≤ K tr (E P E P)` of Gottesman, proof of Theorem 7.7 (b), eqs. (7.49)-(7.54), and
equality holds exactly when `P E P` is a multiple of `P`. -/
theorem trace_conjTranspose_mul_self_cs {P E : Matrix n n ℂ} (hP : Pᴴ = P) (hP2 : P * P = P)
    (hE : Eᴴ = E) :
    ((P.trace • (P * E * P) - (E * P).trace • P)ᴴ *
        (P.trace • (P * E * P) - (E * P).trace • P)).trace =
      P.trace * (P.trace * (E * P * E * P).trace - (E * P).trace * (E * P).trace) := by
  have hK : star P.trace = P.trace := by rw [← trace_conjTranspose, hP]
  have ht : star (E * P).trace = (E * P).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hP, hE, Matrix.trace_mul_comm]
  have hA : (P * E * P)ᴴ = P * E * P := by
    rw [conjTranspose_mul, conjTranspose_mul, hP, hE, Matrix.mul_assoc]
  have hN : (P.trace • (P * E * P) - (E * P).trace • P)ᴴ =
      P.trace • (P * E * P) - (E * P).trace • P := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, hK, ht, hA, hP]
  have hAP : P * E * P * P = P * E * P := by rw [Matrix.mul_assoc _ P P, hP2]
  have hPA : P * (P * E * P) = P * E * P := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP2]
  have htrA : (P * E * P).trace = (E * P).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hP2]
  have htrAA : (P * E * P * (P * E * P)).trace = (E * P * E * P).trace := by
    have : P * E * P * (P * E * P) = P * (E * P * E * P) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P, hP2]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc _ P P, hP2]
  rw [hN]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hAP,
    hPA, hP2, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htrA, htrAA]
  ring

end Matrix

/-! ### The weight enumerators of a general quantum code -/

namespace QCode

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Shor–Laflamme weight enumerator coefficient
`A_j = K⁻² ∑_{wt P = j} |tr (P Π)|²` of a code `Q` of dimension `K` with projector `Π`, the sum
running over the `3^j (n choose j)` Pauli operators of weight `j` without phase
(Gottesman, Definition 7.1, eq. (7.24)). -/
noncomputable def weightCoeff (Q : QCode (ι → F2)) (j : ℕ) : ℝ :=
  ((finrank ℂ Q : ℝ) ^ 2)⁻¹ *
    ∑ v : Symp ι F2 with Symp.weight v = j, Complex.normSq (sigma v * Q.projMatrix).trace

/-- The dual weight enumerator coefficient `B_j = K⁻¹ ∑_{wt P = j} tr (P Π P† Π)`
(Gottesman, Definition 7.2, eq. (7.33)). Each trace is a nonnegative real number
(`QCode.trace_dualTerm_nonneg`); the definition records its real part. -/
noncomputable def dualWeightCoeff (Q : QCode (ι → F2)) (j : ℕ) : ℝ :=
  (finrank ℂ Q : ℝ)⁻¹ *
    ∑ v : Symp ι F2 with Symp.weight v = j,
      (sigma v * Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace.re

/-- The shadow enumerator coefficient `Sh_j = K⁻¹ ∑_{wt P = j} tr (P Π P† Y^{⊗n} Π^* Y^{⊗n})`
(Gottesman, Definition 7.4, eq. (7.86)), with `Π^*` the entrywise complex conjugate in the
computational basis. Each trace is a nonnegative real number (`QCode.trace_shadowTerm_nonneg`);
the definition records its real part. -/
noncomputable def shadowCoeff (Q : QCode (ι → F2)) (j : ℕ) : ℝ :=
  (finrank ℂ Q : ℝ)⁻¹ *
    ∑ v : Symp ι F2 with Symp.weight v = j,
      (sigma v * Q.projMatrix * (sigma v)ᴴ * spinFlip Q.projMatrix).trace.re

section Basic

variable (Q : QCode (ι → F2))

theorem trace_projMatrix_eq : Q.projMatrix.trace = (finrank ℂ Q : ℂ) :=
  Submodule.trace_projMatrix Q

/-- The Pauli coefficients `tr (σ_v Π)` of the projector are real. -/
theorem star_trace_sigma_mul_projMatrix (v : Symp ι F2) :
    star (sigma v * Q.projMatrix).trace = (sigma v * Q.projMatrix).trace := by
  rw [← trace_conjTranspose, conjTranspose_mul, Submodule.conjTranspose_projMatrix,
    conjTranspose_sigma, Matrix.trace_mul_comm]

/-- `|tr (σ_v Π)|² = tr (σ_v Π)²`, the coefficient being real. -/
theorem normSq_trace_sigma_mul_projMatrix (v : Symp ι F2) :
    (Complex.normSq (sigma v * Q.projMatrix).trace : ℂ) =
      (sigma v * Q.projMatrix).trace * (sigma v * Q.projMatrix).trace := by
  rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, star_trace_sigma_mul_projMatrix]

/-- The terms of `B_j` are traces `tr (Nᴴ N)`. -/
theorem trace_dualTerm_eq (v : Symp ι F2) :
    (sigma v * Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace =
      ((Q.projMatrix * sigma v * Q.projMatrix)ᴴ *
        (Q.projMatrix * sigma v * Q.projMatrix)).trace := by
  rw [conjTranspose_sigma]
  exact Matrix.trace_mul_mul_mul_eq_conjTranspose (Submodule.conjTranspose_projMatrix Q)
    (Submodule.projMatrix_mul_self Q) (Submodule.conjTranspose_projMatrix Q)
    (Submodule.projMatrix_mul_self Q) (conjTranspose_sigma v)

/-- The terms `tr (P Π P† Π)` of `B_j` are nonnegative real numbers. -/
theorem trace_dualTerm_nonneg (v : Symp ι F2) :
    0 ≤ (sigma v * Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace := by
  rw [trace_dualTerm_eq]
  exact Matrix.trace_conjTranspose_mul_self_nonneg' _

/-- The terms of `Sh_j` are traces `tr (Nᴴ N)` (Gottesman, proof of Theorem 7.9 (a)). -/
theorem trace_shadowTerm_eq (v : Symp ι F2) :
    (sigma v * Q.projMatrix * (sigma v)ᴴ * spinFlip Q.projMatrix).trace =
      ((Q.projMatrix * sigma v * spinFlip Q.projMatrix)ᴴ *
        (Q.projMatrix * sigma v * spinFlip Q.projMatrix)).trace := by
  rw [conjTranspose_sigma]
  exact Matrix.trace_mul_mul_mul_eq_conjTranspose (Submodule.conjTranspose_projMatrix Q)
    (Submodule.projMatrix_mul_self Q) (spinFlip_isHermitian (Submodule.projMatrix_isHermitian Q))
    (spinFlip_mul_self (Submodule.projMatrix_mul_self Q)) (conjTranspose_sigma v)

/-- The terms `tr (P Π P† Y^{⊗n} Π^* Y^{⊗n})` of `Sh_j` are nonnegative real numbers
(Gottesman, Theorem 7.9 (a), eqs. (7.89)-(7.91)). -/
theorem trace_shadowTerm_nonneg (v : Symp ι F2) :
    0 ≤ (sigma v * Q.projMatrix * (sigma v)ᴴ * spinFlip Q.projMatrix).trace := by
  rw [trace_shadowTerm_eq]
  exact Matrix.trace_conjTranspose_mul_self_nonneg' _

/-- A nonnegative complex number is the real number given by its real part. -/
theorem _root_.Complex.ofReal_re_of_nonneg {z : ℂ} (h : 0 ≤ z) : (z.re : ℂ) = z :=
  Complex.ext (by simp) (by simp [(Complex.nonneg_iff.1 h).2])

/-- The coefficient `A_j` as a complex number: `K⁻² ∑_{wt v = j} tr (σ_v Π)²`. -/
theorem ofReal_weightCoeff (j : ℕ) :
    (Q.weightCoeff j : ℂ) = ((finrank ℂ Q : ℂ) ^ 2)⁻¹ *
      ∑ v : Symp ι F2 with Symp.weight v = j,
        (sigma v * Q.projMatrix).trace * (sigma v * Q.projMatrix).trace := by
  simp only [weightCoeff, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_sum, normSq_trace_sigma_mul_projMatrix]

/-- The coefficient `B_j` as a complex number, as in Gottesman, eq. (7.33). -/
theorem ofReal_dualWeightCoeff (j : ℕ) :
    (Q.dualWeightCoeff j : ℂ) = (finrank ℂ Q : ℂ)⁻¹ *
      ∑ v : Symp ι F2 with Symp.weight v = j,
        (sigma v * Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace := by
  simp only [dualWeightCoeff, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_re_of_nonneg (trace_dualTerm_nonneg Q _)]

/-- The coefficient `Sh_j` as a complex number, as in Gottesman, eq. (7.86). -/
theorem ofReal_shadowCoeff (j : ℕ) :
    (Q.shadowCoeff j : ℂ) = (finrank ℂ Q : ℂ)⁻¹ *
      ∑ v : Symp ι F2 with Symp.weight v = j,
        (sigma v * Q.projMatrix * (sigma v)ᴴ * spinFlip Q.projMatrix).trace := by
  simp only [shadowCoeff, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_re_of_nonneg (trace_shadowTerm_nonneg Q _)]

/-- `A_j ≥ 0` (Gottesman, Theorem 7.7 (b)). -/
theorem weightCoeff_nonneg (j : ℕ) : 0 ≤ Q.weightCoeff j :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => Complex.normSq_nonneg _)

/-- `B_j ≥ 0`. -/
theorem dualWeightCoeff_nonneg (j : ℕ) : 0 ≤ Q.dualWeightCoeff j :=
  mul_nonneg (by positivity) (sum_nonneg fun v _ =>
    (Complex.nonneg_iff.1 (trace_dualTerm_nonneg Q v)).1)

/-- **The shadow inequalities.** `Sh_j ≥ 0` for every code and every `j`
(Gottesman, Theorem 7.9 (a)). -/
theorem shadowCoeff_nonneg (j : ℕ) : 0 ≤ Q.shadowCoeff j :=
  mul_nonneg (by positivity) (sum_nonneg fun v _ =>
    (Complex.nonneg_iff.1 (trace_shadowTerm_nonneg Q v)).1)

end Basic

/-! ### Theorem 7.7: `A_0 = B_0 = 1`, `0 ≤ A_j ≤ B_j`, and the distance -/

section Theorem77

variable (Q : QCode (ι → F2))

omit [Fintype ι] [DecidableEq ι] in
theorem finrank_pos_iff [Finite ι] : 0 < finrank ℂ Q ↔ Q ≠ ⊥ := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]

theorem filter_weight_eq_zero :
    (univ.filter fun v : Symp ι F2 => Symp.weight v = 0) = {0} := by
  ext v
  simp

@[simp] theorem _root_.Pauli.sigma_zero : sigma (0 : Symp ι F2) = 1 := by
  rw [sigma, herm_zero, map_one]

/-- `A_0 = 1` (Gottesman, Theorem 7.7 (a), eq. (7.44)). -/
theorem weightCoeff_zero (hQ : Q ≠ ⊥) : Q.weightCoeff 0 = 1 := by
  have hK : (finrank ℂ Q : ℝ) ≠ 0 := by exact_mod_cast ((finrank_pos_iff Q).2 hQ).ne'
  rw [weightCoeff, filter_weight_eq_zero, sum_singleton, sigma_zero, Matrix.one_mul,
    trace_projMatrix_eq, Complex.normSq_natCast, ← pow_two, inv_mul_cancel₀ (pow_ne_zero 2 hK)]

/-- `B_0 = 1` (Gottesman, Theorem 7.7 (a), eq. (7.45)). -/
theorem dualWeightCoeff_zero (hQ : Q ≠ ⊥) : Q.dualWeightCoeff 0 = 1 := by
  have hK : (finrank ℂ Q : ℝ) ≠ 0 := by exact_mod_cast ((finrank_pos_iff Q).2 hQ).ne'
  rw [dualWeightCoeff, filter_weight_eq_zero, sum_singleton, sigma_zero, conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, Submodule.projMatrix_mul_self, trace_projMatrix_eq,
    Complex.natCast_re, inv_mul_cancel₀ hK]

/-- The zero code has all coefficients zero. -/
@[simp] theorem weightCoeff_bot (j : ℕ) : weightCoeff (⊥ : QCode (ι → F2)) j = 0 := by
  simp [weightCoeff]

@[simp] theorem dualWeightCoeff_bot (j : ℕ) : dualWeightCoeff (⊥ : QCode (ι → F2)) j = 0 := by
  simp [dualWeightCoeff]

@[simp] theorem shadowCoeff_bot (j : ℕ) : shadowCoeff (⊥ : QCode (ι → F2)) j = 0 := by
  simp [shadowCoeff]

/-- The Cauchy–Schwarz gap `K tr (σ_v Π σ_v Π) - |tr (σ_v Π)|²` of the Pauli operator `σ_v`. -/
noncomputable def csGap (v : Symp ι F2) : ℝ :=
  (finrank ℂ Q : ℝ) * (sigma v * Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace.re -
    Complex.normSq (sigma v * Q.projMatrix).trace

/-- The matrix whose squared Frobenius norm is `K` times the Cauchy–Schwarz gap. -/
noncomputable def csMatrix (v : Symp ι F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  (finrank ℂ Q : ℂ) • (Q.projMatrix * sigma v * Q.projMatrix) -
    (sigma v * Q.projMatrix).trace • Q.projMatrix

/-- The complex form of the Cauchy–Schwarz identity for `σ_v`. -/
theorem trace_csMatrix (v : Symp ι F2) :
    ((Q.csMatrix v)ᴴ * Q.csMatrix v).trace = (finrank ℂ Q : ℂ) * (Q.csGap v : ℂ) := by
  have h := Matrix.trace_conjTranspose_mul_self_cs (Submodule.conjTranspose_projMatrix Q)
    (Submodule.projMatrix_mul_self Q) (conjTranspose_sigma v)
  rw [trace_projMatrix_eq] at h
  rw [csMatrix, h, csGap, Complex.ofReal_sub, conjTranspose_sigma,
    Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_re_of_nonneg (by simpa [conjTranspose_sigma] using trace_dualTerm_nonneg Q v),
    normSq_trace_sigma_mul_projMatrix]

/-- The Cauchy–Schwarz inequality `|tr (σ_v Π)|² ≤ K tr (σ_v Π σ_v Π)`
(Gottesman, proof of Theorem 7.7 (b)). -/
theorem csGap_nonneg (v : Symp ι F2) : 0 ≤ Q.csGap v := by
  rcases Nat.eq_zero_or_pos (finrank ℂ Q) with hK | hK
  · have hQ : Q = ⊥ := Submodule.finrank_eq_zero.1 hK
    subst hQ
    simp [csGap]
  · have h0 := Matrix.trace_conjTranspose_mul_self_nonneg' (Q.csMatrix v)
    rw [trace_csMatrix, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.zero_le_real] at h0
    exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hK)).1 h0

/-- `tr (Π σ_v Π) = tr (σ_v Π)`. -/
theorem trace_projMatrix_mul_sigma_mul_projMatrix (v : Symp ι F2) :
    (Q.projMatrix * sigma v * Q.projMatrix).trace = (sigma v * Q.projMatrix).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Submodule.projMatrix_mul_self]

/-- **The equality case of Cauchy–Schwarz.** For a code of positive dimension, the gap
`K tr (σ_v Π σ_v Π) - |tr (σ_v Π)|²` vanishes exactly when `σ_v` is detectable
(Gottesman, proof of Theorem 7.7 (c), eq. (7.58)). -/
theorem csGap_eq_zero_iff (hQ : Q ≠ ⊥) (v : Symp ι F2) :
    Q.csGap v = 0 ↔ sigma v ∈ detectable Q := by
  have hK : (finrank ℂ Q : ℂ) ≠ 0 := by exact_mod_cast ((finrank_pos_iff Q).2 hQ).ne'
  have hiff : Q.csGap v = 0 ↔ Q.csMatrix v = 0 := by
    rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, trace_csMatrix, mul_eq_zero,
      or_iff_right hK, Complex.ofReal_eq_zero]
  rw [hiff, mem_detectable_iff_projMatrix, csMatrix, sub_eq_zero]
  constructor
  · intro h
    refine ⟨(sigma v * Q.projMatrix).trace / (finrank ℂ Q : ℂ), ?_⟩
    rw [div_eq_inv_mul, ← smul_smul, ← h, smul_smul, inv_mul_cancel₀ hK, one_smul]
  · rintro ⟨c, hc⟩
    have ht : (sigma v * Q.projMatrix).trace = c * (finrank ℂ Q : ℂ) := by
      rw [← trace_projMatrix_mul_sigma_mul_projMatrix, hc, Matrix.trace_smul,
        trace_projMatrix_eq, smul_eq_mul]
    rw [hc, ht, smul_smul, mul_comm]

/-- `B_j - A_j = K⁻² ∑_{wt v = j}` (Cauchy–Schwarz gap of `σ_v`). -/
theorem dualWeightCoeff_sub_weightCoeff (j : ℕ) :
    Q.dualWeightCoeff j - Q.weightCoeff j =
      ((finrank ℂ Q : ℝ) ^ 2)⁻¹ * ∑ v : Symp ι F2 with Symp.weight v = j, Q.csGap v := by
  simp only [dualWeightCoeff, weightCoeff, csGap, sum_sub_distrib, ← mul_sum]
  rcases eq_or_ne (finrank ℂ Q : ℝ) 0 with h | h
  · simp [h]
  · field_simp

/-- **`A_j ≤ B_j`** for every quantum code (Gottesman, Theorem 7.7 (b)). -/
theorem weightCoeff_le_dualWeightCoeff (j : ℕ) : Q.weightCoeff j ≤ Q.dualWeightCoeff j := by
  rw [← sub_nonneg, dualWeightCoeff_sub_weightCoeff]
  exact mul_nonneg (by positivity) (sum_nonneg fun v _ => Q.csGap_nonneg v)

/-- `A_j = B_j` exactly when every Pauli operator of weight `j` is detectable. -/
theorem weightCoeff_eq_dualWeightCoeff_iff (hQ : Q ≠ ⊥) (j : ℕ) :
    Q.weightCoeff j = Q.dualWeightCoeff j ↔
      ∀ v : Symp ι F2, Symp.weight v = j → sigma v ∈ detectable Q := by
  have hK : ((finrank ℂ Q : ℝ) ^ 2)⁻¹ ≠ 0 := by
    have : (finrank ℂ Q : ℝ) ≠ 0 := by exact_mod_cast ((finrank_pos_iff Q).2 hQ).ne'
    positivity
  rw [eq_comm, ← sub_eq_zero, dualWeightCoeff_sub_weightCoeff, mul_eq_zero, or_iff_right hK,
    sum_eq_zero_iff_of_nonneg fun v _ => Q.csGap_nonneg v]
  simp only [mem_filter, mem_univ, true_and, csGap_eq_zero_iff Q hQ]

/-- A code on qubits has distance at least `d` exactly when every Hermitian Pauli matrix `σ_v`
of weight less than `d` is detectable. -/
theorem distGE_iff_sigma {d : ℕ} :
    DistGE (X := fun _ : ι => F2) Q d ↔
      ∀ v : Symp ι F2, Symp.weight v < d → sigma v ∈ detectable Q := by
  rw [distGE_iff_pauli]
  constructor
  · intro h v hv
    exact h (herm v) (by rwa [GenPauli.weight_def, toSymp_herm])
  · intro h P hP
    have hv := h P.toSymp hP
    have h2 : toMatrix (GenPauli.ofSymp P.toSymp : Pauli ι) =
        (phaseChar (numY P.toSymp : ZMod 4))⁻¹ • sigma P.toSymp := by
      rw [sigma, toMatrix_herm, smul_smul,
        inv_mul_cancel₀ (GenPauli.addChar_ne_zero phaseChar _), one_smul]
    rw [GenPauli.eq_scalar_mul_ofSymp P, map_mul, GenPauli.toMatrix_scalar, Matrix.smul_mul,
      Matrix.one_mul, h2, smul_smul]
    exact Submodule.smul_mem _ _ hv

/-- **Theorem 7.7 (c).** A quantum code on qubits has distance at least `d` if and only if
`A_j = B_j` for all `j < d` (Gottesman, Theorem 7.7 (c), eqs. (7.55)-(7.58)). The zero code
satisfies both sides. -/
theorem distGE_iff_weightCoeff_eq_dualWeightCoeff {d : ℕ} :
    DistGE (X := fun _ : ι => F2) Q d ↔ ∀ j < d, Q.weightCoeff j = Q.dualWeightCoeff j := by
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · simp only [weightCoeff_bot, dualWeightCoeff_bot, implies_true, iff_true]
    exact fun S _ _ _ => by simp
  rw [distGE_iff_sigma]
  simp only [weightCoeff_eq_dualWeightCoeff_iff Q hQ]
  exact ⟨fun h j hj v hv => h v (hv ▸ hj), fun h v hv => h _ hv v rfl⟩

/-- A quantum code with `A_j = B_j` for every `j < d` has distance at least `d`. -/
theorem distGE_of_weightCoeff_eq {d : ℕ} (h : ∀ j < d, Q.weightCoeff j = Q.dualWeightCoeff j) :
    DistGE (X := fun _ : ι => F2) Q d :=
  (distGE_iff_weightCoeff_eq_dualWeightCoeff Q).2 h

/-- A quantum code of distance at least `d` has `A_j = B_j` for every `j < d`. -/
theorem DistGE.weightCoeff_eq {Q : QCode (ι → F2)} {d : ℕ}
    (h : DistGE (X := fun _ : ι => F2) Q d) {j : ℕ} (hj : j < d) :
    Q.weightCoeff j = Q.dualWeightCoeff j :=
  (distGE_iff_weightCoeff_eq_dualWeightCoeff Q).1 h j hj

end Theorem77

/-! ### Definition 7.3: pure codes -/

section Purity

variable (Q : QCode (ι → F2))

/-- The code `Q` is *pure* to distance `d` when `A_j = B_j = 0` for `0 < j < d`
(Gottesman, Definition 7.3).

**Book erratum:** Definition 7.3 asks for `A_j = B_j = 0` for all `j < d`; this is impossible
for `j = 0`, since `A_0 = B_0 = 1` (Theorem 7.7 (a)). The intended range is `0 < j < d`. -/
def IsPure (d : ℕ) : Prop :=
  ∀ j, 0 < j → j < d → Q.weightCoeff j = 0 ∧ Q.dualWeightCoeff j = 0

/-- `A_0 = B_0` for every code (both are `1`, or both are `0` for the zero code). -/
theorem weightCoeff_zero_eq_dualWeightCoeff_zero : Q.weightCoeff 0 = Q.dualWeightCoeff 0 := by
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · simp
  · rw [weightCoeff_zero Q hQ, dualWeightCoeff_zero Q hQ]

/-- Purity only needs `B_j = 0`, since `0 ≤ A_j ≤ B_j`. -/
theorem isPure_iff_dualWeightCoeff {d : ℕ} :
    Q.IsPure d ↔ ∀ j, 0 < j → j < d → Q.dualWeightCoeff j = 0 := by
  refine ⟨fun h j hj hjd => (h j hj hjd).2, fun h j hj hjd => ⟨?_, h j hj hjd⟩⟩
  exact le_antisymm ((Q.weightCoeff_le_dualWeightCoeff j).trans (h j hj hjd).le)
    (Q.weightCoeff_nonneg j)

/-- A pure code of distance `d` has distance at least `d`: purity is a strengthening of the
condition `A_j = B_j` of Theorem 7.7 (c). -/
theorem IsPure.distGE {Q : QCode (ι → F2)} {d : ℕ} (h : Q.IsPure d) :
    DistGE (X := fun _ : ι => F2) Q d := by
  refine Q.distGE_of_weightCoeff_eq fun j hj => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact Q.weightCoeff_zero_eq_dualWeightCoeff_zero
  · rw [(h j hj0 hj).1, (h j hj0 hj).2]

/-- A code is pure to distance `d` exactly when every Pauli error `E` of weight `0 < wt E < d`
takes the code to an orthogonal subspace: `Π E Π = 0`. -/
theorem isPure_iff_projMatrix_mul_sigma_mul_projMatrix {d : ℕ} :
    Q.IsPure d ↔ ∀ v : Symp ι F2, 0 < Symp.weight v → Symp.weight v < d →
      Q.projMatrix * sigma v * Q.projMatrix = 0 := by
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · simp [IsPure, Submodule.projMatrix_bot]
  have hK : (finrank ℂ Q : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast ((finrank_pos_iff Q).2 hQ).ne')
  have hterm : ∀ v : Symp ι F2,
      (sigma v * Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace.re = 0 ↔
        Q.projMatrix * sigma v * Q.projMatrix = 0 := fun v => by
    rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, ← trace_dualTerm_eq,
      ← Complex.ofReal_re_of_nonneg (trace_dualTerm_nonneg Q v), Complex.ofReal_eq_zero,
      Complex.ofReal_re]
  rw [isPure_iff_dualWeightCoeff]
  simp only [dualWeightCoeff, mul_eq_zero, hK, false_or]
  constructor
  · intro h v hv hvd
    have := (sum_eq_zero_iff_of_nonneg fun w _ =>
      (Complex.nonneg_iff.1 (trace_dualTerm_nonneg Q w)).1).1 (h _ hv hvd) v (by simp)
    exact (hterm v).1 this
  · intro h j hj hjd
    refine sum_eq_zero fun v hv => (hterm v).2 ?_
    have hvj := (mem_filter.1 hv).2
    exact h v (hvj ▸ hj) (hvj ▸ hjd)

/-- If some Pauli operator of weight `j` has `tr (σ_v Π) ≠ 0`, then `A_j > 0`. -/
theorem weightCoeff_pos_of_trace_ne_zero (hQ : Q ≠ ⊥) {v : Symp ι F2}
    (hv : (sigma v * Q.projMatrix).trace ≠ 0) : 0 < Q.weightCoeff (Symp.weight v) := by
  have hK : (0 : ℝ) < ((finrank ℂ Q : ℝ) ^ 2)⁻¹ := by
    have : (0 : ℝ) < finrank ℂ Q := by exact_mod_cast (finrank_pos_iff Q).2 hQ
    positivity
  rw [weightCoeff]
  refine mul_pos hK (lt_of_lt_of_le (Complex.normSq_pos.2 hv) ?_)
  exact single_le_sum (f := fun w => Complex.normSq (sigma w * Q.projMatrix).trace)
    (s := {w : Symp ι F2 | Symp.weight w = Symp.weight v})
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩)

/-- A code in which some Pauli operator of weight `0 < j < d` has a nonzero expectation value
`tr (σ_v Π)` is impure: for instance a degenerate stabilizer code, where some stabilizer element
of weight less than the distance acts trivially on the code (Gottesman, discussion after
Definition 7.3). -/
theorem not_isPure_of_trace_ne_zero (hQ : Q ≠ ⊥) {d : ℕ} {v : Symp ι F2}
    (hv0 : 0 < Symp.weight v) (hvd : Symp.weight v < d)
    (hv : (sigma v * Q.projMatrix).trace ≠ 0) : ¬ Q.IsPure d := fun h =>
  (Q.weightCoeff_pos_of_trace_ne_zero hQ hv).ne' (h _ hv0 hvd).1

end Purity

end QCode

/-! ### Krawtchouk generating identity in homogeneous form

The two lemmas below are the private helpers of `FTQCLean.Stabilizer.MacWilliams`, repeated
here because they are private there. -/

namespace QCode.Krawtchouk

open Polynomial

/-- The coefficients of `(C x + C a * X) ^ k` are `a ^ i * x ^ (k - i) * (k choose i)`. -/
private theorem coeff_C_add_C_mul_X_pow {R : Type*} [CommRing R] (x a : R) (k i : ℕ) :
    ((C x + C a * X) ^ k).coeff i = a ^ i * x ^ (k - i) * (k.choose i : R) := by
  rw [add_comm, add_pow]
  have hterm : ∀ m ∈ range (k + 1),
      (C a * X) ^ m * C x ^ (k - m) * (k.choose m : R[X]) =
        C (a ^ m * x ^ (k - m) * (k.choose m : R)) * X ^ m := fun m _ => by
    simp only [mul_pow, ← C_pow, ← C_eq_natCast, C_mul]
    ring
  rw [sum_congr rfl hterm, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [mem_range, not_lt] at h
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le h)]

/-- The homogeneous generating identity of the Krawtchouk polynomials over any commutative ring:
`∑ j ≤ n, K_j(z) * x ^ (n - j) * y ^ j = (x + c * y) ^ (n - z) * (x - y) ^ z` for `z ≤ n`. -/
private theorem sum_krawtchouk_mul_pow {R : Type*} [CommRing R] (c n z : ℕ) (hz : z ≤ n)
    (x y : R) :
    ∑ j ∈ range (n + 1), (krawtchouk c n j z : R) * x ^ (n - j) * y ^ j =
      (x + (c : R) * y) ^ (n - z) * (x - y) ^ z := by
  let Q : R[X] := (C x + C ((c : R) * y) * X) ^ (n - z) * (C x + C (-y) * X) ^ z
  have hcoeff : ∀ j, Q.coeff j = (krawtchouk c n j z : R) * x ^ (n - j) * y ^ j := by
    intro j
    rw [coeff_mul, ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      krawtchouk]
    push_cast
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun m hm => ?_
    have hmj : m ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hm)
    simp only [Prod.swap, coeff_C_add_C_mul_X_pow]
    by_cases h1 : m ≤ z
    · by_cases h2 : j - m ≤ n - z
      · have hxpow : x ^ (n - z - (j - m)) * x ^ (z - m) = x ^ (n - j) := by
          rw [← pow_add]
          congr 1
          omega
        have hypow : y ^ (j - m) * y ^ m = y ^ j := by
          rw [← pow_add]
          congr 1
          omega
        calc ((c : R) * y) ^ (j - m) * x ^ (n - z - (j - m)) * ((n - z).choose (j - m) : R) *
              ((-y) ^ m * x ^ (z - m) * (z.choose m : R))
            = (-1 : R) ^ m * (c : R) ^ (j - m) * (z.choose m : R) * ((n - z).choose (j - m) : R) *
                (x ^ (n - z - (j - m)) * x ^ (z - m)) * (y ^ (j - m) * y ^ m) := by
              rw [mul_pow, neg_eq_neg_one_mul, mul_pow]
              ring
          _ = (-1 : R) ^ m * (c : R) ^ (j - m) * (z.choose m : R) * ((n - z).choose (j - m) : R) *
                x ^ (n - j) * y ^ j := by
              rw [hxpow, hypow]
      · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h2)]
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h1)]
  have hdeg : Q.natDegree < n + 1 := by
    have h1 : ((C x + C ((c : R) * y) * X) ^ (n - z)).natDegree ≤ n - z := by compute_degree
    have h2 : ((C x + C (-y) * X) ^ z).natDegree ≤ z := by compute_degree
    have h3 : Q.natDegree ≤ (n - z) + z := natDegree_mul_le.trans (add_le_add h1 h2)
    omega
  have hQ : ∑ j ∈ range (n + 1), C (Q.coeff j) * X ^ j = Q :=
    (as_sum_range_C_mul_X_pow' Q hdeg).symm
  simp_rw [hcoeff] at hQ
  have heval := congrArg (evalRingHom (1 : R)) hQ
  simpa only [Q, map_sum, map_mul, map_pow, map_add, coe_evalRingHom, eval_C, eval_X, one_pow,
    mul_one, ← sub_eq_add_neg] using heval

/-- Turning a Krawtchouk relation `s * b j = ∑ i ≤ n, a i * K_j(i)` into the homogeneous
bivariate identity `s * ∑ b_j x^(n-j) y^j = ∑ a_i (x + 3y)^(n-i) (x - y)^i`. -/
private theorem enumerator_eq_of_krawtchouk {R : Type*} [CommRing R] {n : ℕ} (s : R)
    (a b : ℕ → R)
    (h : ∀ j, s * b j = ∑ i ∈ range (n + 1), a i * (krawtchouk 3 n j i : R)) (x y : R) :
    s * ∑ j ∈ range (n + 1), b j * x ^ (n - j) * y ^ j =
      ∑ i ∈ range (n + 1), a i * (x + 3 * y) ^ (n - i) * (x - y) ^ i := by
  rw [mul_sum]
  calc ∑ j ∈ range (n + 1), s * (b j * x ^ (n - j) * y ^ j)
      = ∑ j ∈ range (n + 1), (s * b j) * x ^ (n - j) * y ^ j :=
        sum_congr rfl fun _ _ => by ring
    _ = ∑ j ∈ range (n + 1), ∑ i ∈ range (n + 1),
          a i * ((krawtchouk 3 n j i : R) * x ^ (n - j) * y ^ j) := by
        refine sum_congr rfl fun j _ => ?_
        rw [h j, sum_mul, sum_mul]
        exact sum_congr rfl fun _ _ => by ring
    _ = ∑ i ∈ range (n + 1), a i *
          ∑ j ∈ range (n + 1), (krawtchouk 3 n j i : R) * x ^ (n - j) * y ^ j := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
    _ = ∑ i ∈ range (n + 1), a i * (x + 3 * y) ^ (n - i) * (x - y) ^ i := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_krawtchouk_mul_pow 3 n i (Nat.lt_succ_iff.1 (mem_range.1 hi)) x y,
          Nat.cast_ofNat, mul_assoc]


end QCode.Krawtchouk

/-! ### Theorem 7.8: the quantum MacWilliams identity -/

namespace QCode

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- The terms of `B_j` summed by the twirl identity:
`∑_{wt v = j} tr (σ_v Π σ_v Π) = 2⁻ⁿ ∑_i K_j(i) ∑_{wt u = i} tr (σ_u Π)²`
(Gottesman, eqs. (7.63)-(7.77)). -/
theorem sum_dualTerm_eq (j : ℕ) :
    ∑ v : Symp ι F2 with Symp.weight v = j,
        (sigma v * Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace =
      ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ i ∈ range (Fintype.card ι + 1),
        (krawtchouk 3 (Fintype.card ι) j i : ℂ) *
          ∑ u : Symp ι F2 with Symp.weight u = i,
            (sigma u * Q.projMatrix).trace * (sigma u * Q.projMatrix).trace := by
  simp_rw [conjTranspose_sigma]
  rw [sum_weight_trace_sigma_mul_mul_sigma_mul, sum_eq_sum_range_sum_weight]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [(mem_filter.1 hu).2, mul_assoc]

/-- The terms of `Sh_j` summed by the twirl identity:
`∑_{wt v = j} tr (σ_v Π σ_v Y Π^* Y) = 2⁻ⁿ ∑_i K_j(i) (-1)^i ∑_{wt u = i} tr (σ_u Π)²`
(Gottesman, eqs. (7.93)-(7.99)). -/
theorem sum_shadowTerm_eq (j : ℕ) :
    ∑ v : Symp ι F2 with Symp.weight v = j,
        (sigma v * Q.projMatrix * (sigma v)ᴴ * spinFlip Q.projMatrix).trace =
      ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ i ∈ range (Fintype.card ι + 1),
        (krawtchouk 3 (Fintype.card ι) j i : ℂ) * ((-1) ^ i *
          ∑ u : Symp ι F2 with Symp.weight u = i,
            (sigma u * Q.projMatrix).trace * (sigma u * Q.projMatrix).trace) := by
  simp_rw [conjTranspose_sigma]
  rw [sum_weight_trace_sigma_mul_mul_sigma_mul, sum_eq_sum_range_sum_weight]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have hsign : ((f2Sign ((Symp.weight u : ℕ) : F2) : ℤ) : ℂ) = (-1) ^ Symp.weight u := by
    rw [f2Sign_natCast]
    push_cast
    rfl
  rw [trace_sigma_mul_spinFlip, star_trace_sigma_mul_projMatrix, hsign, (mem_filter.1 hu).2]
  ring

/-- `∑_{wt u = i} tr (σ_u Π)² = K² A_i`. -/
theorem sum_trace_mul_trace_eq (i : ℕ) :
    ∑ u : Symp ι F2 with Symp.weight u = i,
        (sigma u * Q.projMatrix).trace * (sigma u * Q.projMatrix).trace =
      (finrank ℂ Q : ℂ) ^ 2 * (Q.weightCoeff i : ℂ) := by
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · simp [Submodule.projMatrix_bot]
  · have hK : (finrank ℂ Q : ℂ) ≠ 0 := by exact_mod_cast ((finrank_pos_iff Q).2 hQ).ne'
    rw [ofReal_weightCoeff, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hK), one_mul]

/-- Pulling the factor `K²` out of a Krawtchouk sum. -/
private theorem sum_krawtchouk_mul_sq (K : ℂ) (a : ℕ → ℂ) (n j : ℕ) :
    ∑ i ∈ range (n + 1), (krawtchouk 3 n j i : ℂ) * (K ^ 2 * a i) =
      K ^ 2 * ∑ i ∈ range (n + 1), a i * (krawtchouk 3 n j i : ℂ) := by
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Pulling the factor `K²` out of a signed Krawtchouk sum. -/
private theorem sum_krawtchouk_mul_neg_one_pow_mul_sq (K : ℂ) (a : ℕ → ℂ) (n j : ℕ) :
    ∑ i ∈ range (n + 1), (krawtchouk 3 n j i : ℂ) * ((-1) ^ i * (K ^ 2 * a i)) =
      K ^ 2 * ∑ i ∈ range (n + 1), (-1) ^ i * a i * (krawtchouk 3 n j i : ℂ) := by
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- **The quantum MacWilliams identity** in Krawtchouk form, for every quantum code on qubits:
`2ⁿ B_j = K ∑_{i ≤ n} A_i K_j(i)`, with the quaternary Krawtchouk polynomials `K_j`
(Gottesman, Theorem 7.8, eq. (7.77)). -/
theorem macWilliams (j : ℕ) :
    (2 : ℝ) ^ Fintype.card ι * Q.dualWeightCoeff j =
      (finrank ℂ Q : ℝ) * ∑ i ∈ range (Fintype.card ι + 1),
        Q.weightCoeff i * (krawtchouk 3 (Fintype.card ι) j i : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_dualWeightCoeff, sum_dualTerm_eq]
  simp_rw [sum_trace_mul_trace_eq]
  rw [sum_krawtchouk_mul_sq]
  rcases eq_or_ne (finrank ℂ Q : ℂ) 0 with h | h
  · simp [h]
  · field_simp

/-- **The quantum shadow identity** in Krawtchouk form, for every quantum code on qubits:
`2ⁿ Sh_j = K ∑_{i ≤ n} (-1)^i A_i K_j(i)` (Gottesman, Theorem 7.9 (b), eq. (7.99)). -/
theorem shadow_macWilliams (j : ℕ) :
    (2 : ℝ) ^ Fintype.card ι * Q.shadowCoeff j =
      (finrank ℂ Q : ℝ) * ∑ i ∈ range (Fintype.card ι + 1),
        (-1) ^ i * Q.weightCoeff i * (krawtchouk 3 (Fintype.card ι) j i : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_shadowCoeff, sum_shadowTerm_eq]
  simp_rw [sum_trace_mul_trace_eq]
  rw [sum_krawtchouk_mul_neg_one_pow_mul_sq]
  rcases eq_or_ne (finrank ℂ Q : ℂ) 0 with h | h
  · simp [h]
  · field_simp

/-- The MacWilliams identity solved for `B_j`: `B_j = K 2⁻ⁿ ∑_{i ≤ n} A_i K_j(i)`. -/
theorem dualWeightCoeff_eq (j : ℕ) :
    Q.dualWeightCoeff j = (finrank ℂ Q : ℝ) / 2 ^ Fintype.card ι *
      ∑ i ∈ range (Fintype.card ι + 1),
        Q.weightCoeff i * (krawtchouk 3 (Fintype.card ι) j i : ℝ) := by
  rw [div_mul_eq_mul_div, ← macWilliams, mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]

/-- The shadow identity solved for `Sh_j`: `Sh_j = K 2⁻ⁿ ∑_{i ≤ n} (-1)^i A_i K_j(i)`. -/
theorem shadowCoeff_eq (j : ℕ) :
    Q.shadowCoeff j = (finrank ℂ Q : ℝ) / 2 ^ Fintype.card ι *
      ∑ i ∈ range (Fintype.card ι + 1),
        (-1) ^ i * Q.weightCoeff i * (krawtchouk 3 (Fintype.card ι) j i : ℝ) := by
  rw [div_mul_eq_mul_div, ← shadow_macWilliams, mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]

/-! ### Weight enumerator polynomials -/

section Enumerators

/-- The homogeneous weight enumerator `A(x, y) = ∑_{j ≤ n} A_j x^(n-j) y^j`
(Gottesman, Definition 7.1, eq. (7.25), where `A(x) = A(1, x)`). -/
noncomputable def weightEnumerator (x y : ℝ) : ℝ :=
  ∑ j ∈ range (Fintype.card ι + 1), Q.weightCoeff j * x ^ (Fintype.card ι - j) * y ^ j

/-- The homogeneous dual weight enumerator `B(x, y) = ∑_{j ≤ n} B_j x^(n-j) y^j`
(Gottesman, Definition 7.2, eq. (7.34)). -/
noncomputable def dualWeightEnumerator (x y : ℝ) : ℝ :=
  ∑ j ∈ range (Fintype.card ι + 1), Q.dualWeightCoeff j * x ^ (Fintype.card ι - j) * y ^ j

/-- The homogeneous shadow enumerator `Sh(x, y) = ∑_{j ≤ n} Sh_j x^(n-j) y^j`
(Gottesman, Definition 7.4, eq. (7.87)). -/
noncomputable def shadowEnumerator (x y : ℝ) : ℝ :=
  ∑ j ∈ range (Fintype.card ι + 1), Q.shadowCoeff j * x ^ (Fintype.card ι - j) * y ^ j

/-- The univariate enumerator of the book: `A(1, x) = ∑_j A_j x^j`. -/
theorem weightEnumerator_one_left (x : ℝ) :
    Q.weightEnumerator 1 x = ∑ j ∈ range (Fintype.card ι + 1), Q.weightCoeff j * x ^ j := by
  simp [weightEnumerator]

theorem dualWeightEnumerator_one_left (x : ℝ) :
    Q.dualWeightEnumerator 1 x =
      ∑ j ∈ range (Fintype.card ι + 1), Q.dualWeightCoeff j * x ^ j := by
  simp [dualWeightEnumerator]

theorem shadowEnumerator_one_left (x : ℝ) :
    Q.shadowEnumerator 1 x = ∑ j ∈ range (Fintype.card ι + 1), Q.shadowCoeff j * x ^ j := by
  simp [shadowEnumerator]

/-- Homogeneity of a degree-`n` enumerator. -/
private theorem enumerator_smul (a : ℕ → ℝ) (n : ℕ) (c x y : ℝ) :
    ∑ j ∈ range (n + 1), a j * (c * x) ^ (n - j) * (c * y) ^ j =
      c ^ n * ∑ j ∈ range (n + 1), a j * x ^ (n - j) * y ^ j := by
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjn : n - j + j = n := Nat.sub_add_cancel (Nat.lt_succ_iff.1 (mem_range.1 hj))
  rw [mul_pow, mul_pow, ← hjn, pow_add, hjn]
  ring

/-- `A(c x, c y) = cⁿ A(x, y)`. -/
theorem weightEnumerator_smul (c x y : ℝ) :
    Q.weightEnumerator (c * x) (c * y) = c ^ Fintype.card ι * Q.weightEnumerator x y :=
  enumerator_smul _ _ c x y

/-- `B(c x, c y) = cⁿ B(x, y)`. -/
theorem dualWeightEnumerator_smul (c x y : ℝ) :
    Q.dualWeightEnumerator (c * x) (c * y) = c ^ Fintype.card ι * Q.dualWeightEnumerator x y :=
  enumerator_smul _ _ c x y

/-- `Sh(c x, c y) = cⁿ Sh(x, y)`. -/
theorem shadowEnumerator_smul (c x y : ℝ) :
    Q.shadowEnumerator (c * x) (c * y) = c ^ Fintype.card ι * Q.shadowEnumerator x y :=
  enumerator_smul _ _ c x y

/-- The value at `(1, 0)` of an enumerator is its constant coefficient. -/
private theorem enumerator_one_zero (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), a j * (1 : ℝ) ^ (n - j) * (0 : ℝ) ^ j = a 0 := by
  rw [sum_eq_single 0 (fun j _ hj => by simp [zero_pow hj]) (by simp)]
  simp

/-- `A(1, 0) = A_0 = 1`. -/
theorem weightEnumerator_one_zero (hQ : Q ≠ ⊥) : Q.weightEnumerator 1 0 = 1 := by
  rw [weightEnumerator, enumerator_one_zero, weightCoeff_zero Q hQ]

/-- `B(1, 0) = B_0 = 1`. -/
theorem dualWeightEnumerator_one_zero (hQ : Q ≠ ⊥) : Q.dualWeightEnumerator 1 0 = 1 := by
  rw [dualWeightEnumerator, enumerator_one_zero, dualWeightCoeff_zero Q hQ]

/-- **The quantum MacWilliams identity** in homogeneous form, for every quantum code on qubits:
`2ⁿ B(x, y) = K A(x + 3 y, x - y)` (Gottesman, Theorem 7.8, eq. (7.59), homogenized). -/
theorem macWilliams_enumerator (x y : ℝ) :
    (2 : ℝ) ^ Fintype.card ι * Q.dualWeightEnumerator x y =
      (finrank ℂ Q : ℝ) * Q.weightEnumerator (x + 3 * y) (x - y) := by
  have h := QCode.Krawtchouk.enumerator_eq_of_krawtchouk (n := Fintype.card ι)
    ((2 : ℝ) ^ Fintype.card ι) (fun i => (finrank ℂ Q : ℝ) * Q.weightCoeff i)
    (fun j => Q.dualWeightCoeff j)
    (fun j => by rw [macWilliams, mul_sum]; exact sum_congr rfl fun _ _ => by ring) x y
  rw [dualWeightEnumerator, h, weightEnumerator, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The quantum MacWilliams identity in the form of Gottesman, eq. (7.59):
`B(x) = K 2⁻ⁿ (1 + 3x)ⁿ A((1 - x) / (1 + 3x))`, with `A(x) = A(1, x)` and `B(x) = B(1, x)`. -/
theorem macWilliams_univariate (x : ℝ) (hx : 1 + 3 * x ≠ 0) :
    Q.dualWeightEnumerator 1 x = (finrank ℂ Q : ℝ) / 2 ^ Fintype.card ι *
      (1 + 3 * x) ^ Fintype.card ι * Q.weightEnumerator 1 ((1 - x) / (1 + 3 * x)) := by
  have h := Q.macWilliams_enumerator 1 x
  have hs := Q.weightEnumerator_smul (1 + 3 * x) 1 ((1 - x) / (1 + 3 * x))
  rw [mul_one, mul_div_cancel₀ _ hx] at hs
  rw [hs] at h
  field_simp
  linear_combination h

/-- The quantum MacWilliams identity with the halved arguments:
`B(x, y) = K A((x + 3 y) / 2, (x - y) / 2)`. -/
theorem dualWeightEnumerator_eq_mul_weightEnumerator_half (x y : ℝ) :
    Q.dualWeightEnumerator x y =
      (finrank ℂ Q : ℝ) * Q.weightEnumerator ((x + 3 * y) / 2) ((x - y) / 2) := by
  have h := Q.macWilliams_enumerator x y
  have hs := Q.weightEnumerator_smul (1 / 2) (x + 3 * y) (x - y)
  rw [one_div_mul_eq_div, one_div_mul_eq_div] at hs
  rw [hs, _root_.one_div_pow]
  have h2 : (2 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp
  linear_combination h

/-- **The shadow identity** in homogeneous form, for every quantum code on qubits:
`2ⁿ Sh(x, y) = K A(x + 3 y, y - x)` (Gottesman, Theorem 7.9 (b), eq. (7.88), homogenized). -/
theorem shadow_macWilliams_enumerator (x y : ℝ) :
    (2 : ℝ) ^ Fintype.card ι * Q.shadowEnumerator x y =
      (finrank ℂ Q : ℝ) * Q.weightEnumerator (x + 3 * y) (y - x) := by
  have h := QCode.Krawtchouk.enumerator_eq_of_krawtchouk (n := Fintype.card ι)
    ((2 : ℝ) ^ Fintype.card ι) (fun i => (finrank ℂ Q : ℝ) * ((-1) ^ i * Q.weightCoeff i))
    (fun j => Q.shadowCoeff j)
    (fun j => by rw [shadow_macWilliams, mul_sum]; exact sum_congr rfl fun _ _ => by ring) x y
  rw [shadowEnumerator, h, weightEnumerator, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show y - x = -1 * (x - y) by ring, mul_pow]
  ring

/-- The shadow identity in the form of Gottesman, eq. (7.88):
`Sh(x) = K 2⁻ⁿ (1 + 3x)ⁿ A((x - 1) / (1 + 3x))`. -/
theorem shadow_macWilliams_univariate (x : ℝ) (hx : 1 + 3 * x ≠ 0) :
    Q.shadowEnumerator 1 x = (finrank ℂ Q : ℝ) / 2 ^ Fintype.card ι *
      (1 + 3 * x) ^ Fintype.card ι * Q.weightEnumerator 1 ((x - 1) / (1 + 3 * x)) := by
  have h := Q.shadow_macWilliams_enumerator 1 x
  have hs := Q.weightEnumerator_smul (1 + 3 * x) 1 ((x - 1) / (1 + 3 * x))
  rw [mul_one, mul_div_cancel₀ _ hx] at hs
  rw [hs] at h
  field_simp
  linear_combination h

/-- The weight enumerator coefficients sum to `2ⁿ / K`: `A(1, 1) = 2ⁿ / K`. -/
theorem sum_weightCoeff (hQ : Q ≠ ⊥) :
    ∑ j ∈ range (Fintype.card ι + 1), Q.weightCoeff j =
      (2 : ℝ) ^ Fintype.card ι / (finrank ℂ Q : ℝ) := by
  have hK : (finrank ℂ Q : ℂ) ≠ 0 := by exact_mod_cast ((finrank_pos_iff Q).2 hQ).ne'
  have hpars : ∑ u : Symp ι F2, (sigma u * Q.projMatrix).trace * (sigma u * Q.projMatrix).trace =
      (2 : ℂ) ^ Fintype.card ι * (finrank ℂ Q : ℂ) := by
    have h := congrArg (fun M => (Q.projMatrix * M).trace) (eq_sum_trace_smul_sigma Q.projMatrix)
    simp only [Submodule.projMatrix_mul_self, trace_projMatrix_eq, Matrix.mul_sum,
      Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
    rw [h, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [Matrix.trace_mul_comm Q.projMatrix, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [ofReal_weightCoeff]
  rw [← mul_sum, ← sum_eq_sum_range_sum_weight, hpars]
  field_simp

/-- `A(4, 0) = 4ⁿ`, the value appearing in `B(1, 1)` and `Sh(1, 1)`. -/
private theorem weightEnumerator_four_zero (hQ : Q ≠ ⊥) :
    Q.weightEnumerator 4 0 = 2 ^ Fintype.card ι * 2 ^ Fintype.card ι := by
  have hs := Q.weightEnumerator_smul 4 1 0
  rw [mul_one, mul_zero, weightEnumerator_one_zero Q hQ, mul_one] at hs
  rw [hs, ← mul_pow]
  norm_num

/-- The dual weight enumerator coefficients sum to `2ⁿ K`: `B(1, 1) = 2ⁿ K`. -/
theorem sum_dualWeightCoeff (hQ : Q ≠ ⊥) :
    ∑ j ∈ range (Fintype.card ι + 1), Q.dualWeightCoeff j =
      (2 : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) := by
  have h := Q.macWilliams_enumerator 1 1
  rw [show (1 : ℝ) + 3 * 1 = 4 by norm_num, sub_self, weightEnumerator_four_zero Q hQ] at h
  have hB : Q.dualWeightEnumerator 1 1 =
      ∑ j ∈ range (Fintype.card ι + 1), Q.dualWeightCoeff j := by
    simp [dualWeightEnumerator]
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card ι) (two_ne_zero : (2 : ℝ) ≠ 0))
  rw [← hB, h]
  ring

/-- The shadow enumerator coefficients sum to `2ⁿ K`: `Sh(1, 1) = 2ⁿ K`. -/
theorem sum_shadowCoeff (hQ : Q ≠ ⊥) :
    ∑ j ∈ range (Fintype.card ι + 1), Q.shadowCoeff j =
      (2 : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) := by
  have h := Q.shadow_macWilliams_enumerator 1 1
  rw [show (1 : ℝ) + 3 * 1 = 4 by norm_num, sub_self, weightEnumerator_four_zero Q hQ] at h
  have hS : Q.shadowEnumerator 1 1 = ∑ j ∈ range (Fintype.card ι + 1), Q.shadowCoeff j := by
    simp [shadowEnumerator]
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card ι) (two_ne_zero : (2 : ℝ) ≠ 0))
  rw [← hS, h]
  ring

end Enumerators

end QCode

/-! ### Krawtchouk orthogonality and the inverse MacWilliams identity -/

namespace QCode.Krawtchouk

/-- The Krawtchouk polynomials sum to `4ⁿ [z = 0]`. -/
theorem sum_krawtchouk (n z : ℕ) (hz : z ≤ n) :
    ∑ j ∈ range (n + 1), krawtchouk 3 n j z = if z = 0 then 4 ^ n else 0 := by
  have h := sum_krawtchouk_mul_pow (R := ℤ) 3 n z hz 1 1
  simp only [Int.cast_id, one_pow, mul_one, sub_self] at h
  rw [h]
  split_ifs with hz0
  · subst hz0
    norm_num
  · rw [zero_pow hz0, mul_zero]

end QCode.Krawtchouk

namespace Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthogonality of the commutation characters: `∑_w (-1) ^ ⟨w, u⟩ = 4ⁿ [u = 0]`. -/
theorem sum_f2Sign_form_univ (u : Symp ι F2) :
    ∑ w : Symp ι F2, f2Sign (Symp.form w u) = if u = 0 then 4 ^ Fintype.card ι else 0 := by
  rw [sum_eq_sum_range_sum_weight]
  simp_rw [sum_f2Sign_form]
  rw [QCode.Krawtchouk.sum_krawtchouk _ _ (Symp.weight_le_card u)]
  simp only [Symp.weight_eq_zero]

omit [DecidableEq ι] in
/-- The commutation sign is symmetric in characteristic two. -/
theorem f2Sign_form_comm (v w : Symp ι F2) : f2Sign (Symp.form v w) = f2Sign (Symp.form w v) := by
  rw [Symp.form_swap, ZMod.neg_eq_self_mod_two]

omit [DecidableEq ι] in
/-- The character form of Krawtchouk orthogonality:
`∑_{i ≤ n} K_j(i) K_i(wt u) = 4ⁿ [wt u = j]`. -/
theorem sum_krawtchouk_mul_krawtchouk_weight (u : Symp ι F2) (j : ℕ) :
    ∑ i ∈ range (Fintype.card ι + 1),
        krawtchouk 3 (Fintype.card ι) j i * krawtchouk 3 (Fintype.card ι) i (Symp.weight u) =
      if Symp.weight u = j then 4 ^ Fintype.card ι else 0 := by
  classical
  have h1 : ∑ w : Symp ι F2, krawtchouk 3 (Fintype.card ι) j (Symp.weight w) *
        f2Sign (Symp.form w u) =
      ∑ i ∈ range (Fintype.card ι + 1),
        krawtchouk 3 (Fintype.card ι) j i * krawtchouk 3 (Fintype.card ι) i (Symp.weight u) := by
    rw [sum_eq_sum_range_sum_weight]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_f2Sign_form u i, mul_sum]
    exact sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2]
  rw [← h1]
  simp_rw [← sum_f2Sign_form _ j, sum_mul]
  rw [sum_comm]
  have hsign : ∀ v w : Symp ι F2,
      f2Sign (Symp.form v w) * f2Sign (Symp.form w u) = f2Sign (Symp.form w (v + u)) := by
    intro v w
    rw [map_add, AddChar.map_add_eq_mul, f2Sign_form_comm v w]
  simp_rw [hsign, sum_f2Sign_form_univ]
  have hvu : ∀ v : Symp ι F2, v + u = 0 ↔ v = u := fun v => by
    rw [add_eq_zero_iff_eq_neg, show -u = u from by ext i; exact ZMod.neg_eq_self_mod_two _]
  simp_rw [hvu]
  rw [sum_ite_eq']
  simp

omit [DecidableEq ι] in
/-- Every weight `l ≤ n` is the weight of some symplectic vector. -/
theorem exists_weight_eq {l : ℕ} (hl : l ≤ Fintype.card ι) :
    ∃ u : Symp ι F2, Symp.weight u = l := by
  classical
  obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (univ : Finset ι)) (by simpa using hl)
  refine ⟨Symp.mk (fun i => if i ∈ t then 1 else 0) 0, ?_⟩
  rw [← ht, Symp.weight]
  congr 1
  ext i
  by_cases hi : i ∈ t <;> simp [hi]

end Pauli

/-- **Orthogonality of the quaternary Krawtchouk polynomials**:
`∑_{i ≤ n} K_j(i) K_i(l) = 4ⁿ [l = j]` for `l ≤ n`. -/
theorem krawtchouk_orthogonality (n j l : ℕ) (hl : l ≤ n) :
    ∑ i ∈ range (n + 1), krawtchouk 3 n j i * krawtchouk 3 n i l =
      if l = j then 4 ^ n else 0 := by
  obtain ⟨u, hu⟩ := Pauli.exists_weight_eq (ι := Fin n) (by simpa using hl)
  have h := Pauli.sum_krawtchouk_mul_krawtchouk_weight u j
  rwa [hu, Fintype.card_fin] at h

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- There are no Pauli operators of weight more than `n`, so `A_j = 0` for `j > n`. -/
theorem weightCoeff_eq_zero_of_card_lt {j : ℕ} (hj : Fintype.card ι < j) :
    Q.weightCoeff j = 0 := by
  rw [weightCoeff, sum_eq_zero, mul_zero]
  intro v hv
  exact absurd ((mem_filter.1 hv).2 ▸ Symp.weight_le_card v) (not_le.2 hj)

/-- `B_j = 0` for `j > n`. -/
theorem dualWeightCoeff_eq_zero_of_card_lt {j : ℕ} (hj : Fintype.card ι < j) :
    Q.dualWeightCoeff j = 0 := by
  rw [dualWeightCoeff, sum_eq_zero, mul_zero]
  intro v hv
  exact absurd ((mem_filter.1 hv).2 ▸ Symp.weight_le_card v) (not_le.2 hj)

/-- `Sh_j = 0` for `j > n`. -/
theorem shadowCoeff_eq_zero_of_card_lt {j : ℕ} (hj : Fintype.card ι < j) :
    Q.shadowCoeff j = 0 := by
  rw [shadowCoeff, sum_eq_zero, mul_zero]
  intro v hv
  exact absurd ((mem_filter.1 hv).2 ▸ Symp.weight_le_card v) (not_le.2 hj)

/-- **The inverse quantum MacWilliams identity** for every quantum code on qubits:
`2ⁿ K A_j = ∑_{i ≤ n} B_i K_j(i)`, so that `A(x)` and `B(x)` determine each other
(Gottesman, Theorem 7.8, solved for `A`). -/
theorem macWilliams_dual (j : ℕ) :
    (2 : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) * Q.weightCoeff j =
      ∑ i ∈ range (Fintype.card ι + 1),
        Q.dualWeightCoeff i * (krawtchouk 3 (Fintype.card ι) j i : ℝ) := by
  set n := Fintype.card ι
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have hB : ∀ i, Q.dualWeightCoeff i = (finrank ℂ Q : ℝ) / 2 ^ n *
      ∑ l ∈ range (n + 1), Q.weightCoeff l * (krawtchouk 3 n i l : ℝ) := Q.dualWeightCoeff_eq
  simp_rw [hB]
  calc (2 : ℝ) ^ n * (finrank ℂ Q : ℝ) * Q.weightCoeff j
      = (finrank ℂ Q : ℝ) / 2 ^ n * ∑ l ∈ range (n + 1), Q.weightCoeff l *
          ∑ i ∈ range (n + 1), (krawtchouk 3 n j i : ℝ) * (krawtchouk 3 n i l : ℝ) := by
        have horth : ∀ l ∈ range (n + 1), Q.weightCoeff l *
            ∑ i ∈ range (n + 1), (krawtchouk 3 n j i : ℝ) * (krawtchouk 3 n i l : ℝ) =
              if l = j then Q.weightCoeff l * 4 ^ n else 0 := by
          intro l hl
          have := krawtchouk_orthogonality n j l (Nat.lt_succ_iff.1 (mem_range.1 hl))
          rw [← Int.cast_inj (α := ℝ)] at this
          push_cast at this
          rw [this]
          split_ifs <;> simp
        rw [sum_congr rfl horth, sum_ite_eq']
        split_ifs with hj
        · rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
          field_simp
        · rw [Q.weightCoeff_eq_zero_of_card_lt (by simpa using hj)]
          simp
    _ = _ := by
        simp_rw [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The inverse quantum MacWilliams identity in homogeneous form:
`2ⁿ K A(x, y) = B(x + 3 y, x - y)`. -/
theorem macWilliams_dual_enumerator (x y : ℝ) :
    (2 : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) * Q.weightEnumerator x y =
      Q.dualWeightEnumerator (x + 3 * y) (x - y) :=
  QCode.Krawtchouk.enumerator_eq_of_krawtchouk (n := Fintype.card ι)
    ((2 : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ)) (fun i => Q.dualWeightCoeff i)
    (fun j => Q.weightCoeff j) (fun j => Q.macWilliams_dual j) x y

/-- The inverse identity solved for `A_j`, for a code of positive dimension:
`A_j = (2ⁿ K)⁻¹ ∑_{i ≤ n} B_i K_j(i)`. -/
theorem weightCoeff_eq (hQ : Q ≠ ⊥) (j : ℕ) :
    Q.weightCoeff j = ((2 : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ))⁻¹ *
      ∑ i ∈ range (Fintype.card ι + 1),
        Q.dualWeightCoeff i * (krawtchouk 3 (Fintype.card ι) j i : ℝ) := by
  have hK : (2 : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero)
      (by exact_mod_cast ((finrank_pos_iff Q).2 hQ).ne')
  rw [← macWilliams_dual, inv_mul_cancel_left₀ hK]

end QCode
