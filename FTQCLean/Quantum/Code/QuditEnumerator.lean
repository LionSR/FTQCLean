/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.WeightEnumerator
import FTQCLean.Pauli.Matrix.Qudit
import FTQCLean.Stabilizer.Qudit

/-!
# Weight enumerators and the quantum MacWilliams identity for qudit codes

Let `Q` be a quantum code on `n` qudits of dimension `d`: any subspace of the state space
`(ι → ZMod d) → ℂ`, not necessarily a stabilizer code, with orthogonal projector `Π` and
dimension `K`. Writing `P_v = X^x Z^z` for the qudit Pauli matrix without phase above the
symplectic vector `v = (x | z)` over `ZMod d`, the Shor–Laflamme weight enumerator coefficients of
`Q` are

* `A_j = K⁻² ∑_{wt v = j} |tr (P_v Π)|²` (Definition 7.1),
* `B_j = K⁻¹ ∑_{wt v = j} tr (P_v Π P_v† Π)` (Definition 7.2).

The book states Section 7.4 for qubits and remarks after Theorem 7.8 that the theory "can also be
generalized to codes over qudits". This file carries out that generalization, for every `d ≠ 0`
(prime or not, odd or even): the only inputs are that the `d²ⁿ` matrices `P_v` form a basis of the
matrix algebra (`QuditPauli.matrixBasis`) and that the commutation character `ω = e^{2πi/d}` is
primitive (`QuditPauli.isPrimitive_phaseChar`). Unlike the qubit case, `P_v` is unitary but not
Hermitian, so `P_v†` appears where the qubit proof uses `P_v` again.

* **Theorem 7.7.** `A_0 = B_0 = 1`, `0 ≤ A_j ≤ B_j`, and `Q` has distance at least `d'` if and
  only if `A_j = B_j` for all `j < d'`. The Cauchy–Schwarz argument is run for the non-Hermitian
  error `E = P_v†`: for `N = K Π E Π - tr (E Π) Π` one has
  `tr (Nᴴ N) = K (K tr (E† Π E Π) - |tr (E Π)|²)`.
* **Definition 7.3.** Pure qudit codes and their characterization `Π P_v Π = 0`.
* **Theorem 7.8** (qudit quantum MacWilliams identity). `dⁿ B_j = K ∑_i A_i K_j(i)` with the
  Krawtchouk polynomials `K_j = krawtchouk (d² - 1) n j` of the alphabet of `d²` letters,
  `dⁿ B(x, y) = K A(x + (d² - 1) y, x - y)`, the book's univariate form
  `B(x) = K d⁻ⁿ (1 + (d² - 1) x)ⁿ A((1 - x)/(1 + (d² - 1) x))`, the values
  `A(1, 1) = dⁿ / K` and `B(1, 1) = dⁿ K`, and the inverse identity
  `dⁿ K A_j = ∑_i B_i K_j(i)`.
* **Propositions 7.5 and 7.6** for qudit stabilizer codes of prime dimension `p`: `A_j` and `B_j`
  count the vectors of weight `j` in the stabilizer `Ŝ` and in its symplectic dual `Ŝ^⊥`.

The MacWilliams identity rests on two facts. The *twirl identity*
`tr (P_v M P_v† N) = d⁻ⁿ ∑_u ω^⟨v,u⟩ tr (P_u† M) tr (P_u N)` comes from the Pauli expansion
`M = d⁻ⁿ ∑_u tr (P_u† M) P_u` and `P_v P_u P_v† = ω^⟨v,u⟩ P_u`. The *commutation character sum*
`∑_{wt v = j} ω^⟨v,u⟩ = K_j (wt u)` is `sum_prod_eq_krawtchouk` for the letters
`ZMod d × ZMod d` and the one-qudit commutation character, whose rows at nonzero letters sum to
zero by the primitivity of `ω`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 7.4: Definitions 7.1-7.3, Propositions 7.5-7.6, Theorems 7.7-7.8, eqs. (7.24)-(7.80),
and the remark after Theorem 7.8 on codes over qudits; Section 8.1 for the qudit Pauli group.

## Main definitions

* `QuditPauli.sigma v`: the qudit Pauli matrix `P_v` without phase above `v : Symp ι (ZMod d)`.
* `QCode.quditWeightCoeff Q j`, `QCode.quditDualWeightCoeff Q j`: `A_j`, `B_j`
  (Definitions 7.1, 7.2).
* `QCode.quditWeightEnumerator`, `QCode.quditDualWeightEnumerator`: the homogeneous enumerators
  `A(x, y)`, `B(x, y)`.
* `QCode.IsQuditPure Q d'`: purity (Definition 7.3).

## Main statements

* `QuditPauli.trace_sigma_mul_mul_conjTranspose_mul`: the qudit twirl identity.
* `QuditPauli.sum_phaseChar_form`: the qudit commutation character sum.
* `QCode.quditWeightCoeff_zero`, `QCode.quditDualWeightCoeff_zero`: `A_0 = B_0 = 1`
  (Theorem 7.7 (a)).
* `QCode.quditWeightCoeff_nonneg`, `QCode.quditWeightCoeff_le_quditDualWeightCoeff`:
  `0 ≤ A_j ≤ B_j` (Theorem 7.7 (b)).
* `QCode.distGE_iff_quditWeightCoeff_eq_quditDualWeightCoeff`: distance at least `d'` iff
  `A_j = B_j` for `j < d'` (Theorem 7.7 (c)).
* `QCode.isQuditPure_iff_projMatrix_mul_sigma_mul_projMatrix`, `QCode.IsQuditPure.distGE`:
  purity (Definition 7.3).
* `QCode.quditMacWilliams`, `QCode.quditMacWilliams_enumerator`,
  `QCode.quditMacWilliams_univariate`: Theorem 7.8 for qudits.
* `QCode.sum_quditWeightCoeff`, `QCode.sum_quditDualWeightCoeff`: `A(1, 1) = dⁿ / K`,
  `B(1, 1) = dⁿ K`.
* `QCode.quditMacWilliams_dual`, `QCode.quditMacWilliams_dual_enumerator`: the inverse identity.
* `QuditStabCode.quditWeightCoeff_codeSpace`, `QuditStabCode.quditDualWeightCoeff_codeSpace`:
  Propositions 7.5 and 7.6 for qudit stabilizer codes; `QuditStabCode.macWilliams_card` and
  `QuditStabCode.card_dual_eq_card_hat_of_distGE` are their consequences.

## Implementation notes

The coefficients are real numbers. The traces in `B_j` are shown to be nonnegative reals
(`QCode.trace_quditDualTerm_nonneg`); the definition records their real parts and
`QCode.ofReal_quditDualWeightCoeff` gives back the complex form of eq. (7.33). The zero code has
all coefficients zero, so statements that need `A_0 = 1` assume `Q ≠ ⊥`. The qubit theory of
`FTQCLean.Quantum.Code.WeightEnumerator` uses the Hermitian Pauli matrices and the quaternary
Krawtchouk polynomials; for `d = 2` the coefficients defined here agree with it term by term
up to the identification of `ZMod 2`-qudits with qubits, which is not formalized here.
-/

open Matrix Finset Module
open scoped ComplexOrder

namespace QuditPauli

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The qudit Pauli matrix `P_v = X^x Z^z` without phase above the symplectic vector
`v = (x | z)`. -/
noncomputable abbrev sigma (v : Symp ι (ZMod d)) : Matrix (ι → ZMod d) (ι → ZMod d) ℂ :=
  toMatrix (GenPauli.ofSymp v : QuditPauli d ι)

/-- The qudit Pauli matrix of the zero vector is the identity. -/
@[simp] theorem sigma_zero : sigma (0 : Symp ι (ZMod d)) = 1 := by
  rw [sigma, ← map_one (toMatrix (d := d) (ι := ι))]
  rfl

/-- `P_v P_v† = 1`. -/
@[simp] theorem sigma_mul_conjTranspose (v : Symp ι (ZMod d)) : sigma v * (sigma v)ᴴ = 1 := by
  rw [sigma, conjTranspose_toMatrix, ← map_mul, mul_inv_cancel, map_one]

/-- `P_v† P_v = 1`. -/
@[simp] theorem conjTranspose_mul_sigma (v : Symp ι (ZMod d)) : (sigma v)ᴴ * sigma v = 1 := by
  rw [sigma, conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one]

/-- Commuting two qudit Pauli matrices costs `ω` to the symplectic form:
`P_v P_u = ω^⟨v, u⟩ P_u P_v` (Gottesman, eq. (8.15)). -/
theorem sigma_mul_comm (v u : Symp ι (ZMod d)) :
    sigma v * sigma u = phaseChar d (Symp.form v u) • (sigma u * sigma v) := by
  rw [sigma, sigma, GenPauli.toMatrix_mul_comm, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp]
  rfl

/-- Conjugating a qudit Pauli matrix by another one: `P_v P_u P_v† = ω^⟨v, u⟩ P_u`. -/
theorem sigma_mul_sigma_mul_conjTranspose (v u : Symp ι (ZMod d)) :
    sigma v * sigma u * (sigma v)ᴴ = phaseChar d (Symp.form v u) • sigma u := by
  rw [sigma_mul_comm, Matrix.smul_mul, Matrix.mul_assoc, sigma_mul_conjTranspose, Matrix.mul_one]

/-- The Pauli expansion of a matrix with the qudit Pauli matrices:
`M = d⁻ⁿ ∑_u tr (P_u† M) P_u` (Gottesman, eq. (7.60), for qudits). -/
theorem eq_sum_trace_smul_sigma (M : Matrix (ι → ZMod d) (ι → ZMod d) ℂ) :
    M = ∑ u : Symp ι (ZMod d),
      (((d : ℂ) ^ Fintype.card ι)⁻¹ * ((sigma u)ᴴ * M).trace) • sigma u := by
  have h := GenPauli.eq_sum_trace_smul_toMatrix (φ := AddMonoidHom.id (ZMod d)) (phaseChar d)
    (isPrimitive_phaseChar_id d) M
  rwa [ZMod.card] at h

/-- Conjugating a matrix by `P_v` multiplies its Pauli coefficients by the commutation phases. -/
theorem sigma_mul_mul_conjTranspose (v : Symp ι (ZMod d))
    (M : Matrix (ι → ZMod d) (ι → ZMod d) ℂ) :
    sigma v * M * (sigma v)ᴴ = ∑ u : Symp ι (ZMod d),
      (((d : ℂ) ^ Fintype.card ι)⁻¹ * ((sigma u)ᴴ * M).trace * phaseChar d (Symp.form v u)) •
        sigma u := by
  conv_lhs => rw [eq_sum_trace_smul_sigma M]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, sigma_mul_sigma_mul_conjTranspose, smul_smul]

/-- **The qudit twirl identity.**
`tr (P_v M P_v† N) = d⁻ⁿ ∑_u ω^⟨v, u⟩ tr (P_u† M) tr (P_u N)`
(Gottesman, proof of Theorem 7.8, eqs. (7.60)-(7.65), for qudits). -/
theorem trace_sigma_mul_mul_conjTranspose_mul (v : Symp ι (ZMod d))
    (M N : Matrix (ι → ZMod d) (ι → ZMod d) ℂ) :
    (sigma v * M * (sigma v)ᴴ * N).trace = ((d : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ u : Symp ι (ZMod d), phaseChar d (Symp.form v u) * ((sigma u)ᴴ * M).trace *
        (sigma u * N).trace := by
  rw [sigma_mul_mul_conjTranspose, Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

/-! ### Character sums over the qudit Pauli operators of a given weight -/

/-- The identification of a symplectic vector `(x | z)` over `ZMod d` with the word
`i ↦ (x i, z i)` over the `d²`-letter alphabet `ZMod d × ZMod d`. -/
def sympWord (ι : Type*) (d : ℕ) : Symp ι (ZMod d) ≃ (ι → ZMod d × ZMod d) where
  toFun v i := (v (Sum.inl i), v (Sum.inr i))
  invFun f := Symp.mk (fun i => (f i).1) (fun i => (f i).2)
  left_inv v := funext fun x => by cases x <;> rfl
  right_inv _ := funext fun _ => rfl

omit [NeZero d] [DecidableEq ι] in
/-- The weight of a symplectic vector is the Hamming weight of its word. -/
theorem hammingNorm_sympWord (v : Symp ι (ZMod d)) :
    hammingNorm (sympWord ι d v) = Symp.weight v := by
  simp only [hammingNorm, Symp.weight, Symp.support]
  congr 1
  ext i
  by_cases h1 : v (Sum.inl i) = 0 <;> simp [sympWord, h1]

/-- The one-qudit commutation character on `ZMod d × ZMod d`: the letter `b = (b₁, b₂)` of `v`
against the letter `a = (a₁, a₂)` of `u` gives `ω^(b₂ a₁ - b₁ a₂)`. -/
private noncomputable def commKernel (d : ℕ) [NeZero d] (a b : ZMod d × ZMod d) : ℂ :=
  phaseChar d (b.2 * a.1 - b.1 * a.2)

/-- The rows of the one-qudit commutation character at a nonzero letter sum to zero, by the
primitivity of `ω`. -/
private theorem sum_commKernel {a : ZMod d × ZMod d} (ha : a ≠ 0) :
    ∑ b, commKernel d a b = 0 := by
  have hψ := isPrimitive_phaseChar d
  have h : ∀ b : ZMod d × ZMod d, commKernel d a b =
      phaseChar d (b.1 * -a.2) * phaseChar d (b.2 * a.1) := fun b => by
    rw [commKernel, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [h, Fintype.sum_prod_type, ← Finset.sum_mul_sum, AddChar.sum_mulShift _ hψ]
  by_cases h1 : a.1 = 0
  · have h2 : a.2 ≠ 0 := fun h2 => ha (Prod.ext h1 h2)
    simp [h2]
  · simp [h1]

/-- **The qudit commutation character sum.** Summing `ω^⟨v, u⟩` over the qudit Pauli operators
`v` of weight `j` gives the Krawtchouk polynomial `K_j (wt u)` for the alphabet of `d²` letters
(Gottesman, proof of Theorem 7.8, eqs. (7.66)-(7.77), for qudits). -/
theorem sum_phaseChar_form (u : Symp ι (ZMod d)) (j : ℕ) :
    ∑ v : Symp ι (ZMod d) with Symp.weight v = j, phaseChar d (Symp.form v u) =
      krawtchouk (d ^ 2 - 1) (Fintype.card ι) j (Symp.weight u) := by
  have h := sum_prod_eq_krawtchouk (R := ℂ) (commKernel d) (fun b => by simp [commKernel])
    (fun a => by simp [commKernel]) (fun a ha => sum_commKernel ha) (sympWord ι d u) j
  have hc : Fintype.card (ZMod d × ZMod d) - 1 = d ^ 2 - 1 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  rw [hc, hammingNorm_sympWord] at h
  rw [← h]
  refine Finset.sum_equiv (sympWord ι d) (fun v => by simp [hammingNorm_sympWord]) fun v _ => ?_
  simp only [commKernel, ← AddChar.map_sum_eq_prod]
  congr 1
  rw [Symp.form_apply, dotProduct, dotProduct, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [sympWord, Equiv.coe_fn_mk, Symp.x_apply, Symp.z_apply]

/-- Splitting a sum over the qudit Pauli operators according to the weight. -/
theorem sum_eq_sum_range_sum_weight {M : Type*} [AddCommMonoid M]
    (g : Symp ι (ZMod d) → M) :
    ∑ u, g u = ∑ i ∈ range (Fintype.card ι + 1),
      ∑ u : Symp ι (ZMod d) with Symp.weight u = i, g u :=
  (Finset.sum_fiberwise_of_maps_to
    (fun u _ => mem_range.2 (Nat.lt_succ_of_le (Symp.weight_le_card u))) g).symm

/-- **The weight-`j` qudit twirl.**
`∑_{wt v = j} tr (P_v M P_v† N) = d⁻ⁿ ∑_u K_j (wt u) tr (P_u† M) tr (P_u N)`
(Gottesman, proof of Theorem 7.8, eqs. (7.60)-(7.77), for qudits). -/
theorem sum_weight_trace_sigma_mul_mul_conjTranspose_mul (j : ℕ)
    (M N : Matrix (ι → ZMod d) (ι → ZMod d) ℂ) :
    ∑ v : Symp ι (ZMod d) with Symp.weight v = j, (sigma v * M * (sigma v)ᴴ * N).trace =
      ((d : ℂ) ^ Fintype.card ι)⁻¹ * ∑ u : Symp ι (ZMod d),
        (krawtchouk (d ^ 2 - 1) (Fintype.card ι) j (Symp.weight u) : ℂ) *
          ((sigma u)ᴴ * M).trace * (sigma u * N).trace := by
  simp_rw [trace_sigma_mul_mul_conjTranspose_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_phaseChar_form]

end QuditPauli

/-! ### Two trace identities for projectors and non-Hermitian errors -/

namespace Matrix

variable {n : Type*} [Fintype n]

/-- For Hermitian idempotents `P`, `R` and any `E`, `tr (E P E† R) = tr ((P E† R)ᴴ (P E† R))`; in
particular it is a nonnegative real number (Gottesman, proof of Theorem 7.7 (b), for unitary
errors that need not be Hermitian). -/
theorem trace_mul_mul_conjTranspose_mul_eq {P R : Matrix n n ℂ} (hP : Pᴴ = P)
    (hP2 : P * P = P) (hR : Rᴴ = R) (hR2 : R * R = R) (E : Matrix n n ℂ) :
    (E * P * Eᴴ * R).trace = ((P * Eᴴ * R)ᴴ * (P * Eᴴ * R)).trace := by
  rw [conjTranspose_mul, conjTranspose_mul, hP, hR, conjTranspose_conjTranspose]
  calc (E * P * Eᴴ * R).trace = (E * P * Eᴴ * R * R).trace := by
        rw [Matrix.mul_assoc _ R R, hR2]
    _ = (R * (E * P * Eᴴ * R)).trace := Matrix.trace_mul_comm _ _
    _ = (R * (E * P) * (P * Eᴴ * R)).trace := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P P, hP2]

/-- **The Cauchy–Schwarz identity** for a not necessarily Hermitian `E`. For a Hermitian
idempotent `P` of trace `K`, put `t = tr (E P)` and `N = K (P E P) - t P`. Then
`tr (Nᴴ N) = K (K tr (E† P E P) - t̄ t)`. Since `tr (Nᴴ N) ≥ 0`, this is the inequality
`|tr (E P)|² ≤ K tr (E† P E P)` of Gottesman, proof of Theorem 7.7 (b), eqs. (7.49)-(7.54), and
equality holds exactly when `P E P` is a multiple of `P`. -/
theorem trace_conjTranspose_mul_self_cs' {P : Matrix n n ℂ} (hP : Pᴴ = P) (hP2 : P * P = P)
    (E : Matrix n n ℂ) :
    ((P.trace • (P * E * P) - (E * P).trace • P)ᴴ *
        (P.trace • (P * E * P) - (E * P).trace • P)).trace =
      P.trace * (P.trace * (Eᴴ * P * E * P).trace - star (E * P).trace * (E * P).trace) := by
  have hK : star P.trace = P.trace := by rw [← trace_conjTranspose, hP]
  have ht : star (E * P).trace = (Eᴴ * P).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hP, Matrix.trace_mul_comm]
  have hA : (P * E * P)ᴴ = P * Eᴴ * P := by
    rw [conjTranspose_mul, conjTranspose_mul, hP, Matrix.mul_assoc]
  have hN : (P.trace • (P * E * P) - (E * P).trace • P)ᴴ =
      P.trace • (P * Eᴴ * P) - star (E * P).trace • P := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, hK, hA, hP]
  have hAP : ∀ F : Matrix n n ℂ, P * F * P * P = P * F * P := fun F => by
    rw [Matrix.mul_assoc _ P P, hP2]
  have hPA : ∀ F : Matrix n n ℂ, P * (P * F * P) = P * F * P := fun F => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP2]
  have htrA : ∀ F : Matrix n n ℂ, (P * F * P).trace = (F * P).trace := fun F => by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hP2]
  have htrAA : (P * Eᴴ * P * (P * E * P)).trace = (Eᴴ * P * E * P).trace := by
    have : P * Eᴴ * P * (P * E * P) = P * (Eᴴ * P * E * P) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P, hP2]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc _ P P, hP2]
  rw [hN]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hAP,
    hPA, hP2, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htrA, htrAA, ← ht]
  ring

end Matrix

/-! ### The weight enumerators of a general qudit code -/

namespace QCode

open QuditPauli

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Shor–Laflamme weight enumerator coefficient of a qudit code `Q` of dimension `K` with
projector `Π`: `A_j = K⁻² ∑_{wt P = j} |tr (P Π)|²`, the sum running over the
`(d² - 1)^j (n choose j)` qudit Pauli operators `P = X^x Z^z` of weight `j` without phase
(Gottesman, Definition 7.1, eq. (7.24), generalized to qudits as in the remark after
Theorem 7.8). -/
noncomputable def quditWeightCoeff (Q : QCode (ι → ZMod d)) (j : ℕ) : ℝ :=
  ((finrank ℂ Q : ℝ) ^ 2)⁻¹ *
    ∑ v : Symp ι (ZMod d) with Symp.weight v = j, Complex.normSq (sigma v * Q.projMatrix).trace

/-- The dual weight enumerator coefficient of a qudit code: `B_j = K⁻¹ ∑_{wt P = j} tr (P Π P† Π)`
(Gottesman, Definition 7.2, eq. (7.33), generalized to qudits). Each trace is a nonnegative real
number (`QCode.trace_quditDualTerm_nonneg`); the definition records its real part. -/
noncomputable def quditDualWeightCoeff (Q : QCode (ι → ZMod d)) (j : ℕ) : ℝ :=
  (finrank ℂ Q : ℝ)⁻¹ *
    ∑ v : Symp ι (ZMod d) with Symp.weight v = j,
      (sigma v * Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace.re

section Basic

variable (Q : QCode (ι → ZMod d))

/-- The complex conjugate of the coefficient `tr (P_v Π)` is `tr (P_v† Π)`. -/
theorem star_trace_quditSigma_mul_projMatrix (v : Symp ι (ZMod d)) :
    star (sigma v * Q.projMatrix).trace = ((sigma v)ᴴ * Q.projMatrix).trace := by
  rw [← trace_conjTranspose, conjTranspose_mul, Submodule.conjTranspose_projMatrix,
    Matrix.trace_mul_comm]

/-- `|tr (P_v Π)|² = tr (P_v† Π) tr (P_v Π)`. -/
theorem normSq_trace_quditSigma_mul_projMatrix (v : Symp ι (ZMod d)) :
    (Complex.normSq (sigma v * Q.projMatrix).trace : ℂ) =
      ((sigma v)ᴴ * Q.projMatrix).trace * (sigma v * Q.projMatrix).trace := by
  rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, star_trace_quditSigma_mul_projMatrix]

/-- The terms of `B_j` are traces `tr (Nᴴ N)`. -/
theorem trace_quditDualTerm_eq (v : Symp ι (ZMod d)) :
    (sigma v * Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace =
      ((Q.projMatrix * (sigma v)ᴴ * Q.projMatrix)ᴴ *
        (Q.projMatrix * (sigma v)ᴴ * Q.projMatrix)).trace :=
  Matrix.trace_mul_mul_conjTranspose_mul_eq (Submodule.conjTranspose_projMatrix Q)
    (Submodule.projMatrix_mul_self Q) (Submodule.conjTranspose_projMatrix Q)
    (Submodule.projMatrix_mul_self Q) (sigma v)

/-- The terms `tr (P Π P† Π)` of `B_j` are nonnegative real numbers. -/
theorem trace_quditDualTerm_nonneg (v : Symp ι (ZMod d)) :
    0 ≤ (sigma v * Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace := by
  rw [trace_quditDualTerm_eq]
  exact Matrix.trace_conjTranspose_mul_self_nonneg' _

/-- The coefficient `A_j` as a complex number: `K⁻² ∑_{wt v = j} tr (P_v† Π) tr (P_v Π)`. -/
theorem ofReal_quditWeightCoeff (j : ℕ) :
    (Q.quditWeightCoeff j : ℂ) = ((finrank ℂ Q : ℂ) ^ 2)⁻¹ *
      ∑ v : Symp ι (ZMod d) with Symp.weight v = j,
        ((sigma v)ᴴ * Q.projMatrix).trace * (sigma v * Q.projMatrix).trace := by
  simp only [quditWeightCoeff, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_sum, normSq_trace_quditSigma_mul_projMatrix]

/-- The coefficient `B_j` as a complex number, as in Gottesman, eq. (7.33). -/
theorem ofReal_quditDualWeightCoeff (j : ℕ) :
    (Q.quditDualWeightCoeff j : ℂ) = (finrank ℂ Q : ℂ)⁻¹ *
      ∑ v : Symp ι (ZMod d) with Symp.weight v = j,
        (sigma v * Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace := by
  simp only [quditDualWeightCoeff, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum,
    Complex.ofReal_re_of_nonneg (trace_quditDualTerm_nonneg Q _)]

/-- `A_j ≥ 0` (Gottesman, Theorem 7.7 (b), for qudits). -/
theorem quditWeightCoeff_nonneg (j : ℕ) : 0 ≤ Q.quditWeightCoeff j :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => Complex.normSq_nonneg _)

/-- `B_j ≥ 0`. -/
theorem quditDualWeightCoeff_nonneg (j : ℕ) : 0 ≤ Q.quditDualWeightCoeff j :=
  mul_nonneg (by positivity) (sum_nonneg fun v _ =>
    (Complex.nonneg_iff.1 (trace_quditDualTerm_nonneg Q v)).1)

end Basic

/-! ### Theorem 7.7 for qudits: `A_0 = B_0 = 1`, `0 ≤ A_j ≤ B_j`, and the distance -/

section Theorem77

variable (Q : QCode (ι → ZMod d))

omit [Fintype ι] [DecidableEq ι] in
/-- A nonzero code has nonzero dimension. -/
theorem finrank_ne_zero_of_ne_bot [Finite ι] (hQ : Q ≠ ⊥) : (finrank ℂ Q : ℂ) ≠ 0 := by
  rw [Nat.cast_ne_zero, ne_eq, Submodule.finrank_eq_zero]
  exact hQ

/-- The only qudit Pauli operator of weight `0` is the identity. -/
theorem filter_quditWeight_eq_zero :
    (univ.filter fun v : Symp ι (ZMod d) => Symp.weight v = 0) = {0} := by
  ext v
  simp

/-- `A_0 = 1` (Gottesman, Theorem 7.7 (a), eq. (7.44), for qudits). -/
theorem quditWeightCoeff_zero (hQ : Q ≠ ⊥) : Q.quditWeightCoeff 0 = 1 := by
  have hK : (finrank ℂ Q : ℝ) ≠ 0 := by exact_mod_cast Q.finrank_ne_zero_of_ne_bot hQ
  rw [quditWeightCoeff, filter_quditWeight_eq_zero, sum_singleton, sigma_zero, Matrix.one_mul,
    Submodule.trace_projMatrix, Complex.normSq_natCast, ← pow_two,
    inv_mul_cancel₀ (pow_ne_zero 2 hK)]

/-- `B_0 = 1` (Gottesman, Theorem 7.7 (a), eq. (7.45), for qudits). -/
theorem quditDualWeightCoeff_zero (hQ : Q ≠ ⊥) : Q.quditDualWeightCoeff 0 = 1 := by
  have hK : (finrank ℂ Q : ℝ) ≠ 0 := by exact_mod_cast Q.finrank_ne_zero_of_ne_bot hQ
  rw [quditDualWeightCoeff, filter_quditWeight_eq_zero, sum_singleton, sigma_zero,
    conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Submodule.projMatrix_mul_self,
    Submodule.trace_projMatrix, Complex.natCast_re, inv_mul_cancel₀ hK]

/-- The zero code has all coefficients zero. -/
@[simp] theorem quditWeightCoeff_bot (j : ℕ) :
    quditWeightCoeff (⊥ : QCode (ι → ZMod d)) j = 0 := by
  simp [quditWeightCoeff]

/-- The zero code has all dual coefficients zero. -/
@[simp] theorem quditDualWeightCoeff_bot (j : ℕ) :
    quditDualWeightCoeff (⊥ : QCode (ι → ZMod d)) j = 0 := by
  simp [quditDualWeightCoeff]

/-- The Cauchy–Schwarz gap `K tr (P_v Π P_v† Π) - |tr (P_v Π)|²` of the qudit Pauli operator
`P_v`. -/
noncomputable def quditCsGap (v : Symp ι (ZMod d)) : ℝ :=
  (finrank ℂ Q : ℝ) * (sigma v * Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace.re -
    Complex.normSq (sigma v * Q.projMatrix).trace

/-- The matrix `K Π P_v† Π - tr (P_v† Π) Π`, whose squared Frobenius norm is `K` times the
Cauchy–Schwarz gap. -/
noncomputable def quditCsMatrix (v : Symp ι (ZMod d)) : Matrix (ι → ZMod d) (ι → ZMod d) ℂ :=
  (finrank ℂ Q : ℂ) • (Q.projMatrix * (sigma v)ᴴ * Q.projMatrix) -
    ((sigma v)ᴴ * Q.projMatrix).trace • Q.projMatrix

/-- The complex form of the Cauchy–Schwarz identity for `P_v`. -/
theorem trace_quditCsMatrix (v : Symp ι (ZMod d)) :
    ((Q.quditCsMatrix v)ᴴ * Q.quditCsMatrix v).trace =
      (finrank ℂ Q : ℂ) * (Q.quditCsGap v : ℂ) := by
  have h := Matrix.trace_conjTranspose_mul_self_cs' (Submodule.conjTranspose_projMatrix Q)
    (Submodule.projMatrix_mul_self Q) (sigma v)ᴴ
  rw [Submodule.trace_projMatrix, conjTranspose_conjTranspose] at h
  rw [quditCsMatrix, h, quditCsGap, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_re_of_nonneg (trace_quditDualTerm_nonneg Q v),
    normSq_trace_quditSigma_mul_projMatrix, ← star_trace_quditSigma_mul_projMatrix, star_star]
  ring

/-- The Cauchy–Schwarz inequality `|tr (P_v Π)|² ≤ K tr (P_v Π P_v† Π)`
(Gottesman, proof of Theorem 7.7 (b), for qudits). -/
theorem quditCsGap_nonneg (v : Symp ι (ZMod d)) : 0 ≤ Q.quditCsGap v := by
  rcases Nat.eq_zero_or_pos (finrank ℂ Q) with hK | hK
  · have hQ : Q = ⊥ := Submodule.finrank_eq_zero.1 hK
    subst hQ
    simp [quditCsGap]
  · have h0 := Matrix.trace_conjTranspose_mul_self_nonneg' (Q.quditCsMatrix v)
    rw [trace_quditCsMatrix, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.zero_le_real] at h0
    exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hK)).1 h0

/-- **The equality case of Cauchy–Schwarz.** For a qudit code of positive dimension, the gap
`K tr (P_v Π P_v† Π) - |tr (P_v Π)|²` vanishes exactly when `P_v` is detectable
(Gottesman, proof of Theorem 7.7 (c), eq. (7.58), for qudits). -/
theorem quditCsGap_eq_zero_iff (hQ : Q ≠ ⊥) (v : Symp ι (ZMod d)) :
    Q.quditCsGap v = 0 ↔ sigma v ∈ detectable Q := by
  have hK := Q.finrank_ne_zero_of_ne_bot hQ
  have hiff : Q.quditCsGap v = 0 ↔ Q.quditCsMatrix v = 0 := by
    rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, trace_quditCsMatrix, mul_eq_zero,
      or_iff_right hK, Complex.ofReal_eq_zero]
  have hdet : sigma v ∈ detectable Q ↔ (sigma v)ᴴ ∈ detectable Q :=
    ⟨conjTranspose_mem_detectable, fun h => by
      simpa using conjTranspose_mem_detectable h⟩
  rw [hiff, hdet, mem_detectable_iff_projMatrix, quditCsMatrix, sub_eq_zero]
  constructor
  · intro h
    refine ⟨((sigma v)ᴴ * Q.projMatrix).trace / (finrank ℂ Q : ℂ), ?_⟩
    rw [div_eq_inv_mul, ← smul_smul, ← h, smul_smul, inv_mul_cancel₀ hK, one_smul]
  · rintro ⟨c, hc⟩
    have ht : ((sigma v)ᴴ * Q.projMatrix).trace = c * (finrank ℂ Q : ℂ) := by
      have h1 : (Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace =
          ((sigma v)ᴴ * Q.projMatrix).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
          Submodule.projMatrix_mul_self]
      rw [← h1, hc, Matrix.trace_smul, Submodule.trace_projMatrix, smul_eq_mul]
    rw [hc, ht, smul_smul, mul_comm]

/-- `B_j - A_j = K⁻² ∑_{wt v = j}` (Cauchy–Schwarz gap of `P_v`). -/
theorem quditDualWeightCoeff_sub_quditWeightCoeff (j : ℕ) :
    Q.quditDualWeightCoeff j - Q.quditWeightCoeff j =
      ((finrank ℂ Q : ℝ) ^ 2)⁻¹ *
        ∑ v : Symp ι (ZMod d) with Symp.weight v = j, Q.quditCsGap v := by
  simp only [quditDualWeightCoeff, quditWeightCoeff, quditCsGap, sum_sub_distrib, ← mul_sum]
  rcases eq_or_ne (finrank ℂ Q : ℝ) 0 with h | h
  · simp [h]
  · field_simp

/-- **`A_j ≤ B_j`** for every qudit code (Gottesman, Theorem 7.7 (b), for qudits). -/
theorem quditWeightCoeff_le_quditDualWeightCoeff (j : ℕ) :
    Q.quditWeightCoeff j ≤ Q.quditDualWeightCoeff j := by
  rw [← sub_nonneg, quditDualWeightCoeff_sub_quditWeightCoeff]
  exact mul_nonneg (by positivity) (sum_nonneg fun v _ => Q.quditCsGap_nonneg v)

/-- `A_j = B_j` exactly when every qudit Pauli operator of weight `j` is detectable. -/
theorem quditWeightCoeff_eq_quditDualWeightCoeff_iff (hQ : Q ≠ ⊥) (j : ℕ) :
    Q.quditWeightCoeff j = Q.quditDualWeightCoeff j ↔
      ∀ v : Symp ι (ZMod d), Symp.weight v = j → sigma v ∈ detectable Q := by
  have hK : ((finrank ℂ Q : ℝ) ^ 2)⁻¹ ≠ 0 := by
    have : (finrank ℂ Q : ℝ) ≠ 0 := by exact_mod_cast Q.finrank_ne_zero_of_ne_bot hQ
    positivity
  rw [eq_comm, ← sub_eq_zero, quditDualWeightCoeff_sub_quditWeightCoeff, mul_eq_zero,
    or_iff_right hK, sum_eq_zero_iff_of_nonneg fun v _ => Q.quditCsGap_nonneg v]
  simp only [mem_filter, mem_univ, true_and, quditCsGap_eq_zero_iff Q hQ]

/-- A qudit code has distance at least `d'` exactly when every qudit Pauli matrix `P_v` without
phase of weight less than `d'` is detectable. This holds for every `d ≠ 0`, prime or not. -/
theorem distGE_iff_quditSigma {d' : ℕ} :
    DistGE (X := fun _ : ι => ZMod d) Q d' ↔
      ∀ v : Symp ι (ZMod d), Symp.weight v < d' → sigma v ∈ detectable Q := by
  cases d' with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => distGE_zero Q⟩
  | succ d' =>
    rw [distGE_succ_iff_siteErrors_le, ← GenPauli.span_toMatrix_weight_le (phaseChar d)
      (isPrimitive_phaseChar_id d), Submodule.span_le]
    constructor
    · intro h v hv
      exact h ⟨GenPauli.ofSymp v, by
        simpa [GenPauli.weight_def] using Nat.lt_succ_iff.1 hv, rfl⟩
    · rintro h _ ⟨P, hP, rfl⟩
      have hv := h P.toSymp (Nat.lt_succ_of_le hP)
      change toMatrix P ∈ detectable Q
      rw [GenPauli.eq_scalar_mul_ofSymp P, map_mul, toMatrix_scalar, Matrix.smul_mul,
        Matrix.one_mul]
      exact Submodule.smul_mem _ _ hv

/-- **Theorem 7.7 (c) for qudits.** A quantum code on qudits of any dimension `d ≠ 0` has
distance at least `d'` if and only if `A_j = B_j` for all `j < d'` (Gottesman, Theorem 7.7 (c),
eqs. (7.55)-(7.58), generalized to qudits). The zero code satisfies both sides. -/
theorem distGE_iff_quditWeightCoeff_eq_quditDualWeightCoeff {d' : ℕ} :
    DistGE (X := fun _ : ι => ZMod d) Q d' ↔
      ∀ j < d', Q.quditWeightCoeff j = Q.quditDualWeightCoeff j := by
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · simp only [quditWeightCoeff_bot, quditDualWeightCoeff_bot, implies_true, iff_true]
    exact fun S _ _ _ => by simp
  rw [distGE_iff_quditSigma]
  simp only [quditWeightCoeff_eq_quditDualWeightCoeff_iff Q hQ]
  exact ⟨fun h j hj v hv => h v (hv ▸ hj), fun h v hv => h _ hv v rfl⟩

/-- A qudit code of distance at least `d'` has `A_j = B_j` for every `j < d'`. -/
theorem DistGE.quditWeightCoeff_eq {Q : QCode (ι → ZMod d)} {d' : ℕ}
    (h : DistGE (X := fun _ : ι => ZMod d) Q d') {j : ℕ} (hj : j < d') :
    Q.quditWeightCoeff j = Q.quditDualWeightCoeff j :=
  (distGE_iff_quditWeightCoeff_eq_quditDualWeightCoeff Q).1 h j hj

end Theorem77

/-! ### Definition 7.3 for qudits: pure codes -/

section Purity

variable (Q : QCode (ι → ZMod d))

/-- The qudit code `Q` is *pure* to distance `d'` when `A_j = B_j = 0` for `0 < j < d'`
(Gottesman, Definition 7.3, for qudits).

**Book erratum:** Definition 7.3 asks for `A_j = B_j = 0` for all `j < d`; this is impossible
for `j = 0`, since `A_0 = B_0 = 1` (Theorem 7.7 (a)). The intended range is `0 < j < d`, as for
qubits (`QCode.IsPure`). -/
def IsQuditPure (d' : ℕ) : Prop :=
  ∀ j, 0 < j → j < d' → Q.quditWeightCoeff j = 0 ∧ Q.quditDualWeightCoeff j = 0

/-- `A_0 = B_0` for every qudit code (both are `1`, or both are `0` for the zero code). -/
theorem quditWeightCoeff_zero_eq_quditDualWeightCoeff_zero :
    Q.quditWeightCoeff 0 = Q.quditDualWeightCoeff 0 := by
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · simp
  · rw [quditWeightCoeff_zero Q hQ, quditDualWeightCoeff_zero Q hQ]

/-- Purity only needs `B_j = 0`, since `0 ≤ A_j ≤ B_j`. -/
theorem isQuditPure_iff_quditDualWeightCoeff {d' : ℕ} :
    Q.IsQuditPure d' ↔ ∀ j, 0 < j → j < d' → Q.quditDualWeightCoeff j = 0 := by
  refine ⟨fun h j hj hjd => (h j hj hjd).2, fun h j hj hjd => ⟨?_, h j hj hjd⟩⟩
  exact le_antisymm ((Q.quditWeightCoeff_le_quditDualWeightCoeff j).trans (h j hj hjd).le)
    (Q.quditWeightCoeff_nonneg j)

/-- A pure qudit code of distance `d'` has distance at least `d'`. -/
theorem IsQuditPure.distGE {Q : QCode (ι → ZMod d)} {d' : ℕ} (h : Q.IsQuditPure d') :
    DistGE (X := fun _ : ι => ZMod d) Q d' := by
  refine (distGE_iff_quditWeightCoeff_eq_quditDualWeightCoeff Q).2 fun j hj => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact Q.quditWeightCoeff_zero_eq_quditDualWeightCoeff_zero
  · rw [(h j hj0 hj).1, (h j hj0 hj).2]

/-- A qudit code is pure to distance `d'` exactly when every qudit Pauli error `P_v` of weight
`0 < wt v < d'` takes the code to an orthogonal subspace: `Π P_v Π = 0`. -/
theorem isQuditPure_iff_projMatrix_mul_sigma_mul_projMatrix {d' : ℕ} :
    Q.IsQuditPure d' ↔ ∀ v : Symp ι (ZMod d), 0 < Symp.weight v → Symp.weight v < d' →
      Q.projMatrix * sigma v * Q.projMatrix = 0 := by
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · simp [IsQuditPure, Submodule.projMatrix_bot]
  have hK : (finrank ℂ Q : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast Q.finrank_ne_zero_of_ne_bot hQ)
  have hterm : ∀ v : Symp ι (ZMod d),
      (sigma v * Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace.re = 0 ↔
        Q.projMatrix * sigma v * Q.projMatrix = 0 := fun v => by
    rw [← Complex.ofReal_eq_zero, Complex.ofReal_re_of_nonneg (trace_quditDualTerm_nonneg Q v),
      trace_quditDualTerm_eq, Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
    constructor
    · intro h
      simpa [Matrix.conjTranspose_mul, Submodule.conjTranspose_projMatrix, Matrix.mul_assoc]
        using congrArg Matrix.conjTranspose h
    · intro h
      simpa [Matrix.conjTranspose_mul, Submodule.conjTranspose_projMatrix, Matrix.mul_assoc]
        using congrArg Matrix.conjTranspose h
  rw [isQuditPure_iff_quditDualWeightCoeff]
  simp only [quditDualWeightCoeff, mul_eq_zero, hK, false_or]
  constructor
  · intro h v hv hvd
    have := (sum_eq_zero_iff_of_nonneg fun w _ =>
      (Complex.nonneg_iff.1 (trace_quditDualTerm_nonneg Q w)).1).1 (h _ hv hvd) v (by simp)
    exact (hterm v).1 this
  · intro h j hj hjd
    refine sum_eq_zero fun v hv => (hterm v).2 ?_
    have hvj := (mem_filter.1 hv).2
    exact h v (hvj ▸ hj) (hvj ▸ hjd)

/-- A qudit code in which some Pauli operator of weight `0 < j < d'` has a nonzero expectation
value `tr (P_v Π)` is impure (Gottesman, discussion after Definition 7.3, for qudits). -/
theorem not_isQuditPure_of_trace_ne_zero (hQ : Q ≠ ⊥) {d' : ℕ} {v : Symp ι (ZMod d)}
    (hv0 : 0 < Symp.weight v) (hvd : Symp.weight v < d')
    (hv : (sigma v * Q.projMatrix).trace ≠ 0) : ¬ Q.IsQuditPure d' := by
  intro h
  have hK : (0 : ℝ) < ((finrank ℂ Q : ℝ) ^ 2)⁻¹ := by
    have : (finrank ℂ Q : ℝ) ≠ 0 := by exact_mod_cast Q.finrank_ne_zero_of_ne_bot hQ
    positivity
  have hpos : 0 < Q.quditWeightCoeff (Symp.weight v) := by
    rw [quditWeightCoeff]
    refine mul_pos hK (lt_of_lt_of_le (Complex.normSq_pos.2 hv) ?_)
    exact single_le_sum (f := fun w => Complex.normSq (sigma w * Q.projMatrix).trace)
      (s := {w : Symp ι (ZMod d) | Symp.weight w = Symp.weight v})
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩)
  exact hpos.ne' (h _ hv0 hvd).1

end Purity

end QCode

/-! ### The homogeneous Krawtchouk generating identity for any alphabet

The two lemmas below are the private helpers of `FTQCLean.Quantum.Code.WeightEnumerator`, there
stated for the alphabet of four letters, repeated here for an alphabet of `c + 1` letters. -/

namespace QCode.QuditKrawtchouk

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
`∑ j ≤ n, K_j(z) * x ^ (n - j) * y ^ j = (x + c * y) ^ (n - z) * (x - y) ^ z` for `z ≤ n`
(Gottesman, eq. (7.80), homogenized, for an alphabet of `c + 1` letters). -/
theorem sum_krawtchouk_mul_pow {R : Type*} [CommRing R] (c n z : ℕ) (hz : z ≤ n) (x y : R) :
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
            = (-1 : R) ^ m * (c : R) ^ (j - m) * (z.choose m : R) *
                ((n - z).choose (j - m) : R) *
                (x ^ (n - z - (j - m)) * x ^ (z - m)) * (y ^ (j - m) * y ^ m) := by
              rw [mul_pow, neg_eq_neg_one_mul, mul_pow]
              ring
          _ = (-1 : R) ^ m * (c : R) ^ (j - m) * (z.choose m : R) *
                ((n - z).choose (j - m) : R) * x ^ (n - j) * y ^ j := by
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
bivariate identity `s * ∑ b_j x^(n-j) y^j = ∑ a_i (x + c y)^(n-i) (x - y)^i`. -/
theorem enumerator_eq_of_krawtchouk {R : Type*} [CommRing R] {c n : ℕ} (s : R)
    (a b : ℕ → R)
    (h : ∀ j, s * b j = ∑ i ∈ range (n + 1), a i * (krawtchouk c n j i : R)) (x y : R) :
    s * ∑ j ∈ range (n + 1), b j * x ^ (n - j) * y ^ j =
      ∑ i ∈ range (n + 1), a i * (x + (c : R) * y) ^ (n - i) * (x - y) ^ i := by
  rw [mul_sum]
  calc ∑ j ∈ range (n + 1), s * (b j * x ^ (n - j) * y ^ j)
      = ∑ j ∈ range (n + 1), (s * b j) * x ^ (n - j) * y ^ j :=
        sum_congr rfl fun _ _ => by ring
    _ = ∑ j ∈ range (n + 1), ∑ i ∈ range (n + 1),
          a i * ((krawtchouk c n j i : R) * x ^ (n - j) * y ^ j) := by
        refine sum_congr rfl fun j _ => ?_
        rw [h j, sum_mul, sum_mul]
        exact sum_congr rfl fun _ _ => by ring
    _ = ∑ i ∈ range (n + 1), a i *
          ∑ j ∈ range (n + 1), (krawtchouk c n j i : R) * x ^ (n - j) * y ^ j := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
    _ = ∑ i ∈ range (n + 1), a i * (x + (c : R) * y) ^ (n - i) * (x - y) ^ i := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_krawtchouk_mul_pow c n i (Nat.lt_succ_iff.1 (mem_range.1 hi)) x y, mul_assoc]

/-- The Krawtchouk polynomials for `c + 1` letters sum to `(c + 1)ⁿ [z = 0]`. -/
theorem sum_krawtchouk (c n z : ℕ) (hz : z ≤ n) :
    ∑ j ∈ range (n + 1), krawtchouk c n j z = if z = 0 then ((c : ℤ) + 1) ^ n else 0 := by
  have h := sum_krawtchouk_mul_pow (R := ℤ) c n z hz 1 1
  simp only [Int.cast_id, one_pow, mul_one, sub_self] at h
  rw [h]
  split_ifs with hz0
  · subst hz0
    rw [Nat.sub_zero, pow_zero, mul_one, add_comm]
  · rw [zero_pow hz0, mul_zero]

end QCode.QuditKrawtchouk

/-! ### Theorem 7.8 for qudits: the quantum MacWilliams identity -/

namespace QCode

open QuditPauli

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → ZMod d))

/-- The terms of `B_j` summed by the qudit twirl identity:
`∑_{wt v = j} tr (P_v Π P_v† Π) = d⁻ⁿ ∑_i K_j(i) ∑_{wt u = i} tr (P_u† Π) tr (P_u Π)`
(Gottesman, eqs. (7.60)-(7.77), for qudits). -/
theorem sum_quditDualTerm_eq (j : ℕ) :
    ∑ v : Symp ι (ZMod d) with Symp.weight v = j,
        (sigma v * Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace =
      ((d : ℂ) ^ Fintype.card ι)⁻¹ * ∑ i ∈ range (Fintype.card ι + 1),
        (krawtchouk (d ^ 2 - 1) (Fintype.card ι) j i : ℂ) *
          ∑ u : Symp ι (ZMod d) with Symp.weight u = i,
            ((sigma u)ᴴ * Q.projMatrix).trace * (sigma u * Q.projMatrix).trace := by
  rw [sum_weight_trace_sigma_mul_mul_conjTranspose_mul, QuditPauli.sum_eq_sum_range_sum_weight]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [(mem_filter.1 hu).2, mul_assoc]

/-- `∑_{wt u = i} tr (P_u† Π) tr (P_u Π) = K² A_i`. -/
theorem sum_quditTrace_mul_trace_eq (i : ℕ) :
    ∑ u : Symp ι (ZMod d) with Symp.weight u = i,
        ((sigma u)ᴴ * Q.projMatrix).trace * (sigma u * Q.projMatrix).trace =
      (finrank ℂ Q : ℂ) ^ 2 * (Q.quditWeightCoeff i : ℂ) := by
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · simp [Submodule.projMatrix_bot]
  · rw [ofReal_quditWeightCoeff, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 (Q.finrank_ne_zero_of_ne_bot hQ)), one_mul]

/-- **The quantum MacWilliams identity for qudits** in Krawtchouk form, for every quantum code
on qudits of dimension `d`: `dⁿ B_j = K ∑_{i ≤ n} A_i K_j(i)`, with the Krawtchouk polynomials
`K_j` of the alphabet of `d²` letters (Gottesman, Theorem 7.8, eq. (7.77), generalized to qudits
as in the remark after Theorem 7.8). -/
theorem quditMacWilliams (j : ℕ) :
    (d : ℝ) ^ Fintype.card ι * Q.quditDualWeightCoeff j =
      (finrank ℂ Q : ℝ) * ∑ i ∈ range (Fintype.card ι + 1),
        Q.quditWeightCoeff i * (krawtchouk (d ^ 2 - 1) (Fintype.card ι) j i : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_quditDualWeightCoeff, sum_quditDualTerm_eq]
  simp_rw [sum_quditTrace_mul_trace_eq]
  have hd : (d : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  rcases eq_or_ne (finrank ℂ Q : ℂ) 0 with h | h
  · simp [h]
  · field_simp
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring

/-- The qudit MacWilliams identity solved for `B_j`: `B_j = K d⁻ⁿ ∑_{i ≤ n} A_i K_j(i)`. -/
theorem quditDualWeightCoeff_eq (j : ℕ) :
    Q.quditDualWeightCoeff j = (finrank ℂ Q : ℝ) / (d : ℝ) ^ Fintype.card ι *
      ∑ i ∈ range (Fintype.card ι + 1),
        Q.quditWeightCoeff i * (krawtchouk (d ^ 2 - 1) (Fintype.card ι) j i : ℝ) := by
  rw [div_mul_eq_mul_div, ← quditMacWilliams,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d)))]

/-! ### Weight enumerator polynomials of qudit codes -/

section Enumerators

/-- The homogeneous weight enumerator `A(x, y) = ∑_{j ≤ n} A_j x^(n-j) y^j` of a qudit code
(Gottesman, Definition 7.1, eq. (7.25), where `A(x) = A(1, x)`). -/
noncomputable def quditWeightEnumerator (x y : ℝ) : ℝ :=
  ∑ j ∈ range (Fintype.card ι + 1), Q.quditWeightCoeff j * x ^ (Fintype.card ι - j) * y ^ j

/-- The homogeneous dual weight enumerator `B(x, y) = ∑_{j ≤ n} B_j x^(n-j) y^j` of a qudit
code (Gottesman, Definition 7.2, eq. (7.34)). -/
noncomputable def quditDualWeightEnumerator (x y : ℝ) : ℝ :=
  ∑ j ∈ range (Fintype.card ι + 1),
    Q.quditDualWeightCoeff j * x ^ (Fintype.card ι - j) * y ^ j

/-- The univariate enumerator of the book: `A(1, x) = ∑_j A_j x^j`. -/
theorem quditWeightEnumerator_one_left (x : ℝ) :
    Q.quditWeightEnumerator 1 x =
      ∑ j ∈ range (Fintype.card ι + 1), Q.quditWeightCoeff j * x ^ j := by
  simp [quditWeightEnumerator]

/-- The univariate dual enumerator of the book: `B(1, x) = ∑_j B_j x^j`. -/
theorem quditDualWeightEnumerator_one_left (x : ℝ) :
    Q.quditDualWeightEnumerator 1 x =
      ∑ j ∈ range (Fintype.card ι + 1), Q.quditDualWeightCoeff j * x ^ j := by
  simp [quditDualWeightEnumerator]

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
theorem quditWeightEnumerator_smul (c x y : ℝ) :
    Q.quditWeightEnumerator (c * x) (c * y) =
      c ^ Fintype.card ι * Q.quditWeightEnumerator x y :=
  enumerator_smul _ _ c x y

/-- `B(c x, c y) = cⁿ B(x, y)`. -/
theorem quditDualWeightEnumerator_smul (c x y : ℝ) :
    Q.quditDualWeightEnumerator (c * x) (c * y) =
      c ^ Fintype.card ι * Q.quditDualWeightEnumerator x y :=
  enumerator_smul _ _ c x y

/-- The value at `(1, 0)` of an enumerator is its constant coefficient. -/
private theorem enumerator_one_zero (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), a j * (1 : ℝ) ^ (n - j) * (0 : ℝ) ^ j = a 0 := by
  rw [sum_eq_single 0 (fun j _ hj => by simp [zero_pow hj]) (by simp)]
  simp

/-- `A(1, 0) = A_0 = 1`. -/
theorem quditWeightEnumerator_one_zero (hQ : Q ≠ ⊥) : Q.quditWeightEnumerator 1 0 = 1 := by
  rw [quditWeightEnumerator, enumerator_one_zero, quditWeightCoeff_zero Q hQ]

/-- `B(1, 0) = B_0 = 1`. -/
theorem quditDualWeightEnumerator_one_zero (hQ : Q ≠ ⊥) :
    Q.quditDualWeightEnumerator 1 0 = 1 := by
  rw [quditDualWeightEnumerator, enumerator_one_zero, quditDualWeightCoeff_zero Q hQ]

omit [NeZero d] in
/-- The number of nonidentity one-qudit Pauli operators, `d² - 1`, cast to the reals. -/
theorem natCast_sq_sub_one [NeZero d] : ((d ^ 2 - 1 : ℕ) : ℝ) = (d : ℝ) ^ 2 - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (NeZero.pos d)), Nat.cast_pow, Nat.cast_one]

/-- **The quantum MacWilliams identity for qudits** in homogeneous form, for every quantum code
on qudits of dimension `d`: `dⁿ B(x, y) = K A(x + (d² - 1) y, x - y)` (Gottesman, Theorem 7.8,
eq. (7.59), homogenized and generalized to qudits). -/
theorem quditMacWilliams_enumerator (x y : ℝ) :
    (d : ℝ) ^ Fintype.card ι * Q.quditDualWeightEnumerator x y =
      (finrank ℂ Q : ℝ) * Q.quditWeightEnumerator (x + ((d : ℝ) ^ 2 - 1) * y) (x - y) := by
  have h := QCode.QuditKrawtchouk.enumerator_eq_of_krawtchouk (c := d ^ 2 - 1)
    (n := Fintype.card ι) ((d : ℝ) ^ Fintype.card ι)
    (fun i => (finrank ℂ Q : ℝ) * Q.quditWeightCoeff i) (fun j => Q.quditDualWeightCoeff j)
    (fun j => by rw [quditMacWilliams, mul_sum]; exact sum_congr rfl fun _ _ => by ring) x y
  rw [natCast_sq_sub_one] at h
  rw [quditDualWeightEnumerator, h, quditWeightEnumerator, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The qudit MacWilliams identity in the form of Gottesman, eq. (7.59):
`B(x) = K d⁻ⁿ (1 + (d² - 1) x)ⁿ A((1 - x) / (1 + (d² - 1) x))`, with `A(x) = A(1, x)` and
`B(x) = B(1, x)`. For `d = 2` this is the book's `B(x) = K 2⁻ⁿ (1 + 3x)ⁿ A((1 - x)/(1 + 3x))`. -/
theorem quditMacWilliams_univariate (x : ℝ) (hx : 1 + ((d : ℝ) ^ 2 - 1) * x ≠ 0) :
    Q.quditDualWeightEnumerator 1 x = (finrank ℂ Q : ℝ) / (d : ℝ) ^ Fintype.card ι *
      (1 + ((d : ℝ) ^ 2 - 1) * x) ^ Fintype.card ι *
        Q.quditWeightEnumerator 1 ((1 - x) / (1 + ((d : ℝ) ^ 2 - 1) * x)) := by
  have h := Q.quditMacWilliams_enumerator 1 x
  have hs := Q.quditWeightEnumerator_smul (1 + ((d : ℝ) ^ 2 - 1) * x) 1
    ((1 - x) / (1 + ((d : ℝ) ^ 2 - 1) * x))
  rw [mul_one, mul_div_cancel₀ _ hx] at hs
  rw [hs] at h
  have hd : (d : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  field_simp
  linear_combination h

/-- The weight enumerator coefficients of a qudit code sum to `dⁿ / K`: `A(1, 1) = dⁿ / K`. -/
theorem sum_quditWeightCoeff (hQ : Q ≠ ⊥) :
    ∑ j ∈ range (Fintype.card ι + 1), Q.quditWeightCoeff j =
      (d : ℝ) ^ Fintype.card ι / (finrank ℂ Q : ℝ) := by
  have hK := Q.finrank_ne_zero_of_ne_bot hQ
  have hd : (d : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  have hpars : ∑ u : Symp ι (ZMod d),
      ((sigma u)ᴴ * Q.projMatrix).trace * (sigma u * Q.projMatrix).trace =
        (d : ℂ) ^ Fintype.card ι * (finrank ℂ Q : ℂ) := by
    have h := congrArg (fun M => (Q.projMatrix * M).trace) (eq_sum_trace_smul_sigma Q.projMatrix)
    simp only [Submodule.projMatrix_mul_self, Submodule.trace_projMatrix, Matrix.mul_sum,
      Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
    rw [h, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [Matrix.trace_mul_comm Q.projMatrix, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd,
      one_mul]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [ofReal_quditWeightCoeff]
  rw [← mul_sum, ← QuditPauli.sum_eq_sum_range_sum_weight, hpars]
  field_simp

/-- The dual weight enumerator coefficients of a qudit code sum to `dⁿ K`: `B(1, 1) = dⁿ K`. -/
theorem sum_quditDualWeightCoeff (hQ : Q ≠ ⊥) :
    ∑ j ∈ range (Fintype.card ι + 1), Q.quditDualWeightCoeff j =
      (d : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) := by
  have h := Q.quditMacWilliams_enumerator 1 1
  have hs := Q.quditWeightEnumerator_smul ((d : ℝ) ^ 2) 1 0
  rw [mul_one, mul_zero, quditWeightEnumerator_one_zero Q hQ, mul_one] at hs
  rw [show (1 : ℝ) + ((d : ℝ) ^ 2 - 1) * 1 = (d : ℝ) ^ 2 by ring, sub_self, hs] at h
  have hB : Q.quditDualWeightEnumerator 1 1 =
      ∑ j ∈ range (Fintype.card ι + 1), Q.quditDualWeightCoeff j := by
    simp [quditDualWeightEnumerator]
  have hd : (d : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  apply mul_left_cancel₀ hd
  rw [← hB, h, ← pow_mul, mul_comm 2, pow_mul]
  ring

end Enumerators

end QCode

/-! ### Orthogonality of the commutation characters and the inverse identity -/

namespace QuditPauli

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [NeZero d] in
/-- The number of one-qudit Pauli operators: `(d² - 1) + 1 = d²`. -/
theorem natCast_sq_sub_one_add_one [NeZero d] : ((d ^ 2 - 1 : ℕ) : ℤ) + 1 = (d : ℤ) ^ 2 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (NeZero.pos d))]
  push_cast
  ring

/-- Orthogonality of the qudit commutation characters: `∑_w ω^⟨w, u⟩ = d²ⁿ [u = 0]`. -/
theorem sum_phaseChar_form_univ (u : Symp ι (ZMod d)) :
    ∑ w : Symp ι (ZMod d), phaseChar d (Symp.form w u) =
      if u = 0 then ((d : ℂ) ^ 2) ^ Fintype.card ι else 0 := by
  rw [sum_eq_sum_range_sum_weight]
  simp_rw [sum_phaseChar_form]
  rw [← Int.cast_sum, QCode.QuditKrawtchouk.sum_krawtchouk _ _ _ (Symp.weight_le_card u),
    natCast_sq_sub_one_add_one]
  simp only [Symp.weight_eq_zero]
  split_ifs <;> push_cast <;> rfl

omit [DecidableEq ι] in
/-- The character form of the orthogonality of the Krawtchouk polynomials of `d²` letters:
`∑_{i ≤ n} K_j(i) K_i(wt u) = d²ⁿ [wt u = j]`. -/
theorem sum_krawtchouk_mul_krawtchouk_weight (u : Symp ι (ZMod d)) (j : ℕ) :
    ∑ i ∈ range (Fintype.card ι + 1),
        krawtchouk (d ^ 2 - 1) (Fintype.card ι) j i *
          krawtchouk (d ^ 2 - 1) (Fintype.card ι) i (Symp.weight u) =
      if Symp.weight u = j then ((d : ℤ) ^ 2) ^ Fintype.card ι else 0 := by
  classical
  apply Int.cast_injective (α := ℂ)
  push_cast
  have h1 : ∑ w : Symp ι (ZMod d),
        (krawtchouk (d ^ 2 - 1) (Fintype.card ι) j (Symp.weight w) : ℂ) *
          phaseChar d (Symp.form w u) =
      ∑ i ∈ range (Fintype.card ι + 1),
        (krawtchouk (d ^ 2 - 1) (Fintype.card ι) j i : ℂ) *
          krawtchouk (d ^ 2 - 1) (Fintype.card ι) i (Symp.weight u) := by
    rw [sum_eq_sum_range_sum_weight]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_phaseChar_form u i, mul_sum]
    exact sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2]
  rw [← h1]
  simp_rw [← sum_phaseChar_form _ j, sum_mul]
  rw [sum_comm]
  have hsign : ∀ v w : Symp ι (ZMod d),
      phaseChar d (Symp.form v w) * phaseChar d (Symp.form w u) =
        phaseChar d (Symp.form w (u - v)) := by
    intro v w
    rw [map_sub, Symp.form_swap v w, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hsign, sum_phaseChar_form_univ, sub_eq_zero, eq_comm (a := u)]
  rw [sum_ite_eq']
  simp

end QuditPauli

namespace QCode

open QuditPauli

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → ZMod d))

/-- There are no qudit Pauli operators of weight more than `n`, so `A_j = 0` for `j > n`. -/
theorem quditWeightCoeff_eq_zero_of_card_lt {j : ℕ} (hj : Fintype.card ι < j) :
    Q.quditWeightCoeff j = 0 := by
  rw [quditWeightCoeff, sum_eq_zero, mul_zero]
  intro v hv
  exact absurd ((mem_filter.1 hv).2 ▸ Symp.weight_le_card v) (not_le.2 hj)

/-- `B_j = 0` for `j > n`. -/
theorem quditDualWeightCoeff_eq_zero_of_card_lt {j : ℕ} (hj : Fintype.card ι < j) :
    Q.quditDualWeightCoeff j = 0 := by
  rw [quditDualWeightCoeff, sum_eq_zero, mul_zero]
  intro v hv
  exact absurd ((mem_filter.1 hv).2 ▸ Symp.weight_le_card v) (not_le.2 hj)

/-- A weighted sum of the `A_l` as a sum over the qudit Pauli operators. -/
theorem sum_quditWeightCoeff_mul (G : ℕ → ℝ) :
    ∑ l ∈ range (Fintype.card ι + 1), Q.quditWeightCoeff l * G l =
      ((finrank ℂ Q : ℝ) ^ 2)⁻¹ * ∑ u : Symp ι (ZMod d),
        Complex.normSq (sigma u * Q.projMatrix).trace * G (Symp.weight u) := by
  rw [QuditPauli.sum_eq_sum_range_sum_weight, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [quditWeightCoeff, mul_assoc, sum_mul]
  congr 1
  exact sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2]

/-- **The inverse quantum MacWilliams identity for qudits**, for every quantum code on qudits of
dimension `d`: `dⁿ K A_j = ∑_{i ≤ n} B_i K_j(i)`, so that `A(x)` and `B(x)` determine each other
(Gottesman, Theorem 7.8, solved for `A` and generalized to qudits). -/
theorem quditMacWilliams_dual (j : ℕ) :
    (d : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) * Q.quditWeightCoeff j =
      ∑ i ∈ range (Fintype.card ι + 1),
        Q.quditDualWeightCoeff i * (krawtchouk (d ^ 2 - 1) (Fintype.card ι) j i : ℝ) := by
  set n := Fintype.card ι
  have hd : (d : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  have horth : ∀ u : Symp ι (ZMod d), ∑ i ∈ range (n + 1),
      (krawtchouk (d ^ 2 - 1) n j i : ℝ) * (krawtchouk (d ^ 2 - 1) n i (Symp.weight u) : ℝ) =
        if Symp.weight u = j then ((d : ℝ) ^ 2) ^ n else 0 := fun u => by
    have h := congrArg (Int.cast (R := ℝ)) (sum_krawtchouk_mul_krawtchouk_weight u j)
    push_cast at h
    exact h
  have hA : ∑ l ∈ range (n + 1), Q.quditWeightCoeff l * ∑ i ∈ range (n + 1),
      (krawtchouk (d ^ 2 - 1) n j i : ℝ) * (krawtchouk (d ^ 2 - 1) n i l : ℝ) =
        ((d : ℝ) ^ 2) ^ n * Q.quditWeightCoeff j := by
    rw [sum_quditWeightCoeff_mul]
    simp_rw [horth, mul_ite, mul_zero]
    rw [← sum_filter, quditWeightCoeff, ← sum_mul, mul_comm _ (((d : ℝ) ^ 2) ^ n)]
    ring
  calc (d : ℝ) ^ n * (finrank ℂ Q : ℝ) * Q.quditWeightCoeff j
      = (finrank ℂ Q : ℝ) / (d : ℝ) ^ n * ∑ l ∈ range (n + 1), Q.quditWeightCoeff l *
          ∑ i ∈ range (n + 1), (krawtchouk (d ^ 2 - 1) n j i : ℝ) *
            (krawtchouk (d ^ 2 - 1) n i l : ℝ) := by
        rw [hA, ← pow_mul, mul_comm 2, pow_mul]
        field_simp
    _ = _ := by
        simp_rw [quditDualWeightCoeff_eq, mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The inverse qudit MacWilliams identity in homogeneous form:
`dⁿ K A(x, y) = B(x + (d² - 1) y, x - y)`. -/
theorem quditMacWilliams_dual_enumerator (x y : ℝ) :
    (d : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) * Q.quditWeightEnumerator x y =
      Q.quditDualWeightEnumerator (x + ((d : ℝ) ^ 2 - 1) * y) (x - y) := by
  have h := QCode.QuditKrawtchouk.enumerator_eq_of_krawtchouk (c := d ^ 2 - 1)
    (n := Fintype.card ι) ((d : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ))
    (fun i => Q.quditDualWeightCoeff i) (fun j => Q.quditWeightCoeff j)
    (fun j => Q.quditMacWilliams_dual j) x y
  rwa [natCast_sq_sub_one] at h

end QCode

/-! ### Propositions 7.5 and 7.6 for qudit stabilizer codes -/

namespace QuditStabCode

open QuditPauli

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The value of the phase character has absolute value one. -/
theorem normSq_phaseChar (a : ZMod p) : Complex.normSq (phaseChar p a) = 1 := by
  have h : (Complex.normSq (phaseChar p a) : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, GenPauli.star_addChar,
      ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  exact_mod_cast h

/-- The matrix of an element of the stabilizer fixes the projector onto the code space. -/
theorem toMatrix_mul_projMatrix (S : QuditStabCode p ι) {P : QuditPauli p ι} (hP : P ∈ S) :
    toMatrix P * S.codeSpace.projMatrix = S.codeSpace.projMatrix := by
  refine Matrix.mulVec_injective (funext fun ψ => ?_)
  rw [← Matrix.mulVec_mulVec]
  exact mem_codeSpace.1 (Submodule.projMatrix_mulVec_mem _ ψ) P hP

/-- `K |S| = pⁿ`, cast to the reals. -/
theorem finrank_mul_card_real (S : QuditStabCode p ι) :
    (finrank ℂ S.codeSpace : ℝ) * (Nat.card S : ℝ) = (p : ℝ) ^ Fintype.card ι := by
  exact_mod_cast S.finrank_codeSpace_mul_card

omit [DecidableEq ι] in
/-- A qudit stabilizer has a nonzero number of elements. -/
theorem natCard_ne_zero (S : QuditStabCode p ι) : (Nat.card S : ℂ) ≠ 0 := by
  rw [S.card_eq]
  exact_mod_cast (pow_pos (Fact.out : p.Prime).pos S.rank).ne'

open Classical in
/-- The Pauli coefficients of the projector of a qudit stabilizer code:
`|tr (P_v Π)|² = K²` if `v` is the vector of an element of `S`, and `0` otherwise
(Gottesman, proof of Proposition 7.5, eqs. (7.27)-(7.30), for qudits). -/
theorem normSq_trace_sigma_mul_projMatrix (S : QuditStabCode p ι) (v : Symp ι (ZMod p)) :
    Complex.normSq (sigma v * S.codeSpace.projMatrix).trace =
      if v ∈ S.hat then (finrank ℂ S.codeSpace : ℝ) ^ 2 else 0 := by
  rw [← S.projector_eq_projMatrix, projector, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
  simp_rw [sigma, ← map_mul, QuditPauli.trace_toMatrix, GenPauli.toSymp_mul,
    GenPauli.toSymp_ofSymp]
  split_ifs with hv
  · obtain ⟨M, hM, rfl⟩ := mem_hat.1 hv
    have hM' : M⁻¹ ∈ (univ.filter (· ∈ S)) := mem_filter.2 ⟨mem_univ _, inv_mem hM⟩
    rw [Finset.sum_eq_single_of_mem M⁻¹ hM' fun P hP hPM => ?_]
    · rw [ite_eq_left (by simp), Complex.normSq_mul, Complex.normSq_mul, normSq_phaseChar,
        mul_one, Complex.normSq_inv, Complex.normSq_natCast, map_pow, Complex.normSq_natCast]
      have hK := S.finrank_mul_card_real
      have hS : (Nat.card S : ℝ) ≠ 0 := by exact_mod_cast S.natCard_ne_zero
      rw [mul_pow, ← hK]
      field_simp
    · refine ite_eq_right fun h0 => ?_
      refine hPM (S.eq_of_toSymp_eq (mem_filter.1 hP).2 (inv_mem hM) ?_)
      rw [GenPauli.toSymp_inv]
      exact eq_neg_of_add_eq_zero_right h0
  · rw [Finset.sum_eq_zero fun P hP => ite_eq_right fun h0 => hv ?_, mul_zero, map_zero]
    refine mem_hat.2 ⟨P⁻¹, inv_mem (mem_filter.1 hP).2, ?_⟩
    rw [GenPauli.toSymp_inv]
    exact (neg_eq_of_add_eq_zero_left h0)

open Classical in
/-- **Proposition 7.5 for qudits.** For a qudit stabilizer code, `A_j` is the number of elements
of weight `j` in the stabilizer, counted by their symplectic vectors: `A_j = |{v ∈ Ŝ : wt v = j}|`
(Gottesman, Proposition 7.5, eq. (7.26), for qudits of prime dimension; the elements of `S` and
their vectors `Ŝ` are in bijection by `QuditStabCode.toSymp_injOn`). -/
theorem quditWeightCoeff_codeSpace (S : QuditStabCode p ι) (j : ℕ) :
    S.codeSpace.quditWeightCoeff j =
      ((univ.filter fun v : Symp ι (ZMod p) => Symp.weight v = j ∧ v ∈ S.hat).card : ℝ) := by
  have hK : (finrank ℂ S.codeSpace : ℝ) ≠ 0 := by
    exact_mod_cast S.codeSpace.finrank_ne_zero_of_ne_bot S.codeSpace_ne_bot
  rw [QCode.quditWeightCoeff]
  simp_rw [normSq_trace_sigma_mul_projMatrix]
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- The terms of `B_j` for a qudit stabilizer code: conjugating by `P_v` multiplies each element
`M` of the stabilizer by `ω^⟨v, M⟩`. -/
theorem sigma_mul_toMatrix_mul_conjTranspose (v : Symp ι (ZMod p)) (P : QuditPauli p ι) :
    sigma v * toMatrix P * (sigma v)ᴴ = phaseChar p (Symp.form v P.toSymp) • toMatrix P := by
  rw [sigma, GenPauli.toMatrix_mul_comm, GenPauli.toSymp_ofSymp, Matrix.smul_mul,
    Matrix.mul_assoc, ← sigma, sigma_mul_conjTranspose, Matrix.mul_one]
  rfl

open Classical in
/-- The character sum of the commutation phases over a qudit stabilizer:
`∑_{M ∈ S} ω^⟨v, M⟩ = |S|` if `v` commutes with `S` and `0` otherwise. -/
theorem sum_phaseChar_form_toSymp (S : QuditStabCode p ι) (v : Symp ι (ZMod p)) :
    ∑ P ∈ univ.filter (· ∈ S), phaseChar p (Symp.form v P.toSymp) =
      if v ∈ Symp.dual S.hat then (Nat.card S : ℂ) else 0 := by
  split_ifs with hv
  · rw [Finset.sum_congr rfl fun P hP => by
      rw [Symp.mem_dual'.1 hv _ (toSymp_mem_hat (mem_filter.1 hP).2), AddChar.map_zero_eq_one],
      Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · obtain ⟨w, hw, hvw⟩ : ∃ w ∈ S.hat, Symp.form v w ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (Symp.mem_dual'.2 h)
    obtain ⟨M, hM, rfl⟩ := mem_hat.1 hw
    set c := ∑ P ∈ univ.filter (· ∈ S), phaseChar p (Symp.form v P.toSymp)
    have hshift : c = phaseChar p (Symp.form v M.toSymp) * c := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun P _ => M⁻¹ * P) ?_ ?_ ?_ ?_
      · intro P hP
        exact mem_filter.2 ⟨mem_univ _, mul_mem (inv_mem hM) (mem_filter.1 hP).2⟩
      · intro _ _ _ _ h
        exact mul_left_cancel h
      · intro R hR
        exact ⟨M * R, mem_filter.2 ⟨mem_univ _, mul_mem hM (mem_filter.1 hR).2⟩, by simp⟩
      · intro P _
        rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, map_add, map_neg,
          ← AddChar.map_add_eq_mul]
        congr 1
        ring
    have hne : phaseChar p (Symp.form v M.toSymp) ≠ 1 := fun h =>
      hvw (phaseChar_injective p (h.trans (AddChar.map_zero_eq_one _).symm))
    have h0 : (phaseChar p (Symp.form v M.toSymp) - 1) * c = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne)

open Classical in
/-- The terms of `B_j` for a qudit stabilizer code: `tr (P_v Π P_v† Π) = K` if `v` commutes with
the stabilizer and `0` otherwise (Gottesman, proof of Proposition 7.6, for qudits). -/
theorem trace_quditDualTerm_codeSpace (S : QuditStabCode p ι) (v : Symp ι (ZMod p)) :
    (sigma v * S.codeSpace.projMatrix * (sigma v)ᴴ * S.codeSpace.projMatrix).trace =
      ((if v ∈ Symp.dual S.hat then (finrank ℂ S.codeSpace : ℝ) else 0 : ℝ) : ℂ) := by
  have hproj : S.codeSpace.projMatrix =
      (Nat.card S : ℂ)⁻¹ • ∑ P ∈ univ.filter (· ∈ S), toMatrix P := by
    rw [← S.projector_eq_projMatrix, projector]
  have h1 : sigma v * S.codeSpace.projMatrix * (sigma v)ᴴ * S.codeSpace.projMatrix =
      ((Nat.card S : ℂ)⁻¹ * ∑ P ∈ univ.filter (· ∈ S), phaseChar p (Symp.form v P.toSymp)) •
        S.codeSpace.projMatrix := by
    nth_rw 1 [hproj]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
      ← smul_smul]
    congr 1
    rw [Finset.sum_smul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [sigma_mul_toMatrix_mul_conjTranspose, Matrix.smul_mul,
      S.toMatrix_mul_projMatrix (mem_filter.1 hP).2]
  rw [h1, Matrix.trace_smul, Submodule.trace_projMatrix, sum_phaseChar_form_toSymp, smul_eq_mul]
  split_ifs
  · rw [inv_mul_cancel₀ S.natCard_ne_zero, one_mul, Complex.ofReal_natCast]
  · simp

open Classical in
/-- **Proposition 7.6 for qudits.** For a qudit stabilizer code, `B_j` is the number of
symplectic vectors of weight `j` in the normalizer: `B_j = |{v ∈ Ŝ^⊥ : wt v = j}|`
(Gottesman, Proposition 7.6, for qudits of prime dimension; each `v` stands for the `p`
elements `ω^a P_v` of `N(S)`). -/
theorem quditDualWeightCoeff_codeSpace (S : QuditStabCode p ι) (j : ℕ) :
    S.codeSpace.quditDualWeightCoeff j =
      ((univ.filter fun v : Symp ι (ZMod p) =>
        Symp.weight v = j ∧ v ∈ Symp.dual S.hat).card : ℝ) := by
  have hK : (finrank ℂ S.codeSpace : ℝ) ≠ 0 := by
    exact_mod_cast S.codeSpace.finrank_ne_zero_of_ne_bot S.codeSpace_ne_bot
  rw [QCode.quditDualWeightCoeff]
  simp_rw [trace_quditDualTerm_codeSpace, Complex.ofReal_re]
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
  field_simp

open Classical in
/-- **The MacWilliams identity for qudit stabilizer codes**, from the general qudit MacWilliams
identity and Propositions 7.5 and 7.6: with `k` logical qudits,
`pⁿ |{v ∈ Ŝ^⊥ : wt v = j}| = pᵏ ∑_i |{v ∈ Ŝ : wt v = i}| K_j(i)`. -/
theorem macWilliams_card (S : QuditStabCode p ι) (j : ℕ) :
    (p : ℝ) ^ Fintype.card ι *
        ((univ.filter fun v : Symp ι (ZMod p) =>
          Symp.weight v = j ∧ v ∈ Symp.dual S.hat).card : ℝ) =
      (p : ℝ) ^ S.numLogical * ∑ i ∈ range (Fintype.card ι + 1),
        ((univ.filter fun v : Symp ι (ZMod p) => Symp.weight v = i ∧ v ∈ S.hat).card : ℝ) *
          (krawtchouk (p ^ 2 - 1) (Fintype.card ι) j i : ℝ) := by
  have h := S.codeSpace.quditMacWilliams j
  simp_rw [quditDualWeightCoeff_codeSpace, quditWeightCoeff_codeSpace,
    S.finrank_codeSpace] at h
  exact_mod_cast h

open Classical in
/-- For a qudit stabilizer code of distance at least `d'`, the normalizer and the stabilizer have
the same number of vectors of each weight `j < d'`: the elements of `N(S)` of weight less than
`d'` are all in `S` (Gottesman, discussion after Theorem 7.7, for qudits). -/
theorem card_dual_eq_card_hat_of_distGE {S : QuditStabCode p ι} {d' : ℕ} (h : S.DistGE d')
    {j : ℕ} (hj : j < d') :
    (univ.filter fun v : Symp ι (ZMod p) => Symp.weight v = j ∧ v ∈ Symp.dual S.hat).card =
      (univ.filter fun v : Symp ι (ZMod p) => Symp.weight v = j ∧ v ∈ S.hat).card := by
  have h1 := QCode.DistGE.quditWeightCoeff_eq (distGE_codeSpace_iff.2 h) hj
  rw [quditWeightCoeff_codeSpace, quditDualWeightCoeff_codeSpace] at h1
  exact_mod_cast h1.symm

end QuditStabCode
