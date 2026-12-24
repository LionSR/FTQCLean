/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.DiamondNorm
import FTQCLean.Quantum.Channel.IndependentNoise
import FTQCLean.FT.Assumptions.NonMarkovianModel
import QICLean.Analysis.Exponential.HermitianDilation
import QICLean.Analysis.TraceNorm.OptimizedPureStateTraceError

/-!
# Stinespring continuity and multi-qubit locations (eqs. (15.33)-(15.38))

Gottesman's purified model of independent coherent noise (Section 15.8.2) starts from
purifications `U_L`, `V_L` of the ideal and the noisy location with `‖U_L - V_L‖ < ε`, "where `ε`
is some straightforward function of `max_L ε_L`" (eq. (15.33)), `ε_L` the diamond distance of the
location, and expands every purified location in Pauli operators on the qubits of the location
(eq. (15.35)). `FTQCLean.FT.Assumptions.NonMarkovianModel` takes the purifications within `ε` as
a hypothesis and treats single-qubit locations. This file supplies both missing pieces.

## Stinespring continuity

* **Powers-Størmer** (`sum_norm_sq_sub_le`): `‖a - b‖₂² ≤ ‖a² - b²‖₁` for positive semidefinite
  `a`, `b`, i.e. `‖√A - √B‖₂² ≤ ‖A - B‖₁`, by the sign of `a - b` in its eigenbasis and the
  trace-norm duality `|tr (Y S)| ≤ ‖S‖ ‖Y‖₁`.
* **Choi-Stinespring isometries** (`choi`, `stinespring`): from the normalized Choi matrix
  `J = (Φ ⊗ id)(|ω⟩⟨ω|)` of a channel with Kraus operators, `V (o, e) a = √d (√J) (o, a) e` is an
  isometry for a trace-preserving channel (`stinespring_isometry`) and dilates it,
  `Φ (X) = tr_E (V X V†)` (`map_eq_sum_stinespring`).
* **Continuity** (`norm_stinespring_sub_sq_le`, `exists_stinespring_close`):
  `‖V₁ - V₂‖² ≤ d ‖√J₁ - √J₂‖₂² ≤ d ‖J₁ - J₂‖₁ ≤ d ‖Φ₁ - Φ₂‖_◇`, the last step because
  `J = (Φ ⊗ id)(|ω⟩⟨ω|)` with `‖|ω⟩⟨ω|‖₁ = 1` (`rectangularTraceNorm_choi_sub_le`). Hence
  channels within `ε` in diamond norm have Stinespring isometries within `√(d ε)`, and a noisy
  realization of a unitary location within `ε` of it has a purification within `√(d ε)` of
  `U ⊗ |w⟩` (`exists_purification_close`): eq. (15.33) with `ε_purif = √(2 ^ m ε)` for a location
  on `m` qubits.

* **Unitaries** (`exists_unitary_purification_close`): the isometry `V` extends to the unitary
  `[[0, V†], [V, 1 - V V†]]` (`unitaryExtension`), so the noisy and the ideal location have unitary
  purifications within `3 √(d ε)`.

## Multi-qubit locations

* The ideal part of an operator on a location `S` and its environment is `I ⊗ tr_S M / |S|`
  (`idealPart`), the identity-Pauli term of eq. (15.35) for any number of qubits, and the faulty
  part is the rest (`faultPart`); `‖faultPart M‖ ≤ 2 ‖M - I‖` (`norm_faultPart_le`): eq. (15.36)
  with `c = 2` for every location size, instead of the Pauli-by-Pauli `4 ^ m - 1`.
* `isLocallyBounded_purified`: the purified independent model with locations of any size, the
  Pauli fault-path operators locally bounded with the rate `2 ε` (eqs. (15.34)-(15.38)).
* `exists_isLocallyBounded_purified`: the same from the diamond distances of the locations, with the
  rate `6 √(d ε)`.

## Remarks

The dimension factor `d` in `√(d ε)` is harmless for locations of bounded size; the
Kretschmann-Schlingemann-Werner theorem removes it, but is not needed here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2, eqs. (15.33)-(15.38); R. T. Powers and E. Størmer, *Free states of the canonical
anticommutation relations*, Comm. Math. Phys. 16 (1970), Lemma 4.1.

## Main definitions

* `StinespringContinuity.idealPart`, `StinespringContinuity.faultPart`.
* `StinespringContinuity.choi`, `StinespringContinuity.maxEnt`,
  `StinespringContinuity.stinespring`.

## Main statements

* `StinespringContinuity.norm_faultPart_le`, `StinespringContinuity.isLocallyBounded_purified`.
* `StinespringContinuity.sum_norm_sq_sub_le`: the Powers-Størmer inequality.
* `StinespringContinuity.stinespring_isometry`, `StinespringContinuity.map_eq_sum_stinespring`,
  `StinespringContinuity.norm_stinespring_sub_sq_le`,
  `StinespringContinuity.exists_stinespring_close`,
  `StinespringContinuity.exists_purification_close`,
  `StinespringContinuity.exists_unitary_purification_close`: Stinespring continuity.
-/

open Finset Matrix
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace StinespringContinuity

/-! ## Part 1: the ideal and faulty parts of a multi-qubit location (eq. (15.35)) -/

section Split

variable {S E : Type*} [Fintype S] [DecidableEq S]

/-- **The ideal part** `I ⊗ A_I` of an operator `M` on the system `S` of a location (any number
of qubits) and its environment `E` (eq. (15.35)): `A_I = tr_S M / |S|`. -/
noncomputable def idealPart (M : Matrix (S × E) (S × E) ℂ) : Matrix (S × E) (S × E) ℂ :=
  (1 : Matrix S S ℂ) ⊗ₖ (((Fintype.card S : ℂ))⁻¹ • partialTraceLeft M)

/-- **The faulty part** `M - I ⊗ A_I`: the sum of the terms `P ⊗ A_P` over the non-identity
Pauli operators `P` of the location (eq. (15.35)). -/
noncomputable def faultPart (M : Matrix (S × E) (S × E) ℂ) : Matrix (S × E) (S × E) ℂ :=
  M - idealPart M

theorem idealPart_add_faultPart (M : Matrix (S × E) (S × E) ℂ) :
    idealPart M + faultPart M = M :=
  add_sub_cancel _ _

theorem idealPart_sub (M N : Matrix (S × E) (S × E) ℂ) :
    idealPart (M - N) = idealPart M - idealPart N := by
  have h : partialTraceLeft (M - N) = partialTraceLeft M - partialTraceLeft N := by
    ext i j
    simp [sum_sub_distrib]
  rw [idealPart, idealPart, idealPart, h, smul_sub]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [kroneckerMap_apply, mul_sub]

variable [DecidableEq E]

theorem idealPart_one [Nonempty S] : idealPart (1 : Matrix (S × E) (S × E) ℂ) = 1 := by
  have h : partialTraceLeft (1 : Matrix (S × E) (S × E) ℂ) = (Fintype.card S : ℂ) • 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hc : (Fintype.card S : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [idealPart, h, smul_smul, inv_mul_cancel₀ hc, one_smul, one_kronecker_one]

variable [Fintype E]

/-- The ideal part does not increase the operator norm. -/
theorem norm_idealPart_le [Nonempty S] (M : Matrix (S × E) (S × E) ℂ) :
    ‖idealPart M‖ ≤ ‖M‖ := by
  rw [idealPart, l2_opNorm_kronecker]
  have h1 : ‖(1 : Matrix S S ℂ)‖ ≤ 1 := l2_opNorm_unitary_le_one (one_mem _)
  have hc : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have h2 : ‖((Fintype.card S : ℂ))⁻¹ • partialTraceLeft M‖ ≤ ‖M‖ := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc (Fintype.card S : ℝ)⁻¹ * ‖partialTraceLeft M‖
        ≤ (Fintype.card S : ℝ)⁻¹ * (Fintype.card S * ‖M‖) :=
          mul_le_mul_of_nonneg_left (NonMarkovianOverhead.norm_partialTraceLeft_le M)
            (by positivity)
      _ = ‖M‖ := by field_simp
  calc ‖(1 : Matrix S S ℂ)‖ * ‖((Fintype.card S : ℂ))⁻¹ • partialTraceLeft M‖ ≤ 1 * ‖M‖ :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = ‖M‖ := one_mul _

/-- **Eq. (15.36) for a location on any number of qubits**: the faulty part of a near-identity
operator is small, `‖M - I ⊗ A_I‖ ≤ 2 ‖M - I‖`, with the constant `c = 2` whatever the number of
qubits of the location (the Pauli-by-Pauli bound gives `4 ^ m - 1`). -/
theorem norm_faultPart_le [Nonempty S] (M : Matrix (S × E) (S × E) ℂ) :
    ‖faultPart M‖ ≤ 2 * ‖M - 1‖ := by
  have h : faultPart M = (M - 1) - idealPart (M - 1) := by
    rw [faultPart, idealPart_sub, idealPart_one]
    abel
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_idealPart_le (M - 1)]

/-- **The purified coherent error model for locations on any number of qubits** (eqs.
(15.33)-(15.38)). Every location `j` acts on its system `S j` and its own environment `E j`
through a unitary `V j` within `ε` of the purification `U j` of the ideal location; it is placed
into the circuit by a norm-nonincreasing linear map `ι j`, and the circuit is a factorwise
contractive multilinear function `M` of the location operators. Then the noisy circuit is the sum
over the fault paths of the operators with the faulty part of `V U†` on the fault path and its
ideal part elsewhere, and these are locally bounded with the rate `2 ε`. -/
theorem isLocallyBounded_purified {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [NormOneClass A] {J : Type*} [Fintype J] [DecidableEq J]
    (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A) (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖)
    {S E : J → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] [∀ j, Nonempty (S j)]
    [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
    (ι : ∀ j, Matrix (S j × E j) (S j × E j) ℂ →ₗ[ℂ] A) (hι : ∀ j x, ‖ι j x‖ ≤ ‖x‖)
    (U V : ∀ j, Matrix (S j × E j) (S j × E j) ℂ) (hU : ∀ j, U j ∈ Matrix.unitaryGroup _ ℂ)
    (hV : ∀ j, V j ∈ Matrix.unitaryGroup _ ℂ) {ε : ℝ} (hε : ∀ j, ‖V j - U j‖ ≤ ε) :
    (∑ Ω : Finset J, M (Ω.piecewise (fun j => ι j (faultPart (V j * (U j)ᴴ)))
        fun j => ι j (idealPart (V j * (U j)ᴴ)))) = M (fun j => ι j (V j * (U j)ᴴ)) ∧
      IsLocallyBounded (fun Ω : Finset J => M (Ω.piecewise
        (fun j => ι j (faultPart (V j * (U j)ᴴ))) fun j => ι j (idealPart (V j * (U j)ᴴ))))
        fun _ => 2 * ε := by
  have hsum : ∀ j, ι j (idealPart (V j * (U j)ᴴ)) + ι j (faultPart (V j * (U j)ᴴ)) =
      ι j (V j * (U j)ᴴ) := fun j => by rw [← map_add, idealPart_add_faultPart]
  have hcontr : ∀ j, ‖ι j (idealPart (V j * (U j)ᴴ)) + ι j (faultPart (V j * (U j)ᴴ))‖ ≤ 1 := by
    intro j
    rw [hsum]
    refine (hι j _).trans ?_
    have hVU : V j * (U j)ᴴ ∈ Matrix.unitaryGroup _ ℂ :=
      mul_mem (hV j) (by rw [← star_eq_conjTranspose]; exact Unitary.star_mem (hU j))
    exact l2_opNorm_unitary_le_one hVU
  obtain ⟨h1, h2⟩ := NonMarkovianModel.isLocallyBounded_split M hM
    (fun j => ι j (idealPart (V j * (U j)ᴴ))) (fun j => ι j (faultPart (V j * (U j)ᴴ))) hcontr
  refine ⟨h1.trans (by simp only [hsum]), fun T => (h2 T).trans ?_⟩
  refine prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  calc ‖ι j (faultPart (V j * (U j)ᴴ))‖ ≤ ‖faultPart (V j * (U j)ᴴ)‖ := hι j _
    _ ≤ 2 * ‖V j * (U j)ᴴ - 1‖ := norm_faultPart_le _
    _ ≤ 2 * ε := by
        gcongr
        exact (NonMarkovianModel.norm_mul_conjTranspose_sub_one_le (hU j)).trans (hε j)

end Split

/-! ## Part 2: the Powers-Størmer inequality -/

section PowersStormer

variable {n : Type} [Fintype n] [DecidableEq n]

theorem trace_diagonal_mul_mul_diagonal (d σ : n → ℂ) (Y : Matrix n n ℂ) :
    (diagonal d * Y * diagonal σ).trace = ∑ i, d i * Y i i * σ i := by
  simp [trace, diagonal_mul, mul_diagonal]

theorem trace_mul_diagonal_mul_diagonal (d σ : n → ℂ) (Y : Matrix n n ℂ) :
    (Y * diagonal d * diagonal σ).trace = ∑ i, Y i i * d i * σ i := by
  simp [trace, mul_diagonal]

/-- **The Powers-Størmer inequality** in the form `‖a - b‖₂² ≤ ‖a² - b²‖₁` for positive
semidefinite `a`, `b` (with `a = √A`, `b = √B`: `‖√A - √B‖₂² ≤ ‖A - B‖₁`). In the eigenbasis of
`X = a - b`, with `S` the sign of `X`, `tr ((a² - b²) S) = ∑ |d_i| (a'_ii + b'_ii) ≥ ∑ d_i²`,
since `a'_ii - b'_ii = d_i` with `a'_ii, b'_ii ≥ 0`; and `|tr ((a² - b²) S)| ≤ ‖a² - b²‖₁` since
`S` is unitary. -/
theorem sum_norm_sq_sub_le {a b : Matrix n n ℂ} (ha : a.PosSemidef) (hb : b.PosSemidef) :
    ∑ i, ∑ j, ‖(a - b) i j‖ ^ 2 ≤ rectangularTraceNorm (a * a - b * b) := by
  set X := a - b with hXdef
  have hX : X.IsHermitian := ha.isHermitian.sub hb.isHermitian
  set Um : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ) with hUm
  set d : n → ℝ := hX.eigenvalues with hd
  have hU : Um ∈ Matrix.unitaryGroup n ℂ := hX.eigenvectorUnitary.property
  have hUU : star Um * Um = 1 := Unitary.star_mul_self_of_mem hU
  have hUU' : Um * star Um = 1 := Unitary.mul_star_self_of_mem hU
  have hspec : X = Um * diagonal (RCLike.ofReal ∘ d) * star Um := by
    have h := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  set D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ d) with hDdef
  set a' := star Um * a * Um with ha'def
  set b' := star Um * b * Um with hb'def
  have ha' : a'.PosSemidef := by
    rw [ha'def, star_eq_conjTranspose]
    exact ha.conjTranspose_mul_mul_same Um
  have hb' : b'.PosSemidef := by
    rw [hb'def, star_eq_conjTranspose]
    exact hb.conjTranspose_mul_mul_same Um
  have hD : a' - b' = D := by
    rw [ha'def, hb'def, ← Matrix.sub_mul, ← Matrix.mul_sub, ← hXdef, hspec]
    rw [show star Um * (Um * D * star Um) * Um = (star Um * Um) * D * (star Um * Um) by
      simp only [Matrix.mul_assoc]]
    rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hdiag : ∀ i, (a' i i).re - (b' i i).re = d i := by
    intro i
    have h := congrFun (congrFun hD i) i
    rw [Matrix.sub_apply, hDdef, diagonal_apply_eq] at h
    have h2 := congrArg Complex.re h
    simpa using h2
  -- the sign of `X`
  set σ : n → ℂ := fun i => if 0 ≤ d i then 1 else -1 with hσ
  set Sg := Um * diagonal σ * star Um with hSg
  have hσU : diagonal σ ∈ Matrix.unitaryGroup n ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext i
    simp only [hσ, Pi.star_apply]
    split_ifs <;> simp
  have hSgU : Sg ∈ Matrix.unitaryGroup n ℂ :=
    mul_mem (mul_mem hU hσU) (Unitary.star_mem hU)
  have hSg1 : ‖Sg‖ ≤ 1 := l2_opNorm_unitary_le_one hSgU
  -- the key trace identity
  have hkey : ((a * a - b * b) * Sg).trace = ∑ i, ((|d i| : ℝ) : ℂ) * (a' i i + b' i i) := by
    have e1 : a' * a' = star Um * (a * a) * Um := by
      rw [ha'def, show star Um * a * Um * (star Um * a * Um) =
        star Um * a * (Um * star Um) * a * Um by simp only [Matrix.mul_assoc], hUU',
        Matrix.mul_one, Matrix.mul_assoc (star Um) a a]
    have e2 : b' * b' = star Um * (b * b) * Um := by
      rw [hb'def, show star Um * b * Um * (star Um * b * Um) =
        star Um * b * (Um * star Um) * b * Um by simp only [Matrix.mul_assoc], hUU',
        Matrix.mul_one, Matrix.mul_assoc (star Um) b b]
    have hconj : star Um * (a * a - b * b) * Um = a' * a' - b' * b' := by
      rw [e1, e2, Matrix.mul_sub, Matrix.sub_mul]
    have h1 : ((a * a - b * b) * Sg).trace = ((a' * a' - b' * b') * diagonal σ).trace := by
      rw [← hconj, hSg]
      calc ((a * a - b * b) * (Um * diagonal σ * star Um)).trace
          = ((a * a - b * b) * Um * diagonal σ * star Um).trace := by
            simp only [Matrix.mul_assoc]
        _ = (star Um * ((a * a - b * b) * Um * diagonal σ)).trace := trace_mul_comm _ _
        _ = (star Um * (a * a - b * b) * Um * diagonal σ).trace := by
            simp only [Matrix.mul_assoc]
    have h2 : (a' * a' - b' * b') + (a' * a' - b' * b') = D * (a' + b') + (a' + b') * D := by
      rw [← hD]
      noncomm_ring
    have h3 : (2 : ℂ) * ((a' * a' - b' * b') * diagonal σ).trace =
        2 * ∑ i, ((|d i| : ℝ) : ℂ) * (a' i i + b' i i) := by
      have h2' : (2 : ℂ) * ((a' * a' - b' * b') * diagonal σ).trace =
          (((a' * a' - b' * b') + (a' * a' - b' * b')) * diagonal σ).trace := by
        rw [Matrix.add_mul, trace_add]
        ring
      rw [h2', h2, Matrix.add_mul, trace_add, hDdef, trace_diagonal_mul_mul_diagonal,
        trace_mul_diagonal_mul_diagonal, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hs : ((d i : ℂ)) * σ i = ((|d i| : ℝ) : ℂ) := by
        simp only [hσ]
        split_ifs with h
        · rw [mul_one, abs_of_nonneg h]
        · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
          push_cast
          ring
      simp only [Function.comp_apply, Matrix.add_apply]
      rw [show (RCLike.ofReal (d i) : ℂ) = (d i : ℂ) from rfl]
      linear_combination (2 * (a' i i + b' i i)) * hs
    rw [h1]
    exact mul_left_cancel₀ two_ne_zero h3
  -- the lower bound
  have hlow : ∑ i, ∑ j, ‖X i j‖ ^ 2 ≤ (((a * a - b * b) * Sg).trace).re := by
    rw [hkey, Complex.re_sum]
    have hfro : ∑ i, ∑ j, ‖X i j‖ ^ 2 = ∑ i, d i ^ 2 := by
      have h1 := IndependentNoise.sum_norm_sq_eq_re_trace X
      rw [Fintype.sum_prod_type] at h1
      have h1' : ∑ i, ∑ j, ‖X i j‖ ^ 2 = (Xᴴ * X).trace.re := by
        rw [← h1, sum_comm]
      rw [h1', hX.eq, hspec]
      rw [show Um * D * star Um * (Um * D * star Um) = Um * (D * D) * star Um by
        rw [show Um * D * star Um * (Um * D * star Um) = Um * D * (star Um * Um) * D * star Um by
          simp only [Matrix.mul_assoc], hUU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]]
      rw [trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, hDdef, diagonal_mul_diagonal,
        trace_diagonal, Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      simp [sq]
    rw [hfro]
    refine sum_le_sum fun i _ => ?_
    have ha0 : 0 ≤ (a' i i).re := (Complex.nonneg_iff.mp ha'.diag_nonneg).1
    have hb0 : 0 ≤ (b' i i).re := (Complex.nonneg_iff.mp hb'.diag_nonneg).1
    have hdi := hdiag i
    have habs : |d i| ≤ (a' i i).re + (b' i i).re := by
      rw [← hdi]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg ha0, abs_of_nonneg hb0])
    rw [Complex.re_ofReal_mul, Complex.add_re]
    calc d i ^ 2 = |d i| * |d i| := by rw [← sq, sq_abs]
      _ ≤ |d i| * ((a' i i).re + (b' i i).re) :=
          mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  calc ∑ i, ∑ j, ‖X i j‖ ^ 2 ≤ (((a * a - b * b) * Sg).trace).re := hlow
    _ ≤ ‖((a * a - b * b) * Sg).trace‖ := Complex.re_le_norm _
    _ ≤ ‖Sg‖ * rectangularTraceNorm (a * a - b * b) :=
        norm_trace_mul_le_l2_opNorm_mul_rectangularTraceNorm _ _
    _ ≤ 1 * rectangularTraceNorm (a * a - b * b) :=
        mul_le_mul_of_nonneg_right hSg1 (rectangularTraceNorm_nonneg _)
    _ = rectangularTraceNorm (a * a - b * b) := one_mul _

end PowersStormer

/-! ## Part 3: Stinespring isometries from the Choi matrix, and their continuity -/

section Choi

variable {k l : Type} [Fintype k] [DecidableEq k]

/-- **The normalized Choi matrix** `J(Φ) = (Φ ⊗ id)(|ω⟩⟨ω|)`, `ω` the maximally entangled state
of the input and a copy of it: `J (o, a) (o', b) = Φ (|a⟩⟨b|) o o' / d`. -/
noncomputable def choi (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) : Matrix (l × k) (l × k) ℂ :=
  Matrix.of fun p q => ((Fintype.card k : ℂ))⁻¹ * Φ (single p.2 q.2 1) p.1 q.1

/-- The maximally entangled state `|ω⟩⟨ω|` of the input and a copy of it. -/
noncomputable def maxEnt (k : Type) [Fintype k] [DecidableEq k] : Matrix (k × k) (k × k) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then ((Fintype.card k : ℂ))⁻¹ else 0

theorem choi_eq_blockExt (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) :
    choi Φ = IndependentNoise.blockExt Φ k (maxEnt k) := by
  ext p q
  rw [IndependentNoise.blockExt_apply]
  have hblk : IndependentNoise.blk (maxEnt k) p.2 q.2 =
      ((Fintype.card k : ℂ))⁻¹ • single p.2 q.2 1 := by
    ext a b
    simp only [IndependentNoise.blk, maxEnt, of_apply, Matrix.smul_apply, single_apply,
      smul_eq_mul]
    by_cases ha : a = p.2 <;> by_cases hb : b = q.2
    · simp [ha, hb]
    · simp [ha, hb, Ne.symm hb]
    · simp [ha, hb, Ne.symm ha]
    · simp [ha, hb, Ne.symm ha]
  rw [hblk, map_smul, Matrix.smul_apply, smul_eq_mul]
  rfl

theorem rectangularTraceNorm_maxEnt [Nonempty k] : rectangularTraceNorm (maxEnt k) = 1 := by
  set c : ℝ := (Real.sqrt (Fintype.card k))⁻¹ with hc
  have hk : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hc2 : c * c = ((Fintype.card k : ℝ))⁻¹ := by
    rw [hc, ← mul_inv, Real.mul_self_sqrt hk.le]
  set f : k × k → ℂ := fun p => if p.1 = p.2 then (c : ℂ) else 0 with hf
  have hEq : maxEnt k = euclideanOuterProduct (WithLp.toLp 2 f) (WithLp.toLp 2 f) := by
    ext p q
    simp only [maxEnt, of_apply, euclideanOuterProduct, vecMulVec_apply, Pi.star_apply, hf]
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2
    · simp only [hp, hq, and_self, ite_true, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, hc2]
      push_cast
      rfl
    all_goals simp [hp, hq]
  rw [hEq, Matrix.rectangularTraceNorm_euclideanOuterProduct_self, EuclideanSpace.norm_eq,
    Real.sq_sqrt (by positivity)]
  simp only [hf, Fintype.sum_prod_type]
  have h1 : ∀ a : k, ∑ b : k, ‖(if (a, b).1 = (a, b).2 then (c : ℂ) else 0)‖ ^ 2 = c * c := by
    intro a
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [sq, Complex.norm_real, abs_mul_abs_self]
  rw [sum_congr rfl fun a _ => h1 a, sum_const, card_univ, nsmul_eq_mul, hc2]
  field_simp

theorem choi_map_apply (K : KrausFamily k l) (p q : l × k) :
    choi K.map p q = ((Fintype.card k : ℂ))⁻¹ * ∑ i, K.op i p.1 p.2 * star (K.op i q.1 q.2) := by
  simp only [choi, of_apply, KrausFamily.map_apply, Matrix.sum_apply]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp [Matrix.mul_apply, single_apply, conjTranspose_apply, ite_and, Finset.sum_ite_eq, ite_mul]

/-- The Choi matrix of a completely positive map is positive semidefinite. -/
theorem choi_posSemidef [Finite l] (K : KrausFamily k l) : (choi K.map).PosSemidef := by
  have h : choi K.map = ((Fintype.card k : ℝ))⁻¹ • ∑ i, vecMulVec (fun p : l × k => K.op i p.1 p.2)
      (star fun p : l × k => K.op i p.1 p.2) := by
    ext p q
    rw [choi_map_apply, Matrix.smul_apply, Matrix.sum_apply]
    simp only [vecMulVec_apply, Pi.star_apply]
    rw [Complex.real_smul]
    push_cast
    rfl
  rw [h]
  exact (posSemidef_sum _ fun i _ => posSemidef_vecMulVec_self_star _).smul (by positivity)

variable [Fintype l]

open scoped Classical in
/-- **The Stinespring isometry built from the Choi matrix**:
`V (o, e) a = √d (√J) (o, a) e`, with the environment `l × k`. -/
noncomputable def stinespring (K : KrausFamily k l) : Matrix (l × (l × k)) k ℂ :=
  Matrix.of fun p a => (Real.sqrt (Fintype.card k) : ℂ) * CFC.sqrt (choi K.map) (p.1, a) p.2

open scoped Classical in
theorem sqrt_choi_conj (K : KrausFamily k l) (x y : l × k) :
    star (CFC.sqrt (choi K.map) x y) = CFC.sqrt (choi K.map) y x := by
  classical
  have h := Matrix.conjTranspose_cfc_sqrt (choi K.map)
  have h2 := congrFun (congrFun h y) x
  rw [conjTranspose_apply] at h2
  exact h2

open scoped Classical in
theorem sqrt_choi_mul_self (K : KrausFamily k l) :
    CFC.sqrt (choi K.map) * CFC.sqrt (choi K.map) = choi K.map := by
  classical
  exact CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (choi_posSemidef K))

/-- **The Choi-Stinespring map is an isometry** for a trace-preserving channel. -/
theorem stinespring_isometry {K : KrausFamily k l} (hK : K.IsTP) :
    (stinespring K)ᴴ * stinespring K = 1 := by
  classical
  set sq := CFC.sqrt (choi K.map) with hsq
  have hd : (0 : ℝ) ≤ Fintype.card k := Nat.cast_nonneg _
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, stinespring, of_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  have hrow : ∀ o : l, ∑ e : l × k, (Real.sqrt (Fintype.card k) : ℂ) *
      (starRingEnd ℂ) (sq (o, a) e) * ((Real.sqrt (Fintype.card k) : ℂ) * sq (o, b) e) =
      (Fintype.card k : ℂ) * choi K.map (o, b) (o, a) := by
    intro o
    rw [← sqrt_choi_mul_self K, Matrix.mul_apply, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [← hsq, ← Complex.star_def, sqrt_choi_conj K]
    have hsd : (Real.sqrt (Fintype.card k) : ℂ) * (Real.sqrt (Fintype.card k) : ℂ) =
        (Fintype.card k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd]
      push_cast
      rfl
    linear_combination (sq (o, b) e * sq e (o, a)) * hsd
  rw [sum_congr rfl fun o _ => hrow o]
  simp only [choi, of_apply]
  have hk0 : (Fintype.card k : ℂ) ≠ 0 := by
    have : Nonempty k := ⟨a⟩
    exact_mod_cast Fintype.card_ne_zero
  have htr := KrausFamily.trace_map hK (single b a (1 : ℂ))
  rw [trace] at htr
  simp only [diag_apply] at htr
  rw [show ∑ o : l, (Fintype.card k : ℂ) * (((Fintype.card k : ℂ))⁻¹ *
      K.map (single b a 1) o o) = ∑ o, K.map (single b a 1) o o by
    refine sum_congr rfl fun o _ => ?_
    field_simp, htr, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp [trace]
  · rw [ite_eq_right hab, trace]
    exact Finset.sum_eq_zero fun x _ => by
      simp only [diag_apply, single_apply]
      exact ite_eq_right fun h => hab (h.2.trans h.1.symm)

open scoped Classical in
/-- **The Choi-Stinespring map dilates the channel**: `Φ (X) = tr_E (V X V†)`. -/
theorem map_eq_sum_stinespring (K : KrausFamily k l) (X : Matrix k k ℂ) (o o' : l) :
    K.map X o o' = ∑ e, (stinespring K * X * (stinespring K)ᴴ) (o, e) (o', e) := by
  set sq := CFC.sqrt (choi K.map) with hsq
  set c : ℂ := (Real.sqrt (Fintype.card k) : ℂ) with hc
  have hcc : c * (starRingEnd ℂ) c = (Fintype.card k : ℂ) := by
    rw [hc, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  have hX : K.map X o o' = ∑ a, ∑ b, X a b * K.map (single a b 1) o o' := by
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [map_sum, Matrix.sum_apply]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [show single a b (X a b) = X a b • single a b (1 : ℂ) by rw [smul_single, smul_eq_mul,
      mul_one], map_smul, Matrix.smul_apply, smul_eq_mul]
  have hk : ∀ a b, (Fintype.card k : ℂ) * choi K.map (o, a) (o', b) =
      K.map (single a b 1) o o' := by
    intro a b
    rcases isEmpty_or_nonempty k with hk | hk
    · exact (IsEmpty.false a).elim
    have hk0 : (Fintype.card k : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [choi, of_apply]
    field_simp
  have hR : ∀ e, (stinespring K * X * (stinespring K)ᴴ) (o, e) (o', e) =
      ∑ b, ∑ a, c * sq (o, a) e * X a b * ((starRingEnd ℂ) c * sq e (o', b)) := by
    intro e
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, sum_mul, conjTranspose_apply]
    refine sum_congr rfl fun a _ => ?_
    simp only [stinespring, of_apply, star_mul', ← hsq, ← hc]
    rw [hsq, sqrt_choi_conj K, ← hsq, Complex.star_def]
  rw [hX, sum_congr rfl fun e _ => hR e]
  calc ∑ a, ∑ b, X a b * K.map (single a b 1) o o'
      = ∑ a, ∑ b, ∑ e : l × k, c * sq (o, a) e * X a b * ((starRingEnd ℂ) c * sq e (o', b)) := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        rw [← hk a b, ← sqrt_choi_mul_self K, Matrix.mul_apply, ← hsq, mul_sum, mul_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [← hcc]
        ring
    _ = ∑ b, ∑ a, ∑ e : l × k, c * sq (o, a) e * X a b * ((starRingEnd ℂ) c * sq e (o', b)) :=
        sum_comm
    _ = ∑ b, ∑ e : l × k, ∑ a, c * sq (o, a) e * X a b * ((starRingEnd ℂ) c * sq e (o', b)) :=
        sum_congr rfl fun b _ => sum_comm
    _ = ∑ e : l × k, ∑ b, ∑ a, c * sq (o, a) e * X a b * ((starRingEnd ℂ) c * sq e (o', b)) :=
        sum_comm

omit [Fintype l] in
/-- The Choi matrix is linear in the map. -/
theorem choi_sub (Φ Ψ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) : choi Φ - choi Ψ = choi (Φ - Ψ) := by
  rw [choi_eq_blockExt, choi_eq_blockExt, choi_eq_blockExt, IndependentNoise.blockExt_sub_map]

/-- **The Choi matrices of close channels are close**: `‖J(Φ) - J(Ψ)‖₁ ≤ ‖Φ - Ψ‖_◇`. -/
theorem rectangularTraceNorm_choi_sub_le [DecidableEq l] [Nonempty k]
    (Φ Ψ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) :
    rectangularTraceNorm (choi Φ - choi Ψ) ≤ IndependentNoise.diamondNorm (Φ - Ψ) := by
  rw [choi_sub, choi_eq_blockExt]
  exact IndependentNoise.le_diamondNorm _ rectangularTraceNorm_maxEnt.le

open scoped Classical in
/-- **Stinespring continuity** (the existence of purifications within `ε`, eq. (15.33)): the
Choi-Stinespring isometries of two channels satisfy `‖V₁ - V₂‖² ≤ d ‖Φ₁ - Φ₂‖_◇`, `d` the
input dimension. By the Powers-Størmer inequality,
`‖V₁ - V₂‖² ≤ ‖V₁ - V₂‖₂² = d ‖√J₁ - √J₂‖₂² ≤ d ‖J₁ - J₂‖₁ ≤ d ‖Φ₁ - Φ₂‖_◇`. -/
theorem norm_stinespring_sub_sq_le (K₁ K₂ : KrausFamily k l) :
    ‖stinespring K₁ - stinespring K₂‖ ^ 2 ≤
      Fintype.card k * IndependentNoise.diamondNorm (K₁.map - K₂.map) := by
  rcases isEmpty_or_nonempty k with hk | hk
  · have h0 : stinespring K₁ - stinespring K₂ = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    simp
  set s₁ := CFC.sqrt (choi K₁.map) with hs₁
  set s₂ := CFC.sqrt (choi K₂.map) with hs₂
  have hp₁ : s₁.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hp₂ : s₂.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hPS := sum_norm_sq_sub_le hp₁ hp₂
  rw [hs₁, hs₂, sqrt_choi_mul_self, sqrt_choi_mul_self, ← hs₁, ← hs₂] at hPS
  have hd : (0 : ℝ) ≤ Fintype.card k := Nat.cast_nonneg _
  have hent : ∑ p : l × (l × k), ∑ a : k, ‖(stinespring K₁ - stinespring K₂) p a‖ ^ 2 =
      Fintype.card k * ∑ x : l × k, ∑ y : l × k, ‖(s₁ - s₂) x y‖ ^ 2 := by
    have h1 : ∀ p : l × (l × k), ∀ a : k, ‖(stinespring K₁ - stinespring K₂) p a‖ ^ 2 =
        Fintype.card k * ‖(s₁ - s₂) (p.1, a) p.2‖ ^ 2 := by
      intro p a
      simp only [Matrix.sub_apply, stinespring, of_apply, ← hs₁, ← hs₂, ← mul_sub, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hd]
    simp only [h1, ← mul_sum]
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun o _ => ?_
    exact sum_comm
  calc ‖stinespring K₁ - stinespring K₂‖ ^ 2
      ≤ ∑ p : l × (l × k), ∑ a : k, ‖(stinespring K₁ - stinespring K₂) p a‖ ^ 2 :=
        IndependentNoise.sq_l2_opNorm_le_sum_norm_sq _
    _ = Fintype.card k * ∑ x : l × k, ∑ y : l × k, ‖(s₁ - s₂) x y‖ ^ 2 := hent
    _ ≤ Fintype.card k * rectangularTraceNorm (choi K₁.map - choi K₂.map) :=
        mul_le_mul_of_nonneg_left hPS hd
    _ ≤ Fintype.card k * IndependentNoise.diamondNorm (K₁.map - K₂.map) :=
        mul_le_mul_of_nonneg_left (rectangularTraceNorm_choi_sub_le _ _) hd

open scoped Classical in
/-- **Eq. (15.33): close channels have close purifications.** Two trace-preserving channels
`Φ₁`, `Φ₂` on a `d`-dimensional system have Stinespring isometries `V₁`, `V₂` (with the common
environment `l × k`: `V_i† V_i = 1` and `Φ_i (X) = tr_E (V_i X V_i†)`) such that
`‖V₁ - V₂‖ ≤ √(d ‖Φ₁ - Φ₂‖_◇)`. For a location on `m` qubits, `d = 2 ^ m`: purifications within
`ε` follow from a diamond distance `ε ^ 2 / 2 ^ m`, the "straightforward function" of the book. -/
theorem exists_stinespring_close {K₁ K₂ : KrausFamily k l} (h₁ : K₁.IsTP) (h₂ : K₂.IsTP) :
    ∃ V₁ V₂ : Matrix (l × (l × k)) k ℂ, V₁ᴴ * V₁ = 1 ∧ V₂ᴴ * V₂ = 1 ∧
      (∀ X o o', K₁.map X o o' = ∑ e, (V₁ * X * V₁ᴴ) (o, e) (o', e)) ∧
      (∀ X o o', K₂.map X o o' = ∑ e, (V₂ * X * V₂ᴴ) (o, e) (o', e)) ∧
      ‖V₁ - V₂‖ ≤ Real.sqrt (Fintype.card k * IndependentNoise.diamondNorm (K₁.map - K₂.map)) :=
  ⟨stinespring K₁, stinespring K₂, stinespring_isometry h₁, stinespring_isometry h₂,
    map_eq_sum_stinespring K₁, map_eq_sum_stinespring K₂,
    Real.le_sqrt_of_sq_le (norm_stinespring_sub_sq_le K₁ K₂)⟩

/-- **Eq. (15.33) for a noisy realization of a unitary location**: if the channel `Φ` of a noisy
location is within `ε` of the unitary channel `X ↦ U X U†` of the ideal location in diamond
norm, they have Stinespring isometries `V`, `V_U` (the latter `U` tensored with a fixed
environment state) with `‖V - V_U‖ ≤ √(d ε)`. -/
theorem exists_purification_close {K : KrausFamily k k} (hK : K.IsTP) {U : Matrix k k ℂ}
    (hU : U ∈ Matrix.unitaryGroup k ℂ) {ε : ℝ}
    (hε : IndependentNoise.diamondNorm (K.map - (KrausFamily.single U).map) ≤ ε) :
    ∃ V V_U : Matrix (k × (k × k)) k ℂ, Vᴴ * V = 1 ∧ V_Uᴴ * V_U = 1 ∧
      (∀ X o o', K.map X o o' = ∑ e, (V * X * Vᴴ) (o, e) (o', e)) ∧
      (∀ (X : Matrix k k ℂ) (o o' : k), (U * X * Uᴴ) o o' =
        ∑ e, (V_U * X * V_Uᴴ) (o, e) (o', e)) ∧
      ‖V - V_U‖ ≤ Real.sqrt (Fintype.card k * ε) := by
  have hTP : (KrausFamily.single U).IsTP := by
    change ∑ _i : Unit, Uᴴ * U = 1
    rw [Fintype.sum_unique, ← star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hU
  obtain ⟨V, V_U, h1, h2, h3, h4, h5⟩ := exists_stinespring_close hK hTP
  refine ⟨V, V_U, h1, h2, h3, fun X o o' => ?_, h5.trans (Real.sqrt_le_sqrt ?_)⟩
  · rw [← h4 X o o', KrausFamily.map_single]
  · exact mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg _)

/-! ### Unitary purifications -/

/-- **The unitary extension of an isometry** `V : k → P`, on `k ⊕ P`: `[[0, V†], [V, 1 - V V†]]`. It
maps `(a, 0)` to `(0, V a)`. -/
def unitaryExtension {P : Type} [DecidableEq P] (V : Matrix P k ℂ) : Matrix (k ⊕ P) (k ⊕ P) ℂ :=
  fromBlocks 0 Vᴴ V (1 - V * Vᴴ)

theorem unitaryExtension_mem {P : Type} [Fintype P] [DecidableEq P] {V : Matrix P k ℂ}
    (hV : Vᴴ * V = 1) : unitaryExtension V ∈ Matrix.unitaryGroup (k ⊕ P) ℂ := by
  have h1 : V * Vᴴ * V = V := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have h2 : Vᴴ * (V * Vᴴ) = Vᴴ := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  have h3 : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by rw [← Matrix.mul_assoc, h1]
  have hH : (unitaryExtension V)ᴴ = unitaryExtension V := by
    simp [unitaryExtension, fromBlocks_conjTranspose]
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hH, unitaryExtension,
    fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · simp [hV]
  · simp [Matrix.mul_sub, h2]
  · simp [Matrix.sub_mul, h1]
  · simp [Matrix.mul_sub, Matrix.sub_mul, h3]

/-- Close isometries have close unitary extensions. -/
theorem norm_unitaryExtension_sub_le {P : Type} [Fintype P] [DecidableEq P] {V V' : Matrix P k ℂ}
    (hV : Vᴴ * V = 1) (hV' : V'ᴴ * V' = 1) :
    ‖unitaryExtension V - unitaryExtension V'‖ ≤ 3 * ‖V - V'‖ := by
  have hnorm : ∀ {W : Matrix P k ℂ}, Wᴴ * W = 1 → ‖W‖ ≤ 1 := by
    intro W hW
    have h := l2_opNorm_conjTranspose_mul_self W
    have h1 : ‖(1 : Matrix k k ℂ)‖ ≤ 1 := l2_opNorm_unitary_le_one (one_mem _)
    rw [hW] at h
    nlinarith [norm_nonneg W]
  have hsplit : unitaryExtension V - unitaryExtension V' =
      hermitianDilation (V - V')ᴴ + fromBlocks 0 0 0 (V' * V'ᴴ - V * Vᴴ) := by
    simp only [unitaryExtension, hermitianDilation, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add, conjTranspose_add, conjTranspose_neg, conjTranspose_conjTranspose]
    congr 1 <;> abel
  have hblock : ‖(fromBlocks 0 0 0 (V' * V'ᴴ - V * Vᴴ) : Matrix (k ⊕ P) (k ⊕ P) ℂ)‖ ≤
      2 * ‖V - V'‖ := by
    rw [l2_opNorm_fromBlocks_zero_zero, norm_zero, max_eq_right (norm_nonneg _),
      show V' * V'ᴴ - V * Vᴴ = -((V - V') * V'ᴴ + V * (V - V')ᴴ) by
        rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel, norm_neg]
    refine (norm_add_le _ _).trans ?_
    have h1 := l2_opNorm_mul (V - V') V'ᴴ
    have h2 := l2_opNorm_mul V (V - V')ᴴ
    rw [l2_opNorm_conjTranspose] at h1 h2
    nlinarith [hnorm hV, hnorm hV', norm_nonneg (V - V')]
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_hermitianDilation, l2_opNorm_conjTranspose]
  linarith

/-- The system `k` with an environment of one blank state `inl ()` and the environment `E`. -/
def blankEquiv (E : Type) : k ⊕ (k × E) ≃ k × (Unit ⊕ E) :=
  (Equiv.sumCongr (Equiv.prodPUnit k).symm (Equiv.refl _)).trans
    (Equiv.prodSumDistrib k Unit E).symm

/-- `W` **purifies** the map `Φ` on the system `k`: `W` acts on the system and an environment that
starts in the state `e₀`, and `Φ X` is the reduced state of the system. -/
def IsPurification {E : Type} [Fintype E] [DecidableEq E] (e₀ : E)
    (W : Matrix (k × E) (k × E) ℂ) (Φ : Matrix k k ℂ → Matrix k k ℂ) : Prop :=
  ∀ (X : Matrix k k ℂ) (o o' : k), Φ X o o' =
    ∑ e, (W * (X ⊗ₖ (Matrix.single e₀ e₀ 1 : Matrix E E ℂ)) * Wᴴ : Matrix (k × E) (k × E) ℂ)
      (o, e) (o', e)

theorem isPurification_unitaryExtension {E : Type} [Fintype E] [DecidableEq E]
    {V : Matrix (k × E) k ℂ} {Φ : Matrix k k ℂ → Matrix k k ℂ}
    (h : ∀ X o o', Φ X o o' = ∑ e, (V * X * Vᴴ) (o, e) (o', e)) :
    IsPurification (Sum.inl () : Unit ⊕ E)
      (reindex (blankEquiv E) (blankEquiv E) (unitaryExtension V)) Φ := by
  intro X o o'
  have hX : X ⊗ₖ Matrix.single (Sum.inl () : Unit ⊕ E) (Sum.inl ()) (1 : ℂ) =
      reindex (blankEquiv E) (blankEquiv E) (fromBlocks X 0 0 0) := by
    ext ⟨a, e⟩ ⟨b, f⟩
    rcases e with ⟨⟩ | e <;> rcases f with ⟨⟩ | f <;>
      simp [blankEquiv, Matrix.single, Equiv.prodSumDistrib]
  have hW : (reindex (blankEquiv E) (blankEquiv E) (unitaryExtension V)) *
      (X ⊗ₖ Matrix.single (Sum.inl () : Unit ⊕ E) (Sum.inl ()) (1 : ℂ)) *
      (reindex (blankEquiv E) (blankEquiv E) (unitaryExtension V))ᴴ =
      reindex (blankEquiv E) (blankEquiv E) (fromBlocks 0 0 0 (V * X * Vᴴ)) := by
    rw [hX, conjTranspose_reindex]
    simp only [reindex_apply, submatrix_mul_equiv]
    congr 1
    simp [unitaryExtension, fromBlocks_multiply, fromBlocks_conjTranspose]
  rw [hW, h X o o', Fintype.sum_sum_type]
  simp [blankEquiv, Equiv.prodSumDistrib]

/-- **Eq. (15.33) with unitaries.** If the channel `K` of a noisy location is within `ε` of the
unitary channel `X ↦ U X U†` in diamond norm, both have purifications by unitaries `W` and `W_U` on
the system and one common environment, which starts in the same blank state, and
`‖W - W_U‖ ≤ 3 √(d ε)`. This gives the unitaries that `isLocallyBounded_purified` takes. -/
theorem exists_unitary_purification_close {K : KrausFamily k k} (hK : K.IsTP) {U : Matrix k k ℂ}
    (hU : U ∈ Matrix.unitaryGroup k ℂ) {ε : ℝ}
    (hε : IndependentNoise.diamondNorm (K.map - (KrausFamily.single U).map) ≤ ε) :
    ∃ W W_U : Matrix (k × (Unit ⊕ k × k)) (k × (Unit ⊕ k × k)) ℂ,
      W ∈ Matrix.unitaryGroup _ ℂ ∧ W_U ∈ Matrix.unitaryGroup _ ℂ ∧
      IsPurification (Sum.inl ()) W K.map ∧
      IsPurification (Sum.inl ()) W_U (fun X => U * X * Uᴴ) ∧
      ‖W - W_U‖ ≤ 3 * Real.sqrt (Fintype.card k * ε) := by
  obtain ⟨V, V_U, h1, h2, h3, h4, h5⟩ := exists_purification_close hK hU hε
  have hun : ∀ {A : Matrix (k ⊕ k × (k × k)) (k ⊕ k × (k × k)) ℂ},
      A ∈ Matrix.unitaryGroup _ ℂ →
        reindex (blankEquiv (k × k)) (blankEquiv (k × k)) A ∈ Matrix.unitaryGroup _ ℂ := by
    intro A hA
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose] at hA ⊢
    rw [conjTranspose_reindex]
    simp only [reindex_apply, submatrix_mul_equiv, hA, submatrix_one_equiv]
  refine ⟨_, _, hun (unitaryExtension_mem h1), hun (unitaryExtension_mem h2),
    isPurification_unitaryExtension h3, isPurification_unitaryExtension h4, ?_⟩
  have hsub : reindex (blankEquiv (k × k)) (blankEquiv (k × k)) (unitaryExtension V) -
      reindex (blankEquiv (k × k)) (blankEquiv (k × k)) (unitaryExtension V_U) =
      reindex (blankEquiv (k × k)) (blankEquiv (k × k))
        (unitaryExtension V - unitaryExtension V_U) := rfl
  rw [hsub]
  exact (l2_opNorm_reindex_le _ _ _).trans
    ((norm_unitaryExtension_sub_le h1 h2).trans (by gcongr))

/-- **The independent coherent error model, from the diamond distances of the locations** (eqs.
(15.33)-(15.38)). Every location `j` is a trace-preserving channel `K j` on a system of dimension at
most `d`, within `ε` of the unitary channel of `U j` in diamond norm. Then the noisy and the ideal
locations have unitary purifications `V j` and `W j` for which the operators of the fault
paths are locally bounded with the rate `6 √(d ε)`, wherever the locations are placed in a
circuit. -/
theorem exists_isLocallyBounded_purified {J : Type*} [Fintype J] [DecidableEq J] {S : J → Type}
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] [∀ j, Nonempty (S j)]
    {K : ∀ j, KrausFamily (S j) (S j)} (hK : ∀ j, (K j).IsTP) {U : ∀ j, Matrix (S j) (S j) ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (S j) ℂ) {ε : ℝ} {d : ℕ}
    (hd : ∀ j, Fintype.card (S j) ≤ d) (hε0 : 0 ≤ ε)
    (hε : ∀ j, IndependentNoise.diamondNorm ((K j).map - (KrausFamily.single (U j)).map) ≤ ε) :
    ∃ V W : ∀ j, Matrix (S j × (Unit ⊕ S j × S j)) (S j × (Unit ⊕ S j × S j)) ℂ,
      (∀ j, V j ∈ Matrix.unitaryGroup _ ℂ ∧ IsPurification (Sum.inl ()) (V j) (K j).map) ∧
      (∀ j, W j ∈ Matrix.unitaryGroup _ ℂ ∧
        IsPurification (Sum.inl ()) (W j) (fun X => U j * X * (U j)ᴴ)) ∧
      ∀ {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]
        (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A), (∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖) →
        ∀ ι : ∀ j, Matrix (S j × (Unit ⊕ S j × S j)) (S j × (Unit ⊕ S j × S j)) ℂ →ₗ[ℂ] A,
        (∀ j x, ‖ι j x‖ ≤ ‖x‖) →
        (∑ Ω : Finset J, M (Ω.piecewise (fun j => ι j (faultPart (V j * (W j)ᴴ)))
            fun j => ι j (idealPart (V j * (W j)ᴴ)))) = M (fun j => ι j (V j * (W j)ᴴ)) ∧
          IsLocallyBounded (fun Ω : Finset J => M (Ω.piecewise
            (fun j => ι j (faultPart (V j * (W j)ᴴ))) fun j => ι j (idealPart (V j * (W j)ᴴ))))
            fun _ => 6 * Real.sqrt (d * ε) := by
  choose V W hV hW hVK hWU hVW using fun j => exists_unitary_purification_close (hK j) (hU j) (hε j)
  refine ⟨V, W, fun j => ⟨hV j, hVK j⟩, fun j => ⟨hW j, hWU j⟩, fun M hM ι hι => ?_⟩
  have h := isLocallyBounded_purified M hM ι hι W V hW hV (ε := 3 * Real.sqrt (d * ε)) fun j =>
    (hVW j).trans (by gcongr; exact hd j)
  rwa [show 2 * (3 * Real.sqrt (d * ε)) = 6 * Real.sqrt (d * ε) by ring] at h

end Choi

end StinespringContinuity
