/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorageQudit
import FTQCLean.FT.Assumptions.PauliThreeWeightDecay

/-!
# King–Ruskai normal form and complete classification of all unital qubit channels

This file completes Theorem `thm:qubit` of `docs/new-results/bgh-dephasing.tex` (extending
`FTQCLean.FT.Assumptions.PauliThreeWeightDecay` from Pauli channels to **all** unital CPTP qubit
channels, via the King–Ruskai normal form, quant-ph/9911079):

1. **Algebraic `SU(2) → SO(3)` lift (`exists_unitary_adjoint_eq_so3`)**:
   Every proper orthogonal matrix `O ∈ SO(3)` (`Oᵀ * O = 1`, `O.det = 1`) factors into Euler
   rotations `rotZ c₁ s₁ * rotY z r * rotZ c₂ s₂` and lifts via algebraic half-angle formulas to a
   `2 × 2` unitary `U` (`Uᴴ * U = 1`) satisfying `U * σ_j * Uᴴ = ∑ i, O i j • σ_i`.
2. **`3 × 3` proper orthogonal SVD (`exists_so3_svd`)**:
   Every real `3 × 3` matrix `T` admits `P, Q ∈ SO(3)` and `λ : Fin 3 → ℝ` such that
   `Pᵀ * T * Q = Matrix.diagonal λ`, proved from the real spectral theorem on `Tᵀ * T` and the
   3D cross product.
3. **King–Ruskai normal form (`kingRuskai_normalForm`)**:
   Every unital CPTP qubit channel `N` (`IsKrausCPTP N`, `N 1 = 1`) factors as
   `N = singleKrausMap U ∘ₗ pauliChannel w0 wX wY wZ ∘ₗ singleKrausMap V` for `2 × 2` unitaries
   `U, V` and a probability distribution `(w0, wX, wY, wZ)` (`w_j ≥ 0`, `∑ w_j = 1`), where
   nonnegativity of the four Pauli weights is certified by evaluating `idTensorMap P eprMat ≥ 0` on
   the four Bell states.
4. **Complete classification of arbitrary unital qubit noise**
   (`unitalQubitChannel_classification`):
   For **every** unital CPTP qubit channel `N` acting as `N^{⊗ n}` after arbitrary unital CPTP step
   operations `Φ t` on `n` qubits (generalizing `PauliThreeWeightDecay.pauliChannel_classification`
   to arbitrary non-Pauli unital qubit channels and arbitrary unital step operations):
   * **Case 1 (unitary / 1 nonzero weight)**: `N = singleKrausMap U`, and every `n`-qubit state is
     stored forever by `U^{⊗ n}ᴴ` at every step.
   * **Case 2 (dephasing class / 2 nonzero weights)**: `∃ w ∈ (0, 1/2]` such that
     `(1 + 2 w T) I_c(R ⟩ Q) ≤ n log 2 - S(ρ₀)` for all `n, Φ, ρ₀, T, Dec` (via
     `DephasingStorageQudit.qudit_storage_bound_dephasing`).
   * **Case 3 (depolarizing class / 3 or 4 nonzero weights)**: `∃ c ∈ (0, 1]` such that the entropy
     deficit contracts exponentially `Δ(ρ_T) ≤ (1 - c)^T Δ(ρ₀)`, and `S(R)_{ρ₀} ≥ log 2` with
     `I_c(R ⟩ Q) > 0` forces `T < log (n + 1) / c`.
-/

open Matrix Finset
open scoped Matrix ComplexOrder Kronecker

namespace UnitalQubitClassification

open EntropyFresh DephasingStorage DephasingStorageQudit PauliThreeWeightDecay

/-! ### Pauli basis of `M_2(ℂ)` -/

section PauliBasis

/-- The three traceless Pauli matrices indexed by `Fin 3`: `0 ↦ X`, `1 ↦ Y`, `2 ↦ Z`. -/
noncomputable def pauliVec : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![pX, pY, pZ]

theorem pauliVec_herm (i : Fin 3) : (pauliVec i).IsHermitian := by
  fin_cases i <;> simp [pauliVec, pX_herm, pY_herm, pZ_herm]

theorem trace_pauliVec (i : Fin 3) : (pauliVec i).trace = 0 := by
  fin_cases i <;>
    simp [pauliVec, pX_eq, pY_eq, pZ_eq, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

theorem trace_pauliVec_mul (i j : Fin 3) :
    (pauliVec i * pauliVec j).trace = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [pauliVec, pX_eq, pY_eq, pZ_eq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- Every `2 × 2` complex matrix expands in the orthogonal basis `{I, X, Y, Z}`. -/
theorem matrix_fin2_pauli_decomp (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M = ((2 : ℂ)⁻¹ * M.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ∑ i : Fin 3, ((2 : ℂ)⁻¹ * (pauliVec i * M).trace) • pauliVec i := by
  ext a b
  rw [Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;>
    simp [pauliVec, pX_eq, pY_eq, pZ_eq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

end PauliBasis

/-! ### Algebraic `SU(2) → SO(3)` lift via Euler rotations -/

section SO3Lift

/-- Algebraic half-angle: for `(c, s) ∈ S¹`, produces `(ch, sh) ∈ S¹` with `ch² - sh² = c` and
`2 ch sh = s`. -/
private theorem exists_half_angle {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ ch sh : ℝ, ch ^ 2 + sh ^ 2 = 1 ∧ ch ^ 2 - sh ^ 2 = c ∧ 2 * ch * sh = s := by
  by_cases hc : c = -1
  · have hs : s = 0 := by nlinarith
    exact ⟨0, 1, by norm_num, by linarith, by linarith⟩
  · have h1c : 0 < 1 + c := by
      have hge : -1 ≤ c := by nlinarith
      exact lt_of_le_of_ne (by linarith) (fun h => hc (by linarith))
    set ch : ℝ := Real.sqrt ((1 + c) / 2)
    have hch_pos : 0 < ch := Real.sqrt_pos.2 (by linarith)
    have hch_sq : ch ^ 2 = (1 + c) / 2 := Real.sq_sqrt (by linarith)
    set sh : ℝ := s / (2 * ch)
    have h2ch : 2 * ch ≠ 0 := by linarith
    have hsh_sq : sh ^ 2 = (1 - c) / 2 := by
      have h1 : sh ^ 2 = s ^ 2 / (4 * ch ^ 2) := by
        simp only [sh]; rw [div_pow, mul_pow]; norm_num
      rw [h1, hch_sq, show s ^ 2 = 1 - c ^ 2 by linarith]
      have hne : 4 * ((1 + c) / 2) ≠ 0 := by linarith
      field_simp [hne]; ring
    exact ⟨ch, sh, by linarith, by linarith, by simp only [sh]; field_simp⟩

/-- `SO(3)` rotation about the `z`-axis with `(cos φ, sin φ) = (c, s)`. -/
def rotZ (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c, -s, 0; s, c, 0; 0, 0, 1]

/-- `SO(3)` rotation about the `y`-axis with `(cos φ, sin φ) = (c, s)`. -/
def rotY (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c, 0, s; 0, 1, 0; -s, 0, c]

/-- `SU(2)` lift of `rotZ (ch² - sh²) (2 ch sh)`. -/
noncomputable def uZ (ch sh : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(ch : ℂ) - (sh : ℂ) * Complex.I, 0; 0, (ch : ℂ) + (sh : ℂ) * Complex.I]

/-- `SU(2)` lift of `rotY (ch² - sh²) (2 ch sh)`. -/
noncomputable def uY (ch sh : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(ch : ℂ), -(sh : ℂ); (sh : ℂ), (ch : ℂ)]

private theorem rotZ_transpose_mul_self {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    (rotZ c s)ᵀ * rotZ c s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith

private theorem rotY_transpose_mul_self {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    (rotY c s)ᵀ * rotY c s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotY, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith

private theorem rotZ_det {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : (rotZ c s).det = 1 := by
  rw [Matrix.det_fin_three]; simp [rotZ]; linarith

private theorem rotY_det {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : (rotY c s).det = 1 := by
  rw [Matrix.det_fin_three]; simp [rotY]; linarith

private theorem uZ_unitary {ch sh : ℝ} (h : ch ^ 2 + sh ^ 2 = 1) :
    (uZ ch sh)ᴴ * uZ ch sh = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [uZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    nlinarith

private theorem uY_unitary {ch sh : ℝ} (h : ch ^ 2 + sh ^ 2 = 1) :
    (uY ch sh)ᴴ * uY ch sh = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [uY, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    nlinarith

private theorem uZ_adjoint_pauli {ch sh c s : ℝ} (h1 : ch ^ 2 + sh ^ 2 = 1)
    (hc : ch ^ 2 - sh ^ 2 = c) (hs : 2 * ch * sh = s) (j : Fin 3) :
    uZ ch sh * pauliVec j * (uZ ch sh)ᴴ =
      ∑ i : Fin 3, (rotZ c s i j : ℂ) • pauliVec i := by
  ext a b
  rw [Fin.sum_univ_three]
  fin_cases j <;> fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [uZ, rotZ, pauliVec, pX_eq, pY_eq, pZ_eq, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two] <;>
    nlinarith

private theorem uY_adjoint_pauli {ch sh c s : ℝ} (h1 : ch ^ 2 + sh ^ 2 = 1)
    (hc : ch ^ 2 - sh ^ 2 = c) (hs : 2 * ch * sh = s) (j : Fin 3) :
    uY ch sh * pauliVec j * (uY ch sh)ᴴ =
      ∑ i : Fin 3, (rotY c s i j : ℂ) • pauliVec i := by
  ext a b
  rw [Fin.sum_univ_three]
  fin_cases j <;> fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [uY, rotY, pauliVec, pX_eq, pY_eq, pZ_eq, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two] <;>
    nlinarith

/-- Composition rule for Pauli-adjoint lifts. -/
private theorem adjoint_pauli_mul {U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ}
    {O₁ O₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (h₁ : ∀ j, U₁ * pauliVec j * U₁ᴴ = ∑ i : Fin 3, (O₁ i j : ℂ) • pauliVec i)
    (h₂ : ∀ j, U₂ * pauliVec j * U₂ᴴ = ∑ i : Fin 3, (O₂ i j : ℂ) • pauliVec i) (j : Fin 3) :
    (U₁ * U₂) * pauliVec j * (U₁ * U₂)ᴴ = ∑ i : Fin 3, ((O₁ * O₂) i j : ℂ) • pauliVec i := by
  calc (U₁ * U₂) * pauliVec j * (U₁ * U₂)ᴴ
      = U₁ * (U₂ * pauliVec j * U₂ᴴ) * U₁ᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = U₁ * (∑ k : Fin 3, (O₂ k j : ℂ) • pauliVec k) * U₁ᴴ := by rw [h₂ j]
    _ = ∑ k : Fin 3, (O₂ k j : ℂ) • (U₁ * pauliVec k * U₁ᴴ) := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = ∑ k : Fin 3, ∑ i : Fin 3, ((O₁ i k * O₂ k j : ℝ) : ℂ) • pauliVec i := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [h₁ k, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [smul_smul, Complex.ofReal_mul, mul_comm]
    _ = ∑ i : Fin 3, ((O₁ * O₂) i j : ℂ) • pauliVec i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_smul, Matrix.mul_apply, Complex.ofReal_sum]

private theorem so3_eq_rotZ_of_col2 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : Mᵀ * M = 1) (hdet : M.det = 1) (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) (h22 : M 2 2 = 1) :
    M 0 0 ^ 2 + M 1 0 ^ 2 = 1 ∧ M = rotZ (M 0 0) (M 1 0) := by
  have hM' : M * Mᵀ = 1 := mul_eq_one_comm.mp hM
  have hrow2 : M 2 0 = 0 ∧ M 2 1 = 0 := by
    have h22' := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 2 2) hM'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply,
      ↓reduceIte, h22] at h22'
    exact ⟨by nlinarith, by nlinarith⟩
  have hcs : M 0 0 ^ 2 + M 1 0 ^ 2 = 1 := by
    have h00 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 0 0) hM
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply,
      ↓reduceIte, hrow2.1] at h00
    nlinarith
  have h01' : M 0 0 * M 0 1 + M 1 0 * M 1 1 = 0 := by
    have h01 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 0 1) hM
    have hne : (0 : Fin 3) ≠ 1 := by decide
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply,
      ite_eq_right hne, hrow2.1, hrow2.2, mul_zero, add_zero] at h01
    exact h01
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [Matrix.det_fin_three, h02, h12, h22, hrow2.1, hrow2.2] at hdet
    linarith
  have h11_eq : M 1 1 = M 0 0 := by linear_combination M 0 0 * hdet' + M 1 0 * h01' - M 1 1 * hcs
  have h01_eq : M 0 1 = -M 1 0 := by linear_combination M 0 0 * h01' - M 1 0 * hdet' - M 0 1 * hcs
  refine ⟨hcs, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, h02, h12, h22, hrow2.1, hrow2.2, h11_eq, h01_eq]

/-- Every `O ∈ SO(3)` (`Oᵀ * O = 1`, `O.det = 1`) lifts to a `2 × 2` unitary `U` whose adjoint
action on `{X, Y, Z}` has matrix `O`. -/
theorem exists_unitary_adjoint_eq_so3 {O : Matrix (Fin 3) (Fin 3) ℝ}
    (hO : Oᵀ * O = 1) (hdet : O.det = 1) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      Uᴴ * U = 1 ∧ ∀ j : Fin 3, U * pauliVec j * Uᴴ = ∑ i : Fin 3, (O i j : ℂ) • pauliVec i := by
  -- Euler decomposition O = rotZ c₁ s₁ * rotY z r * rotZ c₂ s₂
  set x : ℝ := O 0 2
  set y : ℝ := O 1 2
  set z : ℝ := O 2 2
  have hcol2 : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 2) hO
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply,
      ↓reduceIte] at h22
    linarith [sq x, sq y, sq z]
  set r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hrz : z ^ 2 + r ^ 2 = 1 := by linarith
  obtain ⟨c₁, s₁, hcs₁, hrot₁_x, hrot₁_y⟩ :
      ∃ c₁ s₁ : ℝ, c₁ ^ 2 + s₁ ^ 2 = 1 ∧ c₁ * x + s₁ * y = r ∧ -s₁ * x + c₁ * y = 0 := by
    by_cases hr0 : r = 0
    · have hx0 : x = 0 := by nlinarith
      have hy0 : y = 0 := by nlinarith
      exact ⟨1, 0, by norm_num, by linarith, by linarith⟩
    · refine ⟨x / r, y / r, ?_, ?_, ?_⟩
      · field_simp [hr0]; linarith
      · field_simp [hr0]; linarith
      · field_simp [hr0]; ring
  set O₁ : Matrix (Fin 3) (Fin 3) ℝ := rotZ c₁ (-s₁) * O
  set O₂ : Matrix (Fin 3) (Fin 3) ℝ := rotY z (-r) * O₁
  have hZ1_orth : (rotZ c₁ (-s₁))ᵀ * rotZ c₁ (-s₁) = 1 :=
    rotZ_transpose_mul_self (by linarith)
  have hY_orth : (rotY z (-r))ᵀ * rotY z (-r) = 1 :=
    rotY_transpose_mul_self (by linarith)
  have hO₂_orth : O₂ᵀ * O₂ = 1 := by
    simp only [O₂, O₁, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (rotY z (-r))ᵀ (rotY z (-r)), hY_orth, Matrix.one_mul,
      ← Matrix.mul_assoc (rotZ c₁ (-s₁))ᵀ (rotZ c₁ (-s₁)), hZ1_orth, Matrix.one_mul, hO]
  have hO₂_det : O₂.det = 1 := by
    simp only [O₂, O₁, Matrix.det_mul, rotY_det (by linarith : z ^ 2 + (-r) ^ 2 = 1),
      rotZ_det (by linarith : c₁ ^ 2 + (-s₁) ^ 2 = 1), hdet, mul_one]
  have hO₁_02 : O₁ 0 2 = r := by
    rw [show O₁ = rotZ c₁ (-s₁) * O from rfl, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [rotZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    change c₁ * x + - -s₁ * y + 0 * z = r
    linarith
  have hO₁_12 : O₁ 1 2 = 0 := by
    rw [show O₁ = rotZ c₁ (-s₁) * O from rfl, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [rotZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    change -s₁ * x + c₁ * y + 0 * z = 0
    linarith
  have hO₁_22 : O₁ 2 2 = z := by
    rw [show O₁ = rotZ c₁ (-s₁) * O from rfl, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [rotZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    change 0 * x + 0 * y + 1 * z = z
    ring
  have hO₂_02 : O₂ 0 2 = 0 := by
    rw [show O₂ = rotY z (-r) * O₁ from rfl, Matrix.mul_apply, Fin.sum_univ_three,
      hO₁_02, hO₁_12, hO₁_22]
    change z * r + 0 * 0 + (-r) * z = 0
    ring
  have hO₂_12 : O₂ 1 2 = 0 := by
    rw [show O₂ = rotY z (-r) * O₁ from rfl, Matrix.mul_apply, Fin.sum_univ_three,
      hO₁_02, hO₁_12, hO₁_22]
    change 0 * r + 1 * 0 + 0 * z = 0
    ring
  have hO₂_22 : O₂ 2 2 = 1 := by
    rw [show O₂ = rotY z (-r) * O₁ from rfl, Matrix.mul_apply, Fin.sum_univ_three,
      hO₁_02, hO₁_12, hO₁_22]
    change -(-r) * r + 0 * 0 + z * z = 1
    nlinarith [hrz]
  obtain ⟨hcs₂, hO₂_eq⟩ := so3_eq_rotZ_of_col2 hO₂_orth hO₂_det hO₂_02 hO₂_12 hO₂_22
  set c₂ : ℝ := O₂ 0 0
  set s₂ : ℝ := O₂ 1 0
  have hZ1_inv : rotZ c₁ s₁ * rotZ c₁ (-s₁) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
  have hY_inv : rotY z r * rotY z (-r) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotY, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
  have hO_fact : O = rotZ c₁ s₁ * (rotY z r * rotZ c₂ s₂) := by
    have h1 : rotY z r * O₂ = O₁ := by
      change rotY z r * (rotY z (-r) * O₁) = O₁
      rw [← Matrix.mul_assoc, hY_inv, Matrix.one_mul]
    have h2 : rotZ c₁ s₁ * O₁ = O := by
      change rotZ c₁ s₁ * (rotZ c₁ (-s₁) * O) = O
      rw [← Matrix.mul_assoc, hZ1_inv, Matrix.one_mul]
    rw [← hO₂_eq, h1, h2]
  obtain ⟨ch₁, sh₁, h1, hc1, hs1⟩ := exists_half_angle hcs₁
  obtain ⟨chY, shY, hY1, hcY, hsY⟩ := exists_half_angle hrz
  obtain ⟨ch₂, sh₂, h2, hc2, hs2⟩ := exists_half_angle hcs₂
  let U : Matrix (Fin 2) (Fin 2) ℂ := uZ ch₁ sh₁ * (uY chY shY * uZ ch₂ sh₂)
  have hU_unit : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (uZ ch₁ sh₁)ᴴ (uZ ch₁ sh₁), uZ_unitary h1, Matrix.one_mul,
      ← Matrix.mul_assoc (uY chY shY)ᴴ (uY chY shY), uY_unitary hY1, Matrix.one_mul,
      uZ_unitary h2]
  refine ⟨U, hU_unit, fun j => ?_⟩
  rw [hO_fact]
  exact adjoint_pauli_mul (uZ_adjoint_pauli h1 hc1 hs1)
    (adjoint_pauli_mul (uY_adjoint_pauli hY1 hcY hsY) (uZ_adjoint_pauli h2 hc2 hs2)) j

end SO3Lift

/-! ### Proper orthogonal SVD on `ℝ³` -/

section RealSVD3

/-- 3D cross product on `Fin 3 → ℝ`. -/
def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private theorem cross3_orth_left (a b : Fin 3 → ℝ) : cross3 a b ⬝ᵥ a = 0 := by
  simp [dotProduct, cross3, Fin.sum_univ_three]; ring

private theorem cross3_orth_right (a b : Fin 3 → ℝ) : cross3 a b ⬝ᵥ b = 0 := by
  simp [dotProduct, cross3, Fin.sum_univ_three]; ring

private theorem cross3_norm_sq {a b : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (hab : a ⬝ᵥ b = 0) : cross3 a b ⬝ᵥ cross3 a b = 1 := by
  simp only [dotProduct, cross3, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at ha hb hab ⊢
  nlinarith

private theorem exists_orth_unit_fin3 {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) :
    ∃ b : Fin 3 → ℝ, b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = 0 := by
  simp only [dotProduct, Fin.sum_univ_three] at ha
  have hmin : a 0 ^ 2 < 1 ∨ a 1 ^ 2 < 1 := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg (a 2)]
  rcases hmin with h0 | h1
  · set d := Real.sqrt (1 - a 0 ^ 2)
    have hd_pos : 0 < d := Real.sqrt_pos.2 (by linarith)
    have hd_sq : d ^ 2 = 1 - a 0 ^ 2 := Real.sq_sqrt (by linarith)
    let b : Fin 3 → ℝ := ![d, -(a 0 * a 1) / d, -(a 0 * a 2) / d]
    refine ⟨b, ?_, ?_⟩
    · simp only [b, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp [hd_pos.ne']
      nlinarith [ha, hd_sq]
    · simp only [b, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp [hd_pos.ne']
      have h00 : d ^ 2 - a 1 ^ 2 - a 2 ^ 2 = 0 := by nlinarith [ha, hd_sq]
      linear_combination a 0 * h00
  · set d := Real.sqrt (1 - a 1 ^ 2)
    have hd_pos : 0 < d := Real.sqrt_pos.2 (by linarith)
    have hd_sq : d ^ 2 = 1 - a 1 ^ 2 := Real.sq_sqrt (by linarith)
    let b : Fin 3 → ℝ := ![-(a 1 * a 0) / d, d, -(a 1 * a 2) / d]
    refine ⟨b, ?_, ?_⟩
    · simp only [b, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp [hd_pos.ne']
      nlinarith [ha, hd_sq]
    · simp only [b, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp [hd_pos.ne']
      have h11 : d ^ 2 - a 0 ^ 2 - a 2 ^ 2 = 0 := by nlinarith [ha, hd_sq]
      linear_combination a 1 * h11

/-- Given three pairwise orthogonal vectors `v : Fin 3 → Fin 3 → ℝ`, there exists an orthogonal
matrix `P` (`Pᵀ * P = 1`, `P.det = 1`) and scalars `λ : Fin 3 → ℝ` such that
`v j = λ j • (column j of P)` for every `j`. -/
private theorem exists_so3_align_orth_cols (v : Fin 3 → Fin 3 → ℝ)
    (horth : ∀ i j, i ≠ j → v i ⬝ᵥ v j = 0) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (lam : Fin 3 → ℝ),
      Pᵀ * P = 1 ∧ P.det = 1 ∧ ∀ i j, v j i = P i j * lam j := by
  -- Helper: from any orthonormal triple (p0, p1, p2) with v j = s j • p j, flip one column if
  -- det = -1 so that det = 1
  have mkSO3 : ∀ (p : Fin 3 → Fin 3 → ℝ) (s : Fin 3 → ℝ),
      (∀ i j, p i ⬝ᵥ p j = if i = j then 1 else 0) →
      (∀ i j, v j i = p j i * s j) →
      ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (lam : Fin 3 → ℝ),
        Pᵀ * P = 1 ∧ P.det = 1 ∧ ∀ i j, v j i = P i j * lam j := by
    intro p s hp hvs
    let P₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => p j i
    have hP₀ : P₀ᵀ * P₀ = 1 := by
      ext i j
      have h := hp i j
      simpa [P₀, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply] using h
    have hdet_sq : P₀.det ^ 2 = 1 := by
      have h1 : (P₀ᵀ * P₀).det = 1 := by rw [hP₀, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_transpose] at h1
      linarith [sq P₀.det]
    have hdet_pm : P₀.det = 1 ∨ P₀.det = -1 := by
      have : (P₀.det - 1) * (P₀.det + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> [left; right] <;> linarith
    rcases hdet_pm with hpos | hneg
    · exact ⟨P₀, s, hP₀, hpos, hvs⟩
    · let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
      have hS_orth : Sᵀ * S = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [S, Matrix.mul_apply, Fin.sum_univ_three]
      have hS_det : S.det = -1 := by rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
      refine ⟨P₀ * S, fun j => if j = 0 then -s 0 else s j, ?_, ?_, ?_⟩
      · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P₀ᵀ P₀, hP₀,
          Matrix.one_mul, hS_orth]
      · rw [Matrix.det_mul, hneg, hS_det]; norm_num
      · intro i j
        rw [hvs i j]
        fin_cases j <;> simp [P₀, S, Matrix.mul_apply, Fin.sum_univ_three]
  -- Helper: given a permutation e : Fin 3 ≃ Fin 3, normalize the nonzero vectors among v
  let normV : Fin 3 → ℝ := fun j => Real.sqrt (v j ⬝ᵥ v j)
  have hnorm_nonneg : ∀ j, 0 ≤ v j ⬝ᵥ v j := fun j => by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (v j 0), sq_nonneg (v j 1), sq_nonneg (v j 2)]
  have hnorm_sq : ∀ j, normV j ^ 2 = v j ⬝ᵥ v j := fun j => Real.sq_sqrt (hnorm_nonneg j)
  have hv_zero_of_norm : ∀ j, normV j = 0 → ∀ i, v j i = 0 := fun j hj => by
    have h0 : v j ⬝ᵥ v j = 0 := by rw [← hnorm_sq j, hj]; norm_num
    simp only [dotProduct, Fin.sum_univ_three] at h0
    intro i
    fin_cases i
    · change v j 0 = 0; nlinarith [sq_nonneg (v j 0), sq_nonneg (v j 1), sq_nonneg (v j 2)]
    · change v j 1 = 0; nlinarith [sq_nonneg (v j 0), sq_nonneg (v j 1), sq_nonneg (v j 2)]
    · change v j 2 = 0; nlinarith [sq_nonneg (v j 0), sq_nonneg (v j 1), sq_nonneg (v j 2)]
  let unitV : Fin 3 → Fin 3 → ℝ := fun j i => (normV j)⁻¹ * v j i
  have hunit_dot : ∀ j, normV j ≠ 0 → unitV j ⬝ᵥ unitV j = 1 := fun j hj => by
    have h := hnorm_sq j
    simp only [unitV, dotProduct, Fin.sum_univ_three] at h ⊢
    field_simp [hj]; linarith
  have hunit_orth : ∀ i j, i ≠ j → unitV i ⬝ᵥ unitV j = 0 := fun i j hij => by
    have h := horth i j hij
    simp only [unitV, dotProduct, Fin.sum_univ_three] at h ⊢
    calc (normV i)⁻¹ * v i 0 * ((normV j)⁻¹ * v j 0) +
          (normV i)⁻¹ * v i 1 * ((normV j)⁻¹ * v j 1) +
          (normV i)⁻¹ * v i 2 * ((normV j)⁻¹ * v j 2)
        = (normV i)⁻¹ * (normV j)⁻¹ * (v i 0 * v j 0 + v i 1 * v j 1 + v i 2 * v j 2) := by ring
      _ = 0 := by rw [h, mul_zero]
  have hunit_mul : ∀ j, normV j ≠ 0 → ∀ i, v j i = unitV j i * normV j := fun j hj i => by
    simp only [unitV]; field_simp [hj]
  -- Complete from 2 unit vectors (indices a, b, missing c)
  have complete2 : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
      normV a ≠ 0 → normV b ≠ 0 → normV c = 0 →
      ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (lam : Fin 3 → ℝ),
        Pᵀ * P = 1 ∧ P.det = 1 ∧ ∀ i j, v j i = P i j * lam j := by
    intro a b c hab hac hbc ha hb hc
    let pc : Fin 3 → ℝ := cross3 (unitV a) (unitV b)
    let p : Fin 3 → Fin 3 → ℝ := fun j => if j = c then pc else unitV j
    have hpa : unitV a ⬝ᵥ unitV a = 1 := hunit_dot a ha
    have hpb : unitV b ⬝ᵥ unitV b = 1 := hunit_dot b hb
    have hpab : unitV a ⬝ᵥ unitV b = 0 := hunit_orth a b hab
    have hpc : pc ⬝ᵥ pc = 1 := cross3_norm_sq hpa hpb hpab
    have hpca : pc ⬝ᵥ unitV a = 0 := cross3_orth_left _ _
    have hpcb : pc ⬝ᵥ unitV b = 0 := cross3_orth_right _ _
    refine mkSO3 p normV (fun i j => ?_) (fun i j => ?_)
    · have hj_cases : ∀ k : Fin 3, k = a ∨ k = b ∨ k = c := fun k => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases k <;> omega
      rcases hj_cases i with rfl | rfl | rfl <;> rcases hj_cases j with rfl | rfl | rfl
      · simp [p, hac, hpa]
      · simp [p, hac, hbc, hab, hpab]
      · simp only [p, ite_eq_right hac, ite_eq_left rfl]; rw [dotProduct_comm]; exact hpca
      · simp only [p, ite_eq_right hbc, ite_eq_right hac, ite_eq_right (Ne.symm hab)]
        rw [dotProduct_comm]; exact hpab
      · simp [p, hbc, hpb]
      · simp only [p, ite_eq_right hbc, ite_eq_left rfl]; rw [dotProduct_comm]; exact hpcb
      · simp [p, hac, Ne.symm hac, hpca]
      · simp [p, hbc, Ne.symm hbc, hpcb]
      · simp [p, hpc]
    · by_cases hjc : j = c
      · subst hjc; simp [hv_zero_of_norm j hc i, hc]
      · have hjne : normV j ≠ 0 := by
          have : j = a ∨ j = b := by
            fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> omega
          rcases this with rfl | rfl <;> assumption
        simp [p, hjc, hunit_mul j hjne i]
  -- Complete from 1 unit vector (index a, missing b, c)
  have complete1 : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
      normV a ≠ 0 → normV b = 0 → normV c = 0 →
      ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (lam : Fin 3 → ℝ),
        Pᵀ * P = 1 ∧ P.det = 1 ∧ ∀ i j, v j i = P i j * lam j := by
    intro a b c hab hac hbc ha hb hc
    have hpa : unitV a ⬝ᵥ unitV a = 1 := hunit_dot a ha
    obtain ⟨pb, hpb, hpab⟩ := exists_orth_unit_fin3 hpa
    let pc : Fin 3 → ℝ := cross3 (unitV a) pb
    have hpc : pc ⬝ᵥ pc = 1 := cross3_norm_sq hpa hpb hpab
    have hpca : pc ⬝ᵥ unitV a = 0 := cross3_orth_left _ _
    have hpcb : pc ⬝ᵥ pb = 0 := cross3_orth_right _ _
    let p : Fin 3 → Fin 3 → ℝ := fun j => if j = a then unitV a else if j = b then pb else pc
    refine mkSO3 p normV (fun i j => ?_) (fun i j => ?_)
    · have hj_cases : ∀ k : Fin 3, k = a ∨ k = b ∨ k = c := fun k => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases k <;> omega
      rcases hj_cases i with rfl | rfl | rfl <;> rcases hj_cases j with rfl | rfl | rfl
      · simp [p, hpa]
      · simp [p, hab, Ne.symm hab, hpab]
      · simp only [p, ite_eq_left rfl, ite_eq_right (Ne.symm hac), ite_eq_right (Ne.symm hbc),
          ite_eq_right hac]
        rw [dotProduct_comm]; exact hpca
      · simp only [p, ite_eq_right (Ne.symm hab), ite_eq_left rfl]
        rw [dotProduct_comm]; exact hpab
      · simp [p, Ne.symm hab, hpb]
      · simp only [p, ite_eq_right (Ne.symm hab), ite_eq_right (Ne.symm hac),
          ite_eq_right (Ne.symm hbc), ite_eq_right hbc]
        rw [dotProduct_comm]; exact hpcb
      · simp [p, Ne.symm hac, Ne.symm hbc, hpca]
      · simp [p, Ne.symm hac, Ne.symm hbc, Ne.symm hab, hpcb]
      · simp [p, Ne.symm hac, Ne.symm hbc, hpc]
    · by_cases hja : j = a
      · subst hja; simp [p, hunit_mul j ha i]
      · have hj0 : normV j = 0 := by
          have : j = b ∨ j = c := by
            fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> omega
          rcases this with rfl | rfl <;> assumption
        simp [hv_zero_of_norm j hj0 i, hj0]
  -- Case split on the 8 patterns of normV j = 0
  by_cases h0 : normV 0 = 0 <;> by_cases h1 : normV 1 = 0 <;> by_cases h2 : normV 2 = 0
  · refine ⟨1, 0, by simp, Matrix.det_one, fun i j => ?_⟩
    fin_cases j
    · simp [hv_zero_of_norm 0 h0 i]
    · simp [hv_zero_of_norm 1 h1 i]
    · simp [hv_zero_of_norm 2 h2 i]
  · exact complete1 2 0 1 (by decide) (by decide) (by decide) h2 h0 h1
  · exact complete1 1 0 2 (by decide) (by decide) (by decide) h1 h0 h2
  · exact complete2 1 2 0 (by decide) (by decide) (by decide) h1 h2 h0
  · exact complete1 0 1 2 (by decide) (by decide) (by decide) h0 h1 h2
  · exact complete2 0 2 1 (by decide) (by decide) (by decide) h0 h2 h1
  · exact complete2 0 1 2 (by decide) (by decide) (by decide) h0 h1 h2
  · refine mkSO3 unitV normV (fun i j => ?_) (fun i j => ?_)
    · by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl]; fin_cases i <;> exact hunit_dot _ (by assumption)
      · rw [ite_eq_right hij]; exact hunit_orth i j hij
    · fin_cases j <;> exact hunit_mul _ (by assumption) i

/-- **Proper orthogonal SVD on `ℝ³`**: for every `T : Matrix (Fin 3) (Fin 3) ℝ`, there exist
`P, Q ∈ SO(3)` and `lam : Fin 3 → ℝ` such that `Pᵀ * T * Q = Matrix.diagonal lam`. -/
theorem exists_so3_svd (T : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ (P Q : Matrix (Fin 3) (Fin 3) ℝ) (lam : Fin 3 → ℝ),
      Pᵀ * P = 1 ∧ P.det = 1 ∧ Qᵀ * Q = 1 ∧ Q.det = 1 ∧
      Pᵀ * T * Q = Matrix.diagonal lam := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := Tᵀ * T
  have hSH : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  set Q₀ : Matrix (Fin 3) (Fin 3) ℝ := (hSH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hQ₀_mem := hSH.eigenvectorUnitary.property
  have hQ₀_orth : Q₀ᵀ * Q₀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.star_mul_self_of_mem hQ₀_mem
  have hQ₀_diag : Q₀ᵀ * S * Q₀ = Matrix.diagonal hSH.eigenvalues := by
    have hsp : S = Q₀ * Matrix.diagonal hSH.eigenvalues * Q₀ᵀ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Q₀] using hSH.spectral_theorem
    calc Q₀ᵀ * S * Q₀
        = (Q₀ᵀ * Q₀) * Matrix.diagonal hSH.eigenvalues * (Q₀ᵀ * Q₀) := by
          conv_lhs => rw [hsp]
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hSH.eigenvalues := by rw [hQ₀_orth, Matrix.one_mul, Matrix.mul_one]
  -- Ensure det Q = 1 (flipping sign of column 0 preserves diagonalization of S)
  obtain ⟨Q, hQ_orth, hQ_det, hQ_diag⟩ :
      ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
        Qᵀ * Q = 1 ∧ Q.det = 1 ∧ Qᵀ * S * Q = Matrix.diagonal hSH.eigenvalues := by
    have hdet_sq : Q₀.det ^ 2 = 1 := by
      have h1 : (Q₀ᵀ * Q₀).det = 1 := by rw [hQ₀_orth, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_transpose] at h1
      linarith [sq Q₀.det]
    have hdet_pm : Q₀.det = 1 ∨ Q₀.det = -1 := by
      have : (Q₀.det - 1) * (Q₀.det + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> [left; right] <;> linarith
    rcases hdet_pm with hpos | hneg
    · exact ⟨Q₀, hQ₀_orth, hpos, hQ₀_diag⟩
    · let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
      have hDT : Dᵀ = D := Matrix.diagonal_transpose _
      have hDD : D * D = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_three]
      have hD_det : D.det = -1 := by rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
      refine ⟨Q₀ * D, ?_, ?_, ?_⟩
      · rw [Matrix.transpose_mul, hDT, Matrix.mul_assoc, ← Matrix.mul_assoc Q₀ᵀ Q₀, hQ₀_orth,
          Matrix.one_mul, hDD]
      · rw [Matrix.det_mul, hneg, hD_det]; norm_num
      · calc (Q₀ * D)ᵀ * S * (Q₀ * D)
            = D * (Q₀ᵀ * S * Q₀) * D := by
              rw [Matrix.transpose_mul, hDT]; simp only [Matrix.mul_assoc]
          _ = D * Matrix.diagonal hSH.eigenvalues * D := by rw [hQ₀_diag]
          _ = Matrix.diagonal hSH.eigenvalues := by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [D, Matrix.mul_apply, Matrix.diagonal_apply]
  -- Columns of T * Q are pairwise orthogonal
  let v : Fin 3 → Fin 3 → ℝ := fun j i => (T * Q) i j
  have hv_orth : ∀ i j, i ≠ j → v i ⬝ᵥ v j = 0 := fun i j hij => by
    have hgram : (T * Q)ᵀ * (T * Q) = Matrix.diagonal hSH.eigenvalues := by
      calc (T * Q)ᵀ * (T * Q) = Qᵀ * (Tᵀ * T) * Q := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Qᵀ * S * Q := rfl
        _ = Matrix.diagonal hSH.eigenvalues := hQ_diag
    have hij' := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hgram
    rw [Matrix.mul_apply, Matrix.diagonal_apply, ite_eq_right hij] at hij'
    simpa only [v, Matrix.transpose_apply, dotProduct] using hij'
  obtain ⟨P, lam, hP_orth, hP_det, hP_cols⟩ := exists_so3_align_orth_cols v hv_orth
  refine ⟨P, Q, lam, hP_orth, hP_det, hQ_orth, hQ_det, ?_⟩
  have hTQ : T * Q = P * Matrix.diagonal lam := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact hP_cols i j
  rw [Matrix.mul_assoc, hTQ, ← Matrix.mul_assoc, hP_orth, Matrix.one_mul]

end RealSVD3

/-! ### King–Ruskai normal form for every unital CPTP qubit channel -/

section KingRuskai

/-- If the Choi matrix `(id ⊗ P)(|Φ⁺⟩⟨Φ⁺|)` of `P = pauliChannel w0 wX wY wZ` is positive
semidefinite, then all four Pauli weights `w0, wX, wY, wZ` are nonnegative. -/
private theorem pauliChannel_weights_nonneg_of_choi {w0 wX wY wZ : ℝ}
    (hchoi : (idTensorMap (pauliChannel w0 wX wY wZ) eprMat).PosSemidef) :
    0 ≤ w0 ∧ 0 ≤ wX ∧ 0 ≤ wY ∧ 0 ≤ wZ := by
  have hbell : ∀ ψ : Fin 2 × Fin 2 → ℂ,
      0 ≤ (star ψ ⬝ᵥ (idTensorMap (pauliChannel w0 wX wY wZ) eprMat *ᵥ ψ)).re := fun ψ =>
    (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.1 hchoi).2 ψ)).1
  set C := idTensorMap (pauliChannel w0 wX wY wZ) eprMat
  have hsq2 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (2 : ℝ)⁻¹ := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  have hC_ent : ∀ a b c d : Fin 2,
      C (a, b) (c, d) =
        ((2 : ℂ)⁻¹) * (if a = c then (if b = a ∧ d = a then (w0 : ℂ) + wZ
            else if b ≠ a ∧ d ≠ a then (wX : ℂ) + wY else 0)
          else (if b = a ∧ d = c then (w0 : ℂ) - wZ
            else if b ≠ a ∧ d ≠ c then (wX : ℂ) - wY else 0)) := by
    intro a b c d
    rw [show C = idTensorMap (pauliChannel w0 wX wY wZ) eprMat from rfl,
      idTensorMap_apply, pauliChannel_apply, pX_herm.eq, pY_herm.eq, pZ_herm.eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_two, bipartiteBlock_apply, eprMat, Matrix.vecMulVec_apply]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      apply Complex.ext <;>
      simp [pX_eq, pY_eq, pZ_eq, eprVec, hsq2] <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hbell (fun p => if p.1 = p.2 then 1 else 0)
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
      ↓reduceIte, hC_ent] at h
    norm_num at h; linarith
  · have h := hbell (fun p => if p.1 ≠ p.2 then 1 else 0)
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
      ↓reduceIte, hC_ent] at h
    norm_num at h; linarith
  · have h := hbell (fun p => if p.1 = 0 ∧ p.2 = 1 then 1
      else if p.1 = 1 ∧ p.2 = 0 then -1 else 0)
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
      ↓reduceIte, hC_ent] at h
    norm_num at h; linarith
  · have h := hbell (fun p => if p.1 = 0 ∧ p.2 = 0 then 1
      else if p.1 = 1 ∧ p.2 = 1 then -1 else 0)
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
      ↓reduceIte, hC_ent] at h
    norm_num at h; linarith

/-- **King–Ruskai normal form** (King–Ruskai, quant-ph/9911079; used in Section 6.1 of
`docs/new-results/bgh-dephasing.tex`): every unital CPTP qubit channel `N` factors as
`N = Ad_U ∘ P ∘ Ad_V` for `2 × 2` unitaries `U, V` and a Pauli channel `P`
with nonnegative weights summing to `1`. -/
theorem kingRuskai_normalForm
    {N : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hN : IsKrausCPTP N) (hN1 : N 1 = 1) :
    ∃ (U V : Matrix (Fin 2) (Fin 2) ℂ) (w0 wX wY wZ : ℝ),
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      0 ≤ w0 ∧ 0 ≤ wX ∧ 0 ≤ wY ∧ 0 ≤ wZ ∧ w0 + wX + wY + wZ = 1 ∧
      N = singleKrausMap U ∘ₗ pauliChannel w0 wX wY wZ ∘ₗ singleKrausMap V := by
  -- Real 3×3 Bloch matrix T i j = (1/2) Re tr(σ_i N(σ_j))
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => ((2 : ℂ)⁻¹ * (pauliVec i * N (pauliVec j)).trace).re
  have hN_pauli : ∀ j : Fin 3, N (pauliVec j) = ∑ i : Fin 3, (T i j : ℂ) • pauliVec i := by
    intro j
    have htr0 : (N (pauliVec j)).trace = 0 := by rw [hN.trace_map, trace_pauliVec]
    have hH : (N (pauliVec j)).IsHermitian := by
      rw [Matrix.IsHermitian, ← map_conjTranspose_of_isKrausCP hN.isKrausCP, (pauliVec_herm j).eq]
    have him : ∀ i : Fin 3, ((2 : ℂ)⁻¹ * (pauliVec i * N (pauliVec j)).trace).im = 0 := by
      intro i
      have hconj : (starRingEnd ℂ) (pauliVec i * N (pauliVec j)).trace =
          (pauliVec i * N (pauliVec j)).trace := by
        change star (pauliVec i * N (pauliVec j)).trace = _
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq, (pauliVec_herm i).eq,
          Matrix.trace_mul_comm]
      have him0 : (pauliVec i * N (pauliVec j)).trace.im = 0 :=
        Complex.conj_eq_iff_im.1 hconj
      simp [Complex.mul_im, him0]
    have hdec := matrix_fin2_pauli_decomp (N (pauliVec j))
    rw [htr0, mul_zero, zero_smul, zero_add] at hdec
    rw [hdec]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact Complex.ext rfl (by simp [him i])
  obtain ⟨P, Q, lam, hP_orth, hP_det, hQ_orth, hQ_det, hSVD⟩ := exists_so3_svd T
  obtain ⟨U, hU_unit, hU_adj⟩ := exists_unitary_adjoint_eq_so3 hP_orth hP_det
  obtain ⟨V₀, hV₀_unit, hV₀_adj⟩ := exists_unitary_adjoint_eq_so3 hQ_orth hQ_det
  have hU_unit' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_unit
  have hV₀_unit' : V₀ * V₀ᴴ = 1 := mul_eq_one_comm.mp hV₀_unit
  let V : Matrix (Fin 2) (Fin 2) ℂ := V₀ᴴ
  have hV_unit : Vᴴ * V = 1 := by
    simpa only [V, Matrix.conjTranspose_conjTranspose] using hV₀_unit'
  have hUH_unit : (Uᴴ)ᴴ * Uᴴ = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hU_unit'
  -- Diagonalized channel M = Ad_{Uᴴ} ∘ N ∘ Ad_{V₀}
  let M : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    singleKrausMap Uᴴ ∘ₗ N ∘ₗ singleKrausMap V₀
  have hM_cptp : IsKrausCPTP M :=
    isKrausCPTP_comp (isKrausCPTP_comp (singleKrausMap_isKrausCPTP V₀ hV₀_unit) hN)
      (singleKrausMap_isKrausCPTP Uᴴ hUH_unit)
  have hM_one : M 1 = 1 := by
    simp only [M, LinearMap.comp_apply, singleKrausMap_apply, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_one, hV₀_unit', hN1, hU_unit]
  have hU_inv_adj : ∀ k : Fin 3, Uᴴ * pauliVec k * U = ∑ i : Fin 3, (P k i : ℂ) • pauliVec i := by
    intro k
    have h : U * (∑ i : Fin 3, (P k i : ℂ) • pauliVec i) * Uᴴ = pauliVec k := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      have hterm : ∀ i : Fin 3, U * ((P k i : ℂ) • pauliVec i) * Uᴴ =
          ∑ r : Fin 3, ((P r i * P k i : ℝ) : ℂ) • pauliVec r := fun i => by
        rw [Matrix.mul_smul, Matrix.smul_mul, hU_adj i, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [smul_smul, Complex.ofReal_mul, mul_comm]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hPP : P * Pᵀ = 1 := mul_eq_one_comm.mp hP_orth
      have hcol : ∀ r : Fin 3, ∑ i : Fin 3, ((P r i * P k i : ℝ) : ℂ) • pauliVec r =
          (if r = k then (1 : ℂ) else 0) • pauliVec r := fun r => by
        rw [← Finset.sum_smul]
        congr 1
        have hrk := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M r k) hPP
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hrk
        rw [← Complex.ofReal_sum, hrk]
        split_ifs <;> simp
      simp_rw [hcol]
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk; simp [hrk]
      · simp
    calc Uᴴ * pauliVec k * U
        = Uᴴ * (U * (∑ i : Fin 3, (P k i : ℂ) • pauliVec i) * Uᴴ) * U := by rw [h]
      _ = (Uᴴ * U) * (∑ i : Fin 3, (P k i : ℂ) • pauliVec i) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin 3, (P k i : ℂ) • pauliVec i := by rw [hU_unit, Matrix.one_mul, Matrix.mul_one]
  have hM_pauli : ∀ j : Fin 3, M (pauliVec j) = (lam j : ℂ) • pauliVec j := by
    intro j
    simp only [M, LinearMap.comp_apply, singleKrausMap_apply, Matrix.conjTranspose_conjTranspose]
    rw [hV₀_adj j, map_sum, Matrix.mul_sum, Matrix.sum_mul]
    have hstep1 : ∑ k : Fin 3, Uᴴ * N ((Q k j : ℂ) • pauliVec k) * U =
        ∑ k : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3,
          ((P r i * T r k * Q k j : ℝ) : ℂ) • pauliVec i := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hN_pauli k, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [smul_smul, Matrix.mul_smul, Matrix.smul_mul, hU_inv_adj r, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [smul_smul, Complex.ofReal_mul, Complex.ofReal_mul]; congr 1; ring
    rw [hstep1]
    have hsum : ∑ k : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3,
          ((P r i * T r k * Q k j : ℝ) : ℂ) • pauliVec i =
        ∑ i : Fin 3, ((Pᵀ * T * Q) i j : ℂ) • pauliVec i := by
      calc ∑ k : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3,
              ((P r i * T r k * Q k j : ℝ) : ℂ) • pauliVec i
          = ∑ k : Fin 3, ∑ i : Fin 3, ∑ r : Fin 3,
              ((P r i * T r k * Q k j : ℝ) : ℂ) • pauliVec i :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ i : Fin 3, ∑ k : Fin 3, ∑ r : Fin 3,
              ((P r i * T r k * Q k j : ℝ) : ℂ) • pauliVec i := Finset.sum_comm
        _ = ∑ i : Fin 3, ((Pᵀ * T * Q) i j : ℂ) • pauliVec i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [← Finset.sum_smul]
            congr 1
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
              Complex.ofReal_sum]
    rw [hsum, hSVD]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · simp
  -- Identify M with pauliChannel w0 wX wY wZ
  let w0 : ℝ := (1 + lam 0 + lam 1 + lam 2) / 4
  let wX : ℝ := (1 + lam 0 - lam 1 - lam 2) / 4
  let wY : ℝ := (1 - lam 0 + lam 1 - lam 2) / 4
  let wZ : ℝ := (1 - lam 0 - lam 1 + lam 2) / 4
  have hwsum : w0 + wX + wY + wZ = 1 := by simp only [w0, wX, wY, wZ]; ring
  have hM_eq_pauli : M = pauliChannel w0 wX wY wZ := by
    have hP_pauli : ∀ j : Fin 3,
        pauliChannel w0 wX wY wZ (pauliVec j) = (lam j : ℂ) • pauliVec j := by
      intro j
      fin_cases j
      · change pauliChannel w0 wX wY wZ pX = (lam 0 : ℂ) • pX
        rw [pauliChannel_pX]; congr 1
        have h : blochX w0 wX wY wZ = lam 0 := by simp [blochX, w0, wX, wY, wZ]; ring
        exact congrArg Complex.ofReal h
      · change pauliChannel w0 wX wY wZ pY = (lam 1 : ℂ) • pY
        rw [pauliChannel_pY]; congr 1
        have h : blochY w0 wX wY wZ = lam 1 := by simp [blochY, w0, wX, wY, wZ]; ring
        exact congrArg Complex.ofReal h
      · change pauliChannel w0 wX wY wZ pZ = (lam 2 : ℂ) • pZ
        rw [pauliChannel_pZ]; congr 1
        have h : blochZ w0 wX wY wZ = lam 2 := by simp [blochZ, w0, wX, wY, wZ]; ring
        exact congrArg Complex.ofReal h
    apply LinearMap.ext; intro X
    conv_lhs => rw [matrix_fin2_pauli_decomp X]
    conv_rhs => rw [matrix_fin2_pauli_decomp X]
    simp only [map_add, map_smul, map_sum, hM_one, pauliChannel_one w0 wX wY wZ hwsum,
      hM_pauli, hP_pauli]
  -- Nonnegativity of w0, wX, wY, wZ via PosSemidef of Choi state (id ⊗ M)(eprMat)
  have hchoi_psd : (idTensorMap (pauliChannel w0 wX wY wZ) eprMat).PosSemidef := by
    rw [← hM_eq_pauli]
    exact (idTensorMapLM_isKrausCPTP (δ := Fin 2) hM_cptp).map_posSemidef eprMat_posSemidef
  obtain ⟨hw0, hwX, hwY, hwZ⟩ := pauliChannel_weights_nonneg_of_choi hchoi_psd
  -- Recover N = Ad_U ∘ M ∘ Ad_V
  have hN_eq : N = singleKrausMap U ∘ₗ pauliChannel w0 wX wY wZ ∘ₗ singleKrausMap V := by
    rw [← hM_eq_pauli]
    apply LinearMap.ext; intro X
    simp only [M, V, LinearMap.comp_apply, singleKrausMap_apply, Matrix.conjTranspose_conjTranspose]
    have h1 : V₀ * (V₀ᴴ * X * V₀) * V₀ᴴ = X := by
      calc V₀ * (V₀ᴴ * X * V₀) * V₀ᴴ
          = (V₀ * V₀ᴴ) * X * (V₀ * V₀ᴴ) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hV₀_unit', Matrix.one_mul, Matrix.mul_one]
    have h2 : U * (Uᴴ * N X * U) * Uᴴ = N X := by
      calc U * (Uᴴ * N X * U) * Uᴴ
          = (U * Uᴴ) * N X * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = N X := by rw [hU_unit', Matrix.one_mul, Matrix.mul_one]
    rw [h1, h2]
  exact ⟨U, V, w0, wX, wY, wZ, hU_unit, hV_unit, hw0, hwX, hwY, hwZ, hwsum, hN_eq⟩

end KingRuskai

/-! ### Complete classification of ALL unital qubit channels -/

section Classification

/-- Multi-qubit entropy contraction for any single-qubit CPTP channel `N` obeying the single-site
contraction inequality with rate `c` (same chain-rule induction as `entropy_tensorPow_quditDep_ge`,
abstracted over the single-site inequality). -/
theorem entropy_tensorPow_qubit_ge_of_site
    {N : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hN : IsKrausCPTP N) {c : ℝ}
    (hsite : ∀ {β : Type} [Fintype β] [DecidableEq β]
      {τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ}, τ.PosSemidef → τ.trace = 1 →
      stateEntropy τ + c * (Real.log 2 - condEntropy τ) ≤ stateEntropy (tensorMapId N τ))
    {r : ℕ} :
    ∀ (n : ℕ) (ρ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ),
      ρ.PosSemidef → ρ.trace = 1 →
      (1 - c) * stateEntropy ρ + c * (n * Real.log 2 + stateEntropy (partialTraceRight ρ)) ≤
        stateEntropy (idTensorMap (tensorPow 2 N n) ρ) := by
  intro n
  induction n with
  | zero =>
    intro ρ hρ _
    have hEq : idTensorMap (tensorPow 2 N 0) ρ = ρ := by ext ⟨_, _⟩ ⟨_, _⟩; rfl
    have hptr : partialTraceRight ρ = ρ.submatrix (fun i => (i, ⟨0, by norm_num⟩))
        (fun j => (j, ⟨0, by norm_num⟩)) := by
      ext i j
      simp only [partialTraceRight_apply, submatrix_apply]
      rw [Finset.sum_eq_single (⟨0, by norm_num⟩ : Fin (2 ^ 0))]
      · intro k _ hk; exact absurd (Fin.ext (by have := k.isLt; dsimp only; omega)) hk
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    let e0 : Fin r ≃ Fin r × Fin (2 ^ 0) :=
      { toFun := fun i => (i, ⟨0, by norm_num⟩)
        invFun := Prod.fst
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, k⟩ => Prod.ext rfl (Fin.ext (by have := k.isLt; dsimp only; omega)) }
    have hS : stateEntropy (partialTraceRight ρ) = stateEntropy ρ := by
      rw [hptr]; exact stateEntropy_submatrix_equiv e0 hρ.isHermitian
    rw [hEq, hS, Nat.cast_zero, zero_mul, zero_add]
    linarith
  | succ n ih =>
    intro ρ hρ hρ1
    set e := peelEquiv r n
    set σ := ρ.submatrix e e with hσdef
    have hσ : σ.PosSemidef := hρ.submatrix e
    have hσ1 : σ.trace = 1 := by rw [hσdef, Matrix.trace_submatrix_equiv, hρ1]
    have hN0_cptp : IsKrausCPTP (tensorMapIdLM (δ := Fin r × Fin (2 ^ n)) N) :=
      tensorMapIdLM_isKrausCPTP hN
    set τ := tensorMapId N σ with hτdef
    have hτ : τ.PosSemidef := hN0_cptp.map_posSemidef hσ
    have hτ1 : τ.trace = 1 := by
      change (tensorMapIdLM N σ).trace = 1; rw [hN0_cptp.trace_map, hσ1]
    set T := idTensorMapLM (δ := Fin r) (tensorPow 2 N n)
    have hT_cptp : IsKrausCPTP T := idTensorMapLM_isKrausCPTP (isKrausCPTP_tensorPow hN n)
    have hdp := condEntropy_le_idTensorMap_gen hT_cptp hτ hτ1
    have hs := hsite hσ hσ1
    have hptτ : partialTraceLeft τ = partialTraceLeft σ := by
      ext p1 p2
      have h := hN.trace_map (bipartiteSlice σ p1 p2)
      simp only [trace, Matrix.diag] at h
      simpa [bipartiteSlice, partialTraceLeft_apply, hτdef] using h
    have hσB : (partialTraceLeft σ).PosSemidef := hσ.partialTraceLeft
    have hσB1 : (partialTraceLeft σ).trace = 1 := by rw [trace_partialTraceLeft, hσ1]
    have hIH := ih (partialTraceLeft σ) hσB hσB1
    have hptr_peel : partialTraceRight (partialTraceLeft σ) = partialTraceRight ρ := by
      ext r1 r2
      simp only [hσdef, partialTraceRight_apply, partialTraceLeft_apply, submatrix_apply, e,
        peelEquiv, Equiv.coe_fn_mk]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← (regEquiv 2 n).sum_comp]
    rw [hptr_peel] at hIH
    have hpeel_eq : (idTensorMap (tensorPow 2 N (n + 1)) ρ).submatrix e e = idTensorMap T τ := by
      ext ⟨a, r1, u⟩ ⟨b, r2, v⟩
      set B : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ :=
        (bipartiteBlock ρ r1 r2).submatrix (regEquiv 2 n) (regEquiv 2 n)
      have h3 : bipartiteBlock (bipartiteBlock τ a b) r1 r2 =
          bipartiteBlock (tensorMapId N B) a b := by
        ext u' v'
        have hsl : bipartiteSlice σ (r1, u') (r2, v') = bipartiteSlice B u' v' := by ext i j; rfl
        simp only [hτdef, bipartiteBlock_apply, tensorMapId_apply, hsl]
      change (tensorPow 2 N (n + 1) (bipartiteBlock ρ r1 r2))
          (regEquiv 2 n (a, u)) (regEquiv 2 n (b, v)) =
        tensorPow 2 N n (bipartiteBlock (bipartiteBlock τ a b) r1 r2) u v
      rw [tensorPow_succ, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        h3]
      rfl
    have hfinH : (idTensorMap (tensorPow 2 N (n + 1)) ρ).IsHermitian :=
      ((idTensorMapLM_isKrausCPTP (isKrausCPTP_tensorPow hN (n + 1))).map_posSemidef hρ).isHermitian
    have hLHS : stateEntropy (idTensorMap (tensorPow 2 N (n + 1)) ρ) =
        stateEntropy (idTensorMap T τ) := by
      rw [← stateEntropy_submatrix_equiv e hfinH, hpeel_eq]
    have hpt_fin : partialTraceLeft (idTensorMap T τ) =
        idTensorMap (tensorPow 2 N n) (partialTraceLeft σ) := by
      have hsum : partialTraceLeft τ = ∑ k : Fin 2, bipartiteBlock τ k k := by
        ext i j; simp [Matrix.sum_apply, bipartiteBlock_apply, partialTraceLeft_apply]
      have h1 : partialTraceLeft (idTensorMap T τ) = T (partialTraceLeft τ) := by
        rw [hsum, map_sum]; ext i j
        simp [Matrix.sum_apply, partialTraceLeft_apply, idTensorMap_apply]
      rw [h1, hptτ]; rfl
    have hρσ : stateEntropy ρ = stateEntropy σ :=
      (stateEntropy_submatrix_equiv e hρ.isHermitian).symm
    rw [hLHS, hρσ]
    rw [condEntropy, condEntropy, hpt_fin, hptτ] at hdp
    rw [condEntropy] at hs
    push_cast
    linarith

/-- Case 1 (unitary class) of `unitalQubitChannel_classification`. -/
private theorem unitalQubit_case_unitary
    {N : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    {U V : Matrix (Fin 2) (Fin 2) ℂ} {w0 wX wY wZ : ℝ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hw0 : 0 ≤ w0) (hwX : 0 ≤ wX) (hwY : 0 ≤ wY) (hwZ : 0 ≤ wZ)
    (hwsum : w0 + wX + wY + wZ = 1)
    (hN_eq : N = singleKrausMap U ∘ₗ pauliChannel w0 wX wY wZ ∘ₗ singleKrausMap V)
    (h1 : w0 = 1 ∨ wX = 1 ∨ wY = 1 ∨ wZ = 1) :
    ∃ W : Matrix (Fin 2) (Fin 2) ℂ, Wᴴ * W = 1 ∧ N = singleKrausMap W ∧
      ∀ (r n : ℕ) (ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ) (T : ℕ),
        quditStorageState 2 N (fun _ => singleKrausMap (kronPow Wᴴ n)) ρ₀ T = ρ₀ := by
  have hP_unit : ∃ σ : Matrix (Fin 2) (Fin 2) ℂ,
      σᴴ * σ = 1 ∧ pauliChannel w0 wX wY wZ = singleKrausMap σ := by
    rcases h1 with rfl | rfl | rfl | rfl
    · have hX : wX = 0 := by linarith
      have hY : wY = 0 := by linarith
      have hZ : wZ = 0 := by linarith
      refine ⟨1, by simp, LinearMap.ext fun X => ?_⟩
      simp [pauliChannel_apply, hX, hY, hZ, singleKrausMap_apply]
    · have h0 : w0 = 0 := by linarith
      have hY : wY = 0 := by linarith
      have hZ : wZ = 0 := by linarith
      refine ⟨pX, pX_unitary, LinearMap.ext fun X => ?_⟩
      simp [pauliChannel_apply, h0, hY, hZ, singleKrausMap_apply]
    · have h0 : w0 = 0 := by linarith
      have hX : wX = 0 := by linarith
      have hZ : wZ = 0 := by linarith
      refine ⟨pY, pY_unitary, LinearMap.ext fun X => ?_⟩
      simp [pauliChannel_apply, h0, hX, hZ, singleKrausMap_apply]
    · have h0 : w0 = 0 := by linarith
      have hX : wX = 0 := by linarith
      have hY : wY = 0 := by linarith
      refine ⟨pZ, pZ_unitary, LinearMap.ext fun X => ?_⟩
      simp [pauliChannel_apply, h0, hX, hY, singleKrausMap_apply]
  obtain ⟨σ, hσ, hPσ⟩ := hP_unit
  let W : Matrix (Fin 2) (Fin 2) ℂ := U * σ * V
  have hW : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, ← Matrix.mul_assoc σᴴ σ, hσ,
      Matrix.one_mul, hV]
  have hNW : N = singleKrausMap W := by
    rw [hN_eq, hPσ]
    apply LinearMap.ext; intro X
    simp only [LinearMap.comp_apply, singleKrausMap_apply, W, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
  refine ⟨W, hW, hNW, fun r n ρ₀ T => ?_⟩
  have hWW : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have hstep : ∀ ρ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ,
      idTensorMap (tensorPow 2 N n) (idTensorMap (singleKrausMap (kronPow Wᴴ n)) ρ) = ρ := by
    intro ρ
    rw [hNW, tensorPow_singleKrausMap, ← idTensorMap_comp]
    have hcomp :
        singleKrausMap (kronPow W n) ∘ₗ singleKrausMap (kronPow Wᴴ n) = LinearMap.id := by
      apply LinearMap.ext; intro X
      simp only [LinearMap.comp_apply, LinearMap.id_apply, singleKrausMap_apply,
        kronPow_conjTranspose, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
        kronPow_mul, hWW]
      have h1pow : kronPow (1 : Matrix (Fin 2) (Fin 2) ℂ) n = 1 := by
        have := kronPow_unitary (V := (1 : Matrix (Fin 2) (Fin 2) ℂ)) (by simp) n
        rwa [kronPow_conjTranspose, Matrix.conjTranspose_one, kronPow_mul, Matrix.one_mul] at this
      rw [h1pow, Matrix.one_mul, Matrix.mul_assoc, kronPow_mul, hWW, h1pow, Matrix.mul_one]
    rw [hcomp]
    ext ⟨_, _⟩ ⟨_, _⟩; rfl
  induction T with
  | zero => rfl
  | succ T ih => simp only [quditStorageState, ih, hstep]

/-- Case 2 (dephasing class, exactly 2 nonzero Pauli weights) of
`unitalQubitChannel_classification`. -/
private theorem unitalQubit_case_dephasing
    {N : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    {U V : Matrix (Fin 2) (Fin 2) ℂ} {w0 wX wY wZ : ℝ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hw0 : 0 ≤ w0) (hwX : 0 ≤ wX) (hwY : 0 ≤ wY) (hwZ : 0 ≤ wZ)
    (hwsum : w0 + wX + wY + wZ = 1)
    (hN_eq : N = singleKrausMap U ∘ₗ pauliChannel w0 wX wY wZ ∘ₗ singleKrausMap V)
    (h1 : ¬(w0 = 1 ∨ wX = 1 ∨ wY = 1 ∨ wZ = 1))
    (h3 : ¬(|blochX w0 wX wY wZ| < 1 ∧ |blochY w0 wX wY wZ| < 1 ∧ |blochZ w0 wX wY wZ| < 1)) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧
      ∀ (r n : ℕ)
        (Φ : ℕ → (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)),
        (∀ t, IsKrausCPTP (Φ t)) → (∀ t, Φ t 1 = 1) →
        ∀ (ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ),
          ρ₀.PosSemidef → ρ₀.trace = 1 →
        ∀ (T dQ : ℕ)
          (Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ),
          IsKrausCPTP Dec →
          (1 + 2 * w * T) * coherentInfo (idTensorMap Dec (quditStorageState 2 N Φ ρ₀ T)) ≤
            n * Real.log 2 - stateEntropy ρ₀ := by
  have h2pos : IsTwoWeightPauli w0 wX wY wZ := by
    rw [blochContractive_iff_three_pos hw0 hwX hwY hwZ hwsum] at h3
    push Not at h1 h3
    rcases hw0.eq_or_lt with rfl | h0'
    · rcases hwX.eq_or_lt with rfl | hX'
      · have hY' : 0 < wY := lt_of_le_of_ne hwY (fun h => h1.2.2.2 (by linarith))
        have hZ' : 0 < wZ := lt_of_le_of_ne hwZ (fun h => h1.2.2.1 (by linarith))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hY', hZ', rfl, rfl⟩))))
      · rcases hwY.eq_or_lt with rfl | hY'
        · have hZ' : 0 < wZ := lt_of_le_of_ne hwZ (fun h => h1.2.1 (by linarith))
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hX', hZ', rfl, rfl⟩))))
        · have hZ0 : wZ = 0 := by
            rcases hwZ.eq_or_lt with rfl | hZ'
            · rfl
            · linarith [h3.2.2.1 hY' hZ']
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hX', hY', rfl, hZ0⟩)))
    · rcases hwX.eq_or_lt with rfl | hX'
      · rcases hwY.eq_or_lt with rfl | hY'
        · have hZ' : 0 < wZ := lt_of_le_of_ne hwZ (fun h => h1.1 (by linarith))
          exact Or.inl ⟨h0', hZ', rfl, rfl⟩
        · have hZ0 : wZ = 0 := by
            rcases hwZ.eq_or_lt with rfl | hZ'
            · rfl
            · linarith [h3.2.2.2 hZ' hY']
          exact Or.inr (Or.inr (Or.inl ⟨h0', hY', rfl, hZ0⟩))
      · have hY0 : wY = 0 := by
          rcases hwY.eq_or_lt with rfl | hY'
          · rfl
          · linarith [h3.2.1 hX' h0']
        have hZ0 : wZ = 0 := by
          rcases hwZ.eq_or_lt with rfl | hZ'
          · rfl
          · linarith [h3.1 h0' hX']
        exact Or.inr (Or.inl ⟨h0', hX', hY0, hZ0⟩)
  obtain ⟨U₁, V₁, hU₁, hV₁, hP_eq⟩ := exists_unitary_conj_qdeph_of_two_pos hwsum h2pos
  set w := dephasingWeight w0 wX wY wZ
  obtain ⟨hw_pos, hw_le⟩ := dephasingWeight_bounds_of_two hwsum h2pos
  let W : Matrix (Fin 2) (Fin 2) ℂ := U * U₁ * (V₁ * V)
  let V' : Matrix (Fin 2) (Fin 2) ℂ := (V₁ * V)ᴴ
  have hW_unit : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, ← Matrix.mul_assoc U₁ᴴ U₁, hU₁,
      Matrix.one_mul, ← Matrix.mul_assoc V₁ᴴ V₁, hV₁, Matrix.one_mul, hV]
  have hV'_unit : V'ᴴ * V' = 1 := by
    simp only [V', Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ, mul_eq_one_comm.mp hV, Matrix.one_mul,
      mul_eq_one_comm.mp hV₁]
  have hqdeph_split : qdeph (1 - 2 * w) =
      ((2 * w : ℝ) : ℂ) • qDeph 2 + (((1 - 2 * w : ℝ) : ℂ) • LinearMap.id) := by
    apply LinearMap.ext; intro X; ext a b
    simp only [qdeph, qDeph, schur_apply, coef, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      ring
    · simp [hab]
  have hN_split : N = ((2 * w : ℝ) : ℂ) • (singleKrausMap W ∘ₗ dephBasis 2 V') +
      (((1 - 2 * w : ℝ) : ℂ) • singleKrausMap W) := by
    rw [hN_eq, hP_eq, hqdeph_split]
    apply LinearMap.ext; intro X
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_add, map_smul, dephBasis, conjMap_apply, singleKrausMap_apply,
      Matrix.conjTranspose_conjTranspose]
    have hcancel : ∀ Y : Matrix (Fin 2) (Fin 2) ℂ,
        W * (V' * Y * V'ᴴ) * Wᴴ = U * (U₁ * Y * U₁ᴴ) * Uᴴ := fun Y => by
      simp only [W, V', Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V Vᴴ, mul_eq_one_comm.mp hV, Matrix.one_mul,
        ← Matrix.mul_assoc V₁ V₁ᴴ, mul_eq_one_comm.mp hV₁, Matrix.one_mul,
        ← Matrix.mul_assoc V Vᴴ, mul_eq_one_comm.mp hV, Matrix.one_mul,
        ← Matrix.mul_assoc V₁ V₁ᴴ, mul_eq_one_comm.mp hV₁, Matrix.one_mul]
    have harg : V'ᴴ * X * V' = V₁ * (V * X * Vᴴ) * V₁ᴴ := by
      simp only [V', Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
    have hterm2 : U * (U₁ * (V₁ * (V * X * Vᴴ) * V₁ᴴ) * U₁ᴴ) * Uᴴ = W * X * Wᴴ := by
      simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [harg, hcancel, hterm2]
  have hW_unital : singleKrausMap W 1 = 1 := by
    rw [singleKrausMap_apply, Matrix.mul_one, mul_eq_one_comm.mp hW_unit]
  refine ⟨w, hw_pos, hw_le, fun r n Φ hΦ hUnital ρ₀ hρ₀ hρ₀1 T dQ Dec hDec => ?_⟩
  have h := qudit_storage_bound_dephasing hW_unit hV'_unit
    (singleKrausMap_isKrausCPTP W hW_unit) hW_unital (by linarith : (0 : ℝ) ≤ 2 * w)
    (by linarith : 2 * w ≤ 1) hN_split hΦ hUnital hρ₀ hρ₀1 T hDec
  simpa only [Nat.cast_ofNat] using h

/-- Case 3 (depolarizing class, 3 or 4 nonzero Pauli weights) of
`unitalQubitChannel_classification`. -/
private theorem unitalQubit_case_depolarizing
    {N : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hN : IsKrausCPTP N)
    {U V : Matrix (Fin 2) (Fin 2) ℂ} {w0 wX wY wZ : ℝ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hw0 : 0 ≤ w0) (hwX : 0 ≤ wX) (hwY : 0 ≤ wY) (hwZ : 0 ≤ wZ)
    (hwsum : w0 + wX + wY + wZ = 1)
    (hN_eq : N = singleKrausMap U ∘ₗ pauliChannel w0 wX wY wZ ∘ₗ singleKrausMap V)
    (h3 : |blochX w0 wX wY wZ| < 1 ∧ |blochY w0 wX wY wZ| < 1 ∧ |blochZ w0 wX wY wZ| < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (r n : ℕ)
        (Φ : ℕ → (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)),
        (∀ t, IsKrausCPTP (Φ t)) → (∀ t, Φ t 1 = 1) →
        ∀ (ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ),
          ρ₀.PosSemidef → ρ₀.trace = 1 →
        ∀ (T : ℕ),
          (n * Real.log 2 + stateEntropy (partialTraceRight (quditStorageState 2 N Φ ρ₀ T)) -
              stateEntropy (quditStorageState 2 N Φ ρ₀ T) ≤
            (1 - c) ^ T * (n * Real.log 2 + stateEntropy (partialTraceRight ρ₀) -
              stateEntropy ρ₀)) ∧
          (Real.log 2 ≤ stateEntropy (partialTraceRight ρ₀) →
            ∀ (dQ : ℕ)
              (Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ),
              IsKrausCPTP Dec →
              0 < coherentInfo (idTensorMap Dec (quditStorageState 2 N Φ ρ₀ T)) →
              (T : ℝ) < Real.log ((n : ℝ) + 1) / c) := by
  set c := depolClassRate w0 wX wY wZ
  have hc0 : 0 < c := depolClassRate_pos_of_blochContractive hw0 hwX hwY hwZ hwsum h3
  have hc1 : c ≤ 1 := depolClassRate_le_one hw0 hwX hwY hwZ hwsum
  have hP_cptp := isKrausCPTP_pauliChannel hw0 hwX hwY hwZ hwsum
  have hsite : ∀ {β : Type} [Fintype β] [DecidableEq β]
      {τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ}, τ.PosSemidef → τ.trace = 1 →
      stateEntropy τ + c * (Real.log 2 - condEntropy τ) ≤ stateEntropy (tensorMapId N τ) := by
    intro β _ _ τ hτ hτ1
    rw [hN_eq, tensorMapId_comp, tensorMapId_comp]
    set τ₁ := tensorMapId (singleKrausMap V) τ
    have hV_cptp := tensorMapIdLM_isKrausCPTP (δ := β) (singleKrausMap_isKrausCPTP V hV)
    have hτ₁ : τ₁.PosSemidef := hV_cptp.map_posSemidef hτ
    have hτ₁1 : τ₁.trace = 1 := by
      change (tensorMapIdLM (singleKrausMap V) τ).trace = 1; rw [hV_cptp.trace_map, hτ1]
    have hKV : (V ⊗ₖ (1 : Matrix β β ℂ))ᴴ * (V ⊗ₖ (1 : Matrix β β ℂ)) = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hV, Matrix.one_mul, Matrix.one_kronecker_one]
    have hKU : (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ * (U ⊗ₖ (1 : Matrix β β ℂ)) = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hU, Matrix.one_mul, Matrix.one_kronecker_one]
    have hS₁ : stateEntropy τ₁ = stateEntropy τ := by
      rw [show τ₁ = tensorMapId (singleKrausMap V) τ from rfl, tensorMapId_singleKrausMap]
      exact stateEntropy_unitary_conj hKV hτ.isHermitian
    have hpt₁ : partialTraceLeft τ₁ = partialTraceLeft τ := by
      ext b1 b2
      have htr := (singleKrausMap_isKrausCPTP V hV).trace_map (bipartiteSlice τ b1 b2)
      simp only [trace, Matrix.diag] at htr
      simpa [τ₁, bipartiteSlice, partialTraceLeft_apply] using htr
    have hcond₁ : condEntropy τ₁ = condEntropy τ := by
      rw [condEntropy, condEntropy, hS₁, hpt₁]
    have hPτ₁ : (tensorMapId (pauliChannel w0 wX wY wZ) τ₁).IsHermitian :=
      ((tensorMapIdLM_isKrausCPTP hP_cptp).map_posSemidef hτ₁).isHermitian
    have hSU : stateEntropy (tensorMapId (singleKrausMap U)
        (tensorMapId (pauliChannel w0 wX wY wZ) τ₁)) =
        stateEntropy (tensorMapId (pauliChannel w0 wX wY wZ) τ₁) := by
      rw [tensorMapId_singleKrausMap]
      exact stateEntropy_unitary_conj hKU hPτ₁
    rw [hSU, ← hS₁, ← hcond₁]
    exact stateEntropy_pauliChannel_ge_depolClassRate hw0 hwX hwY hwZ hwsum hτ₁ hτ₁1
  refine ⟨c, hc0, hc1, fun r n Φ hΦ hUnital ρ₀ hρ₀ hρ₀1 T => ?_⟩
  have hdecay : ∀ t, n * Real.log 2 +
        stateEntropy (partialTraceRight (quditStorageState 2 N Φ ρ₀ t)) -
        stateEntropy (quditStorageState 2 N Φ ρ₀ t) ≤
      (1 - c) ^ t *
        (n * Real.log 2 + stateEntropy (partialTraceRight ρ₀) - stateEntropy ρ₀) := by
    intro t
    induction t with
    | zero => simp [quditStorageState]
    | succ t ih =>
      obtain ⟨g1, g2⟩ := quditStorageState_state hN hΦ hρ₀ hρ₀1 t
      have hVm := idTensorMapLM_isKrausCPTP (δ := Fin r) (hΦ t)
      have hmid1 : (idTensorMap (Φ t) (quditStorageState 2 N Φ ρ₀ t)).PosSemidef :=
        hVm.map_posSemidef g1
      have hmid2 : (idTensorMap (Φ t) (quditStorageState 2 N Φ ρ₀ t)).trace = 1 := by
        change (idTensorMapLM (Φ t) _).trace = 1; rw [hVm.trace_map, g2]
      have hstep := entropy_tensorPow_qubit_ge_of_site hN hsite n _ hmid1 hmid2
      have hunital := stateEntropy_le_idTensorMap_unital (hΦ t) (hUnital t) g1
      have hptr1 := partialTraceRight_idTensorMap (isKrausCPTP_tensorPow hN n)
        (idTensorMap (Φ t) (quditStorageState 2 N Φ ρ₀ t))
      have hptr2 := partialTraceRight_idTensorMap (hΦ t) (quditStorageState 2 N Φ ρ₀ t)
      change n * Real.log 2 +
          stateEntropy (partialTraceRight (idTensorMap (tensorPow 2 N n)
            (idTensorMap (Φ t) (quditStorageState 2 N Φ ρ₀ t)))) -
          stateEntropy (idTensorMap (tensorPow 2 N n)
            (idTensorMap (Φ t) (quditStorageState 2 N Φ ρ₀ t))) ≤ _
      rw [hptr1, hptr2]
      rw [hptr2] at hstep
      rw [pow_succ']
      have hle := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - c)
      nlinarith
  refine ⟨hdecay T, fun hR dQ Dec hDec hIc => ?_⟩
  obtain ⟨g1, g2⟩ := quditStorageState_state hN hΦ hρ₀ hρ₀1 T
  have hdp := coherentInfo_idTensorMap_le hDec g1 g2
  have hlogT := stateEntropy_le_mul_log_two (Fintype.card_fin _) g1.partialTraceLeft
    (by rw [trace_partialTraceLeft, g2])
  have hS_nonneg0 := stateEntropy_nonneg hρ₀ hρ₀1
  have hS_nonnegT := stateEntropy_nonneg g1 g2
  have hIc_pos : 0 < n * Real.log 2 - stateEntropy (quditStorageState 2 N Φ ρ₀ T) := by
    rw [coherentInfo, coherentInfo] at hdp; rw [coherentInfo] at hIc; linarith
  have hn_pos : 0 < (n : ℝ) * Real.log 2 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdec := hdecay T
  rw [partialTraceRight_quditStorageState hN hΦ ρ₀ T] at hdec
  set S₀ := stateEntropy (partialTraceRight ρ₀)
  have hS₀_pos : 0 < S₀ := lt_of_lt_of_le hlog2_pos hR
  have hlt : S₀ < (1 - c) ^ T * (n * Real.log 2 + S₀) := by
    have h2 : (1 - c) ^ T * (n * Real.log 2 + S₀ - stateEntropy ρ₀) ≤
        (1 - c) ^ T * (n * Real.log 2 + S₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) T)
    linarith
  have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := by
    refine Real.log_pos ?_
    have : (0 : ℝ) < (n : ℝ) := by nlinarith
    linarith
  rcases hc1.eq_or_lt with hceq | hclt
  · have hT0 : T = 0 := by
      by_contra hne
      have hpow0 : (1 - c) ^ T = 0 := by rw [hceq, sub_self, zero_pow hne]
      rw [hpow0, zero_mul] at hlt; linarith
    rw [hT0, Nat.cast_zero, hceq, div_one]; exact hlog_pos
  · have h1c_pos : 0 < 1 - c := sub_pos.2 hclt
    have hexp_le : (1 - c) ^ T ≤ Real.exp (-c * (T : ℝ)) := by
      have h1e : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
      calc (1 - c) ^ T ≤ (Real.exp (-c)) ^ T := pow_le_pow_left₀ h1c_pos.le h1e T
        _ = Real.exp ((T : ℝ) * (-c)) := (Real.exp_natCast_mul T (-c)).symm
        _ = Real.exp (-c * (T : ℝ)) := by ring_nf
    have hlt_exp : S₀ < Real.exp (-c * (T : ℝ)) * (n * Real.log 2 + S₀) :=
      lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hexp_le (by linarith))
    have hmono : (n * Real.log 2 + S₀) / S₀ ≤ (n : ℝ) + 1 := by
      rw [add_div, div_self hS₀_pos.ne']
      have : n * Real.log 2 / S₀ ≤ n * Real.log 2 / Real.log 2 := by gcongr
      rw [mul_div_cancel_right₀ _ hlog2_pos.ne'] at this
      linarith
    have hinv : Real.exp (c * (T : ℝ)) < (n : ℝ) + 1 := by
      have h1e : Real.exp (c * (T : ℝ)) < (n * Real.log 2 + S₀) / S₀ := by
        rw [lt_div_iff₀ hS₀_pos]
        have hmul := mul_lt_mul_of_pos_left hlt_exp (Real.exp_pos (c * (T : ℝ)))
        have hcancel : Real.exp (c * (T : ℝ)) * Real.exp (-c * (T : ℝ)) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc Real.exp (c * (T : ℝ)) * S₀
            < Real.exp (c * (T : ℝ)) * (Real.exp (-c * (T : ℝ)) * (n * Real.log 2 + S₀)) := hmul
          _ = n * Real.log 2 + S₀ := by rw [← mul_assoc, hcancel, one_mul]
      exact lt_of_lt_of_le h1e hmono
    rw [lt_div_iff₀ hc0, mul_comm]
    calc c * (T : ℝ) = Real.log (Real.exp (c * (T : ℝ))) := (Real.log_exp _).symm
      _ < Real.log ((n : ℝ) + 1) := Real.log_lt_log (Real.exp_pos _) hinv

/-- **Complete classification of ALL unital CPTP qubit channels** (Theorem `thm:qubit` of
`docs/new-results/bgh-dephasing.tex`, without assuming the noise is already in Pauli form, and
allowing arbitrary unital CPTP operations `Φ t` between noise layers):

Every unital CPTP qubit channel `N` falls into one of three exhaustive dynamical classes:
1. **Unitary class (1 nonzero Pauli weight)**: `N = Ad_U` for a unitary `U`, and every `n`-qubit
   state is preserved forever by `(Uᴴ)^{⊗ n}`.
2. **Dephasing class (2 nonzero Pauli weights)**: `∃ w ∈ (0, 1/2]` such that
   `(1 + 2 w T) I_c(R ⟩ Q) ≤ n log 2 - S(ρ₀)` for every `n`, unital step channels `Φ t`, initial
   state `ρ₀`, time `T`, and CPTP decoder `Dec` (storage time `O(n / w)`).
3. **Depolarizing class (3 or 4 nonzero Pauli weights)**: `∃ c ∈ (0, 1]` such that the entropy
   deficit contracts exponentially `Δ(ρ_T) ≤ (1 - c)^T Δ(ρ₀)` for all unital step channels `Φ t`,
   and whenever `log 2 ≤ S(R)_{ρ₀}` and `0 < I_c(R ⟩ Q)`, `T < log (n + 1) / c` (storage time
   `O(log n / c)`). -/
theorem unitalQubitChannel_classification
    {N : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hN : IsKrausCPTP N) (hN1 : N 1 = 1) :
    (∃ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 ∧ N = singleKrausMap U ∧
      ∀ (r n : ℕ) (ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ) (T : ℕ),
        quditStorageState 2 N (fun _ => singleKrausMap (kronPow Uᴴ n)) ρ₀ T = ρ₀) ∨
    (∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧
      ∀ (r n : ℕ)
        (Φ : ℕ → (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)),
        (∀ t, IsKrausCPTP (Φ t)) → (∀ t, Φ t 1 = 1) →
        ∀ (ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ),
          ρ₀.PosSemidef → ρ₀.trace = 1 →
        ∀ (T dQ : ℕ)
          (Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ),
          IsKrausCPTP Dec →
          (1 + 2 * w * T) * coherentInfo (idTensorMap Dec (quditStorageState 2 N Φ ρ₀ T)) ≤
            n * Real.log 2 - stateEntropy ρ₀) ∨
    (∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (r n : ℕ)
        (Φ : ℕ → (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)),
        (∀ t, IsKrausCPTP (Φ t)) → (∀ t, Φ t 1 = 1) →
        ∀ (ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ),
          ρ₀.PosSemidef → ρ₀.trace = 1 →
        ∀ (T : ℕ),
          (n * Real.log 2 + stateEntropy (partialTraceRight (quditStorageState 2 N Φ ρ₀ T)) -
              stateEntropy (quditStorageState 2 N Φ ρ₀ T) ≤
            (1 - c) ^ T * (n * Real.log 2 + stateEntropy (partialTraceRight ρ₀) -
              stateEntropy ρ₀)) ∧
          (Real.log 2 ≤ stateEntropy (partialTraceRight ρ₀) →
            ∀ (dQ : ℕ)
              (Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ),
              IsKrausCPTP Dec →
              0 < coherentInfo (idTensorMap Dec (quditStorageState 2 N Φ ρ₀ T)) →
              (T : ℝ) < Real.log ((n : ℝ) + 1) / c)) := by
  obtain ⟨U, V, w0, wX, wY, wZ, hU, hV, hw0, hwX, hwY, hwZ, hwsum, hN_eq⟩ :=
    kingRuskai_normalForm hN hN1
  by_cases h1 : w0 = 1 ∨ wX = 1 ∨ wY = 1 ∨ wZ = 1
  · exact Or.inl (unitalQubit_case_unitary hU hV hw0 hwX hwY hwZ hwsum hN_eq h1)
  · by_cases h3 : |blochX w0 wX wY wZ| < 1 ∧ |blochY w0 wX wY wZ| < 1 ∧ |blochZ w0 wX wY wZ| < 1
    · exact Or.inr (Or.inr (unitalQubit_case_depolarizing hN hU hV hw0 hwX hwY hwZ hwsum hN_eq h3))
    · exact Or.inr (Or.inl (unitalQubit_case_dephasing hU hV hw0 hwX hwY hwZ hwsum hN_eq h1 h3))

end Classification

end UnitalQubitClassification
