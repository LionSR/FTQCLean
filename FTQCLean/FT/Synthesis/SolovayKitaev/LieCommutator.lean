/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.SolovayKitaev.SpecialUnitary

/-!
# A balanced Lie-algebra commutator for traceless real diagonal matrices

The Lie-algebra step of the balanced commutator in `SU(D)` (Gottesman, 2026 draft,
Section 15.1.2, Theorem 15.1; Dawson–Nielsen, *The Solovay–Kitaev algorithm*, Section 4):
a traceless Hermitian matrix of norm `η` is `i [F, G]` with Hermitian traceless `F, G` of norm
`≤ D √η`. We need it only for `Φ diag(θ) Φ⋆`, where `θ` is real with `∑ θ_j = 0` and `Φ` is
the discrete Fourier matrix.

1. **Zero diagonal.** All entries of `Φ` have modulus `D^{-1/2}`, so the diagonal entries of
   `Φ diag(v) Φ⋆` are all equal to `(∑ v_j) / D` (`fourierOn_conj_diagonal_apply_self`).

2. **Inverting `ad`.** With the levels `λ_j = j - (D - 1)/2` (distinct, `∑ λ_j = 0`) and `t > 0`,
   the diagonal matrix `F = t diag(λ)` and the matrix `G_{jk} = -i Z_{jk} / (t (λ_j - λ_k))`
   (zero on the diagonal) satisfy `F G - G F = -i Z` whenever `Z` has zero diagonal
   (`levelDiag_mul_commPartner_sub`); `G` is Hermitian when `Z` is, and
   `‖G‖ ≤ D max_{jk} |Z_{jk}| / t` (`norm_commPartner_le`). With `t = √η` both have norm
   `≤ D √η` (`exists_hermitian_commutator_eq`).

## Main definitions

* `SolovayKitaev.fourierOn n`: the discrete Fourier matrix on a finite type.
* `SolovayKitaev.levels n`, `SolovayKitaev.levelDiag t`: the levels and `t diag(λ)`.
* `SolovayKitaev.commPartner t Z`: the partner `G` with `[t diag(λ), G] = -i Z`.

## Main statements

* `SolovayKitaev.fourierOn_mem_unitary`, `SolovayKitaev.fourierOn_conj_diagonal_apply_self`.
* `SolovayKitaev.levelDiag_mul_commPartner_sub`, `SolovayKitaev.norm_commPartner_le`.
* `SolovayKitaev.exists_hermitian_commutator_eq`: the balanced Lie-algebra commutator.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace SolovayKitaev

/-! ### The discrete Fourier matrix -/

section Fourier

variable {n : Type*} [Fintype n]

/-- A sum over `n` of a function of the number `Fintype.equivFin n k` is the sum over the
numbers `m < card n`. -/
theorem sum_equivFin {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k : n, f (Fintype.equivFin n k) = ∑ m ∈ Finset.range (Fintype.card n), f m := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (Fintype.equivFin n) _ _ fun _ => rfl

/-- The sum of the powers `w ^ m`, `m < D`, of `w = e^{2πi d / D}` for an integer `d` with
`|d| < D`: it is `D` if `d = 0`, and `0` otherwise. -/
theorem sum_range_exp_pow (D : ℕ) {d : ℤ} (hd : |d| < D) :
    ∑ m ∈ Finset.range D, Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / D) ^ m =
      if d = 0 then (D : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  have hD : D ≠ 0 := by
    rintro rfl
    exact h (abs_nonpos_iff.1 (by exact_mod_cast hd.le))
  have hζ := Complex.isPrimitiveRoot_exp D hD
  have hw : Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / D) =
      Complex.exp (2 * Real.pi * Complex.I / D) ^ d := by
    rw [← Complex.exp_intCast_mul]
    congr 1
    ring
  rw [hw]
  set w := Complex.exp (2 * Real.pi * Complex.I / D) ^ d
  have hne : w ≠ 1 := fun h1 =>
    h (Int.eq_zero_of_abs_lt_dvd ((hζ.zpow_eq_one_iff_dvd d).1 h1) hd)
  have hpow : w ^ D = 1 := by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm d, _root_.zpow_mul, zpow_natCast,
      hζ.pow_eq_one, _root_.one_zpow]
  have key := geom_sum_mul w D
  rw [hpow, sub_self] at key
  exact (mul_eq_zero.1 key).resolve_right (sub_ne_zero.2 hne)

/-- The discrete Fourier matrix `Φ_{jk} = D^{-1/2} e^{2πi j k / D}` on `n`, `D = card n`, with
`n` numbered by `Fintype.equivFin n`. -/
noncomputable def fourierOn (n : Type*) [Fintype n] : Matrix n n ℂ :=
  Matrix.of fun j k => ((√(Fintype.card n : ℝ) : ℝ) : ℂ)⁻¹ *
    Complex.exp (2 * Real.pi * Complex.I *
      (((Fintype.equivFin n j : ℕ) : ℂ) * ((Fintype.equivFin n k : ℕ) : ℂ)) /
        (Fintype.card n : ℂ))

/-- Two entries of the Fourier matrix in the same column: `Φ_{jk} conj(Φ_{lk}) = D⁻¹ w ^ m`,
where `w = e^{2πi (a - b) / D}` and `a`, `b`, `m` are the numbers of `j`, `l`, `k`. -/
theorem fourierOn_mul_star_apply (j l k : n) :
    fourierOn n j k * star (fourierOn n l k) = (Fintype.card n : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I *
        ((((Fintype.equivFin n j : ℕ) : ℤ) - ((Fintype.equivFin n l : ℕ) : ℤ) : ℤ) : ℂ) /
          (Fintype.card n : ℂ)) ^ (Fintype.equivFin n k : ℕ) := by
  have hc : ((√(Fintype.card n : ℝ) : ℝ) : ℂ)⁻¹ * ((√(Fintype.card n : ℝ) : ℝ) : ℂ)⁻¹ =
      (Fintype.card n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  rw [← Complex.exp_natCast_mul, ← hc]
  simp only [fourierOn, Matrix.of_apply, star_mul', star_inv₀, Complex.star_def,
    Complex.conj_ofReal, ← Complex.exp_conj]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  push_cast
  ring

/-- The discrete Fourier matrix is unitary. -/
theorem fourierOn_mem_unitary [DecidableEq n] : fourierOn n ∈ unitary (Matrix n n ℂ) := by
  refine Matrix.mem_unitaryGroup_iff.2 ?_
  ext j l
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, fourierOn_mul_star_apply, ← Finset.mul_sum]
  have hj := (Fintype.equivFin n j).isLt
  have hl := (Fintype.equivFin n l).isLt
  rw [sum_equivFin (fun m => Complex.exp _ ^ m), sum_range_exp_pow _ (by rw [abs_lt]; omega)]
  rcases eq_or_ne j l with rfl | hjl
  · have : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨j⟩).ne'
    simp [this]
  · have : (((Fintype.equivFin n j : ℕ) : ℤ) - ((Fintype.equivFin n l : ℕ) : ℤ)) ≠ 0 := by
      intro h
      exact hjl ((Fintype.equivFin n).injective (Fin.ext (by omega)))
    simp [this, hjl]

/-- Every entry of the Fourier matrix has modulus `D^{-1/2}`. -/
theorem norm_fourierOn_apply (j k : n) :
    ‖fourierOn n j k‖ = (√(Fintype.card n : ℝ))⁻¹ := by
  rw [fourierOn, Matrix.of_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have h : 2 * Real.pi * Complex.I *
      (((Fintype.equivFin n j : ℕ) : ℂ) * ((Fintype.equivFin n k : ℕ) : ℂ)) /
        (Fintype.card n : ℂ) = ((2 * Real.pi * (((Fintype.equivFin n j : ℕ) : ℝ) *
          ((Fintype.equivFin n k : ℕ) : ℝ)) / Fintype.card n : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **Fourier conjugates have zero diagonal**: if `∑ v_j = 0`, every diagonal entry of
`Φ diag(v) Φ⋆` vanishes. -/
theorem fourierOn_conj_diagonal_apply_self [DecidableEq n] (v : n → ℂ) (hv : ∑ j, v j = 0) (j : n) :
    (fourierOn n * diagonal v * star (fourierOn n)) j j = 0 := by
  have h k : fourierOn n j k * v k * star (fourierOn n j k) = (Fintype.card n : ℂ)⁻¹ * v k := by
    rw [mul_right_comm, fourierOn_mul_star_apply]
    simp [mul_comm]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply, h, ← Finset.mul_sum, hv, mul_zero]

end Fourier

/-! ### Inverting the adjoint action of a diagonal matrix -/

section Partner

variable {n : Type*} [Fintype n]

/-- The levels `λ_j = j - (D - 1)/2` of `n` (numbered by `Fintype.equivFin n`, `D = card n`). -/
noncomputable def levels (n : Type*) [Fintype n] (j : n) : ℝ :=
  ((Fintype.equivFin n j : ℕ) : ℝ) - ((Fintype.card n : ℝ) - 1) / 2

/-- Twice the sum `∑_{i < m} i`, computed in `ℝ`. -/
theorem sum_range_natCast_mul_two (m : ℕ) :
    (∑ i ∈ Finset.range m, (i : ℝ)) * 2 = m * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring

/-- The levels sum to zero. -/
theorem sum_levels : ∑ j, levels n j = 0 := by
  have h := sum_range_natCast_mul_two (Fintype.card n)
  rw [← Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)),
    ← Fintype.sum_equiv (Fintype.equivFin n) (fun j => ((Fintype.equivFin n j : ℕ) : ℝ))
      _ (fun _ => rfl)] at h
  simp only [levels, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- `|λ_j| ≤ D`. -/
theorem abs_levels_le (j : n) : |levels n j| ≤ Fintype.card n := by
  have h1 : ((Fintype.equivFin n j : ℕ) : ℝ) + 1 ≤ Fintype.card n := by
    exact_mod_cast (Fintype.equivFin n j).isLt
  have h0 : (0 : ℝ) ≤ (Fintype.equivFin n j : ℕ) := Nat.cast_nonneg _
  rw [levels, abs_le]
  constructor <;> linarith

/-- Distinct levels differ by at least `1`. -/
theorem one_le_abs_levels_sub {j k : n} (h : j ≠ k) : 1 ≤ |levels n j - levels n k| := by
  have hne : (Fintype.equivFin n j : ℕ) ≠ (Fintype.equivFin n k : ℕ) :=
    fun h' => h ((Fintype.equivFin n).injective (Fin.ext h'))
  have hsub : levels n j - levels n k =
      (((Fintype.equivFin n j : ℕ) : ℤ) - ((Fintype.equivFin n k : ℕ) : ℤ) : ℤ) := by
    simp only [levels]; push_cast; ring
  rw [hsub]
  have hz : (((Fintype.equivFin n j : ℕ) : ℤ) - ((Fintype.equivFin n k : ℕ) : ℤ)) ≠ 0 := by
    omega
  exact_mod_cast Int.one_le_abs hz

/-- The diagonal matrix `t diag(λ)`. -/
noncomputable def levelDiag (n : Type*) [Fintype n] [DecidableEq n] (t : ℝ) : Matrix n n ℂ :=
  diagonal fun j => ((t * levels n j : ℝ) : ℂ)

/-- `t diag(λ)` is Hermitian. -/
theorem levelDiag_isHermitian [DecidableEq n] (t : ℝ) : (levelDiag n t).IsHermitian := by
  rw [levelDiag, IsHermitian, diagonal_conjTranspose]
  congr 1

/-- `t diag(λ)` is traceless. -/
theorem trace_levelDiag [DecidableEq n] (t : ℝ) : (levelDiag n t).trace = 0 := by
  rw [levelDiag, trace_diagonal, ← Complex.ofReal_sum, ← Finset.mul_sum, sum_levels, mul_zero]
  simp

/-- `‖t diag(λ)‖ ≤ |t| D`. -/
theorem norm_levelDiag_le [DecidableEq n] (t : ℝ) : ‖levelDiag n t‖ ≤ |t| * Fintype.card n := by
  rw [levelDiag, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_levels_le j) (abs_nonneg t)

/-- The partner `G_{jk} = -i Z_{jk} / (t (λ_j - λ_k))`; its diagonal is `0` (division by zero). -/
noncomputable def commPartner (n : Type*) [Fintype n] (t : ℝ) (Z : Matrix n n ℂ) :
    Matrix n n ℂ :=
  Matrix.of fun j k => -Complex.I * Z j k / ((t * (levels n j - levels n k) : ℝ) : ℂ)

/-- The partner is traceless: its diagonal vanishes. -/
theorem trace_commPartner (t : ℝ) (Z : Matrix n n ℂ) : (commPartner n t Z).trace = 0 := by
  simp [Matrix.trace, commPartner]

/-- The partner of a Hermitian matrix is Hermitian. -/
theorem commPartner_isHermitian {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) (t : ℝ) :
    (commPartner n t Z).IsHermitian := by
  ext j k
  have h : t * (levels n k - levels n j) = -(t * (levels n j - levels n k)) := by ring
  simp only [conjTranspose_apply, commPartner, Matrix.of_apply, star_div₀, star_mul',
    hZ.apply, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, h, Complex.ofReal_neg,
    div_neg, neg_neg, neg_mul, neg_div]

/-- **The partner inverts `ad`**: if `t ≠ 0` and `Z` has zero diagonal, then
`t diag(λ) G - G t diag(λ) = -i Z` for `G = commPartner n t Z`. -/
theorem levelDiag_mul_commPartner_sub [DecidableEq n] {t : ℝ} (ht : t ≠ 0) {Z : Matrix n n ℂ}
    (hZ : ∀ j, Z j j = 0) :
    levelDiag n t * commPartner n t Z - commPartner n t Z * levelDiag n t = -Complex.I • Z := by
  ext j k
  simp only [levelDiag, commPartner, Matrix.sub_apply, diagonal_mul, mul_diagonal,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rcases eq_or_ne j k with rfl | hjk
  · simp [hZ]
  · have hd : ((t * (levels n j - levels n k) : ℝ) : ℂ) ≠ 0 := by
      have := one_le_abs_levels_sub (n := n) hjk
      exact_mod_cast mul_ne_zero ht (abs_pos.1 (by linarith))
    field_simp
    push_cast
    ring

/-- `‖G‖ ≤ D η / t` if `t > 0` and all entries of `Z` have norm `≤ η`. -/
theorem norm_commPartner_le [DecidableEq n] {t : ℝ} (ht : 0 < t) {Z : Matrix n n ℂ} {η : ℝ}
    (hZ : ∀ j k, ‖Z j k‖ ≤ η) : ‖commPartner n t Z‖ ≤ Fintype.card n * η / t := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨j₀⟩⟩
  · rw [Subsingleton.elim (commPartner n t Z) 0, norm_zero, Fintype.card_eq_zero]
    simp
  have hr : 0 ≤ η / t := div_nonneg ((norm_nonneg _).trans (hZ j₀ j₀)) ht.le
  refine (Matrix.l2_opNorm_le_sqrt_card_mul_norm _).trans ?_
  rw [Real.sqrt_mul_self (Nat.cast_nonneg _), mul_div_assoc]
  gcongr
  refine (Matrix.norm_le_iff hr).2 fun j k => ?_
  rw [commPartner, Matrix.of_apply, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos ht]
  rcases eq_or_ne j k with rfl | hjk
  · simpa using hr
  · exact div_le_div₀ ((norm_nonneg _).trans (hZ j k)) (hZ j k) ht
      (le_mul_of_one_le_right ht.le (one_le_abs_levels_sub hjk))

/-- The entries of a matrix are bounded by its `L²` operator norm. -/
theorem norm_apply_le_l2_opNorm [DecidableEq n] (A : Matrix n n ℂ) (j k : n) : ‖A j k‖ ≤ ‖A‖ :=
  Matrix.norm_apply_le_l2_opNorm A j k

/-- **A balanced Lie-algebra commutator.** Let `θ` be real with `∑ θ_j = 0` and `|θ_j| ≤ η`.
Then `Z = Φ diag(θ) Φ⋆` is `i [F, G]`, i.e. `F G - G F = -i Z`, for Hermitian traceless `F, G`
with `‖F‖, ‖G‖ ≤ D √η`, `D = card n`. -/
theorem exists_hermitian_commutator_eq [DecidableEq n] (θ : n → ℝ) (hθ : ∑ j, θ j = 0) {η : ℝ}
    (hη : ∀ j, |θ j| ≤ η) :
    ∃ F G : Matrix n n ℂ, F.IsHermitian ∧ G.IsHermitian ∧ F.trace = 0 ∧ G.trace = 0 ∧
      ‖F‖ ≤ Fintype.card n * √η ∧ ‖G‖ ≤ Fintype.card n * √η ∧
      F * G - G * F =
        -Complex.I • (fourierOn n * diagonal (fun j => (θ j : ℂ)) * star (fourierOn n)) := by
  set Z := fourierOn n * diagonal (fun j => (θ j : ℂ)) * star (fourierOn n) with hZdef
  by_cases h0 : ∀ j, θ j = 0
  · have hZ0 : Z = 0 := by
      have : diagonal (fun j => (θ j : ℂ)) = 0 := by
        ext j k
        simp [h0]
      rw [hZdef, this, Matrix.mul_zero, Matrix.zero_mul]
    refine ⟨0, 0, isHermitian_zero, isHermitian_zero, trace_zero _ _, trace_zero _ _, ?_, ?_, ?_⟩
    · rw [norm_zero]
      positivity
    · rw [norm_zero]
      positivity
    · rw [hZ0, smul_zero, Matrix.mul_zero, sub_zero]
  obtain ⟨j₀, hj₀⟩ := not_forall.1 h0
  have hη0 : 0 < η := (abs_pos.2 hj₀).trans_le (hη j₀)
  have ht : 0 < √η := Real.sqrt_pos.2 hη0
  have hZH : Z.IsHermitian := by
    rw [hZdef, star_eq_conjTranspose]
    refine isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal_of_self_adjoint _ ?_)
    ext j
    simp
  have hdiag : ∀ j, Z j j = 0 := fourierOn_conj_diagonal_apply_self _ (by exact_mod_cast hθ)
  have hZle : ∀ j k, ‖Z j k‖ ≤ η := by
    intro j k
    refine (norm_apply_le_l2_opNorm Z j k).trans ?_
    rw [hZdef, norm_mul_mul_star_of_unitary fourierOn_mem_unitary, l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg hη0.le]
    intro j
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hη j
  refine ⟨levelDiag n √η, commPartner n √η Z, levelDiag_isHermitian _,
    commPartner_isHermitian hZH _, trace_levelDiag _, trace_commPartner _ _, ?_, ?_,
    levelDiag_mul_commPartner_sub ht.ne' hdiag⟩
  · calc ‖levelDiag n √η‖ ≤ |√η| * Fintype.card n := norm_levelDiag_le _
      _ = Fintype.card n * √η := by rw [abs_of_pos ht, mul_comm]
  · calc ‖commPartner n √η Z‖ ≤ Fintype.card n * η / √η := norm_commPartner_le ht hZle
      _ = Fintype.card n * √η := by rw [mul_div_assoc, Real.div_sqrt]

end Partner

end SolovayKitaev
