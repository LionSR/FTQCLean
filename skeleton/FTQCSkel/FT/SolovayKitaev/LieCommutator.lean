/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SolovayKitaev.SpecialUnitary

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

/-- The discrete Fourier matrix `Φ_{jk} = D^{-1/2} e^{2πi j k / D}` on `n`, `D = card n`, with
`n` numbered by `Fintype.equivFin n`. -/
noncomputable def fourierOn (n : Type*) [Fintype n] : Matrix n n ℂ :=
  Matrix.of fun j k => ((√(Fintype.card n : ℝ) : ℝ) : ℂ)⁻¹ *
    Complex.exp (2 * Real.pi * Complex.I *
      (((Fintype.equivFin n j : ℕ) : ℂ) * ((Fintype.equivFin n k : ℕ) : ℂ)) /
        (Fintype.card n : ℂ))

-- SKEL unit=g15.sk_lie size=S route=entry (j, l) of Φ Φ⋆ is D⁻¹ ∑_{k < D} ω^{(a - b) k},
--   ω = e^{2πi/D}, a = e j, b = e l (Fintype.sum_equiv (Fintype.equivFin n)); geometric sum
--   (geom_sum_eq, or QICLean `sum_pow_val_eq_ite` in Channel/Twirl/WeylTwirl) is D or 0
/-- The discrete Fourier matrix is unitary. -/
theorem fourierOn_mem_unitary [DecidableEq n] : fourierOn n ∈ unitary (Matrix n n ℂ) := by
  sorry

-- SKEL unit=g15.sk_lie size=S route=norm_mul, Complex.norm_exp (real part of the exponent is 0),
--   norm of the real cast
/-- Every entry of the Fourier matrix has modulus `D^{-1/2}`. -/
theorem norm_fourierOn_apply (j k : n) :
    ‖fourierOn n j k‖ = (√(Fintype.card n : ℝ))⁻¹ := by
  sorry

-- SKEL unit=g15.sk_lie size=S route=mul_apply, diagonal; entry = ∑_k |Φ_jk|² v_k
--   = D⁻¹ ∑_k v_k (Complex.mul_conj, norm_fourierOn_apply, Real.sq_sqrt)
/-- **Fourier conjugates have zero diagonal**: if `∑ v_j = 0`, every diagonal entry of
`Φ diag(v) Φ⋆` vanishes. -/
theorem fourierOn_conj_diagonal_apply_self [DecidableEq n] (v : n → ℂ) (hv : ∑ j, v j = 0) (j : n) :
    (fourierOn n * diagonal v * star (fourierOn n)) j j = 0 := by
  sorry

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

theorem levelDiag_isHermitian [DecidableEq n] (t : ℝ) : (levelDiag n t).IsHermitian := by
  rw [levelDiag, IsHermitian, diagonal_conjTranspose]
  congr 1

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

-- SKEL unit=g15.sk_lie size=M route=l2_opNorm_le_frobenius_norm, frobenius_norm_def; each entry
--   has norm ≤ η / t (one_le_abs_levels_sub; the diagonal is 0), so the sum of the D² squares is
--   ≤ D² (η/t)²; mind the two scoped norms (open scoped Matrix.Norms.Frobenius in ...)
/-- `‖G‖ ≤ D η / t` if `t > 0` and all entries of `Z` have norm `≤ η`. -/
theorem norm_commPartner_le [DecidableEq n] {t : ℝ} (ht : 0 < t) {Z : Matrix n n ℂ} {η : ℝ}
    (hZ : ∀ j k, ‖Z j k‖ ≤ η) : ‖commPartner n t Z‖ ≤ Fintype.card n * η / t := by
  sorry

/-- The entries of a matrix are bounded by its `L²` operator norm. -/
theorem norm_apply_le_l2_opNorm [DecidableEq n] (A : Matrix n n ℂ) (j k : n) : ‖A j k‖ ≤ ‖A‖ :=
  Matrix.norm_apply_le_l2_opNorm A j k

-- SKEL unit=g15.sk_lie size=M route=n empty or η ≤ 0: θ = 0 (η ≥ |θ_j|), take F = G = 0.
--   Else t = √η > 0, F = levelDiag n t, G = commPartner n t Z with Z = Φ diag(θ) Φ⋆: Z Hermitian
--   (unitary conjugate of a real diagonal), zero diagonal (fourierOn_conj_diagonal_apply_self),
--   |Z_jk| ≤ ‖Z‖ = ‖diag θ‖ ≤ η (norm_apply_le_l2_opNorm, norm_mul_mul_star_of_unitary,
--   l2_opNorm_diagonal); ‖F‖ ≤ t D, ‖G‖ ≤ D η / t = D t
/-- **A balanced Lie-algebra commutator.** Let `θ` be real with `∑ θ_j = 0` and `|θ_j| ≤ η`.
Then `Z = Φ diag(θ) Φ⋆` is `i [F, G]`, i.e. `F G - G F = -i Z`, for Hermitian traceless `F, G`
with `‖F‖, ‖G‖ ≤ D √η`, `D = card n`. -/
theorem exists_hermitian_commutator_eq [DecidableEq n] (θ : n → ℝ) (hθ : ∑ j, θ j = 0) {η : ℝ}
    (hη : ∀ j, |θ j| ≤ η) :
    ∃ F G : Matrix n n ℂ, F.IsHermitian ∧ G.IsHermitian ∧ F.trace = 0 ∧ G.trace = 0 ∧
      ‖F‖ ≤ Fintype.card n * √η ∧ ‖G‖ ≤ Fintype.card n * √η ∧
      F * G - G * F =
        -Complex.I • (fourierOn n * diagonal (fun j => (θ j : ℂ)) * star (fourierOn n)) := by
  sorry

end Partner

end SolovayKitaev
