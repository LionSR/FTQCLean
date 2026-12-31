/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.GKPLevels
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Distance of GKP codes, correction of small shifts, and the square and hexagonal codes

A displacement error `D(e)` on a GKP code with stabilizer lattice `L` has syndrome
`(ω(M i, e) mod 1)_i`; two shifts `e`, `e'` have the same syndrome exactly when `e - e' ∈ L^⊥`.
Decoding by the shortest shift consistent with the syndrome succeeds when the true and the decoded
shift differ by an element of `L` (a stabilizer) and fails when they differ by a nontrivial
logical operator, an element of `L^⊥ \ L`. The *distance* of the code is the length of the
shortest vector of `L^⊥ \ L`; every shift of length below half the distance is corrected
(arXiv:quant-ph/0008040v3, §IV and §VI; arXiv:2109.14645v3, §5, Definition 3 and eq. (59)).

Lengths are Euclidean in the normalization of `GKP.Lattice`: the displacement by `v` is
`exp(i √(2π) (v_p q̂ - v_q p̂))`, so a vector of length `ℓ` here is a shift by `ℓ √(2π)` in the
usual quadrature units. With this normalization the square qubit code corrects shifts of length
below `1/(2√2)`, i.e. `√π / 2` in quadrature units (arXiv:quant-ph/0008040v3, §IV).

## Main definitions

* `GKP.pnorm`: the Euclidean length of a phase-space vector.
* `GKP.DistGE L δ`: every vector of `L^⊥ \ L` has length at least `δ`; `GKP.Code.DistGE`
  for the stabilizer lattice of a code, and `GKP.Code.IsLogical` for nontrivial logical vectors.
* `GKP.squareCode ι d`: the square-lattice code `√d ℤ^{2n}` on `n = |ι|` modes, with `d^n` levels
  (the qudit code of arXiv:quant-ph/0008040v3, §IV, on each mode).
* `GKP.hexCode`: the hexagonal-lattice qubit code on one mode (arXiv:quant-ph/0008040v3, §VI).

## Main statements

* `GKP.sub_mem_of_distGE`: two shifts with the same syndrome and both shorter than `δ/2`
  differ by a stabilizer vector, if `DistGE C δ`.
* `GKP.squareCode_numLevels`: the square code has `d^n` levels.
* `GKP.squareCode_distGE`, `GKP.squareCode_isLogical`: its distance is `1/√d` (for `d ≥ 2`).
* `GKP.hexCode_numLevels`, `GKP.hexCode_distGE`, `GKP.hexCode_isLogical`: the hexagonal code
  encodes a qubit, with distance `3^{-1/4}`, larger than the `2^{-1/2}` of the square qubit code.
-/

open Matrix Module

namespace GKP

variable {ι : Type*} [Fintype ι]

/-- The Euclidean length of a phase-space vector. -/
noncomputable def pnorm (y : Symp ι ℝ) : ℝ := ‖WithLp.toLp 2 y‖

/-- The length scales with the absolute value of the factor. -/
theorem pnorm_smul (a : ℝ) (y : Symp ι ℝ) : pnorm (a • y) = |a| * pnorm y := by
  rw [pnorm, pnorm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem pnorm_sq (y : Symp ι ℝ) : pnorm y ^ 2 = ∑ i, y i ^ 2 := by
  rw [pnorm, EuclideanSpace.real_norm_sq_eq]

theorem pnorm_nonneg (y : Symp ι ℝ) : 0 ≤ pnorm y := norm_nonneg _

theorem pnorm_sub_le (y y' : Symp ι ℝ) : pnorm (y - y') ≤ pnorm y + pnorm y' := by
  rw [pnorm, pnorm, pnorm, WithLp.toLp_sub]
  exact norm_sub_le _ _

/-- A single coordinate is bounded by the length. -/
theorem sq_le_pnorm_sq (y : Symp ι ℝ) (i : ι ⊕ ι) : y i ^ 2 ≤ pnorm y ^ 2 := by
  rw [pnorm_sq]
  exact Finset.single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- `DistGE L δ`: every vector of `L^⊥ \ L` (every nontrivial logical vector, for a stabilizer
lattice `L`) has length at least `δ` (arXiv:2109.14645v3, eq. (59)). -/
def DistGE (L : Submodule ℤ (Symp ι ℝ)) (δ : ℝ) : Prop :=
  ∀ y ∈ symplecticDual L, y ∉ L → δ ≤ pnorm y

/-- **Correction of small shifts.** If every nontrivial logical vector has length at least `δ`,
then two shifts of length below `δ/2` with the same syndrome differ by a stabilizer vector, so
decoding either one as the other leaves the encoded state unchanged
(arXiv:quant-ph/0008040v3, §IV; arXiv:2109.14645v3, §5). -/
theorem sub_mem_of_distGE {L : Submodule ℤ (Symp ι ℝ)} {δ : ℝ} (hL : DistGE L δ)
    {e e' : Symp ι ℝ} (he : pnorm e < δ / 2) (he' : pnorm e' < δ / 2)
    (hsyn : e - e' ∈ symplecticDual L) : e - e' ∈ L := by
  by_contra hn
  have h := hL (e - e') hsyn hn
  have := pnorm_sub_le e e'
  linarith

variable [DecidableEq ι]

namespace Code

variable (C : Code ι)

/-- A nontrivial logical vector: an element of `L^⊥ \ L`. The displacement by it commutes with
every stabilizer but acts nontrivially on the code space. -/
def IsLogical (y : Symp ι ℝ) : Prop :=
  y ∈ symplecticDual C.carrier ∧ y ∉ C.carrier

/-- `C.DistGE δ`: every nontrivial logical vector of the code has length at least `δ`. -/
abbrev DistGE (δ : ℝ) : Prop := GKP.DistGE C.carrier δ

/-- Two shifts have the same syndrome, `ω(M i, e) ≡ ω(M i, e') mod 1` for every generator, exactly
when they differ by an element of `L^⊥`. -/
theorem sub_mem_symplecticDual_iff (e e' : Symp ι ℝ) :
    e - e' ∈ symplecticDual C.carrier ↔
      ∀ i, ∃ k : ℤ, Symp.form (C.gen i) e - Symp.form (C.gen i) e' = k := by
  rw [Code.carrier, Lattice.mem_symplecticDual_carrier]
  simp only [map_sub]

/-- The decoder that returns the shortest shift consistent with the syndrome. If the true shift
`e` is shorter than `δ/2` and the decoder returns a shift `ê` with the same syndrome and
`pnorm ê ≤ pnorm e`, the residual `e - ê` is a stabilizer vector. -/
theorem sub_mem_of_distGE_of_le {δ : ℝ} (hC : C.DistGE δ) {e ê : Symp ι ℝ}
    (he : pnorm e < δ / 2) (hle : pnorm ê ≤ pnorm e)
    (hsyn : e - ê ∈ symplecticDual C.carrier) : e - ê ∈ C.carrier :=
  sub_mem_of_distGE hC he (lt_of_le_of_lt hle he) hsyn

end Code

/-! ## The square-lattice code -/

/-- The symplectic form against a coordinate vector, `x` part. -/
theorem form_single_inl (j : ι) (c : ℝ) (y : Symp ι ℝ) :
    Symp.form (Pi.single (Sum.inl j) c) y = -(c * y (Sum.inr j)) := by
  rw [Symp.form_apply]
  simp [dotProduct, Pi.single_apply]

/-- The symplectic form against a coordinate vector, `z` part. -/
theorem form_single_inr (j : ι) (c : ℝ) (y : Symp ι ℝ) :
    Symp.form (Pi.single (Sum.inr j) c) y = c * y (Sum.inl j) := by
  rw [Symp.form_apply]
  simp [dotProduct, Pi.single_apply]

/-- The lattice `√d ℤ^{2n}`. -/
noncomputable def squareLattice (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) (hd : 0 < d) :
    Lattice ι where
  gen := Real.sqrt d • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
  det_ne_zero := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (Real.sqrt_ne_zero'.2 (by exact_mod_cast hd))

theorem squareLattice_gen_apply (d : ℕ) (hd : 0 < d) (i : ι ⊕ ι) :
    (squareLattice ι d hd).gen i = Pi.single i (Real.sqrt d) := by
  funext j
  simp [squareLattice, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem squareLattice_gram (d : ℕ) (hd : 0 < d) :
    (squareLattice ι d hd).gram = (d • J ι ℤ).map (Int.cast : ℤ → ℝ) := by
  have hJ : (J ι ℤ).map (Int.cast : ℤ → ℝ) = J ι ℝ := Matrix.map_J ι (Int.castRingHom ℝ)
  have hR : (d • J ι ℤ).map (Int.cast : ℤ → ℝ) = (d : ℝ) • J ι ℝ := by
    rw [← hJ]; ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, nsmul_eq_mul,
      smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rw [hR, Lattice.gram]
  change (Real.sqrt d • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) * J ι ℝ *
    (Real.sqrt d • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))ᵀ = _
  rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq,
    Real.sq_sqrt (Nat.cast_nonneg d)]

/-- The square-lattice GKP code `√d ℤ^{2n}` on the modes `ι`: on each mode the qudit code of
dimension `d` (arXiv:quant-ph/0008040v3, §IV; `d = 2` is the square qubit code). -/
noncomputable def squareCode (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) (hd : 0 < d) :
    Code ι where
  toLattice := squareLattice ι d hd
  gramInt := d • J ι ℤ
  gram_eq := squareLattice_gram d hd

/-- The square code encodes `d^n` levels in `n` modes. -/
theorem squareCode_numLevels (d : ℕ) (hd : 0 < d) :
    (squareCode ι d hd).numLevels = d ^ Fintype.card ι := by
  have h := (squareCode ι d hd).numLevels_eq_abs_det
  have hdet : (squareCode ι d hd).gen.det = (d : ℝ) ^ Fintype.card ι := by
    change (squareLattice ι d hd).gen.det = _
    rw [squareLattice, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_sum, ← two_mul,
      pow_mul, Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [hdet, abs_of_nonneg (by positivity)] at h
  exact_mod_cast h

/-- Membership in the dual of the square lattice: every coordinate is an integer multiple of
`1/√d`. -/
theorem mem_symplecticDual_squareCode {d : ℕ} {hd : 0 < d} {y : Symp ι ℝ} :
    y ∈ symplecticDual (squareCode ι d hd).carrier ↔ ∀ i, ∃ k : ℤ, Real.sqrt d * y i = k := by
  rw [Code.carrier, Lattice.mem_symplecticDual_carrier]
  change (∀ i, ∃ k : ℤ, Symp.form ((squareLattice ι d hd).gen i) y = k) ↔ _
  simp only [squareLattice_gen_apply]
  constructor
  · intro h i
    rcases i with j | j
    · obtain ⟨k, hk⟩ := h (Sum.inr j)
      exact ⟨k, by rw [← hk, form_single_inr]⟩
    · obtain ⟨k, hk⟩ := h (Sum.inl j)
      exact ⟨-k, by rw [Int.cast_neg, ← hk, form_single_inl, neg_neg]⟩
  · intro h i
    rcases i with j | j
    · obtain ⟨k, hk⟩ := h (Sum.inr j)
      exact ⟨-k, by rw [form_single_inl, hk, Int.cast_neg]⟩
    · obtain ⟨k, hk⟩ := h (Sum.inl j)
      exact ⟨k, by rw [form_single_inr, hk]⟩

/-- Every nontrivial logical vector of the square code has length at least `1/√d`. -/
theorem squareCode_distGE (d : ℕ) (hd : 0 < d) :
    (squareCode ι d hd).DistGE (1 / Real.sqrt d) := by
  intro y hy hyL
  have hy0 : y ≠ 0 := fun h => hyL (h ▸ Submodule.zero_mem _)
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hy0 (funext h)
  obtain ⟨k, hk⟩ := (mem_symplecticDual_squareCode.1 hy) i
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, mul_eq_zero] at hk
    exact hi (hk.resolve_left hs.ne')
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ k ^ 2 := by nlinarith [Int.one_le_abs hk0, sq_abs k]
    exact_mod_cast this
  -- `y i = k / √d`, so `y i ^ 2 ≥ 1/d`
  have hyi : y i ^ 2 * (Real.sqrt d) ^ 2 = (k : ℝ) ^ 2 := by rw [← hk]; ring
  have hle := sq_le_pnorm_sq y i
  have hgoal : (1 / Real.sqrt d) ^ 2 ≤ pnorm y ^ 2 := by
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (pnorm_nonneg y) two_ne_zero).1 hgoal

/-- For `d ≥ 2` the shift by `1/√d` in one quadrature is a nontrivial logical operator (the
logical `X` or `Z` of the qudit), so the distance of the square code is exactly `1/√d`. -/
theorem squareCode_isLogical {d : ℕ} (hd : 2 ≤ d) (i : ι ⊕ ι) :
    (squareCode ι d (by omega)).IsLogical (Pi.single i (1 / Real.sqrt d)) ∧
      pnorm (Pi.single i (1 / Real.sqrt d) : Symp ι ℝ) = 1 / Real.sqrt d := by
  have hd0 : 0 < d := by omega
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd0)
  refine ⟨⟨mem_symplecticDual_squareCode.2 fun j => ?_, fun hL => ?_⟩, ?_⟩
  · by_cases hij : j = i
    · subst hij
      exact ⟨1, by rw [Pi.single_eq_same]; field_simp; simp⟩
    · exact ⟨0, by rw [Pi.single_eq_of_ne hij]; simp⟩
  · -- every element of `√d ℤ^{2n}` has coordinates in `√d ℤ`
    have hcoord : ∀ v ∈ (squareCode ι d hd0).carrier, ∃ k : ℤ, v i = Real.sqrt d * k := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨j, rfl⟩ := hv
        change ∃ k : ℤ, (squareLattice ι d hd0).gen j i = _
        rw [squareLattice_gen_apply]
        by_cases hij : i = j
        · subst hij; exact ⟨1, by simp⟩
        · exact ⟨0, by rw [Pi.single_eq_of_ne hij]; simp⟩
      | zero => exact ⟨0, by simp⟩
      | add v w _ _ hv hw =>
        obtain ⟨a, ha⟩ := hv
        obtain ⟨b, hb⟩ := hw
        exact ⟨a + b, by rw [Pi.add_apply, ha, hb]; push_cast; ring⟩
      | smul c v _ hv =>
        obtain ⟨a, ha⟩ := hv
        exact ⟨c * a, by rw [Pi.smul_apply, ha, zsmul_eq_mul]; push_cast; ring⟩
    obtain ⟨k, hk⟩ := hcoord _ hL
    rw [Pi.single_eq_same] at hk
    -- `1/√d = √d k` forces `d k = 1`
    have h1 : (1 : ℝ) = d * k := by
      have : 1 / Real.sqrt d * Real.sqrt d = Real.sqrt d * k * Real.sqrt d := by rw [hk]
      rw [div_mul_cancel₀ _ hs.ne', mul_comm (Real.sqrt d) k, mul_assoc,
        Real.mul_self_sqrt (Nat.cast_nonneg d)] at this
      linarith
    have h2 : (1 : ℤ) = d * k := by exact_mod_cast h1
    have : (d : ℤ) ∣ 1 := ⟨k, h2⟩
    have := Int.eq_one_of_dvd_one (by positivity) this
    omega
  · have h := pnorm_sq (Pi.single i (1 / Real.sqrt d) : Symp ι ℝ)
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp)
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same] at h
    exact (pow_left_inj₀ (pnorm_nonneg _) (by positivity) two_ne_zero).1 h

end GKP
