/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.GKPDistance

/-!
# GKP codes from a Gram matrix, and the hexagonal qubit code

`GKP.Code.ofGram` builds a GKP code from vectors whose symplectic Gram matrix is a given integer
matrix with nonzero determinant; the invertibility of the generator matrix follows from
`det (M J Mᵀ) = (det M)² det J`. We use it for the hexagonal-lattice qubit code of
arXiv:quant-ph/0008040v3, §III: the stabilizer lattice is the triangular lattice spanned by
`c (1, 0)` and `c (1/2, √3/2)` with `c² = 4/√3`, so that the cell has symplectic area `2`.
Among one-mode qubit codes it has the largest distance; we prove that its distance is
`3^{-1/4} ≈ 0.760`, against `2^{-1/2} ≈ 0.707` for the square qubit code (`GKP.squareCode`).

## Main definitions

* `GKP.Code.ofGram`: a code from vectors with integer symplectic Gram matrix of nonzero
  determinant.
* `GKP.hexCode`: the hexagonal qubit code on one mode.

## Main statements

* `GKP.Code.numLevels_of_gramInt_eq_smul_J`: a code with Gram matrix `d J` has `d^n` levels.
* `GKP.Code.exists_form_eq_mul_of_dvd`: if `m` divides every Gram entry, `ω(x, y) ∈ m ℤ` on `L`.
* `GKP.hexCode_numLevels`: the hexagonal code encodes a qubit.
* `GKP.hexCode_distGE`, `GKP.hexCode_isLogical`: its distance is `3^{-1/4}`.
* `GKP.squareCode_dist_lt_hexCode_dist`: `2^{-1/2} < 3^{-1/4}`.
-/

open Matrix Module

namespace GKP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `det (M J Mᵀ) = (det M)² det J` for any square matrix `M`. -/
theorem det_mul_J_mul_transpose (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    (M * J ι ℝ * Mᵀ).det = M.det ^ 2 := by
  rw [det_mul, det_mul, det_transpose, Matrix.det_J]
  ring

namespace Code

/-- A GKP code from vectors `M i` whose symplectic Gram matrix is an integer matrix `A` with
nonzero determinant. -/
noncomputable def ofGram (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)
    (hM : ∀ i j, Symp.form (M i) (M j) = A i j) (hA : A.det ≠ 0) : Code ι where
  gen := M
  det_ne_zero := by
    have hg : M * J ι ℝ * Mᵀ = A.map (Int.cast : ℤ → ℝ) := by
      ext i j; rw [mul_J_mul_transpose_apply, hM, Matrix.map_apply]
    have hd := det_mul_J_mul_transpose M
    rw [hg] at hd
    have h2 := (Int.castRingHom ℝ).map_det A
    simp only [eq_intCast] at h2
    intro h0
    rw [h0, zero_pow two_ne_zero] at hd
    have h3 : (A.det : ℝ) = 0 := h2.trans hd
    exact hA (by exact_mod_cast h3)
  gramInt := A
  gram_eq := by ext i j; rw [Lattice.gram_apply, Matrix.map_apply]; exact hM i j

@[simp] theorem ofGram_gen (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)
    (hM : ∀ i j, Symp.form (M i) (M j) = A i j) (hA : A.det ≠ 0) :
    (ofGram M A hM hA).gen = M := rfl

@[simp] theorem ofGram_gramInt (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)
    (hM : ∀ i j, Symp.form (M i) (M j) = A i j) (hA : A.det ≠ 0) :
    (ofGram M A hM hA).gramInt = A := rfl

variable (C : Code ι)

/-- A code whose integer Gram matrix is `d J` has `d^n` logical levels on `n = |ι|` modes. -/
theorem numLevels_of_gramInt_eq_smul_J (d : ℕ) (h : C.gramInt = d • J ι ℤ) :
    C.numLevels = d ^ Fintype.card ι := by
  have h1 := C.numLevels_sq
  rw [relIndex_eq, h, ← Nat.cast_smul_eq_nsmul ℤ, Matrix.det_smul, Matrix.det_J, mul_one,
    Fintype.card_sum, ← two_mul, pow_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast,
    ← pow_mul, mul_comm, pow_mul] at h1
  exact (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) two_ne_zero).1 h1

/-- If `m` divides every entry of the Gram matrix, the symplectic form takes values in `m ℤ` on
the stabilizer lattice. -/
theorem exists_form_eq_mul_of_dvd (m : ℤ) (hm : ∀ i j, m ∣ C.gramInt i j) {x y : Symp ι ℝ}
    (hx : x ∈ C.carrier) (hy : y ∈ C.carrier) : ∃ k : ℤ, Symp.form x y = m * k := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      obtain ⟨k, hk⟩ := hm i j
      exact ⟨k, by rw [form_gen, hk]; push_cast; ring⟩
    | zero => exact ⟨0, by simp⟩
    | add y y' _ _ h h' =>
      obtain ⟨a, ha⟩ := h
      obtain ⟨b, hb⟩ := h'
      exact ⟨a + b, by rw [map_add, ha, hb]; push_cast; ring⟩
    | smul c y _ h =>
      obtain ⟨a, ha⟩ := h
      exact ⟨c * a, by rw [map_zsmul, ha, zsmul_eq_mul]; push_cast; ring⟩
  | zero => exact ⟨0, by simp⟩
  | add x x' _ _ h h' =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := h'
    exact ⟨a + b, by rw [map_add, LinearMap.add_apply, ha, hb]; push_cast; ring⟩
  | smul c x _ h =>
    obtain ⟨a, ha⟩ := h
    exact ⟨c * a, by rw [map_zsmul, LinearMap.smul_apply, ha, zsmul_eq_mul]; push_cast; ring⟩

end Code

/-! ## The hexagonal qubit code -/

/-- The scale `c` of the hexagonal lattice, `c² = 4/√3`. -/
noncomputable def hexScale : ℝ := Real.sqrt (4 / Real.sqrt 3)

theorem sqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

theorem sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem hexScale_pos : 0 < hexScale := Real.sqrt_pos.2 (div_pos (by norm_num) sqrt_three_pos)

theorem hexScale_sq : hexScale ^ 2 = 4 / Real.sqrt 3 :=
  Real.sq_sqrt (div_pos (by norm_num) sqrt_three_pos).le

/-- A phase-space vector of one mode, with position `a` and momentum `b`. -/
def mode (a b : ℝ) : Symp Unit ℝ := Symp.mk (fun _ => a) (fun _ => b)

@[simp] theorem form_mode (a b a' b' : ℝ) :
    Symp.form (mode a b) (mode a' b') = b * a' - a * b' := by
  simp [mode, dotProduct]

theorem eq_mode (y : Symp Unit ℝ) : y = mode (y (Sum.inl ())) (y (Sum.inr ())) := by
  funext i; rcases i with ⟨⟩ | ⟨⟩ <;> rfl

theorem pnorm_sq_mode (a b : ℝ) : pnorm (mode a b) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [pnorm_sq]
  simp [mode]

/-- The generator matrix of the hexagonal lattice: rows `c (1, 0)` and `c (1/2, √3/2)`. -/
noncomputable def hexGen : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  fun i => Sum.elim (fun _ => mode hexScale 0)
    (fun _ => mode (hexScale / 2) (hexScale * Real.sqrt 3 / 2)) i

theorem form_hexGen (i j : Unit ⊕ Unit) :
    Symp.form (hexGen i) (hexGen j) = ((2 : ℕ) • J Unit ℤ) i j := by
  have hc : hexScale ^ 2 * Real.sqrt 3 = 4 := by
    rw [hexScale_sq]; field_simp [sqrt_three_pos.ne']
  rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩ <;>
    simp [hexGen, J, Matrix.smul_apply] <;> nlinarith [hc]

/-- The hexagonal-lattice GKP qubit code on one mode (arXiv:quant-ph/0008040v3, §III). -/
noncomputable def hexCode : Code Unit :=
  Code.ofGram hexGen ((2 : ℕ) • J Unit ℤ) form_hexGen (by
    rw [← Nat.cast_smul_eq_nsmul ℤ, Matrix.det_smul, Matrix.det_J]; simp)

/-- The hexagonal code encodes one qubit. -/
theorem hexCode_numLevels : hexCode.numLevels = 2 := by
  rw [Code.numLevels_of_gramInt_eq_smul_J hexCode 2 rfl]
  simp

/-- Membership in the dual of the hexagonal lattice: `c y_z = -k₁` and `c √3 y_x = 2 k₂ - k₁`
for integers `k₁, k₂`. -/
theorem exists_of_mem_symplecticDual_hexCode {y : Symp Unit ℝ}
    (hy : y ∈ symplecticDual hexCode.carrier) :
    ∃ k₁ k₂ : ℤ, hexScale * y (Sum.inr ()) = -k₁ ∧
      hexScale * Real.sqrt 3 * y (Sum.inl ()) = 2 * k₂ - k₁ := by
  rw [Code.carrier, Lattice.mem_symplecticDual_carrier] at hy
  obtain ⟨k₁, h₁⟩ := hy (Sum.inl ())
  obtain ⟨k₂, h₂⟩ := hy (Sum.inr ())
  change Symp.form (hexGen (Sum.inl ())) y = k₁ at h₁
  change Symp.form (hexGen (Sum.inr ())) y = k₂ at h₂
  rw [eq_mode y] at h₁ h₂
  simp only [hexGen, Sum.elim_inl, Sum.elim_inr, form_mode] at h₁ h₂
  exact ⟨k₁, k₂, by linarith, by linarith⟩

/-- Every nontrivial logical vector of the hexagonal code has length at least `3^{-1/4}`. -/
theorem hexCode_distGE : hexCode.DistGE (Real.sqrt (Real.sqrt 3))⁻¹ := by
  rintro y ⟨hy, hyL⟩
  obtain ⟨k₁, k₂, h₁, h₂⟩ := exists_of_mem_symplecticDual_hexCode hy
  set a := y (Sum.inl ())
  set b := y (Sum.inr ())
  have hc := hexScale_pos
  have hs := sqrt_three_pos
  have hs2 := sq_sqrt_three
  -- `(k₁, k₂) ≠ 0`, otherwise `y = 0 ∈ L`
  have hk : k₁ ≠ 0 ∨ k₂ ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    obtain ⟨rfl, rfl⟩ := h
    have hb : b = 0 := by
      have : hexScale * b = 0 := by rw [h₁]; simp
      exact (mul_eq_zero.1 this).resolve_left hc.ne'
    have ha : a = 0 := by
      have : hexScale * Real.sqrt 3 * a = 0 := by rw [h₂]; simp
      exact (mul_eq_zero.1 this).resolve_left (mul_pos hc hs).ne'
    apply hyL
    rw [eq_mode y]
    change mode a b ∈ _
    rw [ha, hb]
    convert Submodule.zero_mem _
    funext i; rcases i with ⟨⟩ | ⟨⟩ <;> rfl
  have hQ : (1 : ℝ) ≤ (k₁ : ℝ) ^ 2 - k₁ * k₂ + (k₂ : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ k₁ ^ 2 - k₁ * k₂ + k₂ ^ 2 := by
      rcases hk with h | h
      · nlinarith [Int.one_le_abs h, sq_abs k₁, sq_nonneg (k₁ - 2 * k₂), sq_nonneg k₂,
          abs_nonneg k₁]
      · nlinarith [Int.one_le_abs h, sq_abs k₂, sq_nonneg (k₂ - 2 * k₁), sq_nonneg k₁,
          abs_nonneg k₂]
    exact_mod_cast this
  -- `3 c² |y|² = 4 Q` and `c² = 4/√3`
  have hn : pnorm y ^ 2 = a ^ 2 + b ^ 2 := by rw [eq_mode y, pnorm_sq_mode]
  have hkey : 3 * hexScale ^ 2 * (a ^ 2 + b ^ 2) =
      4 * ((k₁ : ℝ) ^ 2 - k₁ * k₂ + (k₂ : ℝ) ^ 2) := by
    have e : (hexScale * Real.sqrt 3 * a) ^ 2 + 3 * (hexScale * b) ^ 2 =
        (2 * k₂ - k₁ : ℝ) ^ 2 + 3 * (-k₁ : ℝ) ^ 2 := by rw [h₁, h₂]
    nlinarith [e, hs2]
  have hgoal : ((Real.sqrt (Real.sqrt 3))⁻¹) ^ 2 ≤ pnorm y ^ 2 := by
    rw [inv_pow, Real.sq_sqrt hs.le, hn, hexScale_sq] at *
    rw [inv_le_iff_one_le_mul₀ hs]
    have h4 : 3 * (4 / Real.sqrt 3) = 4 * Real.sqrt 3 := by
      field_simp; nlinarith [hs2]
    rw [h4] at hkey
    nlinarith [hkey, hQ, hs]
  exact (pow_le_pow_iff_left₀ (by positivity) (pnorm_nonneg y) two_ne_zero).1 hgoal

/-- Half of the first generator, `(c/2, 0)`, is a nontrivial logical operator of length `3^{-1/4}`,
so the distance of the hexagonal code is exactly `3^{-1/4}`. -/
theorem hexCode_isLogical :
    hexCode.IsLogical (mode (hexScale / 2) 0) ∧
      pnorm (mode (hexScale / 2) 0) = (Real.sqrt (Real.sqrt 3))⁻¹ := by
  have hc := hexScale_pos
  have hs := sqrt_three_pos
  have hcs : hexScale ^ 2 * Real.sqrt 3 = 4 := by
    rw [hexScale_sq]; field_simp [hs.ne']
  refine ⟨⟨?_, fun hL => ?_⟩, ?_⟩
  · rw [Code.carrier, Lattice.mem_symplecticDual_carrier]
    rintro (⟨⟩ | ⟨⟩)
    · exact ⟨0, by change Symp.form (hexGen (Sum.inl ())) _ = _; simp [hexGen]⟩
    · refine ⟨1, ?_⟩
      change Symp.form (hexGen (Sum.inr ())) _ = _
      simp only [hexGen, Sum.elim_inr, form_mode]
      push_cast
      nlinarith [hcs]
  · -- on `L` the form is even, but `ω(c (1/2, √3/2), (c/2, 0)) = 1`
    have hgen : hexGen (Sum.inr ()) ∈ hexCode.carrier := Submodule.subset_span ⟨Sum.inr (), rfl⟩
    obtain ⟨k, hk⟩ := hexCode.exists_form_eq_mul_of_dvd 2 (fun i j => by
      change (2 : ℤ) ∣ ((2 : ℕ) • J Unit ℤ) i j
      rw [Matrix.smul_apply, nsmul_eq_mul]; exact ⟨_, by push_cast; rfl⟩) hgen hL
    simp only [hexGen, Sum.elim_inr, form_mode] at hk
    have h1 : (1 : ℝ) = 2 * k := by nlinarith [hcs]
    have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast h1
    omega
  · have h := pnorm_sq_mode (hexScale / 2) 0
    have hval : (hexScale / 2) ^ 2 + 0 ^ 2 = ((Real.sqrt (Real.sqrt 3))⁻¹) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt hs.le, div_pow, hexScale_sq]
      field_simp
      norm_num
    rw [hval] at h
    exact (pow_left_inj₀ (pnorm_nonneg _) (by positivity) two_ne_zero).1 h

/-- The hexagonal qubit code has larger distance than the square qubit code:
`2^{-1/2} < 3^{-1/4}`. -/
theorem squareCode_dist_lt_hexCode_dist :
    1 / Real.sqrt (2 : ℕ) < (Real.sqrt (Real.sqrt 3))⁻¹ := by
  have hs := sqrt_three_pos
  rw [one_div, inv_lt_inv₀ (by positivity) (by positivity)]
  rw [Real.sqrt_lt_sqrt_iff hs.le, Real.sqrt_lt' (by positivity)]
  norm_num

end GKP
