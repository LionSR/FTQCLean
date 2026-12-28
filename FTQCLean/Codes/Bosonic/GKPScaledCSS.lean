/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.GKPHexagonal
import FTQCLean.Codes.Bosonic.GKPStabilizer

/-!
# Dual Gram matrix, scaled and qudit hexagonal GKP codes, CSS lattices, and cubic phase

This module closes several algebraic results from Gottesman–Kitaev–Preskill
(arXiv:quant-ph/0008040v3, §§VI, XI) and Conrad–Eisert–Arzani (arXiv:2109.14645v3, §§2, 3, 5):

1. **Gram matrix of the symplectic dual lattice** (GKP §VI; CEA eq. (36), corrected):
   `Λ.dual.gram = Λ.gram⁻¹ᵀ = -Λ.gram⁻¹` (noting the sign correction relative to CEA's printed
   `A^⊥ = A⁻¹`).
2. **Scaled GKP codes `√d M₀`** (CEA eqs. (39), (63)): scaling a code `C₀` by `√d` multiplies its
   logical dimension by `d^n`; when `C₀` is self-dual (`numLevels = 1`), the scaled code has
   `d^n` levels and exact distance `λ₁(L₀) / √d` (for `d ≥ 2`).
3. **Hexagonal GKP code for arbitrary `d ≥ 1` levels** (GKP §VI): built by scaling the self-dual
   triangular lattice `hexSelfDual` by `√d`, with `d` levels, exact distance
   `√(2 / √3) / √d` (for `d ≥ 2`), strictly larger than the square code's `1 / √d` by the factor
   `(2 / √3)^{1/2}` for every `d ≥ 1`.
4. **CSS GKP lattices `M_q ⊕ M_p`** (GKP §VI; CEA §3, eqs. (45)–(46)): block-diagonal generator
   matrix `fromBlocks Mq 0 0 Mp` with integer `A = Mq Mpᵀ`, proving `numLevels = |det A|`,
   `|det Mq · det Mp|`, and the block-off-diagonal symplectic dual generator matrix
   `fromBlocks 0 (-Mq⁻¹ᵀ) (Mp⁻¹ᵀ) 0`.
5. **Cubic phase congruence** (GKP §XI, eq. (122)): `2 x³ + x² - 2 x ≡ 0 (mod 8)` for even `x`
   and `≡ 1 (mod 8)` for odd `x`.
6. **Concatenation distance at `d = 3`** (CEA §5, after eq. (65)): any distance-3 stabilizer code
   concatenated with the square GKP qubit code has distance at least `√(3/2) > 1`.

## Main definitions

* `GKP.Code.scaled C₀ d hd`: the scaled GKP code with generator matrix `√d • C₀.gen`.
* `GKP.hexSelfDual`: the self-dual triangular GKP lattice on one mode.
* `GKP.hexCodeQudit d hd`: the `d`-level hexagonal GKP code on one mode.
* `GKP.cssCode Mq Mp A hMq hMp hA`: a CSS GKP code with block-diagonal generator matrix.
-/

open Matrix Module

namespace GKP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Part 1: Gram matrix of the symplectic dual lattice (CEA eq. (36), corrected) -/

namespace Lattice

variable (Λ : Lattice ι)

theorem isUnit_det_gram : IsUnit Λ.gram.det := by
  rw [det_gram]
  exact (Λ.isUnit_det_gen.pow 2).mul (Matrix.isUnit_det_J ι ℝ)

/-- `Λ.dual.gram * Λ.gram = -1`. -/
theorem dual_gram_mul_gram : Λ.dual.gram * Λ.gram = -1 := by
  have h1 : Λ.gen * J ι ℝ * Λ.dualGenᵀ = 1 := by
    rw [dualGen, Matrix.transpose_transpose, Matrix.mul_nonsing_inv _ Λ.isUnit_det_gen_mul_J]
  have h2 : Λ.dualGen * J ι ℝ * Λ.genᵀ = -1 := by
    have ht := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.J_transpose,
      Matrix.transpose_one, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc] at ht
    simpa [Matrix.mul_assoc] using congrArg Neg.neg ht
  have h3 : (Λ.gen * J ι ℝ)⁻¹ * (Λ.gen * J ι ℝ) = 1 :=
    Matrix.nonsing_inv_mul _ Λ.isUnit_det_gen_mul_J
  have hdual : Λ.dualGenᵀ = (Λ.gen * J ι ℝ)⁻¹ := by
    rw [dualGen, Matrix.transpose_transpose]
  calc Λ.dual.gram * Λ.gram
      = (Λ.dualGen * J ι ℝ * Λ.dualGenᵀ) * (Λ.gen * J ι ℝ * Λ.genᵀ) := rfl
    _ = Λ.dualGen * J ι ℝ * (Λ.dualGenᵀ * (Λ.gen * J ι ℝ)) * Λ.genᵀ := by
        simp only [Matrix.mul_assoc]
    _ = Λ.dualGen * J ι ℝ * 1 * Λ.genᵀ := by rw [hdual, h3]
    _ = Λ.dualGen * J ι ℝ * Λ.genᵀ := by rw [Matrix.mul_one]
    _ = -1 := h2

/-- **Gram matrix of the symplectic dual lattice** (CEA eq. (36), corrected):
`A^⊥ = -A⁻¹`. -/
theorem dual_gram_eq_neg_inv : Λ.dual.gram = -Λ.gram⁻¹ := by
  have h := congrArg (· * Λ.gram⁻¹) Λ.dual_gram_mul_gram
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ Λ.isUnit_det_gram, Matrix.mul_one,
    Matrix.neg_mul, Matrix.one_mul] at h
  exact h

/-- **Gram matrix of the symplectic dual lattice** (GKP §VI; CEA eq. (36), corrected):
`A^⊥ = (A⁻¹)ᵀ`. -/
theorem dual_gram_eq_inv_transpose : Λ.dual.gram = Λ.gram⁻¹ᵀ := by
  rw [dual_gram_eq_neg_inv]
  have hmul : Λ.gram⁻¹ᵀ * Λ.gram = -1 := by
    have h := congrArg Matrix.transpose (Matrix.mul_nonsing_inv _ Λ.isUnit_det_gram)
    rw [Matrix.transpose_mul, Matrix.transpose_one, Λ.gram_transpose, Matrix.mul_neg] at h
    exact neg_eq_iff_eq_neg.1 h
  have h := congrArg (· * Λ.gram⁻¹) hmul
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ Λ.isUnit_det_gram, Matrix.mul_one,
    Matrix.neg_mul, Matrix.one_mul] at h
  exact h.symm

end Lattice

/-! ## Part 2: Scaled GKP codes `√d M₀` (CEA eqs. (39), (63)) -/

omit [DecidableEq ι] in
/-- `pnorm (c • y) = |c| * pnorm y`. -/
theorem pnorm_smul (c : ℝ) (y : Symp ι ℝ) : pnorm (c • y) = |c| * pnorm y := by
  rw [pnorm, pnorm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

namespace Code

variable (C₀ : Code ι)

/-- **Scaled GKP code `√d M₀`** (CEA eq. (39)): scaling the generator matrix of a GKP code `C₀`
by `√d` (`d > 0`) scales the integer Gram matrix by `d`. -/
noncomputable def scaled (d : ℕ) (hd : 0 < d) : Code ι where
  gen := Real.sqrt d • C₀.gen
  det_ne_zero := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.sqrt_ne_zero'.2 (by exact_mod_cast hd))) C₀.det_ne_zero
  gramInt := d • C₀.gramInt
  gram_eq := by
    have hR : (d • C₀.gramInt).map (Int.cast : ℤ → ℝ) =
        (d : ℝ) • C₀.gramInt.map (Int.cast : ℤ → ℝ) := by
      ext i j
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, nsmul_eq_mul,
        smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    rw [hR, ← C₀.gram_eq, Lattice.gram, Lattice.gram]
    change (Real.sqrt d • C₀.gen) * J ι ℝ * (Real.sqrt d • C₀.gen)ᵀ = _
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← sq, Real.sq_sqrt (Nat.cast_nonneg d)]

@[simp] theorem scaled_gen (d : ℕ) (hd : 0 < d) : (C₀.scaled d hd).gen = Real.sqrt d • C₀.gen :=
  rfl

@[simp] theorem scaled_gramInt (d : ℕ) (hd : 0 < d) :
    (C₀.scaled d hd).gramInt = d • C₀.gramInt := rfl

/-- Scaling a code by `√d` on `n = |ι|` modes multiplies its logical dimension by `d^n`
(CEA eq. (39)). -/
theorem scaled_numLevels (d : ℕ) (hd : 0 < d) :
    (C₀.scaled d hd).numLevels = d ^ Fintype.card ι * C₀.numLevels := by
  have h1 := (C₀.scaled d hd).numLevels_sq
  have h0 := C₀.numLevels_sq
  rw [relIndex_eq, scaled_gramInt, ← Nat.cast_smul_eq_nsmul ℤ, Matrix.det_smul,
    Fintype.card_sum, ← two_mul, pow_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
    Int.natAbs_natCast, ← relIndex_eq, ← h0] at h1
  have hsq : (C₀.scaled d hd).numLevels ^ 2 = (d ^ Fintype.card ι * C₀.numLevels) ^ 2 := by
    calc (C₀.scaled d hd).numLevels ^ 2
        = (d ^ 2) ^ Fintype.card ι * C₀.numLevels ^ 2 := h1
      _ = (d ^ Fintype.card ι) ^ 2 * C₀.numLevels ^ 2 := by
          rw [← pow_mul, mul_comm 2, pow_mul]
      _ = (d ^ Fintype.card ι * C₀.numLevels) ^ 2 := by ring
  exact (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) two_ne_zero).1 hsq

/-- Scaling a self-dual lattice (`numLevels = 1`) by `√d` yields `d^n` logical levels
(CEA eq. (39)). -/
theorem scaled_numLevels_of_selfDual (hself : C₀.numLevels = 1) (d : ℕ) (hd : 0 < d) :
    (C₀.scaled d hd).numLevels = d ^ Fintype.card ι := by
  rw [scaled_numLevels, hself, mul_one]

/-- A self-dual GKP code (`numLevels = 1`) equals its own symplectic dual lattice. -/
theorem symplecticDual_eq_self_of_numLevels_eq_one (hself : C₀.numLevels = 1) :
    symplecticDual C₀.carrier = C₀.carrier := by
  have hrel :
      (C₀.carrier.toAddSubgroup).relIndex (symplecticDual C₀.carrier).toAddSubgroup = 1 := by
    rw [← C₀.numLevels_sq, hself]; simp
  have hsub := (AddSubgroup.relIndex_eq_one.1 hrel)
  exact le_antisymm hsub C₀.le_symplecticDual

/-- Membership in the scaled lattice: `y ∈ √d L₀ ↔ (√d)⁻¹ • y ∈ L₀`. -/
theorem mem_carrier_scaled_iff (d : ℕ) (hd : 0 < d) {y : Symp ι ℝ} :
    y ∈ (C₀.scaled d hd).carrier ↔ (Real.sqrt d)⁻¹ • y ∈ C₀.carrier := by
  have hs : Real.sqrt d ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hd)
  have hrow : ∀ i : ι ⊕ ι, (C₀.scaled d hd).gen i = Real.sqrt d • C₀.gen i := fun i => rfl
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [hrow i, inv_smul_smul₀ hs]
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add x x' _ _ ihx ihx' =>
      rw [smul_add]; exact C₀.carrier.add_mem ihx ihx'
    | smul c x _ ih =>
      rw [smul_comm]; exact C₀.carrier.smul_mem c ih
  · intro hy
    have hy' : y = Real.sqrt d • ((Real.sqrt d)⁻¹ • y) := by rw [smul_inv_smul₀ hs]
    rw [hy']
    generalize (Real.sqrt d)⁻¹ • y = z at hy ⊢
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [← hrow i]
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add x x' _ _ ihx ihx' =>
      rw [smul_add]; exact (C₀.scaled d hd).carrier.add_mem ihx ihx'
    | smul c x _ ih =>
      rw [smul_comm]; exact (C₀.scaled d hd).carrier.smul_mem c ih

/-- Membership in the symplectic dual of a scaled lattice:
`y ∈ (√d L₀)^⊥ ↔ √d • y ∈ L₀^⊥`. -/
theorem mem_symplecticDual_scaled_iff (d : ℕ) (hd : 0 < d) {y : Symp ι ℝ} :
    y ∈ symplecticDual (C₀.scaled d hd).carrier ↔
      Real.sqrt d • y ∈ symplecticDual C₀.carrier := by
  rw [Code.carrier, Lattice.mem_symplecticDual_carrier, Code.carrier,
    Lattice.mem_symplecticDual_carrier]
  refine forall_congr' fun i => ?_
  have hform : Symp.form ((C₀.scaled d hd).gen i) y = Symp.form (C₀.gen i) (Real.sqrt d • y) := by
    change Symp.form (Real.sqrt d • C₀.gen i) y = _
    rw [map_smul, LinearMap.smul_apply, map_smul]
  simp only [hform]

/-- **Distance lower bound for scaled self-dual codes** (CEA eq. (63)): if `C₀` is self-dual and
every nonzero vector of `L₀` has length at least `λ₁`, then `√d L₀` has distance at least
`λ₁ / √d`. -/
theorem distGE_scaled_of_selfDual (hself : C₀.numLevels = 1) (d : ℕ) (hd : 0 < d)
    {l₁ : ℝ} (hmin : ∀ v ∈ C₀.carrier, v ≠ 0 → l₁ ≤ pnorm v) :
    (C₀.scaled d hd).DistGE (l₁ / Real.sqrt d) := by
  have hspos : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  intro y hy hyL
  have hy0 : Real.sqrt d • y ∈ C₀.carrier := by
    rw [← C₀.symplecticDual_eq_self_of_numLevels_eq_one hself]
    exact (C₀.mem_symplecticDual_scaled_iff d hd).1 hy
  have hne : Real.sqrt d • y ≠ 0 := by
    intro hz
    have hyz : y = 0 := (smul_eq_zero.1 hz).resolve_left hspos.ne'
    exact hyL (hyz ▸ (C₀.scaled d hd).carrier.zero_mem)
  have hle := hmin (Real.sqrt d • y) hy0 hne
  rw [pnorm_smul, abs_of_pos hspos] at hle
  rwa [div_le_iff₀' hspos]

/-- **Exact distance attainment for scaled self-dual codes** (CEA eq. (63)): if `C₀` is self-dual,
`d ≥ 2`, and `v ∈ L₀` is a shortest nonzero vector of `L₀`, then `(√d)⁻¹ • v` is a nontrivial
logical vector of `√d L₀` of length `pnorm v / √d`. -/
theorem isLogical_scaled_of_minNorm (hself : C₀.numLevels = 1) {d : ℕ} (hd : 2 ≤ d)
    {v : Symp ι ℝ} (hv : v ∈ C₀.carrier) (hv0 : v ≠ 0)
    (hmin : ∀ w ∈ C₀.carrier, w ≠ 0 → pnorm v ≤ pnorm w) :
    (C₀.scaled d (by omega)).IsLogical ((Real.sqrt d)⁻¹ • v) ∧
      pnorm ((Real.sqrt d)⁻¹ • v) = pnorm v / Real.sqrt d := by
  have hspos : 0 < Real.sqrt d := Real.sqrt_pos.2 (by positivity)
  have hvpos : 0 < pnorm v := by
    rw [pnorm, norm_pos_iff]
    intro h
    exact hv0 ((WithLp.toLp_eq_zero 2).1 h)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [C₀.mem_symplecticDual_scaled_iff d (by omega), smul_inv_smul₀ hspos.ne',
      C₀.symplecticDual_eq_self_of_numLevels_eq_one hself]
    exact hv
  · intro hmem
    rw [C₀.mem_carrier_scaled_iff d (by omega), smul_smul, ← mul_inv, ← sq,
      Real.sq_sqrt (Nat.cast_nonneg d)] at hmem
    set w : Symp ι ℝ := (d : ℝ)⁻¹ • v
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hw0 : w ≠ 0 := by
      intro hz
      exact hv0 ((smul_eq_zero.1 hz).resolve_left (inv_ne_zero hdpos.ne'))
    have hle := hmin w hmem hw0
    have hpw : pnorm w = pnorm v / (d : ℝ) := by
      rw [pnorm_smul, abs_of_pos (inv_pos.2 hdpos), inv_mul_eq_div]
    rw [hpw, le_div_iff₀ hdpos] at hle
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  · rw [pnorm_smul, abs_of_pos (inv_pos.2 hspos), inv_mul_eq_div]

end Code

/-! ## Part 3: Hexagonal GKP code for arbitrary `d ≥ 1` levels (GKP §VI) -/

/-- The scale `c₀` of the self-dual triangular lattice, `c₀² = 2 / √3`. -/
noncomputable def hexUnitScale : ℝ := Real.sqrt (2 / Real.sqrt 3)

theorem hexUnitScale_pos : 0 < hexUnitScale :=
  Real.sqrt_pos.2 (div_pos (by norm_num) sqrt_three_pos)

theorem hexUnitScale_sq : hexUnitScale ^ 2 = 2 / Real.sqrt 3 :=
  Real.sq_sqrt (div_pos (by norm_num) sqrt_three_pos).le

/-- The generator matrix of the self-dual triangular lattice:
rows `c₀ (1, 0)` and `c₀ (1/2, √3/2)` with `c₀² = 2 / √3`. -/
noncomputable def hexSelfDualGen : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  fun i => Sum.elim (fun _ => mode hexUnitScale 0)
    (fun _ => mode (hexUnitScale / 2) (hexUnitScale * Real.sqrt 3 / 2)) i

theorem form_hexSelfDualGen (i j : Unit ⊕ Unit) :
    Symp.form (hexSelfDualGen i) (hexSelfDualGen j) = (J Unit ℤ) i j := by
  have hc : hexUnitScale ^ 2 * Real.sqrt 3 = 2 := by
    rw [hexUnitScale_sq]; field_simp [sqrt_three_pos.ne']
  rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩ <;>
    simp [hexSelfDualGen, J] <;> nlinarith [hc]

/-- The self-dual triangular GKP lattice on one mode (`numLevels = 1`, area `1`). -/
noncomputable def hexSelfDual : Code Unit :=
  Code.ofGram hexSelfDualGen (J Unit ℤ) form_hexSelfDualGen (by rw [Matrix.det_J]; norm_num)

theorem hexSelfDual_numLevels : hexSelfDual.numLevels = 1 := by
  have h := Code.numLevels_of_gramInt_eq_smul_J hexSelfDual 1 (by simp [hexSelfDual])
  simpa using h

/-- Every nonzero vector of the self-dual triangular lattice has length at least `√(2 / √3)`. -/
theorem hexUnitScale_le_pnorm_of_mem_hexSelfDual {v : Symp Unit ℝ}
    (hv : v ∈ hexSelfDual.carrier) (hv0 : v ≠ 0) : hexUnitScale ≤ pnorm v := by
  have hdual : v ∈ symplecticDual hexSelfDual.carrier := hexSelfDual.le_symplecticDual hv
  rw [Code.carrier, Lattice.mem_symplecticDual_carrier] at hdual
  obtain ⟨k₁, h₁⟩ := hdual (Sum.inl ())
  obtain ⟨k₂, h₂⟩ := hdual (Sum.inr ())
  change Symp.form (hexSelfDualGen (Sum.inl ())) v = k₁ at h₁
  change Symp.form (hexSelfDualGen (Sum.inr ())) v = k₂ at h₂
  set a := v (Sum.inl ())
  set b := v (Sum.inr ())
  rw [eq_mode v] at h₁ h₂
  simp only [hexSelfDualGen, Sum.elim_inl, Sum.elim_inr, form_mode] at h₁ h₂
  have hc := hexUnitScale_pos
  have hs := sqrt_three_pos
  have hs2 := sq_sqrt_three
  have h1' : hexUnitScale * b = -k₁ := by linarith
  have h2' : hexUnitScale * Real.sqrt 3 * a = 2 * k₂ - k₁ := by linarith
  have hk : k₁ ≠ 0 ∨ k₂ ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    obtain ⟨rfl, rfl⟩ := h
    have hb : b = 0 := (mul_eq_zero.1 (by simpa using h1')).resolve_left hc.ne'
    have ha : a = 0 := (mul_eq_zero.1 (by simpa using h2')).resolve_left (mul_pos hc hs).ne'
    apply hv0
    rw [eq_mode v]
    funext i; rcases i with ⟨⟩ | ⟨⟩ <;> simp [mode, a, b, ha, hb]
  have hQ : (1 : ℝ) ≤ (k₁ : ℝ) ^ 2 - k₁ * k₂ + (k₂ : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ k₁ ^ 2 - k₁ * k₂ + k₂ ^ 2 := by
      rcases hk with h | h
      · nlinarith [Int.one_le_abs h, sq_abs k₁, sq_nonneg (k₁ - 2 * k₂), sq_nonneg k₂,
          abs_nonneg k₁]
      · nlinarith [Int.one_le_abs h, sq_abs k₂, sq_nonneg (k₂ - 2 * k₁), sq_nonneg k₁,
          abs_nonneg k₂]
    exact_mod_cast this
  have hn : pnorm v ^ 2 = a ^ 2 + b ^ 2 := by rw [eq_mode v, pnorm_sq_mode]
  have hkey : 3 * hexUnitScale ^ 2 * (a ^ 2 + b ^ 2) =
      4 * ((k₁ : ℝ) ^ 2 - k₁ * k₂ + (k₂ : ℝ) ^ 2) := by
    have e : (hexUnitScale * Real.sqrt 3 * a) ^ 2 + 3 * (hexUnitScale * b) ^ 2 =
        (2 * k₂ - k₁ : ℝ) ^ 2 + 3 * (-k₁ : ℝ) ^ 2 := by rw [h1', h2']
    nlinarith [e, hs2]
  have hsq : hexUnitScale ^ 2 ≤ pnorm v ^ 2 := by
    rw [hn]
    have h4 : 3 * hexUnitScale ^ 2 * hexUnitScale ^ 2 = 4 := by
      rw [hexUnitScale_sq]
      field_simp [hs.ne']
      nlinarith [hs2]
    nlinarith [hkey, hQ, h4, sq_nonneg hexUnitScale]
  exact (pow_le_pow_iff_left₀ hc.le (pnorm_nonneg v) two_ne_zero).1 hsq

/-- **The `d`-level hexagonal GKP code on one mode** (GKP §VI): `√d` times the self-dual
triangular lattice. -/
noncomputable def hexCodeQudit (d : ℕ) (hd : 0 < d) : Code Unit :=
  hexSelfDual.scaled d hd

/-- The `d`-level hexagonal GKP code has `d` logical levels. -/
theorem hexCodeQudit_numLevels (d : ℕ) (hd : 0 < d) : (hexCodeQudit d hd).numLevels = d := by
  rw [hexCodeQudit, Code.scaled_numLevels_of_selfDual hexSelfDual hexSelfDual_numLevels d hd]
  simp

/-- Every nontrivial logical vector of the `d`-level hexagonal GKP code has length at least
`√(2 / √3) / √d`. -/
theorem hexCodeQudit_distGE (d : ℕ) (hd : 0 < d) :
    (hexCodeQudit d hd).DistGE (hexUnitScale / Real.sqrt d) :=
  hexSelfDual.distGE_scaled_of_selfDual hexSelfDual_numLevels d hd
    fun _ hv hv0 => hexUnitScale_le_pnorm_of_mem_hexSelfDual hv hv0

/-- For `d ≥ 2`, the `d`-level hexagonal GKP code has an explicit nontrivial logical vector of
length `√(2 / √3) / √d`, so its distance is exactly `√(2 / √3) / √d`. -/
theorem hexCodeQudit_isLogical {d : ℕ} (hd : 2 ≤ d) :
    (hexCodeQudit d (by omega)).IsLogical
        ((Real.sqrt d)⁻¹ • hexSelfDual.gen (Sum.inl ())) ∧
      pnorm ((Real.sqrt d)⁻¹ • hexSelfDual.gen (Sum.inl ())) = hexUnitScale / Real.sqrt d := by
  have hv_mem : hexSelfDual.gen (Sum.inl ()) ∈ hexSelfDual.carrier :=
    Submodule.subset_span ⟨Sum.inl (), rfl⟩
  have hnorm : pnorm (hexSelfDual.gen (Sum.inl ())) = hexUnitScale := by
    have h : pnorm (hexSelfDual.gen (Sum.inl ())) ^ 2 = hexUnitScale ^ 2 := by
      change pnorm (mode hexUnitScale 0) ^ 2 = _
      rw [pnorm_sq_mode]; ring
    exact (pow_left_inj₀ (pnorm_nonneg _) hexUnitScale_pos.le two_ne_zero).1 h
  have hv0 : hexSelfDual.gen (Sum.inl ()) ≠ 0 := by
    intro h0
    rw [h0] at hnorm
    have hp0 : pnorm (0 : Symp Unit ℝ) = 0 := by simp [pnorm]
    linarith [hexUnitScale_pos]
  have hres := hexSelfDual.isLogical_scaled_of_minNorm hexSelfDual_numLevels hd hv_mem hv0
    fun w hw hw0 => hnorm.symm ▸ hexUnitScale_le_pnorm_of_mem_hexSelfDual hw hw0
  simpa [hexCodeQudit, hnorm] using hres

/-- For every `d ≥ 1`, the `d`-level hexagonal GKP code strictly improves on the `d`-level square
code distance `1 / √d` by the factor `(2 / √3)^{1/2}`. -/
theorem squareCode_dist_lt_hexCodeQudit_dist (d : ℕ) (hd : 0 < d) :
    1 / Real.sqrt d < hexUnitScale / Real.sqrt d := by
  have hspos : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  rw [div_lt_div_iff_of_pos_right hspos]
  have h1 : (1 : ℝ) ^ 2 < hexUnitScale ^ 2 := by
    rw [hexUnitScale_sq, one_pow, lt_div_iff₀ sqrt_three_pos, one_mul]
    have : Real.sqrt 3 ^ 2 < (2 : ℝ) ^ 2 := by rw [sq_sqrt_three]; norm_num
    nlinarith [sqrt_three_pos]
  nlinarith [hexUnitScale_pos]

/-! ## Part 4: CSS GKP lattices `M_q ⊕ M_p` (GKP §VI; CEA §3, eqs. (45)–(46)) -/

/-- **CSS GKP code** (GKP §VI; CEA §3, eqs. (45)–(46)): a block-diagonal generator matrix
`M = M_q ⊕ M_p` whose off-diagonal symplectic pairings `M_q M_pᵀ = A` are integral. -/
noncomputable def cssCode (Mq Mp : Matrix ι ι ℝ) (A : Matrix ι ι ℤ)
    (hMq : Mq.det ≠ 0) (hMp : Mp.det ≠ 0)
    (hA : Mq * Mpᵀ = A.map (Int.cast : ℤ → ℝ)) : Code ι where
  gen := Matrix.fromBlocks Mq 0 0 Mp
  det_ne_zero := by
    rw [Matrix.det_fromBlocks_zero₁₂]
    exact mul_ne_zero hMq hMp
  gramInt := Matrix.fromBlocks 0 (-A) Aᵀ 0
  gram_eq := by
    have hAT : Mp * Mqᵀ = Aᵀ.map (Int.cast : ℤ → ℝ) := by
      have h := congrArg Matrix.transpose hA
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.transpose_map] at h
      exact h
    rw [Lattice.gram]
    change Matrix.fromBlocks Mq 0 0 Mp * J ι ℝ * (Matrix.fromBlocks Mq 0 0 Mp)ᵀ = _
    rw [Matrix.J, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_one, hA, hAT]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp

/-- The number of logical levels of a CSS GKP code is `|det(M_q M_pᵀ)|` (CEA eq. (46)). -/
theorem cssCode_numLevels (Mq Mp : Matrix ι ι ℝ) (A : Matrix ι ι ℤ)
    (hMq : Mq.det ≠ 0) (hMp : Mp.det ≠ 0)
    (hA : Mq * Mpᵀ = A.map (Int.cast : ℤ → ℝ)) :
    (cssCode Mq Mp A hMq hMp hA).numLevels = A.det.natAbs := by
  have h1 := (cssCode Mq Mp A hMq hMp hA).numLevels_eq_abs_det
  have h2 : (A.det.natAbs : ℝ) = |(cssCode Mq Mp A hMq hMp hA).gen.det| := by
    have hdetA : (A.det : ℝ) = Mq.det * Mp.det := by
      have h := congrArg Matrix.det hA
      rw [Matrix.det_mul, Matrix.det_transpose] at h
      have hmap := (Int.castRingHom ℝ).map_det A
      simp only [eq_intCast] at hmap
      have hmap' : (A.det : ℝ) = (A.map (Int.cast : ℤ → ℝ)).det := hmap
      exact hmap'.trans h.symm
    change (A.det.natAbs : ℝ) = |(Matrix.fromBlocks Mq 0 0 Mp).det|
    rw [Matrix.det_fromBlocks_zero₁₂, ← hdetA, Nat.cast_natAbs, Int.cast_abs]
  exact_mod_cast h1.trans h2.symm

/-- The symplectic dual generator matrix of a CSS GKP code has block form
`M^⊥ = fromBlocks 0 (-M_q⁻¹ᵀ) (M_p⁻¹ᵀ) 0`, so the dual lattice splits as `L_p^* ⊕ L_q^*`
(CEA eq. (45)). -/
theorem cssCode_dualGen (Mq Mp : Matrix ι ι ℝ) (A : Matrix ι ι ℤ)
    (hMq : Mq.det ≠ 0) (hMp : Mp.det ≠ 0)
    (hA : Mq * Mpᵀ = A.map (Int.cast : ℤ → ℝ)) :
    (cssCode Mq Mp A hMq hMp hA).toLattice.dualGen =
      Matrix.fromBlocks 0 (-Mq⁻¹ᵀ) (Mp⁻¹ᵀ) 0 := by
  have hMqU : IsUnit Mq.det := hMq.isUnit
  have hMpU : IsUnit Mp.det := hMp.isUnit
  have hinv : Matrix.fromBlocks Mq 0 0 Mp * J ι ℝ *
      (Matrix.fromBlocks 0 (-Mq⁻¹ᵀ) (Mp⁻¹ᵀ) 0)ᵀ = 1 := by
    rw [Matrix.J, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_neg,
      Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_one, neg_neg, Matrix.mul_nonsing_inv _ hMqU,
      Matrix.mul_nonsing_inv _ hMpU]
    rw [← Matrix.fromBlocks_one]
  have hMJ : IsUnit ((Matrix.fromBlocks Mq 0 0 Mp) * J ι ℝ).det :=
    (cssCode Mq Mp A hMq hMp hA).toLattice.isUnit_det_gen_mul_J
  have h := congrArg (((Matrix.fromBlocks Mq 0 0 Mp * J ι ℝ)⁻¹) * ·) hinv
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMJ, Matrix.one_mul, Matrix.mul_one] at h
  have ht := congrArg Matrix.transpose h
  rw [Matrix.transpose_transpose] at ht
  exact ht.symm

/-! ## Part 5: Cubic phase congruence (GKP §XI, eq. (122)) -/

/-- **Cubic phase congruence** (GKP §XI, eq. (122)): `2 x³ + x² - 2 x` is `0 (mod 8)` for even
integers `x` and `1 (mod 8)` for odd integers `x`. -/
theorem cubic_phase_mod_eight (x : ℤ) :
    (2 * x ^ 3 + x ^ 2 - 2 * x) % 8 = if Even x then 0 else 1 := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [ite_eq_left ⟨k, rfl⟩]
    have h : 2 * (k + k) ^ 3 + (k + k) ^ 2 - 2 * (k + k) =
        8 * (2 * k ^ 3) + 4 * k * (k - 1) := by ring
    have heven : Even (k * (k - 1)) := by
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by ring⟩
    obtain ⟨t, ht⟩ := heven
    have h8 : 2 * (k + k) ^ 3 + (k + k) ^ 2 - 2 * (k + k) = 8 * (2 * k ^ 3 + t) := by
      linarith [h, ht]
    rw [h8, Int.mul_emod_right]
  · rw [ite_eq_right (by rintro ⟨m, hm⟩; omega)]
    have h : 2 * (2 * k + 1) ^ 3 + (2 * k + 1) ^ 2 - 2 * (2 * k + 1) =
        8 * (2 * k ^ 3 + 3 * k ^ 2 + k) + 4 * (k ^ 2 + k) + 1 := by ring
    have heven : Even (k ^ 2 + k) := by
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨2 * m ^ 2 + m, by ring⟩
      · exact ⟨2 * m ^ 2 + 3 * m + 1, by ring⟩
    obtain ⟨t, ht⟩ := heven
    have h8 : 2 * (2 * k + 1) ^ 3 + (2 * k + 1) ^ 2 - 2 * (2 * k + 1) =
        8 * (2 * k ^ 3 + 3 * k ^ 2 + k + t) + 1 := by
      linarith [h, ht]
    rw [h8]
    omega

/-! ## Part 6: Distance-3 stabilizer concatenation exceeds unit distance (CEA §5, after eq. (65)) -/

omit [DecidableEq ι] in
/-- Concatenating any distance-3 stabilizer code (such as the `[[17, 1, 3]]` surface code or
Steane `[[7, 1, 3]]` code) with the square GKP qubit code yields distance at least `√(3/2) > 1`
(CEA §5, after eq. (65)). -/
theorem distGE_gkp_three (S : StabCode ι) (hdist : S.DistGE 3) :
    DistGE S.gkp (Real.sqrt (3 / 2)) ∧ (1 : ℝ) < Real.sqrt (3 / 2) := by
  refine ⟨by simpa using S.distGE_gkp hdist, ?_⟩
  have h : (1 : ℝ) ^ 2 < Real.sqrt (3 / 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg (3 / 2)]

end GKP
