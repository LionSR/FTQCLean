/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.RainsTheoremFourteen
import FTQCLean.Stabilizer.Generators

/-!
# Bell-pair correspondence between `((6m − 1, K ≥ 2, 2m + 1))` and pure `((6m, 1, 2m + 2))` codes

For any two-dimensional quantum code `Q` on `n` qubits (additive or nonadditive) with orthonormal
encoder `V : Matrix (ι → F2) F2 ℂ`, encoding half of a Bell pair produces the one-dimensional
quantum code `QCode.bellCode V` on `Option ι` (`n + 1` qubits) spanned by
`ψ(b, t) = (√2)⁻¹ V(t, b)`.

We prove the exact Shor–Laflamme enumerator identity for every `((n, 2))` code `Q`:
`A_{j+1}(Q_ψ) = A_{j+1}(Q) + (B_j(Q) − A_j(Q))` (`QCode.weightCoeff_bellCode_succ`),
which implies `Q_ψ.IsPure (d + 1) ↔ Q.IsPure d ∧ Q.weightCoeff d = 0` (`QCode.isPure_bellCode_iff`).
Conversely, every pure `((n + 1, 1, ≥ 2))` code on `Option ι` splits along qubit `none` as
`QCode.bellCode V` for a two-dimensional code `Q` on `ι`
(`QCode.exists_isometry_bellCode_eq_of_isPure_two`).

Combined with Rains's Theorem 14 (`FTQCLean/Quantum/Code/RainsTheoremFourteen.lean`) and Theorem 15
"Moreover" (`FTQCLean/Quantum/Code/RainsEvenSubcode.lean`), this yields for every `m ≥ 1`:

* **General (possibly impure / nonadditive) `↔` existence equivalence**
  (`QCode.exists_six_mul_sub_one_iff_exists_pure_six_mul`): an extremal `((6m − 1, K ≥ 2, 2m + 1))`
  code on `ι` exists if and only if a pure (hence Type II) `((6m, 1, 2m + 2))` code on `Option ι`
  exists.
* **Even-weight dual equality**
  (`QCode.dualWeightCoeff_eq_weightCoeff_of_even_of_card_eq_six_mul_sub_one`): for every
  `((6m − 1, K ≥ 2, 2m + 1))` code (additive or nonadditive), `B_j = A_j` for every even `j`.
* **Odd-weight nontrivial logicals**
  (`StabCode.odd_weight_of_mem_dual_notMem_hat_of_card_eq_six_mul_sub_one`): for every
  `[[6m − 1, k ≥ 1, 2m + 1]]` stabilizer code `S`, every element of `S^⊥ \ S` has odd weight.
* **Stabilizer Bell-extension / shortening `↔` equivalence**
  (`StabCode.exists_six_mul_sub_one_iff_exists_selfDual_six_mul`): an extremal
  `[[6m − 1, k ≥ 1, 2m + 1]]` stabilizer code on `ι` exists if and only if a self-dual Type II
  `[[6m, 0, 2m + 2]]` stabilizer code on `Option ι` exists.

Source: E. M. Rains, *Quantum shadow enumerators*, arXiv:quant-ph/9611001v2 (IEEE Trans. Inf.
Theory 45 (1999), 2361–2366), Theorems 14–15 and the Bell-encoding reduction.

## Main definitions

* `QCode.bellVec`, `QCode.bellMat`, `QCode.bellCode`: Bell-pair encoding of an isometry
  `V : Matrix (ι → F2) F2 ℂ` into a one-dimensional code on `Option ι`.

## Main statements

* `QCode.weightCoeff_bellCode_succ`: `A_{j+1}(bellCode V) = A_{j+1}(Q) + (B_j(Q) − A_j(Q))`.
* `QCode.isPure_bellCode_iff`: `(bellCode V).IsPure (d + 1) ↔ Q.IsPure d ∧ Q.weightCoeff d = 0`.
* `QCode.exists_isometry_bellCode_eq_of_isPure_two`: splitting a pure `((n + 1, 1, ≥ 2))` code.
* `QCode.exists_six_mul_sub_one_iff_exists_pure_six_mul`: `((6m−1, K≥2, 2m+1)) ↔ ((6m, 1, 2m+2))`.
* `QCode.dualWeightCoeff_eq_weightCoeff_of_even_of_card_eq_six_mul_sub_one`: `B_j = A_j` for even
  `j` on every `((6m − 1, K ≥ 2, 2m + 1))` code.
* `StabCode.odd_weight_of_mem_dual_notMem_hat_of_card_eq_six_mul_sub_one`: every nontrivial logical
  operator of a `[[6m − 1, k ≥ 1, 2m + 1]]` stabilizer code has odd weight.
* `StabCode.exists_six_mul_sub_one_iff_exists_selfDual_six_mul`:
  `[[6m − 1, k ≥ 1, 2m + 1]] ↔ [[6m, 0, 2m + 2]]`.
-/

open Finset Matrix Module

namespace RainsBell

section Split

variable {ι : Type*}

private theorem sum_f2 {M : Type*} [AddCommMonoid M] (f : F2 → M) :
    ∑ b : F2, f b = f 0 + f 1 := by
  rw [show (Finset.univ : Finset F2) = {0, 1} by decide, Finset.sum_pair (by decide)]

/-- Split a bit string on `Option ι` into its `none` bit and its `some` part. -/
def splitCfg : (Option ι → F2) ≃ F2 × (ι → F2) where
  toFun s := (s none, fun i => s (some i))
  invFun p := Option.elim' p.1 p.2
  left_inv s := funext fun o => by cases o <;> rfl
  right_inv p := by rcases p with ⟨b, t⟩; rfl

/-- Split a binary symplectic vector on `Option ι` into its `none` pair and its `some` vector. -/
def splitSymp : Symp (Option ι) F2 ≃ (F2 × F2) × Symp ι F2 where
  toFun w := ((w (Sum.inl none), w (Sum.inr none)),
    Symp.mk (fun i => w (Sum.inl (some i))) (fun i => w (Sum.inr (some i))))
  invFun p := Symp.mk (Option.elim' p.1.1 (Symp.x p.2)) (Option.elim' p.1.2 (Symp.z p.2))
  left_inv w := by
    ext x
    rcases x with o | o <;> cases o <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, v⟩
    apply Prod.ext
    · rfl
    · ext x; rcases x with i | i <;> rfl

/-- Linear equivalence version of `splitSymp`. -/
def splitSympLinear : Symp (Option ι) F2 ≃ₗ[F2] (F2 × F2) × Symp ι F2 where
  toEquiv := splitSymp
  map_add' u v := by
    apply Prod.ext
    · apply Prod.ext <;> rfl
    · ext x; rcases x with i | i <;> rfl
  map_smul' c u := by
    apply Prod.ext
    · apply Prod.ext <;> rfl
    · ext x; rcases x with i | i <;> rfl

@[simp] theorem splitSymp_symm_x_none (p : F2 × F2) (v : Symp ι F2) :
    Symp.x (splitSymp.symm (p, v)) none = p.1 := rfl

@[simp] theorem splitSymp_symm_z_none (p : F2 × F2) (v : Symp ι F2) :
    Symp.z (splitSymp.symm (p, v)) none = p.2 := rfl

@[simp] theorem splitSymp_symm_x_some (p : F2 × F2) (v : Symp ι F2) (i : ι) :
    Symp.x (splitSymp.symm (p, v)) (some i) = Symp.x v i := rfl

@[simp] theorem splitSymp_symm_z_some (p : F2 × F2) (v : Symp ι F2) (i : ι) :
    Symp.z (splitSymp.symm (p, v)) (some i) = Symp.z v i := rfl

theorem weight_splitSymp_symm [Fintype ι] (p : F2 × F2) (v : Symp ι F2) :
    Symp.weight (splitSymp.symm (p, v)) = (if p = (0, 0) then 0 else 1) + Symp.weight v := by
  classical
  simp only [Symp.weight, Symp.support, Finset.card_filter, Fintype.sum_option]
  congr 1
  rcases p with ⟨a, b⟩
  change (if a ≠ 0 ∨ b ≠ 0 then 1 else 0) = if (a, b) = (0, 0) then 0 else 1
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> decide

theorem numY_splitSymp_symm [Fintype ι] (p : F2 × F2) (v : Symp ι F2) :
    Pauli.numY (splitSymp.symm (p, v)) = (if p = (1, 1) then 1 else 0) + Pauli.numY v := by
  simp only [Pauli.numY, Finset.card_filter, Fintype.sum_option]
  congr 1
  rcases p with ⟨a, b⟩
  change (if a = 1 ∧ b = 1 then 1 else 0) = if (a, b) = (1, 1) then 1 else 0
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> decide

theorem form_splitSymp_symm [Fintype ι] (p q : F2 × F2) (u v : Symp ι F2) :
    Symp.form (splitSymp.symm (p, u)) (splitSymp.symm (q, v)) =
      (p.1 * q.2 + p.2 * q.1) + Symp.form u v := by
  have hneg : ∀ x : F2, -x = x := by decide
  simp only [Symp.form_apply, dotProduct, Fintype.sum_option, splitSymp_symm_x_none,
    splitSymp_symm_z_none, splitSymp_symm_x_some, splitSymp_symm_z_some, sub_eq_add_neg, hneg]
  ring

theorem I_pow_zmod4_val (k : ℕ) : Complex.I ^ (k : ZMod 4).val = Complex.I ^ k := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

/-- Action of `Pauli.sigma (splitSymp.symm (p, v))` on a state on `Option ι`. -/
theorem sigma_splitSymp_mulVec [Fintype ι] [DecidableEq ι] (p : F2 × F2) (v : Symp ι F2)
    (ψ : (Option ι → F2) → ℂ) (b : F2) (t : ι → F2) :
    (Pauli.sigma (splitSymp.symm (p, v)) *ᵥ ψ) (Option.elim' b t) =
      Complex.I ^ (if p = (1, 1) then 1 else 0) * (-1 : ℂ) ^ (p.2 * (b + p.1)).val *
        (Pauli.sigma v *ᵥ (fun t' => ψ (Option.elim' (b + p.1) t'))) t := by
  rw [Pauli.sigma, Pauli.toMatrix_mulVec_apply, Pauli.sigma, Pauli.toMatrix_mulVec_apply]
  simp only [Pauli.herm_x, Pauli.herm_z, Pauli.herm_phase, I_pow_zmod4_val, numY_splitSymp_symm,
    pow_add]
  have harg : Option.elim' b t + Symp.x (splitSymp.symm (p, v)) =
      Option.elim' (b + p.1) (t + Symp.x v) := by
    funext o
    cases o <;> rfl
  have hdot : Symp.z (splitSymp.symm (p, v)) ⬝ᵥ Option.elim' (b + p.1) (t + Symp.x v) =
      p.2 * (b + p.1) + Symp.z v ⬝ᵥ (t + Symp.x v) := by
    simp only [dotProduct, Fintype.sum_option, splitSymp_symm_z_none, splitSymp_symm_z_some,
      Option.elim'_none, Option.elim'_some]
  have hsign : ∀ x y : F2, (-1 : ℂ) ^ (x + y).val = (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val := by
    intro x y
    rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one y with rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · rw [show (1 : F2) + 1 = 0 by decide, show (0 : F2).val = 0 from rfl,
        show (1 : F2).val = 1 from rfl]
      norm_num
  rw [harg, hdot, hsign]
  ring

theorem parallelogram_four (m00 m01 m10 m11 : ℂ) :
    Complex.normSq ((1 / 2 : ℂ) * (m00 - m11)) +
      Complex.normSq ((1 / 2 : ℂ) * (m01 + m10)) +
      Complex.normSq ((1 / 2 : ℂ) * Complex.I * (-m01 + m10)) =
      (1 / 2 : ℝ) * (Complex.normSq m00 + Complex.normSq m01 +
        Complex.normSq m10 + Complex.normSq m11) -
        Complex.normSq ((1 / 2 : ℂ) * (m00 + m11)) := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
  ring

end Split

end RainsBell

namespace QCode

open Pauli RainsBell

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bell-pair encoded state `ψ(b, t) = (√2)⁻¹ V(t, b)` on `Option ι` for an isometry
`V : Matrix (ι → F2) F2 ℂ`. -/
noncomputable def bellVec (V : Matrix (ι → F2) F2 ℂ) : (Option ι → F2) → ℂ :=
  fun s => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * V (fun i => s (some i)) (s none)

/-- One-column encoder matrix of `bellVec V`. -/
noncomputable def bellMat (V : Matrix (ι → F2) F2 ℂ) : Matrix (Option ι → F2) Unit ℂ :=
  Matrix.of fun s _ => bellVec V s

/-- The one-dimensional Bell-encoded quantum code on `Option ι` associated to `V`. -/
noncomputable def bellCode (V : Matrix (ι → F2) F2 ℂ) : QCode (Option ι → F2) :=
  LinearMap.range (bellMat V).mulVecLin

theorem bellMat_isometry {V : Matrix (ι → F2) F2 ℂ} (hV : Vᴴ * V = 1) :
    (bellMat V)ᴴ * bellMat V = 1 := by
  ext a b
  cases a; cases b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, bellMat,
    Matrix.of_apply, bellVec]
  rw [← Equiv.sum_comp splitCfg.symm, Fintype.sum_prod_type]
  have hsq : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hcol : ∀ c : F2, ∑ t : ι → F2, star (V t c) * V t c = 1 := fun c => by
    have h := congrFun (congrFun hV c) c
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  calc
    ∑ c : F2, ∑ t : ι → F2,
        star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * V t c) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * V t c)
      = (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
          ∑ c : F2, ∑ t : ι → F2, star (V t c) * V t c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [star_mul']
        ring
    _ = (2 : ℂ)⁻¹ * ∑ c : F2, (1 : ℂ) := by
        rw [hsq]
        congr 1
        exact Finset.sum_congr rfl fun c _ => hcol c
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        norm_num

theorem finrank_bellCode {V : Matrix (ι → F2) F2 ℂ} (hV : Vᴴ * V = 1) :
    finrank ℂ (bellCode V) = 1 := by
  have hinj : Function.Injective (bellMat V).mulVecLin := fun x y h => by
    have h1 := congrArg ((bellMat V)ᴴ *ᵥ ·) h
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, bellMat_isometry hV] using h1
  rw [bellCode, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_unit]

theorem projMatrix_bellCode {V : Matrix (ι → F2) F2 ℂ} (hV : Vᴴ * V = 1) :
    (bellCode V).projMatrix = bellMat V * (bellMat V)ᴴ :=
  Submodule.projMatrix_eq_mul_conjTranspose (bellMat_isometry hV) rfl

theorem trace_sigma_mul_projMatrix_bellCode {V : Matrix (ι → F2) F2 ℂ} (hV : Vᴴ * V = 1)
    (p : F2 × F2) (v : Symp ι F2) :
    (sigma (splitSymp.symm (p, v)) * (bellCode V).projMatrix).trace =
      (1 / 2 : ℂ) * Complex.I ^ (if p = (1, 1) then 1 else 0) *
        ∑ b : F2, (-1 : ℂ) ^ (p.2 * (b + p.1)).val * (Vᴴ * sigma v * V) b (b + p.1) := by
  have htr : (sigma (splitSymp.symm (p, v)) * (bellCode V).projMatrix).trace =
      ∑ s : Option ι → F2,
        star (bellVec V s) * (sigma (splitSymp.symm (p, v)) *ᵥ bellVec V) s := by
    rw [projMatrix_bellCode hV, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace,
      Fintype.sum_unique]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, bellMat,
      Matrix.of_apply, Matrix.mulVec, dotProduct]
  rw [htr, ← Equiv.sum_comp splitCfg.symm, Fintype.sum_prod_type]
  have hsq : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hM : ∀ b b' : F2,
      ∑ t : ι → F2, star (V t b) * (sigma v *ᵥ fun t' => V t' b') t =
        (Vᴴ * sigma v * V) b b' := fun b b' => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    ring
  calc
    ∑ b : F2, ∑ t : ι → F2,
        star (bellVec V (Option.elim' b t)) *
          (sigma (splitSymp.symm (p, v)) *ᵥ bellVec V) (Option.elim' b t)
      = ∑ b : F2, ∑ t : ι → F2,
          (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            Complex.I ^ (if p = (1, 1) then 1 else 0) *
            (-1 : ℂ) ^ (p.2 * (b + p.1)).val *
            (star (V t b) * (sigma v *ᵥ fun t' => V t' (b + p.1)) t) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
        rw [sigma_splitSymp_mulVec]
        have hlin : (sigma v *ᵥ fun t' => bellVec V (Option.elim' (b + p.1) t')) t =
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (sigma v *ᵥ fun t' => V t' (b + p.1)) t := by
          simp only [bellVec, Option.elim'_none, Option.elim'_some, Matrix.mulVec, dotProduct,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun t' _ => by ring
        rw [hlin]
        simp only [bellVec, Option.elim'_none, Option.elim'_some, star_mul']
        ring
    _ = (1 / 2 : ℂ) * Complex.I ^ (if p = (1, 1) then 1 else 0) *
          ∑ b : F2, (-1 : ℂ) ^ (p.2 * (b + p.1)).val * (Vᴴ * sigma v * V) b (b + p.1) := by
        rw [hsq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hM b (b + p.1), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring

theorem trace_sigma_mul_projMatrix_bellCode_cases {V : Matrix (ι → F2) F2 ℂ} (hV : Vᴴ * V = 1)
    (v : Symp ι F2) :
    let M := Vᴴ * sigma v * V
    (sigma (splitSymp.symm ((0, 0), v)) * (bellCode V).projMatrix).trace =
        (1 / 2 : ℂ) * (M 0 0 + M 1 1) ∧
    (sigma (splitSymp.symm ((0, 1), v)) * (bellCode V).projMatrix).trace =
        (1 / 2 : ℂ) * (M 0 0 - M 1 1) ∧
    (sigma (splitSymp.symm ((1, 0), v)) * (bellCode V).projMatrix).trace =
        (1 / 2 : ℂ) * (M 0 1 + M 1 0) ∧
    (sigma (splitSymp.symm ((1, 1), v)) * (bellCode V).projMatrix).trace =
        (1 / 2 : ℂ) * Complex.I * (-M 0 1 + M 1 0) := by
  intro M
  have h11 : (1 : F2) + 1 = 0 := by decide
  have hv0 : (0 : F2).val = 0 := rfl
  have hv1 : (1 : F2).val = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [trace_sigma_mul_projMatrix_bellCode hV, sum_f2]
    simp only [show ((0 : F2), (0 : F2)) ≠ (1, 1) by decide, ite_false, pow_zero, mul_one,
      zero_mul, add_zero, hv0, one_mul]
    rfl
  · rw [trace_sigma_mul_projMatrix_bellCode hV, sum_f2]
    simp only [show ((0 : F2), (1 : F2)) ≠ (1, 1) by decide, ite_false, pow_zero, mul_one,
      one_mul, add_zero, hv0, hv1, pow_one, neg_one_mul, sub_eq_add_neg]
    rfl
  · rw [trace_sigma_mul_projMatrix_bellCode hV, sum_f2]
    simp only [show ((1 : F2), (0 : F2)) ≠ (1, 1) by decide, ite_false, pow_zero, mul_one,
      zero_mul, zero_add, h11, hv0, one_mul]
    rfl
  · rw [trace_sigma_mul_projMatrix_bellCode hV, sum_f2]
    simp only [ite_true, pow_one, one_mul, zero_add, h11, hv0, hv1, pow_zero, neg_one_mul]
    ring

theorem weightCoeff_bellCode_zero {V : Matrix (ι → F2) F2 ℂ} (hV : Vᴴ * V = 1) :
    (bellCode V).weightCoeff 0 = 1 := by
  have hne : bellCode V ≠ ⊥ := fun h => by
    have := finrank_bellCode hV; rw [h, finrank_bot] at this; omega
  exact weightCoeff_zero _ hne

/-- **Exact Bell-pair weight enumerator identity**: for every two-dimensional quantum code `Q`
(additive or nonadditive) with orthonormal encoder `V : Matrix (ι → F2) F2 ℂ`, the Bell-encoded
one-dimensional code `bellCode V` on `Option ι` satisfies
`A_{j+1}(bellCode V) = A_{j+1}(Q) + (B_j(Q) − A_j(Q))` for every `j : ℕ`. -/
theorem weightCoeff_bellCode_succ {Q : QCode (ι → F2)} {V : Matrix (ι → F2) F2 ℂ}
    (hV : Vᴴ * V = 1) (hQ : LinearMap.range V.mulVecLin = Q) (j : ℕ) :
    (bellCode V).weightCoeff (j + 1) =
      Q.weightCoeff (j + 1) + (Q.dualWeightCoeff j - Q.weightCoeff j) := by
  have hfinQ : finrank ℂ Q = 2 := by
    have hinj : Function.Injective V.mulVecLin := fun x y h => by
      have h1 := congrArg (Vᴴ *ᵥ ·) h
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hV] using h1
    rw [← hQ, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, ZMod.card]
  have hprojQ : Q.projMatrix = V * Vᴴ := Submodule.projMatrix_eq_mul_conjTranspose hV hQ
  have htraceQ : ∀ v : Symp ι F2,
      (sigma v * Q.projMatrix).trace =
        (Vᴴ * sigma v * V) 0 0 + (Vᴴ * sigma v * V) 1 1 := fun v => by
    rw [hprojQ, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace, sum_f2]
    simp only [Matrix.diag_apply, Matrix.mul_assoc]
  have hdualQ : ∀ v : Symp ι F2,
      (sigma v * Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace.re =
        Complex.normSq ((Vᴴ * sigma v * V) 0 0) + Complex.normSq ((Vᴴ * sigma v * V) 0 1) +
        Complex.normSq ((Vᴴ * sigma v * V) 1 0) + Complex.normSq ((Vᴴ * sigma v * V) 1 1) := by
    intro v
    set M := Vᴴ * sigma v * V
    have hMH : Mᴴ = M := by
      simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        conjTranspose_sigma, Matrix.mul_assoc]
    have htr : (sigma v * Q.projMatrix * (sigma v)ᴴ * Q.projMatrix).trace = (Mᴴ * M).trace := by
      rw [hprojQ, conjTranspose_sigma, hMH]
      have h1 : sigma v * (V * Vᴴ) * sigma v * (V * Vᴴ) =
          (sigma v * V * (Vᴴ * sigma v * V)) * Vᴴ := by simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      simp only [M, Matrix.mul_assoc]
    rw [htr, Matrix.trace, sum_f2]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, sum_f2,
      Complex.add_re]
    have hnorm : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    simp only [hnorm]
    ring
  rw [weightCoeff, finrank_bellCode hV]
  simp only [Nat.cast_one, one_pow, inv_one, one_mul]
  have hsplitSum :
      ∑ w : Symp (Option ι) F2 with Symp.weight w = j + 1,
          Complex.normSq (sigma w * (bellCode V).projMatrix).trace =
        (∑ v : Symp ι F2 with Symp.weight v = j + 1,
          Complex.normSq (sigma (splitSymp.symm ((0, 0), v)) * (bellCode V).projMatrix).trace) +
        ∑ v : Symp ι F2 with Symp.weight v = j,
          (Complex.normSq (sigma (splitSymp.symm ((0, 1), v)) * (bellCode V).projMatrix).trace +
           Complex.normSq (sigma (splitSymp.symm ((1, 0), v)) * (bellCode V).projMatrix).trace +
           Complex.normSq
             (sigma (splitSymp.symm ((1, 1), v)) * (bellCode V).projMatrix).trace) := by
    rw [Finset.sum_filter, ← Equiv.sum_comp splitSymp.symm, Fintype.sum_prod_type]
    have hsumP : ∀ f : F2 × F2 → ℝ,
        ∑ p : F2 × F2, f p = f (0, 0) + (f (0, 1) + f (1, 0) + f (1, 1)) := fun f => by
      rw [Fintype.sum_prod_type, sum_f2, sum_f2, sum_f2]
      ring
    rw [hsumP]
    simp only [weight_splitSymp_symm, ite_true, zero_add,
      show ((0 : F2), (1 : F2)) ≠ (0, 0) by decide,
      show ((1 : F2), (0 : F2)) ≠ (0, 0) by decide,
      show ((1 : F2), (1 : F2)) ≠ (0, 0) by decide,
      ite_false, show ∀ n : ℕ, (1 + n = j + 1 ↔ n = j) from fun n => by omega]
    rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [hsplitSum]
  have hpart1 :
      ∑ v : Symp ι F2 with Symp.weight v = j + 1,
          Complex.normSq (sigma (splitSymp.symm ((0, 0), v)) * (bellCode V).projMatrix).trace =
        Q.weightCoeff (j + 1) := by
    rw [weightCoeff, hfinQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [(trace_sigma_mul_projMatrix_bellCode_cases hV v).1, ← htraceQ v, map_mul]
    norm_num [Complex.normSq_apply]
  have hpart2 :
      ∑ v : Symp ι F2 with Symp.weight v = j,
          (Complex.normSq (sigma (splitSymp.symm ((0, 1), v)) * (bellCode V).projMatrix).trace +
           Complex.normSq (sigma (splitSymp.symm ((1, 0), v)) * (bellCode V).projMatrix).trace +
           Complex.normSq (sigma (splitSymp.symm ((1, 1), v)) * (bellCode V).projMatrix).trace) =
        Q.dualWeightCoeff j - Q.weightCoeff j := by
    rw [dualWeightCoeff, weightCoeff, hfinQ, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨_, h01, h10, h11⟩ := trace_sigma_mul_projMatrix_bellCode_cases hV v
    rw [h01, h10, h11, parallelogram_four, ← hdualQ v, ← htraceQ v, map_mul]
    norm_num [Complex.normSq_apply]
  rw [hpart1, hpart2]

/-- Purity of the Bell-encoded code `bellCode V` to distance `d + 1` is equivalent to purity of `Q`
to distance `d` together with `A_d(Q) = 0`. -/
theorem isPure_bellCode_iff {Q : QCode (ι → F2)} {V : Matrix (ι → F2) F2 ℂ}
    (hV : Vᴴ * V = 1) (hQ : LinearMap.range V.mulVecLin = Q) {d : ℕ} (hd : 1 ≤ d) :
    (bellCode V).IsPure (d + 1) ↔ Q.IsPure d ∧ Q.weightCoeff d = 0 := by
  have hK1 : finrank ℂ (bellCode V) = 1 := finrank_bellCode hV
  have hPureEq : (bellCode V).IsPure (d + 1) ↔
      ∀ j, 0 < j → j < d + 1 → (bellCode V).weightCoeff j = 0 := by
    rw [isPure_iff_dualWeightCoeff]
    refine ⟨fun h j hj hjd => ?_, fun h j hj hjd => ?_⟩
    · rw [← (bellCode V).dualWeightCoeff_eq_weightCoeff_of_finrank_eq_one hK1]; exact h j hj hjd
    · rw [(bellCode V).dualWeightCoeff_eq_weightCoeff_of_finrank_eq_one hK1]; exact h j hj hjd
  rw [hPureEq]
  constructor
  · intro h
    have hstep : ∀ k < d, Q.weightCoeff (k + 1) = 0 ∧ Q.dualWeightCoeff k = Q.weightCoeff k := by
      intro k hk
      have h0 := h (k + 1) (Nat.succ_pos k) (by omega)
      rw [weightCoeff_bellCode_succ hV hQ k] at h0
      have ha : 0 ≤ Q.weightCoeff (k + 1) := Q.weightCoeff_nonneg (k + 1)
      have hb : 0 ≤ Q.dualWeightCoeff k - Q.weightCoeff k :=
        sub_nonneg.2 (Q.weightCoeff_le_dualWeightCoeff k)
      exact ⟨by linarith, by linarith⟩
    refine ⟨fun j hj hjd => ?_, (hstep (d - 1) (by omega)).1 |> fun hx => by
      rwa [Nat.sub_add_cancel hd] at hx⟩
    have hAj : Q.weightCoeff j = 0 := by
      have := (hstep (j - 1) (by omega)).1
      rwa [Nat.sub_add_cancel hj] at this
    exact ⟨hAj, (hstep j hjd).2.trans hAj⟩
  · rintro ⟨hQp, hAd⟩ j hj hjd
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [weightCoeff_bellCode_succ hV hQ k]
    have hAk1 : Q.weightCoeff (k + 1) = 0 := by
      by_cases hk : k + 1 < d
      · exact (hQp (k + 1) (Nat.succ_pos k) hk).1
      · have : k + 1 = d := by omega
        rwa [this]
    have hBA : Q.dualWeightCoeff k = Q.weightCoeff k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact Q.weightCoeff_zero_eq_dualWeightCoeff_zero.symm
      · rw [(hQp k hk0 (by omega)).1, (hQp k hk0 (by omega)).2]
    rw [hAk1, hBA, sub_self, add_zero]

/-- **Splitting a pure `((n + 1, 1, ≥ 2))` code**: every one-dimensional code `Q'` on `Option ι`
that is pure to distance `2` is the Bell encoding `bellCode V` of a two-dimensional code `Q` on
`ι`. -/
theorem exists_isometry_bellCode_eq_of_isPure_two {Q' : QCode (Option ι → F2)}
    (hK : finrank ℂ Q' = 1) (hPure : Q'.IsPure 2) :
    ∃ (Q : QCode (ι → F2)) (V : Matrix (ι → F2) F2 ℂ),
      Vᴴ * V = 1 ∧ LinearMap.range V.mulVecLin = Q ∧ finrank ℂ Q = 2 ∧ bellCode V = Q' := by
  obtain ⟨U₀, hU₀, hQ'⟩ := Submodule.exists_isometry_range_eq Q'
  let e1 : Unit ≃ Fin (finrank ℂ Q') :=
    { toFun := fun _ => ⟨0, by omega⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun x => Fin.ext (by omega) }
  set ψ : (Option ι → F2) → ℂ := fun s => U₀ s (e1 ())
  have hψ_norm : ∑ s : Option ι → F2, star (ψ s) * ψ s = 1 := by
    have h := congrFun (congrFun hU₀ (e1 ())) (e1 ())
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, ψ] using h
  set V : Matrix (ι → F2) F2 ℂ :=
    Matrix.of fun t b => ((Real.sqrt 2 : ℝ) : ℂ) * ψ (Option.elim' b t)
  have hbell_eq : bellVec V = ψ := by
    funext s
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    simp only [bellVec, V, Matrix.of_apply]
    have hs : Option.elim' (s none) (fun i => s (some i)) = s :=
      funext fun o => by cases o <;> rfl
    rw [hs, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hbellMat_iso : (bellMat V)ᴴ * bellMat V = 1 := by
    ext a b; cases a; cases b
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, bellMat, hbell_eq] using hψ_norm
  have hbellCode_eq : bellCode V = Q' := by
    rw [bellCode, ← hQ']
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨c, rfl⟩
      refine ⟨fun _ => c (), ?_⟩
      funext s
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bellMat, Matrix.of_apply,
        hbell_eq, Fintype.sum_unique]
      rw [Finset.sum_eq_single (e1 ())]
      · intro j _ hj; exact absurd (Fin.ext (by omega)) hj
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hinj : Function.Injective (bellMat V).mulVecLin := fun x y h => by
        have h1 := congrArg ((bellMat V)ᴴ *ᵥ ·) h
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hbellMat_iso] using h1
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_unit, hQ', hK]
  have hprojQ' : Q'.projMatrix = bellMat V * (bellMat V)ᴴ :=
    Submodule.projMatrix_eq_mul_conjTranspose hbellMat_iso hbellCode_eq
  have htr0 : ∀ p : F2 × F2,
      (sigma (splitSymp.symm (p, 0)) * Q'.projMatrix).trace =
        (1 / 2 : ℂ) * Complex.I ^ (if p = (1, 1) then 1 else 0) *
          ∑ b : F2, (-1 : ℂ) ^ (p.2 * (b + p.1)).val * (Vᴴ * V) b (b + p.1) := by
    intro p
    have htr : (sigma (splitSymp.symm (p, 0)) * Q'.projMatrix).trace =
        ∑ s : Option ι → F2,
          star (bellVec V s) * (sigma (splitSymp.symm (p, 0)) *ᵥ bellVec V) s := by
      rw [hprojQ', ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace, Fintype.sum_unique]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, bellMat,
        Matrix.of_apply, Matrix.mulVec, dotProduct]
    rw [htr, ← Equiv.sum_comp splitCfg.symm, Fintype.sum_prod_type]
    have hsq : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hsig0 : sigma (0 : Symp ι F2) = 1 := by
      have h0 : herm (0 : Symp ι F2) = 1 := by ext <;> simp [herm, numY]
      rw [sigma, h0, map_one]
    calc
      ∑ b : F2, ∑ t : ι → F2,
          star (bellVec V (Option.elim' b t)) *
            (sigma (splitSymp.symm (p, 0)) *ᵥ bellVec V) (Option.elim' b t)
        = ∑ b : F2, ∑ t : ι → F2,
            (1 / 2 : ℂ) * Complex.I ^ (if p = (1, 1) then 1 else 0) *
              (-1 : ℂ) ^ (p.2 * (b + p.1)).val * (star (V t b) * V t (b + p.1)) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
          rw [sigma_splitSymp_mulVec, hsig0, Matrix.one_mulVec]
          simp only [bellVec, Option.elim'_none, Option.elim'_some, star_mul']
          have : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * star (V t b) *
              (Complex.I ^ (if p = (1, 1) then 1 else 0) * (-1 : ℂ) ^ (p.2 * (b + p.1)).val *
                (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * V t (b + p.1))) =
              (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
                Complex.I ^ (if p = (1, 1) then 1 else 0) * (-1 : ℂ) ^ (p.2 * (b + p.1)).val *
                (star (V t b) * V t (b + p.1)) := by ring
          rw [this, hsq]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [Matrix.conjTranspose_apply]
          ring
  have hzero : ∀ p : F2 × F2, p ≠ (0, 0) →
      (sigma (splitSymp.symm (p, 0)) * Q'.projMatrix).trace = 0 := by
    intro p hp
    have hwt : Symp.weight (splitSymp.symm (p, (0 : Symp ι F2))) = 1 := by
      rw [weight_splitSymp_symm, Symp.weight_zero]; simp only [hp, ite_false]
    have hne : Q' ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK; omega
    by_contra htr
    have hpos := weightCoeff_pos_of_trace_ne_zero Q' hne htr
    rw [hwt, (hPure 1 (by omega) (by omega)).1] at hpos
    exact lt_irrefl 0 hpos
  have h11f2 : (1 : F2) + 1 = 0 := by decide
  have hv0 : (0 : F2).val = 0 := rfl
  have hv1 : (1 : F2).val = 1 := rfl
  have h00 : (Vᴴ * V) 0 0 + (Vᴴ * V) 1 1 = 2 := by
    have htr1 : (sigma (splitSymp.symm ((0, 0), 0)) * Q'.projMatrix).trace = 1 := by
      have hw0 : splitSymp.symm ((0, 0), (0 : Symp ι F2)) = 0 := by
        ext x; rcases x with o | o <;> cases o <;> rfl
      have hh0 : herm (0 : Symp (Option ι) F2) = 1 := by ext <;> simp [herm, numY]
      rw [hw0, sigma, hh0, map_one, Matrix.one_mul, trace_projMatrix_eq, hK, Nat.cast_one]
    have h := htr0 (0, 0)
    rw [htr1, sum_f2] at h
    simp only [show ((0 : F2), (0 : F2)) ≠ (1, 1) by decide, ite_false, pow_zero, mul_one,
      zero_mul, add_zero, hv0, one_mul] at h
    linear_combination -2 * h
  have h01 : (Vᴴ * V) 0 0 - (Vᴴ * V) 1 1 = 0 := by
    have h := htr0 (0, 1)
    rw [hzero (0, 1) (by decide), sum_f2] at h
    simp only [show ((0 : F2), (1 : F2)) ≠ (1, 1) by decide, ite_false, pow_zero, mul_one,
      one_mul, add_zero, hv0, hv1, pow_one, neg_one_mul] at h
    linear_combination -2 * h
  have h10 : (Vᴴ * V) 0 1 + (Vᴴ * V) 1 0 = 0 := by
    have h := htr0 (1, 0)
    rw [hzero (1, 0) (by decide), sum_f2] at h
    simp only [show ((1 : F2), (0 : F2)) ≠ (1, 1) by decide, ite_false, pow_zero, mul_one,
      zero_mul, zero_add, h11f2, hv0, one_mul] at h
    linear_combination -2 * h
  have h11 : -(Vᴴ * V) 0 1 + (Vᴴ * V) 1 0 = 0 := by
    have h := htr0 (1, 1)
    rw [hzero (1, 1) (by decide), sum_f2] at h
    simp only [ite_true, pow_one, one_mul, zero_add, h11f2, hv0, hv1, pow_zero, neg_one_mul] at h
    have h2 : Complex.I * (-(Vᴴ * V) 0 1 + (Vᴴ * V) 1 0) = 0 := by linear_combination -2 * h
    exact (mul_eq_zero.1 h2).resolve_left Complex.I_ne_zero
  have hV_iso : Vᴴ * V = 1 := by
    ext a b
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · simp only [Matrix.one_apply_eq]; linear_combination (h00 + h01) / 2
    · simp only [Matrix.one_apply_ne (by decide : (0 : F2) ≠ 1)]
      linear_combination (h10 - h11) / 2
    · simp only [Matrix.one_apply_ne (by decide : (1 : F2) ≠ 0)]
      linear_combination (h10 + h11) / 2
    · simp only [Matrix.one_apply_eq]; linear_combination (h00 - h01) / 2
  have hinjV : Function.Injective V.mulVecLin := fun x y h => by
    have h1 := congrArg (Vᴴ *ᵥ ·) h
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hV_iso] using h1
  refine ⟨LinearMap.range V.mulVecLin, V, hV_iso, rfl, ?_, hbellCode_eq⟩
  rw [LinearMap.finrank_range_of_inj hinjV, Module.finrank_pi, ZMod.card]

/-- Every `((6m − 1, K ≥ 2, 2m + 1))` quantum code (impure and nonadditive included) yields a pure
Type II `((6m, 1, 2m + 2))` code on `Option ι` via Bell-pair encoding, with exact weight-enumerator
relation `A_{j+1}(Q') = A_{j+1}(Q) + (B_j(Q) − A_j(Q))`. -/
theorem exists_pure_six_mul_of_six_mul_sub_one (Q : QCode (ι → F2)) (m : ℕ) (hm : 1 ≤ m)
    (hn : Fintype.card ι = 6 * m - 1) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * m + 1)) :
    ∃ Q' : QCode (Option ι → F2),
      finrank ℂ Q' = 1 ∧
      Q'.IsPure (2 * m + 2) ∧
      (∀ j, Odd j → Q'.weightCoeff j = 0) ∧
      (∀ j, Q'.weightCoeff (j + 1) =
        Q.weightCoeff (j + 1) + (Q.dualWeightCoeff j - Q.weightCoeff j)) := by
  have hK2 : finrank ℂ Q = 2 := Q.finrank_eq_two_of_card_eq_six_mul_sub_one m hm hn hK hd
  have hPure : Q.IsPure (2 * m + 1) := Q.isPure_of_card_eq_six_mul_sub_one m hm hn hK hd
  have hAodd : Q.weightCoeff (2 * m + 1) = 0 :=
    Q.weightCoeff_eq_zero_of_odd_of_card_eq_six_mul_sub_one m hm hn hK hd ⟨m, rfl⟩
  obtain ⟨U₀, hU₀, hQU₀⟩ := Submodule.exists_isometry_range_eq Q
  let e2 : F2 ≃ Fin (finrank ℂ Q) :=
    { toFun := fun b => ⟨b.val, by have := b.val_lt; omega⟩
      invFun := fun i => (i.val : F2)
      left_inv := fun b => by rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> rfl
      right_inv := fun i => by
        rcases i with ⟨k, hk⟩
        have hk2 : k < 2 := by omega
        apply Fin.ext
        interval_cases k <;> rfl }
  set V : Matrix (ι → F2) F2 ℂ := U₀.submatrix id e2
  have hV : Vᴴ * V = 1 := by
    ext a b
    have h := congrFun (congrFun hU₀ (e2 a)) (e2 b)
    simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, e2.injective.eq_iff]
      using h
  have hQV : LinearMap.range V.mulVecLin = Q := by
    rw [← hQU₀]
    ext ψ
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c ∘ e2.symm, ?_⟩
      funext t
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, V, Matrix.submatrix_apply,
        id_eq, Function.comp_apply]
      rw [← Equiv.sum_comp e2]
      simp
    · rintro ⟨c, rfl⟩
      refine ⟨c ∘ e2, ?_⟩
      funext t
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, V, Matrix.submatrix_apply,
        id_eq, Function.comp_apply]
      exact Equiv.sum_comp e2 (fun j => U₀ t j * c j)
  have hPure' : (bellCode V).IsPure (2 * m + 2) :=
    (isPure_bellCode_iff hV hQV (by omega)).2 ⟨hPure, hAodd⟩
  have hn' : Fintype.card (Option ι) = 6 * m := by rw [Fintype.card_option, hn]; omega
  have hEven' : ∀ j, Odd j → (bellCode V).weightCoeff j = 0 :=
    ((bellCode V).even_and_shadow_eq_of_isPure_six_mul m hm hn' (finrank_bellCode hV) hPure').1
  exact ⟨bellCode V, finrank_bellCode hV, hPure', hEven', weightCoeff_bellCode_succ hV hQV⟩

/-- **Exact `↔` existence equivalence for general (possibly impure / nonadditive) extremal codes**
(Rains, quant-ph/9611001, v2, Theorems 14–15): for every `m ≥ 1`, an extremal
`((6m − 1, K ≥ 2, 2m + 1))` quantum code on `ι` exists if and only if a pure `((6m, 1, 2m + 2))`
quantum code on `Option ι` exists. -/
theorem exists_six_mul_sub_one_iff_exists_pure_six_mul (m : ℕ) (hm : 1 ≤ m)
    (hn : Fintype.card ι = 6 * m - 1) :
    (∃ Q : QCode (ι → F2), 2 ≤ finrank ℂ Q ∧ DistGE (X := fun _ : ι => F2) Q (2 * m + 1)) ↔
      ∃ Q' : QCode (Option ι → F2), finrank ℂ Q' = 1 ∧ Q'.IsPure (2 * m + 2) := by
  constructor
  · rintro ⟨Q, hK, hd⟩
    obtain ⟨Q', hK', hPure', _, _⟩ := exists_pure_six_mul_of_six_mul_sub_one Q m hm hn hK hd
    exact ⟨Q', hK', hPure'⟩
  · rintro ⟨Q', hK', hPure'⟩
    have hPure2 : Q'.IsPure 2 := fun j hj h2 => hPure' j hj (by omega)
    obtain ⟨Q, V, hV, hQV, hK2, rfl⟩ := exists_isometry_bellCode_eq_of_isPure_two hK' hPure2
    have hPureQ : Q.IsPure (2 * m + 1) := ((isPure_bellCode_iff hV hQV (by omega)).1 hPure').1
    exact ⟨Q, by omega, hPureQ.distGE⟩

/-- **Even-weight dual equality for every `((6m − 1, K ≥ 2, 2m + 1))` code** (additive or
nonadditive): for every `m ≥ 1` and every even `j`, `B_j = A_j`. -/
theorem dualWeightCoeff_eq_weightCoeff_of_even_of_card_eq_six_mul_sub_one (Q : QCode (ι → F2))
    (m : ℕ) (hm : 1 ≤ m) (hn : Fintype.card ι = 6 * m - 1) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * m + 1)) {j : ℕ} (hj : Even j) :
    Q.dualWeightCoeff j = Q.weightCoeff j := by
  obtain ⟨Q', _, _, hEven', hRel⟩ := exists_pure_six_mul_of_six_mul_sub_one Q m hm hn hK hd
  have h0 : Q'.weightCoeff (j + 1) = 0 := hEven' (j + 1) (by
    obtain ⟨k, rfl⟩ := hj; exact ⟨k, by omega⟩)
  rw [hRel j] at h0
  have ha : 0 ≤ Q.weightCoeff (j + 1) := Q.weightCoeff_nonneg (j + 1)
  have hb : 0 ≤ Q.dualWeightCoeff j - Q.weightCoeff j :=
    sub_nonneg.2 (Q.weightCoeff_le_dualWeightCoeff j)
  linarith

end QCode

namespace StabCode

open RainsBell

variable {ι : Type*} [Fintype ι]

/-- **Every nontrivial logical operator of a `[[6m − 1, k ≥ 1, 2m + 1]]` stabilizer code has odd
weight**: for every `m ≥ 1` and every `v ∈ Symp.dual S.hat \ S.hat`, `Odd (Symp.weight v)`. -/
theorem odd_weight_of_mem_dual_notMem_hat_of_card_eq_six_mul_sub_one (S : StabCode ι) (m : ℕ)
    (hm : 1 ≤ m) (hn : Fintype.card ι = 6 * m - 1) (hk : 1 ≤ S.numLogical)
    (hd : S.DistGE (2 * m + 1)) {v : Symp ι F2} (hvDual : v ∈ Symp.dual S.hat)
    (hvNot : v ∉ S.hat) : Odd (Symp.weight v) := by
  classical
  by_contra hnotOdd
  have hEven : Even (Symp.weight v) := Nat.not_odd_iff_even.1 hnotOdd
  have hK : 2 ≤ finrank ℂ S.codeSpace := by
    rw [S.finrank_codeSpace]
    exact Nat.le_self_pow (by omega) 2
  have hdQ : QCode.DistGE (X := fun _ : ι => F2) S.codeSpace (2 * m + 1) :=
    S.distGE_codeSpace_iff.2 hd
  have heq := QCode.dualWeightCoeff_eq_weightCoeff_of_even_of_card_eq_six_mul_sub_one
    S.codeSpace m hm hn hK hdQ hEven
  rw [S.dualWeightCoeff_codeSpace, S.weightCoeff_codeSpace] at heq
  have hncard : S.dualWeightCount (Symp.weight v) = S.weightCount (Symp.weight v) := by
    exact_mod_cast heq
  have hsub : {w : Symp ι F2 | w ∈ S.hat ∧ Symp.weight w = Symp.weight v} ⊆
      {w : Symp ι F2 | w ∈ Symp.dual S.hat ∧ Symp.weight w = Symp.weight v} :=
    fun w hw => ⟨S.isIsotropic_hat hw.1, hw.2⟩
  have hssub : {w : Symp ι F2 | w ∈ S.hat ∧ Symp.weight w = Symp.weight v} ⊂
      {w : Symp ι F2 | w ∈ Symp.dual S.hat ∧ Symp.weight w = Symp.weight v} :=
    Set.ssubset_iff_subset_ne.2 ⟨hsub, fun h => by
      have hv : v ∈ {w : Symp ι F2 | w ∈ Symp.dual S.hat ∧ Symp.weight w = Symp.weight v} :=
        ⟨hvDual, rfl⟩
      rw [← h] at hv
      exact hvNot hv.1⟩
  have hlt : S.weightCount (Symp.weight v) < S.dualWeightCount (Symp.weight v) :=
    Set.ncard_lt_ncard hssub (Set.toFinite _)
  omega

/-- Every `[[6m − 1, k ≥ 1, 2m + 1]]` stabilizer code extends to a self-dual Type II
`[[6m, 0, 2m + 2]]` stabilizer code on `Option ι`. -/
theorem exists_selfDual_six_mul_of_six_mul_sub_one (S : StabCode ι) (m : ℕ) (hm : 1 ≤ m)
    (hn : Fintype.card ι = 6 * m - 1) (hk : 1 ≤ S.numLogical) (hd : S.DistGE (2 * m + 1)) :
    ∃ C : StabCode (Option ι),
      C.numLogical = 0 ∧
      (∀ w ∈ C.hat, Even (Symp.weight w)) ∧
      (∀ w ∈ C.hat, w ≠ 0 → 2 * m + 2 ≤ Symp.weight w) ∧
      (∀ v : Symp ι F2, splitSymp.symm ((0, 0), v) ∈ C.hat ↔ v ∈ S.hat) := by
  classical
  obtain ⟨hk1, _, _, C0, _, _, _, hC0d, _, hEvenSymp⟩ :=
    S.exists_selfDual_evenSubcode_of_card_eq_six_mul_sub_one m hm hn hk hd
  have hRankS : finrank F2 S.hat = 6 * m - 2 := by
    have := S.rank_add_numLogical; rw [rank] at this; omega
  have hRankDual : finrank F2 (Symp.dual S.hat) = 6 * m := by
    have := Symp.finrank_add_finrank_dual S.hat; omega
  have hne : S.hat ≠ Symp.dual S.hat := fun h => by rw [h] at hRankS; omega
  have hnotLe : ¬ Symp.dual S.hat ≤ S.hat := fun h => hne (le_antisymm S.isIsotropic_hat h)
  obtain ⟨xBar, hxDual, hxNot⟩ := not_le_iff_exists_mem_notMem.1 hnotLe
  have hxNotDD : xBar ∉ Symp.dual (Symp.dual S.hat) := by rwa [Symp.dual_dual]
  rw [Symp.mem_dual] at hxNotDD
  push Not at hxNotDD
  obtain ⟨zBar, hzDual, hxz_ne⟩ := hxNotDD
  have hxz : Symp.form xBar zBar = 1 := by
    rw [Symp.form_comm]; exact F2.eq_one_of_ne_zero hxz_ne
  let φ : (F2 × F2) × S.hat →ₗ[F2] Symp (Option ι) F2 :=
    { toFun := fun q => splitSympLinear.symm (q.1, q.1.1 • xBar + q.1.2 • zBar + q.2.val)
      map_add' := fun q₁ q₂ => by
        rw [← map_add]; congr 1; apply Prod.ext
        · rfl
        · simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]; abel
      map_smul' := fun c q => by
        rw [← map_smul]; congr 1; apply Prod.ext
        · rfl
        · simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_add, smul_smul,
            smul_eq_mul, RingHom.id_apply] }
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ h
    have h1 := splitSympLinear.symm.injective h
    obtain ⟨hp, hv⟩ := Prod.mk.inj h1
    rw [hp] at hv
    exact Prod.ext hp (Subtype.ext (add_left_cancel hv))
  set V : Submodule F2 (Symp (Option ι) F2) := LinearMap.range φ
  have hViso : Symp.IsIsotropic V := by
    rw [Symp.isIsotropic_iff]
    rintro _ ⟨⟨⟨a₁, b₁⟩, ⟨s₁, hs₁⟩⟩, rfl⟩ _ ⟨⟨⟨a₂, b₂⟩, ⟨s₂, hs₂⟩⟩, rfl⟩
    change Symp.form (splitSymp.symm ((a₁, b₁), a₁ • xBar + b₁ • zBar + s₁))
      (splitSymp.symm ((a₂, b₂), a₂ • xBar + b₂ • zBar + s₂)) = 0
    rw [form_splitSymp_symm]
    have hs1x : Symp.form s₁ xBar = 0 := Symp.mem_dual.1 hxDual s₁ hs₁
    have hs1z : Symp.form s₁ zBar = 0 := Symp.mem_dual.1 hzDual s₁ hs₁
    have hs2x : Symp.form xBar s₂ = 0 := by rw [Symp.form_comm]; exact Symp.mem_dual.1 hxDual s₂ hs₂
    have hs2z : Symp.form zBar s₂ = 0 := by rw [Symp.form_comm]; exact Symp.mem_dual.1 hzDual s₂ hs₂
    have hs12 : Symp.form s₁ s₂ = 0 := Symp.isIsotropic_iff.1 S.isIsotropic_hat s₁ hs₁ s₂ hs₂
    have hzx : Symp.form zBar xBar = 1 := by rw [Symp.form_comm]; exact hxz
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Symp.form_self, hs1x, hs1z, hs2x, hs2z, hs12, hxz, hzx]
    ring_nf
    have h2 : (2 : F2) = 0 := by decide
    simp [h2]
  obtain ⟨C, hChat⟩ := StabCode.exists_hat_eq hViso
  have hRankC : C.rank = 6 * m := by
    rw [rank, hChat, LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_self, hRankS]
    omega
  have hCk : C.numLogical = 0 := by
    have := C.rank_add_numLogical; rw [Fintype.card_option] at this; omega
  have hnonS : ∀ (a b : F2) (s : Symp ι F2), s ∈ S.hat → (a, b) ≠ (0, 0) →
      a • xBar + b • zBar + s ∈ Symp.dual S.hat ∧ a • xBar + b • zBar + s ∉ S.hat := by
    intro a b s hs hab
    have hmem : a • xBar + b • zBar + s ∈ Symp.dual S.hat :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ a hxDual)
        (Submodule.smul_mem _ b hzDual)) (S.isIsotropic_hat hs)
    refine ⟨hmem, fun hIn => hab ?_⟩
    have ha : a = 0 := by
      have hz := Symp.mem_dual.1 hzDual _ hIn
      have hsz : Symp.form s zBar = 0 := Symp.mem_dual.1 hzDual s hs
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        Symp.form_self, hsz, hxz, mul_one, mul_zero, add_zero] at hz
      exact hz
    have hb : b = 0 := by
      have hx := Symp.mem_dual.1 hxDual _ hIn
      have hsx : Symp.form s xBar = 0 := Symp.mem_dual.1 hxDual s hs
      have hzx : Symp.form zBar xBar = 1 := by rw [Symp.form_comm]; exact hxz
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        Symp.form_self, hsx, hzx, mul_one, mul_zero, zero_add, add_zero] at hx
      exact hx
    exact Prod.ext ha hb
  refine ⟨C, hCk, ?_, ?_, ?_⟩
  · intro w hw
    rw [hChat] at hw
    obtain ⟨⟨⟨a, b⟩, ⟨s, hs⟩⟩, rfl⟩ := hw
    change Even (Symp.weight (splitSymp.symm ((a, b), a • xBar + b • zBar + s)))
    rw [weight_splitSymp_symm]
    by_cases hab : (a, b) = (0, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      simp only [ite_true, zero_add, zero_smul, add_zero]
      exact ((hEvenSymp s).1 hs).2
    · simp only [hab, ite_false]
      obtain ⟨hmem, hnot⟩ := hnonS a b s hs hab
      have hodd := S.odd_weight_of_mem_dual_notMem_hat_of_card_eq_six_mul_sub_one m hm hn hk hd
        hmem hnot
      obtain ⟨k, hk'⟩ := hodd
      exact ⟨k + 1, by omega⟩
  · intro w hw hw0
    rw [hChat] at hw
    obtain ⟨⟨⟨a, b⟩, ⟨s, hs⟩⟩, rfl⟩ := hw
    change 2 * m + 2 ≤ Symp.weight (splitSymp.symm ((a, b), a • xBar + b • zBar + s))
    rw [weight_splitSymp_symm]
    by_cases hab : (a, b) = (0, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      simp only [ite_true, zero_add, zero_smul, add_zero]
      have hs0 : s ≠ 0 := fun h => hw0 (by
        change splitSympLinear.symm ((0, 0), (0 : F2) • xBar + (0 : F2) • zBar + s) = 0
        rw [h, zero_smul, zero_smul, add_zero, add_zero]; exact map_zero _)
      obtain ⟨hsC0, hsEven⟩ := (hEvenSymp s).1 hs
      have hge := hC0d s hsC0 hs0
      obtain ⟨k, hk'⟩ := hsEven
      omega
    · simp only [hab, ite_false]
      obtain ⟨hmem, hnot⟩ := hnonS a b s hs hab
      have hge : 2 * m + 1 ≤ Symp.weight (a • xBar + b • zBar + s) := by
        by_contra hlt; push Not at hlt
        exact hnot ((distGE_iff_symp.1 hd) _ hmem hlt)
      omega
  · intro v
    rw [hChat]
    constructor
    · rintro ⟨⟨⟨a, b⟩, ⟨s, hs⟩⟩, h⟩
      have h1 := splitSymp.symm.injective h
      obtain ⟨hab, hv⟩ := Prod.mk.inj h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      have hsv : s = v := by simpa using hv
      rwa [← hsv]
    · intro hv
      refine ⟨((0, 0), ⟨v, hv⟩), ?_⟩
      change splitSymp.symm ((0, 0), (0 : F2) • xBar + (0 : F2) • zBar + v) = _
      simp

private theorem evalNone_surjective_of_selfDual_minWeight (C : StabCode (Option ι))
    (hCselfDual : Symp.dual C.hat = C.hat) (hCd : ∀ w ∈ C.hat, w ≠ 0 → 2 ≤ Symp.weight w) :
    Function.Surjective
      (((LinearMap.fst F2 (F2 × F2) (Symp ι F2)).comp
        (splitSympLinear.toLinearMap.comp C.hat.subtype)) : C.hat →ₗ[F2] F2 × F2) := by
  classical
  set evalNone : C.hat →ₗ[F2] F2 × F2 :=
    (LinearMap.fst F2 (F2 × F2) (Symp ι F2)).comp (splitSympLinear.toLinearMap.comp C.hat.subtype)
  by_contra hnot
  have hlt : finrank F2 (LinearMap.range evalNone) < 2 := by
    have htop : finrank F2 (⊤ : Submodule F2 (F2 × F2)) = 2 := by
      rw [finrank_top, Module.finrank_prod, Module.finrank_self]
    have hne : LinearMap.range evalNone ≠ ⊤ := fun h => hnot (LinearMap.range_eq_top.1 h)
    have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.2 hne)
    omega
  let B : F2 × F2 →ₗ[F2] (LinearMap.range evalNone →ₗ[F2] F2) :=
    { toFun := fun q =>
        { toFun := fun p => p.val.1 * q.2 + p.val.2 * q.1
          map_add' := fun p₁ p₂ => by
            change (p₁.val.1 + p₂.val.1) * q.2 + (p₁.val.2 + p₂.val.2) * q.1 = _
            ring
          map_smul' := fun c p => by
            change (c * p.val.1) * q.2 + (c * p.val.2) * q.1 = c * _
            ring }
      map_add' := fun q₁ q₂ => by
        ext ⟨p, _⟩
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add,
          Prod.snd_add]
        ring
      map_smul' := fun c q => by
        ext ⟨p, _⟩
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        ring }
  have hker : LinearMap.ker B ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective B := LinearMap.ker_eq_bot.1 hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have h1 : finrank F2 (F2 × F2) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
    have h2 : finrank F2 (LinearMap.range evalNone →ₗ[F2] F2) =
        finrank F2 (LinearMap.range evalNone) := by
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    omega
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hqperp : ∀ p ∈ LinearMap.range evalNone, p.1 * q.2 + p.2 * q.1 = 0 := fun p hp => by
    have h0 := LinearMap.congr_fun (LinearMap.mem_ker.1 hq) ⟨p, hp⟩
    simpa [B] using h0
  set wq : Symp (Option ι) F2 := splitSymp.symm (q, 0)
  have hwqDual : wq ∈ Symp.dual C.hat := by
    rw [Symp.mem_dual]
    intro u hu
    have hu_eq : u = splitSymp.symm (splitSymp u) := (splitSymp.symm_apply_apply u).symm
    rw [hu_eq]
    change Symp.form (splitSymp.symm (splitSymp u)) (splitSymp.symm (q, 0)) = 0
    rw [form_splitSymp_symm, map_zero, add_zero]
    exact hqperp (splitSymp u).1 ⟨⟨u, hu⟩, rfl⟩
  have hwqC : wq ∈ C.hat := hCselfDual ▸ hwqDual
  have hsplit0 : (splitSymp (0 : Symp (Option ι) F2)).1 = (0, 0) := rfl
  have hq0' : q ≠ (0, 0) := hq0
  have hwq0 : wq ≠ 0 := fun h => hq0' (by
    have := congrArg (fun x => (splitSymp x).1) h
    simpa [wq, hsplit0] using this)
  have hwt1 : Symp.weight wq = 1 := by
    rw [weight_splitSymp_symm, Symp.weight_zero]; simp only [hq0', ite_false]
  have := hCd wq hwqC hwq0
  omega

/-- The one-qubit shortening at `none` of any self-dual `[[6m, 0, 2m + 2]]` stabilizer code on
`Option ι` is a `[[6m − 1, 1, 2m + 1]]` stabilizer code on `ι`. -/
theorem exists_six_mul_sub_one_of_selfDual_six_mul (C : StabCode (Option ι)) (m : ℕ) (hm : 1 ≤ m)
    (hn : Fintype.card ι = 6 * m - 1) (hCk : C.numLogical = 0)
    (hCd : ∀ w ∈ C.hat, w ≠ 0 → 2 * m + 2 ≤ Symp.weight w) :
    ∃ S : StabCode ι,
      S.numLogical = 1 ∧
      S.DistGE (2 * m + 1) ∧
      (∀ v : Symp ι F2, v ∈ S.hat ↔ splitSymp.symm ((0, 0), v) ∈ C.hat) := by
  classical
  have hCselfDual : Symp.dual C.hat = C.hat := by
    refine Symp.isSelfDual_iff.1 (Symp.isSelfDual_iff_finrank.2 ⟨C.isIsotropic_hat, ?_⟩)
    have := C.rank_add_numLogical; rw [rank] at this; omega
  let evalNone : C.hat →ₗ[F2] F2 × F2 :=
    (LinearMap.fst F2 (F2 × F2) (Symp ι F2)).comp (splitSympLinear.toLinearMap.comp C.hat.subtype)
  have hsurj : Function.Surjective evalNone :=
    evalNone_surjective_of_selfDual_minWeight C hCselfDual fun w hw hw0 => by
      have := hCd w hw hw0; omega
  let emb : Symp ι F2 →ₗ[F2] Symp (Option ι) F2 :=
    splitSympLinear.symm.toLinearMap.comp (LinearMap.inr F2 (F2 × F2) (Symp ι F2))
  set V : Submodule F2 (Symp ι F2) := C.hat.comap emb
  have hViso : Symp.IsIsotropic V := by
    rw [Symp.isIsotropic_iff]
    intro u hu v hv
    have h := Symp.isIsotropic_iff.1 C.isIsotropic_hat _ hu _ hv
    change Symp.form (splitSymp.symm ((0, 0), u)) (splitSymp.symm ((0, 0), v)) = 0 at h
    rw [form_splitSymp_symm] at h
    simpa using h
  obtain ⟨S, hShat⟩ := StabCode.exists_hat_eq hViso
  have hker_equiv : V ≃ₗ[F2] LinearMap.ker evalNone :=
    { toFun := fun ⟨v, hv⟩ => ⟨⟨emb v, hv⟩, by
        rw [LinearMap.mem_ker]
        change (splitSymp (splitSymp.symm ((0, 0), v))).1 = (0, 0)
        simp⟩
      invFun := fun ⟨⟨w, hw⟩, hker⟩ => ⟨(splitSymp w).2, by
        have h0 : (splitSymp w).1 = (0, 0) := LinearMap.mem_ker.1 hker
        change splitSymp.symm ((0, 0), (splitSymp w).2) ∈ C.hat
        rw [← h0, Prod.mk.eta, splitSymp.symm_apply_apply]
        exact hw⟩
      map_add' := fun u v => Subtype.ext (Subtype.ext (map_add emb u.val v.val))
      map_smul' := fun c u => Subtype.ext (Subtype.ext (map_smul emb c u.val))
      left_inv := fun ⟨v, _⟩ => by
        ext; change (splitSymp (splitSymp.symm ((0, 0), v))).2 _ = _; simp
      right_inv := fun ⟨⟨w, _⟩, hker⟩ => by
        ext
        have h0 : (splitSymp w).1 = (0, 0) := LinearMap.mem_ker.1 hker
        change splitSymp.symm ((0, 0), (splitSymp w).2) _ = w _
        rw [← h0, Prod.mk.eta, splitSymp.symm_apply_apply] }
  have hRankS : S.rank = 6 * m - 2 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker evalNone
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod, Module.finrank_self] at h1
    have hRankC : finrank F2 C.hat = 6 * m := by
      have := C.rank_add_numLogical; rw [rank, Fintype.card_option] at this; omega
    rw [rank, hShat, hker_equiv.finrank_eq]
    omega
  have hSk1 : S.numLogical = 1 := by
    have := S.rank_add_numLogical; omega
  obtain ⟨⟨u₁, hu₁C⟩, hu₁⟩ := hsurj (1, 0)
  obtain ⟨⟨u₂, hu₂C⟩, hu₂⟩ := hsurj (0, 1)
  have hSdist : S.DistGE (2 * m + 1) := by
    rw [distGE_iff_symp]
    intro v hvDual hwt
    by_contra hvNot
    set a : F2 := Symp.form u₂ (emb v)
    set b : F2 := Symp.form u₁ (emb v)
    set w : Symp (Option ι) F2 := splitSymp.symm ((a, b), v)
    have hwDual : w ∈ Symp.dual C.hat := by
      rw [Symp.mem_dual]
      intro u hu
      have hu_decomp : u + (evalNone ⟨u, hu⟩).1 • u₁ + (evalNone ⟨u, hu⟩).2 • u₂ ∈
          C.hat ∧ evalNone ⟨u + (evalNone ⟨u, hu⟩).1 • u₁ + (evalNone ⟨u, hu⟩).2 • u₂,
            C.hat.add_mem (C.hat.add_mem hu (C.hat.smul_mem _ hu₁C)) (C.hat.smul_mem _ hu₂C)⟩ =
            (0, 0) := by
        refine ⟨C.hat.add_mem (C.hat.add_mem hu (C.hat.smul_mem _ hu₁C))
          (C.hat.smul_mem _ hu₂C), ?_⟩
        have hlin : evalNone ⟨u + (evalNone ⟨u, hu⟩).1 • u₁ + (evalNone ⟨u, hu⟩).2 • u₂,
            C.hat.add_mem (C.hat.add_mem hu (C.hat.smul_mem _ hu₁C)) (C.hat.smul_mem _ hu₂C)⟩ =
            evalNone ⟨u, hu⟩ + (evalNone ⟨u, hu⟩).1 • evalNone ⟨u₁, hu₁C⟩ +
              (evalNone ⟨u, hu⟩).2 • evalNone ⟨u₂, hu₂C⟩ := by
          simp only [← map_smul, ← map_add]; rfl
        rw [hlin, hu₁, hu₂]
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, mul_one, mul_zero, add_zero] <;> exact F2.add_self _
      set u0 : Symp (Option ι) F2 :=
        u + (evalNone ⟨u, hu⟩).1 • u₁ + (evalNone ⟨u, hu⟩).2 • u₂
      have hu0_eq : u0 = emb (splitSymp u0).2 := by
        have h0 : (splitSymp u0).1 = (0, 0) := hu_decomp.2
        change u0 = splitSymp.symm ((0, 0), (splitSymp u0).2)
        rw [← h0, Prod.mk.eta, splitSymp.symm_apply_apply]
      have hu0V : (splitSymp u0).2 ∈ S.hat := by
        rw [hShat]; change emb (splitSymp u0).2 ∈ C.hat; rw [← hu0_eq]; exact hu_decomp.1
      have hfu0 : Symp.form u0 w = 0 := by
        rw [hu0_eq]
        change Symp.form (splitSymp.symm ((0, 0), (splitSymp u0).2))
          (splitSymp.symm ((a, b), v)) = 0
        rw [form_splitSymp_symm]
        simp only [zero_mul, add_zero, zero_add]
        exact Symp.mem_dual.1 hvDual _ hu0V
      have hfu1 : Symp.form u₁ w = 0 := by
        have h1 : u₁ = splitSymp.symm ((1, 0), (splitSymp u₁).2) := by
          have : (splitSymp u₁).1 = (1, 0) := hu₁
          rw [← this, Prod.mk.eta, splitSymp.symm_apply_apply]
        have h2 : Symp.form (splitSymp u₁).2 v = b := by
          change Symp.form (splitSymp u₁).2 v = Symp.form u₁ (splitSymp.symm ((0, 0), v))
          conv_rhs => rw [h1]
          rw [form_splitSymp_symm]
          simp
        conv_lhs => rw [h1]
        change Symp.form (splitSymp.symm ((1, 0), (splitSymp u₁).2))
          (splitSymp.symm ((a, b), v)) = 0
        rw [form_splitSymp_symm, h2]
        simp only [one_mul, zero_mul, add_zero]
        exact F2.add_self b
      have hfu2 : Symp.form u₂ w = 0 := by
        have h1 : u₂ = splitSymp.symm ((0, 1), (splitSymp u₂).2) := by
          have : (splitSymp u₂).1 = (0, 1) := hu₂
          rw [← this, Prod.mk.eta, splitSymp.symm_apply_apply]
        have h2 : Symp.form (splitSymp u₂).2 v = a := by
          change Symp.form (splitSymp u₂).2 v = Symp.form u₂ (splitSymp.symm ((0, 0), v))
          conv_rhs => rw [h1]
          rw [form_splitSymp_symm]
          simp
        conv_lhs => rw [h1]
        change Symp.form (splitSymp.symm ((0, 1), (splitSymp u₂).2))
          (splitSymp.symm ((a, b), v)) = 0
        rw [form_splitSymp_symm, h2]
        simp only [zero_mul, one_mul, zero_add]
        exact F2.add_self a
      have hu_eq : u = u0 + (evalNone ⟨u, hu⟩).1 • u₁ + (evalNone ⟨u, hu⟩).2 • u₂ := by
        simp only [u0, add_assoc]
        have hself : ∀ x : Symp (Option ι) F2, x + x = 0 := fun x => by
          ext i; exact F2.add_self (x i)
        calc
          u = u + ((evalNone ⟨u, hu⟩).1 • u₁ + (evalNone ⟨u, hu⟩).1 • u₁) +
                ((evalNone ⟨u, hu⟩).2 • u₂ + (evalNone ⟨u, hu⟩).2 • u₂) := by
            rw [hself, hself, add_zero, add_zero]
          _ = _ := by abel
      rw [hu_eq]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hfu0, hfu1, hfu2, mul_zero, add_zero]
    have hwC : w ∈ C.hat := hCselfDual ▸ hwDual
    have hab : (a, b) ≠ (0, 0) := by
      intro h0
      change splitSymp.symm ((a, b), v) ∈ C.hat at hwC
      rw [h0] at hwC
      exact hvNot (by rw [hShat]; exact hwC)
    have hsplit0 : (splitSymp (0 : Symp (Option ι) F2)).1 = (0, 0) := rfl
    have hw0 : w ≠ 0 := fun h => hab (by
      have := congrArg (fun x => (splitSymp x).1) h
      simpa [w, hsplit0] using this)
    have hwtW : Symp.weight w = 1 + Symp.weight v := by
      rw [weight_splitSymp_symm]; simp only [hab, ite_false]
    have := hCd w hwC hw0
    omega
  exact ⟨S, hSk1, hSdist, fun v => by rw [hShat]; rfl⟩

/-- **Exact `↔` existence equivalence for extremal stabilizer codes** (Rains, quant-ph/9611001,
v2, Theorems 14–15): for every `m ≥ 1`, an extremal `[[6m − 1, k ≥ 1, 2m + 1]]` stabilizer code on
`ι` exists if and only if a self-dual (hence Type II) `[[6m, 0, 2m + 2]]` stabilizer code on
`Option ι` exists. -/
theorem exists_six_mul_sub_one_iff_exists_selfDual_six_mul (m : ℕ) (hm : 1 ≤ m)
    (hn : Fintype.card ι = 6 * m - 1) :
    (∃ S : StabCode ι, 1 ≤ S.numLogical ∧ S.DistGE (2 * m + 1)) ↔
      ∃ C : StabCode (Option ι),
        C.numLogical = 0 ∧ ∀ w ∈ C.hat, w ≠ 0 → 2 * m + 2 ≤ Symp.weight w := by
  constructor
  · rintro ⟨S, hk, hd⟩
    obtain ⟨C, hCk, _, hCd, _⟩ := S.exists_selfDual_six_mul_of_six_mul_sub_one m hm hn hk hd
    exact ⟨C, hCk, hCd⟩
  · rintro ⟨C, hCk, hCd⟩
    obtain ⟨S, hSk1, hSd, _⟩ := C.exists_six_mul_sub_one_of_selfDual_six_mul m hm hn hCk hCd
    exact ⟨S, by omega, hSd⟩

end StabCode
