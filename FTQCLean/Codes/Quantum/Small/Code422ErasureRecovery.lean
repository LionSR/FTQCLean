/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small.Code422ErasureCircuit
import FTQCLean.Codes.Quantum.Small.CanonicalCodes

/-!
# Exact leading recovery for the scheduled four-qubit erasure circuit

The codeword labelled by the logical pair `a` is the normalized CSS coset
of the two words `inputWord (e,e) a`, with `e` binary. With site three erased,
the recovered auxiliary record is exactly the old erased bit, independent
of the logical pair. Summing these two Kraus contributions recovers the
logical state, including its off-diagonal entries.
-/

open Finset Matrix
open scoped ComplexOrder

namespace Code422.ErasureCircuit

private theorem split_inputWord (j : Auxiliary) (a : Logical) :
    splitWord (inputWord j a) = (j, a) :=
  wordEquiv.left_inv (j, a)

private noncomputable def amp : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private theorem star_amp : star amp = amp := by simp [amp]

private theorem amp_sq : amp * amp = (1 / 2 : ℂ) := by
  rw [amp, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The normalized computational coset basis of the existing four-qubit code. -/
noncomputable def encodingMatrix : Matrix Word Logical ℂ :=
  fun x a => if (splitWord x).1.1 = (splitWord x).1.2 ∧ (splitWord x).2 = a then amp else 0

private theorem encoding_entry (j : Auxiliary) (a b : Logical) :
    encodingMatrix (inputWord j a) b = if j.1 = j.2 ∧ a = b then amp else 0 := by
  simp only [encodingMatrix, split_inputWord]

noncomputable def encoder : KrausFamily Logical Word := .single encodingMatrix

private theorem classical_mem_iff (x : Word) :
    x ∈ Code422.classicalCode ↔ x = 0 ∨ x = 1 := by
  rw [Code422.classicalCode, LinearCode.mem_ofGenerator]
  revert x
  decide

private theorem encoded_classical (x : Word) (a : Logical) :
    x - inputWord (0, 0) a = 0 ∨ x - inputWord (0, 0) a = 1 ↔
      (splitWord x).1.1 = (splitWord x).1.2 ∧ (splitWord x).2 = a := by
  revert x a
  decide

theorem encoding_column_mem (a : Logical) : (fun x => encodingMatrix x a) ∈ code.codeSpace := by
  classical
  have hrep : inputWord (0, 0) a ∈ css.C_Z.dual := by
    change inputWord (0, 0) a ∈ Code422.classicalCode.dual
    apply LinearCode.mem_dual.mpr
    intro x hx
    rcases (classical_mem_iff x).mp hx with rfl | rfl
    · simp
    · revert a
      decide
  have h := CSSCode.cosetState_mem_codeSpace (C := css) hrep
  have heq : (fun x => encodingMatrix x a) = amp • css.cosetState (inputWord (0, 0) a) := by
    funext x
    change encodingMatrix x a =
      amp * (if x - inputWord (0, 0) a ∈ Code422.classicalCode then 1 else 0)
    rw [classical_mem_iff, encoded_classical]
    simp [encodingMatrix, mul_ite]
  rw [heq]
  exact code.codeSpace.smul_mem _ h

theorem encoding_mem_codeSpace (ψ : Logical → ℂ) : encodingMatrix *ᵥ ψ ∈ code.codeSpace := by
  have h : encodingMatrix *ᵥ ψ = ∑ a, ψ a • (fun x => encodingMatrix x a) := by
    funext x
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [h]
  exact code.codeSpace.sum_mem fun a _ => code.codeSpace.smul_mem _ (encoding_column_mem a)

theorem encoder_isTP : encoder.IsTP := by
  rw [encoder, KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  ext a b
  rw [Matrix.mul_apply, ← wordEquiv.sum_comp]
  change ∑ p : Auxiliary × Logical, star (encodingMatrix (inputWord p.1 p.2) a) *
    encodingMatrix (inputWord p.1 p.2) b = (1 : Matrix Logical Logical ℂ) a b
  rw [Fintype.sum_prod_type]
  simp only [encoding_entry, Matrix.one_apply]
  by_cases he : a = b
  · subst b
    have h (j : Auxiliary) : (∑ x : Logical,
        star (if j.1 = j.2 ∧ x = a then amp else 0) *
          (if j.1 = j.2 ∧ x = a then amp else 0)) = if j.1 = j.2 then 1 / 2 else 0 := by
      by_cases hj : j.1 = j.2
      · simp [hj, apply_ite star, star_amp, ite_mul, amp_sq, Finset.sum_ite_eq']
      · simp [hj]
    simp_rw [h]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    norm_num
  · have h (j : Auxiliary) (x : Logical) :
        star (if j.1 = j.2 ∧ x = a then amp else 0) *
          (if j.1 = j.2 ∧ x = b then amp else 0) = 0 := by
      split_ifs with hx hy
      · exact (he (hx.2.symm.trans hy.2)).elim
      · simp
      · simp
      · simp
    simp only [h, Finset.sum_const_zero, ite_eq_right he]

/-- The encoder spans the entire code space of the existing
`[[4, 2, 2]]` stabilizer code. -/
theorem encoding_range : LinearMap.range encodingMatrix.mulVecLin = code.codeSpace := by
  have hV : encodingMatrixᴴ * encodingMatrix = 1 := by
    have h := KrausFamily.isTP_iff_effect_eq_one.mp encoder_isTP
    simpa only [encoder, KrausFamily.effect_single] using h
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨ψ, rfl⟩
    exact encoding_mem_codeSpace ψ
  · rw [LinearMap.finrank_range_of_inj (Matrix.mulVec_injective_of_isometry hV),
      Module.finrank_fintype_fun_eq_card, code.finrank_codeSpace, numLogical_code]
    decide

private def lastValue : {i : Site // i ∈ erased} := ⟨3, Finset.mem_singleton_self 3⟩

private theorem lastValue_unique (i : {i : Site // i ∈ erased}) : i = lastValue :=
  Subtype.ext (Finset.mem_singleton.mp i.property)

private def bitOnErased : F2 ≃ Register.Erased InSystem erased where
  toFun e _ := e
  invFun w := w lastValue
  left_inv _ := rfl
  right_inv w := funext fun i => congrArg w (lastValue_unique i).symm

def cleanBit : Register.Erased InSystem erased := bitOnErased 0

def resetErased : KrausFamily Word Word := Register.resetSites InSystem erased cleanBit

private def setLast (x : Word) (b : F2) : Word := Function.update x 3 b

private theorem setLast_inputWord (j : Auxiliary) (a : Logical) (e : F2) :
    setLast (inputWord j a) e = inputWord (j.1, e) a := by
  revert j a e
  decide

private theorem erasedCut_join (x : Word) (b : F2) :
    (Register.erasureCut InSystem erased).symm
      ((Register.erasureCut InSystem erased x).1, bitOnErased b) = setLast x b := by
  funext i
  change (Register.cut InSystem erased).symm (bitOnErased b, fun j => x j) i = setLast x b i
  by_cases hi : i = 3
  · subst i
    rw [Register.cut_symm_apply_of_mem (X := InSystem) (S := erased) _ _
      (show (3 : Site) ∈ erased from lastValue.property)]
    simp [setLast, bitOnErased]
  · rw [Register.cut_symm_apply_of_notMem (X := InSystem) (S := erased) _ _
      (fun hm => hi (Finset.mem_singleton.mp hm))]
    simp [setLast, Function.update_of_ne hi]

private theorem erasurePart_eq_zero (x : Word) :
    (Register.erasureCut InSystem erased x).2 = cleanBit ↔ x 3 = 0 := by
  constructor
  · intro h
    exact congrFun h lastValue
  · intro h
    funext i
    rw [lastValue_unique i]
    exact h

private theorem reset_entries (ρ : Matrix Word Word ℂ) (x y : Word) :
    resetErased.map ρ x y =
      if x 3 = 0 ∧ y 3 = 0 then ∑ e : F2, ρ (setLast x e) (setLast y e) else 0 := by
  rw [resetErased, Register.map_resetSites]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, partialTraceRight_apply]
  rw [← bitOnErased.sum_comp]
  simp only [erasedCut_join, Matrix.single_apply, eq_comm (a := cleanBit)]
  simp only [erasurePart_eq_zero]
  split_ifs <;> simp

private theorem encoded_entries (τ : Matrix Logical Logical ℂ)
    (j k : Auxiliary) (a b : Logical) :
    encoder.map τ (inputWord j a) (inputWord k b) =
      if j.1 = j.2 ∧ k.1 = k.2 then (1 / 2 : ℂ) * τ a b else 0 := by
  rw [encoder, KrausFamily.map_single]
  simp only [Matrix.mul_apply, conjTranspose_apply, encoding_entry]
  by_cases hj : j.1 = j.2 <;> by_cases hk : k.1 = k.2
  · suffices h : amp * τ a b * amp = (1 / 2 : ℂ) * τ a b by
      simpa [hj, hk, apply_ite star, star_amp, ite_mul, mul_ite, Finset.sum_ite_eq] using h
    calc
      amp * τ a b * amp = (amp * amp) * τ a b := by ring
      _ = _ := by rw [amp_sq]
  · simp [hj, hk]
  · simp [hj, hk]
  · simp [hj, hk]

/-- Exact recovery on every logical operator, after the complete known-site
reset. This discharges the reference-free decoder hypothesis of the bridge. -/
theorem recovery_reset_encoder (τ : Matrix Logical Logical ℂ) :
    recovery.map (resetErased.map (encoder.map τ)) = τ := by
  ext a b
  rw [recovery_map]
  -- Only the physical readout word with reset site equal to zero can survive.
  have h (j : Auxiliary) :
      resetErased.map (encoder.map τ) (inputWord j a) (inputWord j b) =
        if j.2 = 0 then (1 / 2 : ℂ) * τ a b else 0 := by
    rw [reset_entries]
    have h3 (l : Logical) : inputWord j l 3 = j.2 := rfl
    simp only [h3, and_self]
    by_cases hj : j.2 = 0
    · simp only [hj, ite_true, setLast_inputWord, encoded_entries, and_self]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    · simp only [hj, ite_false]
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

/-- The physical CNOT and discard schedule recovers the full logical/reference
state given one common retained/reference marginal. -/
theorem leadingRecovery {R : Type} [Fintype R] [DecidableEq R]
    (ρ : Matrix (Word × R) (Word × R) ℂ) (σ : Matrix (Logical × R) (Logical × R) ℂ)
    (h : Register.retainedMarginal InSystem erased ρ =
      Register.retainedMarginal InSystem erased ((encoder.tensorRight R).map σ)) :
    (recovery.tensorRight R).map ((resetErased.tensorRight R).map ρ) = σ := by
  exact Register.decode_resetSites_of_retainedMarginal InSystem erased cleanBit encoder recovery
    (fun τ _ _ => recovery_reset_encoder τ) ρ σ h

/-- A complete trace-preserving operation confined to the declared erased
qubit is admissible, including one that overwrites the qubit entirely. -/
theorem leadingRecovery_afterLocalChannel {R : Type} [Fintype R] [DecidableEq R]
    (K : KrausFamily (Register.Erased InSystem erased) (Register.Erased InSystem erased))
    (hK : K.IsTP) (σ : Matrix (Logical × R) (Logical × R) ℂ) :
    (recovery.tensorRight R).map ((resetErased.tensorRight R).map
      (((Register.onErasedSites InSystem erased K).tensorRight R).map
        ((encoder.tensorRight R).map σ))) = σ :=
  leadingRecovery _ σ (Register.retainedMarginal_map_onErasedSites InSystem erased K hK _)

end Code422.ErasureCircuit
