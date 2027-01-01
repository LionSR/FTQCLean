/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Inputs.Born

/-!
# States loaded into a larger register

A state `ρ` of the qubits `Q` is loaded into a register `Q'` along an injection `ι : Q → Q'`: the
qubit `ι q` holds the qubit `q` of `ρ`, and all other qubits are in the state `|0⟩`
(`CSSInput.loadM`). The Born rule of a CSS circuit on the loaded state is the combination, with the
phase-point coefficients of `ρ`, of the laws of the runs from the points that agree with a point of
`Q` on the loaded qubits, if these laws do not depend on the other coordinates
(`CSSInput.wtr_loadM`).

## Main definitions

* `CSSInput.loadM`: the loaded state.

## Main statements

* `CSSInput.isDensity_loadM`: the loaded state is a density matrix.
* `CSSInput.wtr_loadM`: the Born rule on the loaded state.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 6.2 and 13.2 (magic states).
-/

open Matrix Finset CSSTower

open scoped ComplexOrder

namespace CSSInput

variable {Q Q' : Type} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] (ι : Q → Q')

/-- The part of a vector away from the loaded qubits. -/
def offL (U : Q' → F2) (q' : Q') : F2 := if ∃ q, ι q = q' then 0 else U q'

/-- **The state `ρ` loaded into the register `Q'`** along `ι`, the other qubits in `|0⟩`. -/
def loadM (ρ : Matrix (Q → F2) (Q → F2) ℂ) : Matrix (Q' → F2) (Q' → F2) ℂ :=
  Matrix.of fun U V => if offL ι U = 0 ∧ offL ι V = 0 then ρ (U ∘ ι) (V ∘ ι) else 0

/-- The point `x` on the loaded qubits and `w` elsewhere. -/
noncomputable def extL (x : Q → Bool) (w : Q' → Bool) : Q' → Bool := Function.extend ι x w

variable {ι}

omit [Fintype Q'] [Fintype Q] [DecidableEq Q] [DecidableEq Q'] in
theorem extL_comp (hι : Function.Injective ι) (x : Q → Bool) (w : Q' → Bool) :
    extL ι x w ∘ ι = x :=
  Function.extend_comp hι x w

omit [DecidableEq Q] in
theorem dot_extL (hι : Function.Injective ι) (z : Q → Bool) (w : Q' → Bool) (D : Q' → F2) :
    toF (extL ι z w) ⬝ᵥ D = toF z ⬝ᵥ (D ∘ ι) + toF w ⬝ᵥ offL ι D := by
  have h1 : ∀ q', toF (extL ι z w) q' * D q' =
      (if ∃ q, ι q = q' then toF (extL ι z w) q' * D q' else 0) + toF w q' * offL ι D q' := by
    intro q'
    unfold offL
    split_ifs with h
    · simp
    · rw [zero_add, toF_apply, toF_apply, extL, Function.extend_apply' _ _ _ h]
  have h2 : (univ.filter fun q' => ∃ q, ι q = q') = univ.image ι := by
    ext q'
    simp
  simp only [dotProduct]
  rw [sum_congr rfl fun q' _ => h1 q', sum_add_distrib, ← sum_filter, h2,
    sum_image fun _ _ _ _ h => hι h]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [toF_apply, toF_apply, extL, hι.extend_apply]
  rfl

omit [Fintype Q'] [DecidableEq Q] in
theorem eq_extL_iff (hι : Function.Injective ι) (x : Q → Bool) (V : Q' → F2) :
    V = toF (extL ι x 0) ↔ offL ι V = 0 ∧ V ∘ ι = toF x := by
  constructor
  · rintro rfl
    refine ⟨funext fun q' => ?_, funext fun q => ?_⟩
    · unfold offL
      split_ifs with h
      · rfl
      · rw [toF_apply, extL, Function.extend_apply' _ _ _ h]
        rfl
    · rw [Function.comp_apply, toF_apply, extL, hι.extend_apply, toF_apply]
  · rintro ⟨h1, h2⟩
    funext q'
    by_cases h : ∃ q, ι q = q'
    · obtain ⟨q, rfl⟩ := h
      rw [toF_apply, extL, hι.extend_apply, ← toF_apply, ← h2]
      rfl
    · have h3 := congrFun h1 q'
      rw [offL, ite_eq_right h] at h3
      rw [h3, toF_apply, extL, Function.extend_apply' _ _ _ h]
      rfl

omit [Fintype Q'] [DecidableEq Q] in
theorem offL_add (U V : Q' → F2) : offL ι (U + V) = offL ι U + offL ι V := by
  funext q'
  simp only [offL, Pi.add_apply]
  split_ifs <;> simp

omit [DecidableEq Q] in
/-- **A loaded phase point**: the average of the phase points with the coordinates of the point on
the loaded qubits, `0` in the bits `x` elsewhere, and arbitrary bits `z` elsewhere. -/
theorem loadM_ppoB (hι : Function.Injective ι) (x z : Q → Bool) :
    loadM ι (ppoB x z) = ((2 : ℂ) ^ Fintype.card Q')⁻¹ •
      ∑ w : Q' → Bool, ppoB (extL ι x 0) (extL ι z w) := by
  ext U V
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp only [loadM, Matrix.of_apply, ppoB, ppo_apply, smul_eq_mul]
  by_cases hV : V = toF (extL ι x 0)
  · subst hV
    obtain ⟨hV1, hV2⟩ := (eq_extL_iff hι x _).mp rfl
    have e : ∀ w : Q' → Bool, F2.sign ℂ (toF (extL ι z w) ⬝ᵥ (U + toF (extL ι x 0))) =
        F2.sign ℂ (toF z ⬝ᵥ (U ∘ ι + toF x)) * F2.sign ℂ (toF w ⬝ᵥ offL ι U) := by
      intro w
      rw [dot_extL hι, F2.sign_add, offL_add, hV1, add_zero]
      congr 3
      funext q
      rw [Pi.add_apply, ← hV2]
      rfl
    simp only [hV1, and_true, hV2, ↓reduceIte, e]
    rw [← Finset.mul_sum, sum_sg_dot]
    split_ifs with h0
    · field_simp
    · simp
  · simp only [hV, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    split_ifs with h1 h2
    · exact absurd ((eq_extL_iff hι x V).mpr ⟨h1.2, h2⟩) hV
    · rfl
    · rfl

omit [DecidableEq Q] in
theorem loadM_sum {A : Type} (s : Finset A) (c : A → ℂ)
    (M : A → Matrix (Q → F2) (Q → F2) ℂ) :
    loadM ι (∑ i ∈ s, c i • M i) = ∑ i ∈ s, c i • loadM ι (M i) := by
  ext U V
  rw [Matrix.sum_apply]
  simp only [loadM, Matrix.of_apply, Matrix.smul_apply]
  split_ifs with h
  · rw [Matrix.sum_apply]
    rfl
  · simp

/-- **The Born rule on a loaded state**: if the average weight of the records of the runs from the
points with the coordinates `x`, `z` on the loaded qubits is `c x z`, the weighted trace on the
loaded state `ρ` is the sum of the `c x z` with the phase-point coefficients of `ρ`. -/
theorem wtr_loadM {Out : Type} (C : Circuit Out) {ι : Q → C.Q} (hι : Function.Injective ι)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (F : C.L → Fault) (g : (C.L → Bool) → ℂ)
    (c : (Q → Bool) → (Q → Bool) → ℂ)
    (h : ∀ x' z' : C.Q → Bool, ((2 : ℂ) ^ Fintype.card C.L)⁻¹ *
      ∑ ω, g (grecord C x' z' F ω) = c (x' ∘ ι) (z' ∘ ι)) :
    wtr C F g (loadM ι ρ) = ∑ x : Q → Bool, ∑ z : Q → Bool, ppCoef ρ x z * c x z := by
  have h1 : ∀ x z : Q → Bool, wtr C F g (loadM ι (ppoB x z)) = c x z := fun x z => by
    rw [loadM_ppoB hι, wtr_smul, wtr_finsum]
    simp only [wtr_ppoB, h, extL_comp hι, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  conv_lhs => rw [← sum_ppCoef_smul ρ]
  have h2 : loadM ι (∑ x : Q → Bool, ∑ z : Q → Bool, ppCoef ρ x z • ppoB x z) =
      ∑ x : Q → Bool, ∑ z : Q → Bool, ppCoef ρ x z • loadM ι (ppoB x z) := by
    have h3 := loadM_sum (ι := ι) univ (fun _ : Q → Bool => (1 : ℂ))
      fun x => ∑ z : Q → Bool, ppCoef ρ x z • ppoB x z
    simp only [one_smul] at h3
    rw [h3]
    exact sum_congr rfl fun x _ => loadM_sum _ _ _
  rw [h2, wtr_finsum]
  refine sum_congr rfl fun x _ => ?_
  rw [wtr_sum]
  exact sum_congr rfl fun z _ => by rw [h1]

variable (ι) in
/-- The isometry that loads a state. -/
def loadJ : Matrix (Q' → F2) (Q → F2) ℂ :=
  Matrix.of fun U u => if offL ι U = 0 ∧ U ∘ ι = u then 1 else 0

theorem loadM_eq_conj (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    loadM ι ρ = loadJ ι * ρ * (loadJ ι)ᴴ := by
  ext U V
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, loadJ, Matrix.of_apply, loadM]
  by_cases hU : offL ι U = 0 <;> by_cases hV : offL ι V = 0 <;>
    simp [hU, hV]

theorem trace_loadM (hι : Function.Injective ι) (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    trace (loadM ι ρ) = trace ρ := by
  have h1 : (loadJ ι)ᴴ * loadJ ι = (1 : Matrix (Q → F2) (Q → F2) ℂ) := by
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [conjTranspose_apply, loadJ, Matrix.of_apply]
    rw [Finset.sum_eq_single (toF (extL ι (ofF u) 0)) (fun U _ hU => ?_) (by simp)]
    · obtain ⟨h1, h2⟩ := (eq_extL_iff hι (ofF u) _).mp rfl
      rw [toF_ofF] at h2
      simp [h1, h2]
    · have : ¬ (offL ι U = 0 ∧ U ∘ ι = u) := fun h => hU
        ((eq_extL_iff hι (ofF u) U).mpr ⟨h.1, h.2.trans (toF_ofF u).symm⟩)
      simp [this]
  rw [loadM_eq_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- **A loaded density matrix is a density matrix.** -/
theorem isDensity_loadM (hι : Function.Injective ι) {ρ : Matrix (Q → F2) (Q → F2) ℂ}
    (hρ : MTower.IsDensity ρ) : MTower.IsDensity (loadM ι ρ) where
  psd := by
    rw [loadM_eq_conj]
    exact hρ.psd.mul_mul_conjTranspose_same _
  trace_eq := by rw [trace_loadM hι, hρ.trace_eq]

end CSSInput
