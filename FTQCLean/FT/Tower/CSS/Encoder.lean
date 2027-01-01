/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Logical
import FTQCLean.FT.Tower.Certificates.Tableau.Frame

/-!
# The encoder of a CSS code with one logical qubit

For a CSS code `C` on the block `B` and a vector `L ∉ C_X` of the logical operators, the encoding
isometry sends `|w⟩` to the uniform superposition of the coset `C_X + w L`
(`CSS.encV C L`; Gottesman, Section 5.1: `|0̄⟩ ∝ ∑_{c ∈ C_X} |c⟩` and `|1̄⟩ = X^L |0̄⟩`), with the
normalization `|C_X|^{-1/2}` (`CSS.encNorm`). The encoder of a block with Pauli frame `f` is
`P_f V` (`CSS.enc`; Gottesman, Section 10.1.3).

Proved once, for every such code:

* the encoders are isometries (`CSS.encV_isometry`, `CSS.enc_isometry`);
* the stabilizers fix the encoder (`CSS.ofSymp_mul_encV`) and the logical operators act as `X`
  and `Z` on the logical qubit (`CSS.ofSymp_xL_mul_encV_apply`, `CSS.ofSymp_zL_mul_encV_apply`);
* the row `|0…0⟩` of the encoder is `|C_X|^{-1/2} ⟨0|` (`CSS.encV_zero`);
* the encoder is the indicator of the words satisfying the checks of a list of generators of
  `C_X` whose logical parity is the logical input (`CSS.encV_eq_ite`), from a finite check of
  that description of the cosets of `C_X`.

**Scope restriction:** CSS codes with one logical qubit, described by one vector `L` for both
logical operators, as for `CSS.gadgets`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 5.1 (the code
words of a CSS code), Section 10.1.3 (Pauli frames).

## Main definitions

* `FTQCLean.Tower.CSS.encNorm`, `FTQCLean.Tower.CSS.encV`, `FTQCLean.Tower.CSS.enc`.

## Main statements

* `FTQCLean.Tower.CSS.enc_isometry`, `FTQCLean.Tower.CSS.enc_frame`,
  `FTQCLean.Tower.CSS.ofSymp_mul_encV`, `FTQCLean.Tower.CSS.encV_eq_ite`.
-/

open Finset Matrix FTQCLean.Semantics

namespace FTQCLean.Tower.CSS

open _root_.FTQCLean.Tower.Tableau

variable {B : Type} [Fintype B] [DecidableEq B] (C : CSSCode B) (L : B → F2)

/-- **The normalization of the encoder**: `|C_X|^{-1/2}`. -/
noncomputable def encNorm : ℂ := ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ)⁻¹

open Classical in
/-- **The encoding isometry of a CSS code**: `|w⟩ ↦ |C_X|^{-1/2} ∑_{c ∈ C_X} |c + w L⟩`. -/
noncomputable def encV : Matrix (B → F2) F2 ℂ :=
  fun y w => if y + w • L ∈ C.C_X then encNorm C else 0

/-- **The encoder of a block with a Pauli frame**: `P_f V`. -/
noncomputable def enc (f : Symp B F2) : Matrix (B → F2) F2 ℂ :=
  Pauli.toMatrix (GenPauli.ofSymp f) * encV C L

variable {C L}

omit [DecidableEq B] in
theorem encNorm_ne_zero : encNorm C ≠ 0 := by
  have : (0 : ℝ) < Nat.card C.C_X := Nat.cast_pos.2 Nat.card_pos
  simp [encNorm, (Real.sqrt_pos.2 this).ne']

omit [DecidableEq B] in
theorem star_encNorm_mul : star (encNorm C) * encNorm C = ((Nat.card C.C_X : ℕ) : ℂ)⁻¹ := by
  have h : (0 : ℝ) ≤ Nat.card C.C_X := Nat.cast_nonneg _
  have hs := Real.mul_self_sqrt h
  simp only [encNorm, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← Complex.ofReal_mul, hs]
  simp

theorem ofSymp_zero : Pauli.toMatrix (GenPauli.ofSymp (0 : Symp B F2) : Pauli B) = 1 := by
  have h : (GenPauli.ofSymp (0 : Symp B F2) : Pauli B) = 1 := by
    ext <;> simp
  rw [h, map_one]

theorem enc_zero : enc C L 0 = encV C L := by
  rw [enc, ofSymp_zero, Matrix.one_mul]

/-- **The frame law**: the encoder with a frame is the Pauli operator of the frame times the
encoder with frame `0`. -/
theorem enc_frame (f : Symp B F2) :
    enc C L f = Pauli.toMatrix (GenPauli.ofSymp f) * enc C L 0 := by
  rw [enc_zero]
  rfl

omit [DecidableEq B] in
/-- The logical vector is not a stabilizer when it lies in `C_X^⊥` with `L ⬝ L = 1`. -/
theorem notMem_of_dotProduct (hL : L ∈ C.C_X.dual) (hLL : L ⬝ᵥ L = 1) : L ∉ C.C_X := fun h => by
  have := dotL_eq_zero hL h
  simp only [dotL, LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [hLL] at this
  exact one_ne_zero this

open Classical in
theorem card_coset (w : F2) :
    (univ.filter fun y : B → F2 => y + w • L ∈ C.C_X).card = Nat.card C.C_X := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.addRight (w • L)) fun _ => Iff.rfl)

omit [DecidableEq B] in
theorem smul_mem_iff (hL : L ∉ C.C_X) (w : F2) : w • L ∈ C.C_X ↔ w = 0 := by
  rcases F2.eq_zero_or_eq_one w with rfl | rfl
  · simp
  · simp [hL]

/-- **The encoding isometry is an isometry**: `Vᴴ V = 1`, when `L ∉ C_X`. -/
theorem encV_isometry (hL : L ∉ C.C_X) : (encV C L)ᴴ * encV C L = 1 := by
  classical
  ext w w'
  have key : ∀ y, star (encV C L y w) * encV C L y w' =
      if y + w • L ∈ C.C_X ∧ w = w' then star (encNorm C) * encNorm C else 0 := by
    intro y
    unfold encV
    by_cases h1 : y + w • L ∈ C.C_X
    · by_cases h2 : y + w' • L ∈ C.C_X
      · have hw : w = w' := by
          have h3 := C.C_X.add_mem h1 h2
          have he : y + w • L + (y + w' • L) = (w + w') • L := by
            funext b
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul]
            generalize y b = a; generalize w * L b = c; generalize w' * L b = d
            revert a c d; decide
          rw [he, smul_mem_iff hL] at h3
          exact (by decide : ∀ a b : F2, a + b = 0 → a = b) w w' h3
        subst hw
        simp [h1]
      · have hw : w ≠ w' := fun e => h2 (e ▸ h1)
        simp [h1, h2, hw]
    · simp [h1]
  simp only [Matrix.mul_apply, conjTranspose_apply, key]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hw : w = w'
  · subst hw
    simp only [and_true, card_coset, star_encNorm_mul, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  · simp [hw, Matrix.one_apply_ne hw]

/-- **The encoders are isometries**: `(P_f V)ᴴ (P_f V) = 1`. -/
theorem enc_isometry (hL : L ∉ C.C_X) (f : Symp B F2) : (enc C L f)ᴴ * enc C L f = 1 :=
  ofSymp_mul_isometry f (encV_isometry hL)

omit [DecidableEq B] in
/-- **The row `|0…0⟩` of the encoder**: only `|0̄⟩` has amplitude there. -/
theorem encV_zero (hL : L ∉ C.C_X) (w : F2) :
    encV C L 0 w = if w = 0 then encNorm C else 0 := by
  classical
  unfold encV
  rw [zero_add]
  exact if_congr (smul_mem_iff hL w) rfl rfl

omit [DecidableEq B] in
/-- **The encoder as an indicator of checks**: when the coset `C_X + w L` is the set of words
satisfying the checks `checks` with logical parity `w` along `lg` (a finite check on the code),
the encoder is the indicator of these words. -/
theorem encV_eq_ite (checks : List (List B)) (lg : List B)
    (h : ∀ y w, y + w • L ∈ C.C_X ↔ (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ (lg.map y).sum + w = 0)
    (y : B → F2) (w : F2) : encV C L y w =
      if (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ (lg.map y).sum + w = 0 then encNorm C else 0 := by
  classical
  unfold encV
  exact if_congr (h y w) rfl rfl

/-- **The stabilizers fix the encoder** (Gottesman, Section 5.1): `P_v V = V` for every `v` with
`X` part in `C_X` and `Z` part in `C_Z`, when `L ∈ C_Z^⊥`. -/
theorem ofSymp_mul_encV (hL : L ∈ C.C_Z.dual) (v : Symp B F2) (hv : v ∈ C.toStabCode.hat) :
    Pauli.toMatrix (GenPauli.ofSymp v) * encV C L = encV C L := by
  classical
  rw [CSSCode.mem_hat_toStabCode] at hv
  ext y w
  rw [ofSymp_mul_apply]
  unfold encV
  by_cases h : y + w • L ∈ C.C_X
  · have h' : y + Symp.x v + w • L ∈ C.C_X := by
      rw [add_right_comm]; exact C.C_X.add_mem h hv.1
    simp only [h, h', ↓reduceIte]
    have hz : Symp.z v ⬝ᵥ (y + Symp.x v) = 0 := by
      have hy : y + Symp.x v = (y + Symp.x v + w • L) + w • L := by
        rw [add_assoc, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]
      rw [hy, dotProduct_add, dotProduct_smul,
        C.dotProduct_eq_zero' h' hv.2, LinearCode.mem_dual.1 hL _ hv.2]
      simp
    rw [hz, F2.sign_zero, one_mul]
  · have h' : y + Symp.x v + w • L ∉ C.C_X := fun h' => h (by
      have := C.C_X.add_mem h' hv.1
      have hxx : Symp.x v + Symp.x v = 0 := funext fun _ => CharTwo.add_self_eq_zero _
      rwa [add_right_comm, add_assoc y, hxx, add_zero] at this)
    simp only [h, h', ↓reduceIte, mul_zero]

/-- **The logical `X̄ = X^L` acts as `X` on the logical qubit.** -/
theorem ofSymp_xL_mul_encV_apply (y : B → F2) (w : F2) :
    (Pauli.toMatrix (GenPauli.ofSymp (Symp.mk L 0)) * encV C L) y w = encV C L y (w + 1) := by
  classical
  rw [ofSymp_mul_apply]
  simp only [Symp.z_mk, Symp.x_mk, zero_dotProduct, F2.sign_zero, one_mul]
  unfold encV
  refine if_congr ?_ rfl rfl
  rw [add_smul, one_smul, add_right_comm, add_assoc]

/-- **The logical `Z̄ = Z^L` acts as `Z` on the logical qubit**, when `L ∈ C_X^⊥` and
`L ⬝ L = 1`. -/
theorem ofSymp_zL_mul_encV_apply (hL : L ∈ C.C_X.dual) (hLL : L ⬝ᵥ L = 1) (y : B → F2)
    (w : F2) :
    (Pauli.toMatrix (GenPauli.ofSymp (Symp.mk 0 L)) * encV C L) y w =
      F2.sign ℂ w * encV C L y w := by
  classical
  rw [ofSymp_mul_apply]
  simp only [Symp.z_mk, Symp.x_mk, add_zero]
  unfold encV
  by_cases h : y + w • L ∈ C.C_X
  · have hy : y = (y + w • L) + w • L := by
      rw [add_assoc, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]
    have hc : (y + w • L) ⬝ᵥ L = 0 := LinearCode.mem_dual.1 hL _ h
    have hd : L ⬝ᵥ y = w := by
      rw [hy, dotProduct_add, dotProduct_comm, hc, dotProduct_smul, hLL]
      simp
    rw [hd]
  · simp [h]

end FTQCLean.Tower.CSS
