/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Encoder

/-!
# The encoder of a CSS code with several logical qubits

The register form of `FTQCLean.FT.Tower.CSS.Encoder`. For a CSS code `C` on the block `B` and
logical vectors `L a` (`a ∈ μ`), the encoder is

`|x̄⟩ ↦ |C_X|^{-1/2} ∑_{c ∈ C_X} |c + ∑_a x_a L_a⟩`,

a matrix with columns indexed by the configurations `μ → F2` of the logical qubits of the block
(`CSS.rencV`), and with a Pauli frame `f` the matrix `P_f V` (`CSS.renc`). It is an isometry as
soon as no nonzero combination of the logical vectors is a stabilizer (`CSS.rencV_isometry`); it
is the indicator of the words satisfying a list of checks with logical parities read along lists
`lg a` (`CSS.rencV_eq_ite`), and that description follows from a dual basis of the code
(`CSS.renc_checks_of_dualBasis`), a finite identity of matrices.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 5.1 (CSS
codes and their encoders); Yamasaki–Koashi, arXiv:2207.08826v3, the codes `Q_r` with their
`K_r` logical qubits.

## Main definitions

* `FTQCLean.Tower.CSS.lword`, `FTQCLean.Tower.CSS.rencV`, `FTQCLean.Tower.CSS.renc`.

## Main statements

* `FTQCLean.Tower.CSS.renc_isometry`, `FTQCLean.Tower.CSS.renc_frame`.
* `FTQCLean.Tower.CSS.renc_checks_of_dualBasis`.
-/

open Finset Matrix

namespace FTQCLean.Tower.CSS

open _root_.FTQCLean.Tower.Tableau

variable {B μ : Type} [Fintype B] [DecidableEq B] [Fintype μ] [DecidableEq μ]

/-- **The logical word** `∑_a x_a L_a` of a configuration `x` of the logical qubits
(Gottesman, Section 5.1). -/
def lword (L : μ → B → F2) (x : μ → F2) : B → F2 := fun b => ∑ a, x a * L a b

omit [Fintype B] [DecidableEq B] [DecidableEq μ] in
theorem lword_add (L : μ → B → F2) (x x' : μ → F2) :
    lword L (x + x') = lword L x + lword L x' := by
  funext b
  simp only [lword, Pi.add_apply, add_mul, sum_add_distrib]

variable (C : CSSCode B) (L : μ → B → F2)

open Classical in
/-- **The encoding isometry of a CSS code with the logical qubits `μ`** (Gottesman, Section 5.1;
Yamasaki–Koashi, arXiv:2207.08826v3, the encoder of `Q_r` on its `K_r` logical qubits):
`|x⟩ ↦ |C_X|^{-1/2} ∑_{c ∈ C_X} |c + ∑_a x_a L_a⟩`. -/
noncomputable def rencV : Matrix (B → F2) (μ → F2) ℂ :=
  fun y x => if y + lword L x ∈ C.C_X then encNorm C else 0

/-- **The encoder of a block of `μ` logical qubits with a Pauli frame**: `P_f V`. -/
noncomputable def renc (f : Symp B F2) : Matrix (B → F2) (μ → F2) ℂ :=
  Pauli.toMatrix (GenPauli.ofSymp f) * rencV C L

variable {C L}

omit [DecidableEq μ] in
theorem renc_zero : renc C L 0 = rencV C L := by
  rw [renc, ofSymp_zero, Matrix.one_mul]

omit [DecidableEq μ] in
/-- **The frame law** of the register encoder. -/
theorem renc_frame (f : Symp B F2) :
    renc C L f = Pauli.toMatrix (GenPauli.ofSymp f) * renc C L 0 := by
  rw [renc_zero]
  rfl

omit [DecidableEq μ] in
open Classical in
theorem card_rcoset (x : μ → F2) :
    (univ.filter fun y : B → F2 => y + lword L x ∈ C.C_X).card = Nat.card C.C_X := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.addRight (lword L x)) fun _ => Iff.rfl)

omit [DecidableEq μ] in
/-- **The register encoding isometry is an isometry**, when no nonzero combination of the
logical vectors is a stabilizer. -/
theorem rencV_isometry (hL : ∀ x, lword L x ∈ C.C_X → x = 0) : (rencV C L)ᴴ * rencV C L = 1 := by
  classical
  ext w w'
  have key : ∀ y, star (rencV C L y w) * rencV C L y w' =
      if y + lword L w ∈ C.C_X ∧ w = w' then star (encNorm C) * encNorm C else 0 := by
    intro y
    unfold rencV
    by_cases h1 : y + lword L w ∈ C.C_X
    · by_cases h2 : y + lword L w' ∈ C.C_X
      · have hw : w = w' := by
          have h3 := C.C_X.add_mem h1 h2
          have he : y + lword L w + (y + lword L w') = lword L (w + w') := by
            rw [lword_add]
            funext b
            simp only [Pi.add_apply]
            generalize y b = a; generalize lword L w b = c; generalize lword L w' b = d
            revert a c d; decide
          rw [he] at h3
          have h0 := hL _ h3
          funext a
          have := congrFun h0 a
          simp only [Pi.add_apply, Pi.zero_apply] at this
          exact (by decide : ∀ a b : F2, a + b = 0 → a = b) _ _ this
        subst hw
        simp [h1]
      · have hw : w ≠ w' := fun e => h2 (e ▸ h1)
        simp [h1, h2, hw]
    · simp [h1]
  simp only [Matrix.mul_apply, conjTranspose_apply, key]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hw : w = w'
  · subst hw
    simp only [and_true, card_rcoset, star_encNorm_mul, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  · simp [hw, Matrix.one_apply_ne hw]

omit [DecidableEq μ] in
/-- **The register encoders are isometries**: `(P_f V)ᴴ (P_f V) = 1`. -/
theorem renc_isometry (hL : ∀ x, lword L x ∈ C.C_X → x = 0) (f : Symp B F2) :
    (renc C L f)ᴴ * renc C L f = 1 :=
  ofSymp_mul_isometry f (rencV_isometry hL)

omit [DecidableEq B] [DecidableEq μ] in
/-- **The row `|0…0⟩` of the register encoder**: only `|0̄…0̄⟩` has amplitude there. -/
theorem rencV_zero (hL : ∀ x, lword L x ∈ C.C_X → x = 0) (x : μ → F2) :
    rencV C L 0 x = if x = 0 then encNorm C else 0 := by
  classical
  unfold rencV
  rw [zero_add]
  refine if_congr ⟨hL x, fun h => ?_⟩ rfl rfl
  subst h
  have : lword L (0 : μ → F2) = 0 := by funext b; simp [lword]
  rw [this]
  exact C.C_X.zero_mem

omit [DecidableEq B] [DecidableEq μ] in
/-- **The register encoder as an indicator of checks**: when the coset `C_X + ∑_a x_a L_a` is
the set of words satisfying the checks `checks` with logical parities `x a` along `lg a`, the
encoder is the indicator of these words. -/
theorem rencV_eq_ite (checks : List (List B)) (lg : μ → List B)
    (h : ∀ y x, y + lword L x ∈ C.C_X ↔
      (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ ∀ a, ((lg a).map y).sum + x a = 0)
    (y : B → F2) (x : μ → F2) : rencV C L y x =
      if (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ ∀ a, ((lg a).map y).sum + x a = 0 then
        encNorm C else 0 := by
  classical
  unfold rencV
  exact if_congr (h y x) rfl rfl

/-! ### The checks from a dual basis -/

section DualBasis

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

/-- The matrix of the logical vectors, one row per logical qubit. -/
def lmat (L : μ → B → F2) : Matrix μ B F2 := Matrix.of L

omit [Fintype B] [DecidableEq B] [DecidableEq μ] in
theorem lword_eq_vecMul (x : μ → F2) : lword L x = x ᵥ* lmat L := by
  funext b
  simp [lword, vecMul, dotProduct, lmat]

omit [DecidableEq ρ] in
/-- **The checks of the register encoder from a dual basis** (Gottesman, Section 5.1): if
`C_X` is generated by the rows of `H`, the rows of `H` are orthogonal to each other and to the
logical vectors, the logical vectors are orthonormal, and `Hᵀ Φ + Ĥ H + Lᵀ L = 1` for some
matrices `Φ`, `Ĥ` (a finite identity), then a word `y + ∑_a x_a L_a` is a stabilizer exactly
when `H y = 0` and `L_a ⬝ y = x_a` for every logical qubit `a`. -/
theorem renc_checks_of_dualBasis (H : Matrix ρ B F2)
    (hC : ∀ y, y ∈ C.C_X ↔ ∃ c, c ᵥ* H = y) (hHH : H * Hᵀ = 0) (hHL : H * (lmat L)ᵀ = 0)
    (hLL : lmat L * (lmat L)ᵀ = 1) (Φ : Matrix ρ B F2) (Hh : Matrix B ρ F2)
    (hid : Hᵀ * Φ + Hh * H + (lmat L)ᵀ * lmat L = 1) (y : B → F2) (x : μ → F2) :
    y + lword L x ∈ C.C_X ↔ H *ᵥ y = 0 ∧ lmat L *ᵥ y + x = 0 := by
  rw [hC, lword_eq_vecMul]
  constructor
  · rintro ⟨c, hc⟩
    have hy : y = c ᵥ* H + x ᵥ* lmat L := by
      rw [hc]
      funext b
      simp only [Pi.add_apply]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have e1 : H *ᵥ (c ᵥ* H) = 0 := by
      rw [← mulVec_transpose, mulVec_mulVec, hHH, zero_mulVec]
    refine ⟨?_, ?_⟩
    · rw [hy, mulVec_add, e1, zero_add, ← mulVec_transpose,
        mulVec_mulVec, hHL, zero_mulVec]
    · rw [hy, mulVec_add, ← mulVec_transpose, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
        show lmat L * Hᵀ = (H * (lmat L)ᵀ)ᵀ by rw [transpose_mul, transpose_transpose], hHL,
        transpose_zero, zero_mulVec, zero_add, hLL, one_mulVec]
      funext a
      simp only [Pi.add_apply, Pi.zero_apply]
      generalize x a = u; revert u; decide
  · rintro ⟨h1, h2⟩
    set z := y + x ᵥ* lmat L
    have hz1 : H *ᵥ z = 0 := by
      rw [mulVec_add, h1, zero_add, ← mulVec_transpose, mulVec_mulVec, hHL, zero_mulVec]
    have hz2 : lmat L *ᵥ z = 0 := by
      rw [mulVec_add, ← mulVec_transpose, mulVec_mulVec, hLL, one_mulVec]
      exact h2
    have hz : z = (1 : Matrix B B F2) *ᵥ z := (one_mulVec z).symm
    rw [← hid, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hz1,
      hz2, mulVec_zero, mulVec_zero, add_zero, add_zero, mulVec_transpose] at hz
    exact ⟨Φ *ᵥ z, hz.symm⟩

end DualBasis

end FTQCLean.Tower.CSS
