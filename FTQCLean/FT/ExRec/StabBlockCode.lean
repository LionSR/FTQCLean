/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.EnvCode
/-!
# Block codes of the towers built from the block code of a stabilizer code

The code of a block in a tower is `HilbertMB.BlockCode`. For a stabilizer code with a frame it is
`HilbertMB.Stab.blockCode F z`: the \*-decoder of the frame `F` and the `r`-filters of Definition
10.7 in syndrome coordinates. The blocks of the gadget tables of the library also contain ancillas,
and their registers are labelled in other ways. They are obtained from `Stab.blockCode` by the
operations of this file and by `BlockCode.envExt` (a workspace in the syndrome register).

## Main definitions

* `BlockCode.relabel`: a block code with relabelled physical, logical and syndrome registers;
  `BlockCode.reindexY`: with a relabelled physical register.
* `BlockCode.withAncilla`: a block of one code next to an ancilla block of another code, whose
  logical value and syndrome belong to the syndrome register.
* `BlockCode.withPass`: the same \*-decoder with the filters of a table of accepted syndromes.
* `BlockCode.ofDecoding`: the block code of a classical code, given by the decoding of the basis
  states of a block and the weights of the syndromes.

## Main statements

* `Stab.blockCode_filt_eq`: for a frame whose table has least weight, the `r`-filter of a
  stabilizer code accepts the syndromes whose entry in the table has weight at most `r`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.7, 10.8, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace BlockCode

variable {Y Y' Lb Lb' Rb Rb' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb'] [Fintype Rb] [DecidableEq Rb]
  [Fintype Rb'] [DecidableEq Rb']

/-- **A block code read through relabellings** of its physical register, of its logical register
and of its syndrome register. -/
noncomputable def relabel (Q : BlockCode Y Lb Rb) (eY : Y' ≃ Y) (eL : Lb' ≃ Lb) (eR : Rb' ≃ Rb) :
    BlockCode Y' Lb' Rb' where
  D := Q.D.submatrix (Equiv.prodCongr eL eR) eY
  D_isometry := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, Q.D_isometry, submatrix_one_equiv]
  D_unitary := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, Q.D_unitary, submatrix_one_equiv]
  filt r := (Q.filt r).submatrix eR eR
  filt_isHermitian r := (Q.filt_isHermitian r).submatrix eR
  filt_mono r r' h := by rw [submatrix_mul_equiv, Q.filt_mono r r' h]
  zero := eR.symm Q.zero
  filt_zero r := by
    have h : (Pi.single (eR.symm Q.zero) 1 : Rb' → ℂ) = Pi.single Q.zero 1 ∘ eR := by
      funext x
      by_cases hx : x = eR.symm Q.zero
      · rw [hx, Pi.single_eq_same, Function.comp_apply, Equiv.apply_symm_apply, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hx, Function.comp_apply,
          Pi.single_eq_of_ne fun h => hx (eR.eq_symm_apply.2 h)]
    rw [h, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
      Q.filt_zero]

/-- **A block code read through a relabelling of its physical register.** -/
noncomputable def reindexY (Q : BlockCode Y Lb Rb) (e : Y' ≃ Y) : BlockCode Y' Lb Rb :=
  Q.relabel e (Equiv.refl _) (Equiv.refl _)

/-- The \*-decoder of a code with a relabelled physical register. -/
theorem reindexY_D (Q : BlockCode Y Lb Rb) (e : Y' ≃ Y) :
    (Q.reindexY e).D = Q.D.submatrix id e :=
  rfl

/-- The filters of a code with a relabelled physical register. -/
theorem reindexY_filt (Q : BlockCode Y Lb Rb) (e : Y' ≃ Y) (r : ℕ) :
    (Q.reindexY e).filt r = Q.filt r :=
  rfl

/-- **A block code read through a relabelling of its physical register, conjugated.** -/
theorem reindexY_conj (Q : BlockCode Y Lb Rb) (e : Y' ≃ Y)
    (X : Matrix (Lb × Rb) (Lb × Rb) ℂ) :
    (Q.reindexY e).Dᴴ * X * (Q.reindexY e).D = (Q.Dᴴ * X * Q.D).submatrix e e :=
  rfl

/-- **A block with an ancilla block**: the \*-decoder decodes both blocks, the logical value and
the syndrome of the ancilla block belong to the syndrome register, and the `r`-filter accepts the
syndromes that the `r`-filters of both blocks accept. `a₀` is the logical value of the ancilla
block in the trivial syndrome. -/
noncomputable def withAncilla (Q : BlockCode Y Lb Rb) (Q' : BlockCode Y' Lb' Rb') (a₀ : Lb') :
    BlockCode (Y × Y') Lb (Rb × (Lb' × Rb')) where
  D := (Q.D ⊗ₖ Q'.D).submatrix (Equiv.prodAssoc Lb Rb (Lb' × Rb')).symm (Equiv.refl _)
  D_isometry := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
      ← mul_kronecker_mul, Q.D_isometry, Q'.D_isometry, one_kronecker_one, submatrix_one_equiv]
  D_unitary := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
      ← mul_kronecker_mul, Q.D_unitary, Q'.D_unitary, one_kronecker_one, submatrix_one_equiv]
  filt r := Q.filt r ⊗ₖ ((1 : Matrix Lb' Lb' ℂ) ⊗ₖ Q'.filt r)
  filt_isHermitian r := by
    rw [Matrix.IsHermitian, conjTranspose_kronecker, conjTranspose_kronecker,
      (Q.filt_isHermitian r).eq, (Q'.filt_isHermitian r).eq, conjTranspose_one]
  filt_mono r r' h := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Q.filt_mono r r' h, Q'.filt_mono r r' h,
      Matrix.one_mul]
  zero := (Q.zero, (a₀, Q'.zero))
  filt_zero r := by
    have h1 := fun a => congrFun (Q.filt_zero r) a
    have h2 := fun a => congrFun (Q'.filt_zero r) a
    simp only [mulVec_single_one, col_apply] at h1 h2 ⊢
    funext ⟨a, l, b⟩
    rw [col_apply, kroneckerMap_apply, kroneckerMap_apply, h1, h2, Matrix.one_apply]
    simp only [Pi.single_apply, Prod.mk.injEq]
    by_cases ha : a = Q.zero <;> by_cases hl : l = a₀ <;> by_cases hb : b = Q'.zero <;>
      simp [ha, hl, hb]

/-- **A block code with the filters of a table**: the `r`-filter accepts the syndromes `ρ` with
`pass r ρ`. -/
noncomputable def withPass (Q : BlockCode Y Lb Rb) (pass : ℕ → Rb → Prop)
    [∀ r ρ, Decidable (pass r ρ)] (hmono : ∀ r r' ρ, r ≤ r' → pass r ρ → pass r' ρ) (zero : Rb)
    (hzero : ∀ r, pass r zero) : BlockCode Y Lb Rb where
  D := Q.D
  D_isometry := Q.D_isometry
  D_unitary := Q.D_unitary
  filt r := diagonal fun ρ => if pass r ρ then 1 else 0
  filt_isHermitian r := by
    refine isHermitian_diagonal_iff.2 fun ρ => ?_
    by_cases h : pass r ρ
    · rw [ite_eq_left h]
      exact IsSelfAdjoint.one ℂ
    · rw [ite_eq_right h]
      exact IsSelfAdjoint.zero ℂ
  filt_mono r r' h := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext ρ
    by_cases h1 : pass r ρ
    · rw [ite_eq_left h1, ite_eq_left (hmono r r' ρ h h1), mul_one]
    · rw [ite_eq_right h1, mul_zero]
  zero := zero
  filt_zero r := by
    funext ρ
    rw [mulVec_diagonal]
    by_cases h : ρ = zero
    · rw [h, ite_eq_left (hzero r), one_mul]
    · rw [Pi.single_eq_of_ne h, mul_zero]

/-! ### Classical codes -/

/-- **The block code of a classical code** (Gottesman, Section 15.3.1, p. 287): the decoding `e`
of the basis states of a block gives their logical value and their syndrome, and the `r`-filter
accepts the syndromes of weight `wt` at most `r`. -/
noncomputable def ofDecoding (e : Y ≃ Lb × Rb) (wt : Rb → ℕ) (zero : Rb) (h : wt zero = 0) :
    BlockCode Y Lb Rb :=
  withPass
    { D := (1 : Matrix (Lb × Rb) (Lb × Rb) ℂ).submatrix id e
      D_isometry := by
        rw [conjTranspose_submatrix, conjTranspose_one, ← Equiv.coe_refl, submatrix_mul_equiv,
          Matrix.one_mul, submatrix_one_equiv]
      D_unitary := by
        rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.one_mul,
          submatrix_id_id]
      filt := fun _ => 1
      filt_isHermitian := fun _ => isHermitian_one
      filt_mono := fun _ _ _ => Matrix.one_mul _
      zero := zero
      filt_zero := fun _ => Matrix.one_mulVec _ }
    (fun r s => wt s ≤ r) (fun _ _ _ hr hs => hs.trans hr) zero fun _ => h.trans_le (Nat.zero_le _)

variable (e : Y ≃ Lb × Rb) (wt : Rb → ℕ) (zero : Rb) (h : wt zero = 0)

/-- The \*-decoder of a classical code maps a basis state to its decoding. -/
theorem ofDecoding_D : (ofDecoding e wt zero h).D = (1 : Matrix _ _ ℂ).submatrix id e :=
  rfl

/-- The filters of a classical code are given by the weights of the syndromes. -/
theorem ofDecoding_filt (r : ℕ) :
    (ofDecoding e wt zero h).filt r = diagonal fun s => if wt s ≤ r then 1 else 0 :=
  rfl

/-- **An operator on a block of a classical code in decoded coordinates.** -/
theorem ofDecoding_conj (M : Matrix Y Y ℂ) :
    (ofDecoding e wt zero h).D * M * ((ofDecoding e wt zero h).D)ᴴ =
      M.submatrix e.symm e.symm := by
  have hM : M = (M.submatrix e.symm e.symm).submatrix e e := by simp
  conv_lhs => rw [hM]
  rw [ofDecoding_D, conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv,
    submatrix_mul_equiv, Matrix.one_mul, Matrix.mul_one, submatrix_id_id]

end BlockCode

namespace Stab

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {S : StabCode ι} (F : S.Frame lam κ)
  (z : F.toLogicalFrame.ZeroState)

/-- **The filters of the block code of a stabilizer code are those of its table** (Gottesman,
Definition 10.7): when every entry of the table of the frame has the least weight of its
syndrome, the `r`-filter accepts the syndromes whose entry has weight at most `r`. -/
theorem blockCode_filt_eq (hF : F.IsMinWeight) (r : ℕ) :
    (blockCode F z).filt r =
      diagonal fun s => if (F.dec s).weight ≤ r then (1 : ℂ) else 0 := by
  rw [blockCode_filt, Pauli.syndromeFilter]
  refine congrArg diagonal (funext fun s => ?_)
  by_cases h : (F.dec s).weight ≤ r
  · rw [ite_eq_left h, ite_eq_left ((F.weight_dec_le_iff hF).1 h)]
  · rw [ite_eq_right h, ite_eq_right (mt (F.weight_dec_le_iff hF).2 h)]

end Stab

end HilbertMB
