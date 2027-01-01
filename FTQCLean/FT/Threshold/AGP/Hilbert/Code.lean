/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.Decode
import FTQCLean.FT.ExRec.SharedEnvironment.PauliFTE
import FTQCLean.FT.Gadget.ECGadgets
import FTQCLean.Codes.Quantum.Small.CanonicalCodes
import FTQCLean.Pauli.Matrix.Tensor

/-!
# The Steane code of a block with padding systems, and decoded Pauli operators

A block of a level of the AGP tower, laid out for the simulation of Section 14.4.2, holds the
seven data qubits of a Steane block and further systems `X` (ancillas of its gadgets, attempts,
and systems never touched). Its code is the Steane code on the data qubits, with the systems `X`
in the syndrome register: the \*-decoder is the Steane \*-decoder times the identity on `X`, and
the `r`-filter of Definition 10.7 is the Steane `r`-filter, which does not look at `X`.

A Pauli operator of the blocks decodes block by block (Section 3.4 in the coordinates of
Section 14.4.2): on a block it is the Steane-decoded Pauli operator of its data part (a logical
Pauli operator that depends on the syndrome, and a shift of the syndrome), times the Pauli
operator of its part on `X`, in the syndrome register. A Pauli operator whose data part has
weight at most `s` is a gadget with `s` faults satisfying GPP and GCP for the logical identity at
`t = 1` (Definitions 10.10, 10.11; the Steane code has distance `3`).

## Main definitions

* `MemTower.sCodeF.padded X`: **the Steane code of a block with padding systems `X`**.
* `MemTower.dataPart`, `MemTower.padPart`: the parts of a Pauli operator of a padded block.
* `Compile.blockPauli`: the Pauli operator of one block of a Pauli operator of the physical
  systems.

## Main statements

* `BlockCode.relabel_conj`, `BlockCode.IsGab.relabel`: GPP and GCP pass to a relabelled code;
  `BlockCode.IsGab.envExt_kronecker`: GPP and GCP with an operator on the added systems.
* `MemTower.sCodeF.padded_conj_toMatrix`: **the decoded Pauli operator of a padded block** is the
  Steane-decoded Pauli operator of its data part times the Pauli operator of its part on `X`.
* `MemTower.sCodeF.padded_isGab_toMatrix`: a Pauli operator whose data part has weight at most
  `s` satisfies GPP and GCP for the logical identity with `s` faults, at `t = 1`.
* `MemTower.sCodeF_filt_zero`: the `0`-filter of the Steane code accepts the trivial syndrome
  only.
* `Compile.gd_conj_toMatrix`, `SegLevel.regDec_toMatrix`: **the decoded operator of a Pauli
  operator of the physical systems** is the product over the blocks of the decoded Pauli
  operators of the blocks, times the phase.
* `Compile.toMatrix_submatrix_cur_eq_place1`: a Pauli operator acting on the systems of one block
  is a placed operator of that block.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 3.4 and 14.4.2, Theorem 3.5, Definitions 10.7, 10.10, 10.11.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace BlockCode

section Relabel

variable {Y Y' Lb Lb' Rb Rb' E : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb'] [Fintype Rb] [DecidableEq Rb]
  [Fintype Rb'] [DecidableEq Rb'] [Fintype E] [DecidableEq E] (Q : BlockCode Y Lb Rb)

/-- The \*-decoder of a relabelled code. -/
theorem relabel_D (eY : Y' ≃ Y) (eL : Lb' ≃ Lb) (eR : Rb' ≃ Rb) :
    (Q.relabel eY eL eR).D = Q.D.submatrix (Equiv.prodCongr eL eR) eY :=
  rfl

/-- The filters of a relabelled code. -/
theorem relabel_filt (eY : Y' ≃ Y) (eL : Lb' ≃ Lb) (eR : Rb' ≃ Rb) (r : ℕ) :
    (Q.relabel eY eL eR).filt r = (Q.filt r).submatrix eR eR :=
  rfl

/-- **The decoded operators of a relabelled code** are the relabelled decoded operators. -/
theorem relabel_conj (eY : Y' ≃ Y) (eL : Lb' ≃ Lb) (eR : Rb' ≃ Rb) (N : Matrix Y Y ℂ) :
    (Q.relabel eY eL eR).D * N.submatrix eY eY * ((Q.relabel eY eL eR).D)ᴴ =
      (Q.D * N * Q.Dᴴ).submatrix (Equiv.prodCongr eL eR) (Equiv.prodCongr eL eR) := by
  rw [relabel_D, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

/-- The filters of a relabelled code, on the logical and syndrome registers. -/
theorem one_kronecker_filt_relabel (eY : Y' ≃ Y) (eL : Lb' ≃ Lb) (eR : Rb' ≃ Rb) (r : ℕ) :
    (1 : Matrix Lb' Lb' ℂ) ⊗ₖ (Q.relabel eY eL eR).filt r =
      ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt r).submatrix (Equiv.prodCongr eL eR)
        (Equiv.prodCongr eL eR) := by
  rw [relabel_filt, ← submatrix_one_equiv eL, kroneckerMap_submatrix_submatrix]
  rfl

variable {Q}

/-- **GPP and GCP pass to a relabelled code** (Definitions 10.10, 10.11). -/
theorem IsGab.relabel {t s : ℕ} {U : Matrix Lb Lb ℂ} {N : Matrix Y Y ℂ} (h : Q.IsGab t U N s)
    (eY : Y' ≃ Y) (eL : Lb' ≃ Lb) (eR : Rb' ≃ Rb) :
    (Q.relabel eY eL eR).IsGab t (U.submatrix eL eL) (N.submatrix eY eY) s := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rw [relabel_conj, one_kronecker_filt_relabel, one_kronecker_filt_relabel,
      submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, h.prop r hr]
  · obtain ⟨A, hA⟩ := h.correct r hr
    refine ⟨A.submatrix eR eR, ?_⟩
    rw [relabel_conj, one_kronecker_filt_relabel, submatrix_mul_equiv, hA,
      kroneckerMap_submatrix_submatrix]
    rfl

/-- **GPP and GCP with an operator on the added systems** of the code with the added systems in
its syndrome register (Definitions 10.10, 10.11): the filters do not look at the added systems. -/
theorem IsGab.envExt_kronecker {t s : ℕ} {U : Matrix Lb Lb ℂ} {M : Matrix Y Y ℂ}
    (h : Q.IsGab t U M s) (e₀ : E) (K : Matrix E E ℂ) :
    (Q.envExt E e₀).IsGab t U (M ⊗ₖ K) s := by
  have hc : (Q.envExt E e₀).D * (M ⊗ₖ K) * ((Q.envExt E e₀).D)ᴴ =
      ((Q.D * M * Q.Dᴴ) ⊗ₖ K).submatrix (Equiv.prodAssoc Lb Rb E).symm
        (Equiv.prodAssoc Lb Rb E).symm := by
    rw [conj_D_envExt, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rw [hc, one_kronecker_filt_envExt, one_kronecker_filt_envExt, submatrix_mul_equiv,
      submatrix_mul_equiv, submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, h.prop r hr]
  · obtain ⟨A, hA⟩ := h.correct r hr
    refine ⟨A ⊗ₖ K, ?_⟩
    rw [hc, one_kronecker_filt_envExt, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one,
      hA, kronecker_assoc']

end Relabel

end BlockCode

namespace MemTower

open BlockCode

/-! ### The Steane code with padding systems -/

section Steane

/-- The logical and syndrome registers of the Steane code with the logical qubit as `F2`, as
those of the Steane code of the frame. -/
abbrev lsE : F2 × (κS → F2) ≃ (Fin 1 → F2) × (κS → F2) :=
  Equiv.prodCongr eF (Equiv.refl _)

/-- The decoded operators of the Steane code with the logical qubit as `F2`. -/
theorem sCodeF_conj (M : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :
    sCodeF.D * M * sCodeF.Dᴴ =
      (DepthOne.sCode.D * M * DepthOne.sCode.Dᴴ).submatrix lsE lsE := by
  have h := relabel_conj DepthOne.sCode (Equiv.refl _) eF (Equiv.refl _) M
  rw [Equiv.coe_refl, submatrix_id_id] at h
  exact h

/-- **The Steane-decoded Pauli operator** (Section 3.4 in the coordinates of Section 14.4.2): a
Pauli operator `E` of the seven data qubits is, in logical and syndrome coordinates, the shift
of the syndrome by the syndrome of `E` with a logical Pauli operator depending on the syndrome
(`StabCode.Frame.decodedMatrix`). -/
theorem sCodeF_conj_toMatrix (E : Pauli (Fin 7)) :
    sCodeF.D * Pauli.toMatrix E * sCodeF.Dᴴ =
      (DepthOne.sFrame.decodedMatrix E).submatrix lsE lsE := by
  rw [sCodeF_conj, Stab.blockCode_D, conjTranspose_conjTranspose,
    StabCode.Frame.conjTranspose_embed_mul_toMatrix_mul_embed]

/-- **A Pauli operator of weight at most `s` on a Steane block satisfies GPP and GCP for the
logical identity with `s` faults** at `t = 1` (Definitions 10.10, 10.11; Theorem 3.5, the Steane
code having distance `3`). -/
theorem sCode_isGab_toMatrix {E : Pauli (Fin 7)} {s : ℕ} (hE : E.weight ≤ s) :
    DepthOne.sCode.IsGab 1 1 (Pauli.toMatrix E) s := by
  have h1 : FT.transversal1 (fun _ : Fin 7 => (1 : Matrix F2 F2 ℂ)) = 1 := piKron_one
  have h := Gadget.toMatrix_mul_transversal1_isGa DepthOne.sZero DepthOne.sFrame_isMinWeight
    (t := 1) Steane713.distGE_code (u := fun _ => 1) (fun _ => one_mem _) (U_L := 1)
    (by rw [h1, Matrix.one_mul, Matrix.mul_one]) hE
  rw [h1, Matrix.mul_one] at h
  exact Stab.isGab_of_isGa h

/-- The same for the Steane code with the logical qubit as `F2`. -/
theorem sCodeF_isGab_toMatrix {E : Pauli (Fin 7)} {s : ℕ} (hE : E.weight ≤ s) :
    sCodeF.IsGab 1 1 (Pauli.toMatrix E) s := by
  have h := (sCode_isGab_toMatrix hE).relabel (Equiv.refl _) eF (Equiv.refl _)
  rw [submatrix_one_equiv, Equiv.coe_refl, submatrix_id_id] at h
  exact h

/-- **The `0`-filter of the Steane code** accepts the trivial syndrome only (Definition 10.7). -/
theorem sCodeF_filt_zero : sCodeF.filt 0 = diagonal fun s => if s = 0 then (1 : ℂ) else 0 := by
  rw [sCodeF_filt, Stab.blockCode_filt_eq _ _ DepthOne.sFrame_isMinWeight]
  refine congrArg diagonal (funext fun s => ?_)
  by_cases hs : s = 0
  · subst hs
    rw [ite_eq_left rfl, ite_eq_left (by rw [DepthOne.sFrame.dec_zero, GenPauli.weight_one])]
  · rw [ite_eq_right hs, ite_eq_right fun h => hs ?_]
    have h0 := GenPauli.weight_eq_zero.1 (Nat.le_zero.1 h)
    rw [← DepthOne.sFrame.syndrome_dec s, h0]
    exact Pauli.syndrome_scalar _ _

end Steane

section Padded

variable (X : Type) [Fintype X] [DecidableEq X]

/-- The configurations of a padded block: the data qubits and the padding systems. -/
abbrev padE : (Fin 7 ⊕ X → F2) ≃ (Fin 7 → F2) × (X → F2) :=
  Equiv.sumArrowEquivProdArrow (Fin 7) X F2

/-- **The Steane code of a block with padding systems `X`** (Section 14.4.2): the Steane
\*-decoder on the seven data qubits, with the logical qubit as `F2`, and the systems `X` in the
syndrome register; the `r`-filter is the Steane `r`-filter (Definition 10.7) and does not look at
`X`. The trivial syndrome has the systems `X` in `|0⟩`. -/
noncomputable def sCodeF.padded : BlockCode (Fin 7 ⊕ X → F2) F2 ((κS → F2) × (X → F2)) :=
  (sCodeF.envExt (X → F2) 0).reindexY (padE X)

/-- The \*-decoder of the padded Steane code. -/
theorem sCodeF.padded_D : (sCodeF.padded X).D =
    (sCodeF.D ⊗ₖ (1 : Matrix (X → F2) (X → F2) ℂ)).submatrix
      (Equiv.prodAssoc F2 (κS → F2) (X → F2)).symm (padE X) :=
  rfl

/-- The filters of the padded Steane code. -/
theorem sCodeF.padded_filt (r : ℕ) :
    (sCodeF.padded X).filt r = sCodeF.filt r ⊗ₖ (1 : Matrix (X → F2) (X → F2) ℂ) :=
  rfl

/-- The trivial syndrome of the padded Steane code. -/
theorem sCodeF.padded_zero : (sCodeF.padded X).zero = (sCodeF.zero, 0) :=
  rfl

/-- **The decoded operators of the padded Steane code.** -/
theorem sCodeF.padded_conj (N : Matrix (Fin 7 ⊕ X → F2) (Fin 7 ⊕ X → F2) ℂ) :
    (sCodeF.padded X).D * N * ((sCodeF.padded X).D)ᴴ =
      ((sCodeF.D ⊗ₖ (1 : Matrix (X → F2) (X → F2) ℂ)) *
          N.submatrix (padE X).symm (padE X).symm * ((sCodeF.D)ᴴ ⊗ₖ 1)).submatrix
        (Equiv.prodAssoc F2 (κS → F2) (X → F2)).symm
        (Equiv.prodAssoc F2 (κS → F2) (X → F2)).symm := by
  have hN : N = (N.submatrix (padE X).symm (padE X).symm).submatrix (padE X) (padE X) := by
    rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  conv_lhs => rw [hN]
  have h := relabel_conj (sCodeF.envExt (X → F2) 0) (padE X) (Equiv.refl _) (Equiv.refl _)
    (N.submatrix (padE X).symm (padE X).symm)
  rw [Equiv.prodCongr_refl_refl, Equiv.coe_refl, submatrix_id_id, conj_D_envExt] at h
  exact h

/-- **The decoded operator of a product operator of a padded block**: the Steane-decoded operator
of its data part times its operator on the padding systems, in the syndrome register. -/
theorem sCodeF.padded_conj_kronecker (M : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)
    (K : Matrix (X → F2) (X → F2) ℂ) :
    (sCodeF.padded X).D * (M ⊗ₖ K).submatrix (padE X) (padE X) * ((sCodeF.padded X).D)ᴴ =
      ((sCodeF.D * M * sCodeF.Dᴴ) ⊗ₖ K).submatrix
        (Equiv.prodAssoc F2 (κS → F2) (X → F2)).symm
        (Equiv.prodAssoc F2 (κS → F2) (X → F2)).symm := by
  rw [sCodeF.padded_conj, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-! ### Pauli operators of a padded block -/

/-- The part of a Pauli operator of a padded block on the seven data qubits, with its phase. -/
def dataPart (P : Pauli (Fin 7 ⊕ X)) : Pauli (Fin 7) :=
  ⟨P.x ∘ Sum.inl, P.z ∘ Sum.inl, P.phase⟩

/-- The part of a Pauli operator of a padded block on the padding systems, without phase. -/
def padPart (P : Pauli (Fin 7 ⊕ X)) : Pauli X :=
  ⟨P.x ∘ Sum.inr, P.z ∘ Sum.inr, 0⟩

omit [DecidableEq X] in
/-- A Pauli operator of a padded block is the tensor product of its two parts. -/
theorem tensor_dataPart_padPart (P : Pauli (Fin 7 ⊕ X)) :
    GenPauli.tensor (dataPart X P, padPart X P) = P := by
  ext1
  · funext j
    cases j <;> rfl
  · funext j
    cases j <;> rfl
  · simp [dataPart, padPart]

/-- The matrix of a Pauli operator of a padded block is the Kronecker product of the matrices of
its two parts. -/
theorem toMatrix_eq_kronecker (P : Pauli (Fin 7 ⊕ X)) :
    Pauli.toMatrix P = (Pauli.toMatrix (dataPart X P) ⊗ₖ Pauli.toMatrix (padPart X P)).submatrix
      (padE X) (padE X) := by
  conv_lhs => rw [← tensor_dataPart_padPart X P]
  rw [GenPauli.toMatrix_tensor, reindex_apply, Equiv.symm_symm]

/-- **The decoded Pauli operator of a padded block** (Section 3.4 in the coordinates of
Section 14.4.2): the Steane-decoded Pauli operator of the data part (the shift of the syndrome by
its syndrome, and a logical Pauli operator depending on the syndrome), times the Pauli operator of
the part on the padding systems, in the syndrome register. -/
theorem sCodeF.padded_conj_toMatrix (P : Pauli (Fin 7 ⊕ X)) :
    (sCodeF.padded X).D * Pauli.toMatrix P * ((sCodeF.padded X).D)ᴴ =
      ((DepthOne.sFrame.decodedMatrix (dataPart X P)).submatrix lsE lsE ⊗ₖ
          Pauli.toMatrix (padPart X P)).submatrix
        (Equiv.prodAssoc F2 (κS → F2) (X → F2)).symm
        (Equiv.prodAssoc F2 (κS → F2) (X → F2)).symm := by
  rw [toMatrix_eq_kronecker, sCodeF.padded_conj_kronecker, sCodeF_conj_toMatrix]

/-- **A Pauli operator of a padded block whose data part has weight at most `s` satisfies GPP
and GCP for the logical identity with `s` faults**, at `t = 1` (Definitions 10.10, 10.11;
Theorem 3.5): its part on the padding systems stays in the syndrome register. -/
theorem sCodeF.padded_isGab_toMatrix {P : Pauli (Fin 7 ⊕ X)} {s : ℕ}
    (hP : (dataPart X P).weight ≤ s) :
    (sCodeF.padded X).IsGab 1 1 (Pauli.toMatrix P) s := by
  have h := ((sCodeF_isGab_toMatrix hP).envExt_kronecker (0 : X → F2)
    (Pauli.toMatrix (padPart X P))).relabel (padE X) (Equiv.refl _) (Equiv.refl _)
  rw [← toMatrix_eq_kronecker, submatrix_one_equiv] at h
  exact h

end Padded

end MemTower

/-! ### Decoded Pauli operators of the physical systems -/

namespace Compile

section BlockPauli

variable {B B' W : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype W]
  [DecidableEq W]

/-- **The Pauli operator of the block `b`** of a Pauli operator of the physical systems: its
factors on the systems `eb⁻¹ (b, w)`, without phase. -/
def blockPauli (eb : B' ≃ B × W) (P : Pauli B') (b : B) : Pauli W :=
  ⟨fun w => P.x (eb.symm (b, w)), fun w => P.z (eb.symm (b, w)), 0⟩

omit [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype W] [DecidableEq W] in
theorem cur_apply (eb : B' ≃ B × W) (Z : Type) (c : B → W → Z) (p : B') :
    cur eb Z c p = c (eb p).1 (eb p).2 :=
  rfl

omit [DecidableEq B] in
/-- A sign of a sum over the blocks is the product of the signs. -/
private theorem neg_one_pow_val_sum (a : B → F2) :
    (-1 : ℂ) ^ (∑ b, a b).val = ∏ b, (-1 : ℂ) ^ (a b).val := by
  classical
  have key : ∀ s : Finset B, Pauli.phaseChar (∑ x ∈ s, F2.toPhase (a x)) =
      ∏ x ∈ s, Pauli.phaseChar (F2.toPhase (a x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih => rw [sum_insert hb, prod_insert hb, AddChar.map_add_eq_mul, ih]
  simp only [← Pauli.phaseChar_toPhase, map_sum]
  exact key univ

omit [DecidableEq B] in
/-- **A Pauli operator of the physical systems is the product over the blocks of its Pauli
operators of the blocks**, times its phase, the systems being grouped block by block. -/
theorem toMatrix_submatrix_cur (eb : B' ≃ B × W) (P : Pauli B') :
    (Pauli.toMatrix P).submatrix (cur eb F2) (cur eb F2) =
      Complex.I ^ P.phase.val • piKron fun b => Pauli.toMatrix (blockPauli eb P b) := by
  ext c d
  rw [submatrix_apply, Pauli.toMatrix_apply, Matrix.smul_apply, piKron_apply, smul_eq_mul]
  simp only [Pauli.toMatrix_apply, blockPauli]
  by_cases h : ∀ b, c b = d b + fun w => P.x (eb.symm (b, w))
  · have h' : cur eb F2 c = cur eb F2 d + P.x := by
      funext p
      have hp := congrFun (h (eb p).1) (eb p).2
      simpa [cur_apply] using hp
    have hdot : P.z ⬝ᵥ cur eb F2 d = ∑ b, (fun w => P.z (eb.symm (b, w))) ⬝ᵥ d b := by
      simp only [dotProduct, cur_apply]
      rw [← eb.symm.sum_comp, Fintype.sum_prod_type]
      simp
    rw [ite_eq_left h', Finset.prod_congr rfl fun b _ => ite_eq_left (h b), hdot,
      neg_one_pow_val_sum]
    simp
  · obtain ⟨b, hb⟩ := not_forall.1 h
    have h' : cur eb F2 c ≠ cur eb F2 d + P.x := fun h' => hb (funext fun w => by
      simpa [cur_apply] using congrFun h' (eb.symm (b, w)))
    rw [ite_eq_right h', Finset.prod_eq_zero (mem_univ b) (ite_eq_right hb), mul_zero]

/-- **A Pauli operator acting on the systems of one block** is the placed Pauli operator of that
block, times its phase. -/
theorem toMatrix_submatrix_cur_eq_place1 (eb : B' ≃ B × W) (P : Pauli B') (b : B)
    (hP : ∀ p, (eb p).1 ≠ b → P.x p = 0 ∧ P.z p = 0) :
    (Pauli.toMatrix P).submatrix (cur eb F2) (cur eb F2) =
      Complex.I ^ P.phase.val • BlockCode.place1 b (Pauli.toMatrix (blockPauli eb P b)) := by
  rw [toMatrix_submatrix_cur, BlockCode.place1]
  congr 2
  funext c
  by_cases hc : c = b
  · subst hc
    rw [Function.update_self]
  · rw [Function.update_of_ne hc]
    have hne : ∀ w, (eb (eb.symm (c, w))).1 ≠ b := fun w => by
      rw [Equiv.apply_symm_apply]
      exact hc
    have h1 : blockPauli eb P c = 1 := by
      ext1
      · funext w
        exact (hP _ (hne w)).1
      · funext w
        exact (hP _ (hne w)).2
      · rfl
    rw [h1, map_one]

variable {Lb Lb' Rb : Type} [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb']
  [Fintype Rb] [DecidableEq Rb]

/-- **Conjugation by the \*-decoder of the register** is conjugation by the product \*-decoder
of the code, the physical systems grouped block by block (Section 14.4.2). -/
theorem gd_mul_mul_conjTranspose (Q : BlockCode (W → Lb') Lb Rb) (eb : B' ≃ B × W)
    (M : Matrix (B' → Lb') (B' → Lb') ℂ) :
    gd Q eb * M * (gd Q eb)ᴴ =
      Q.gDec B * M.submatrix (cur eb Lb') (cur eb Lb') * (Q.gDec B)ᴴ := by
  have hM : M = (M.submatrix (cur eb Lb') (cur eb Lb')).submatrix (cur eb Lb').symm
      (cur eb Lb').symm := by
    rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  rw [gd, conjTranspose_submatrix]
  conv_lhs => rw [hM]
  rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]

omit [DecidableEq B] in
/-- **The decoded operator of a Pauli operator of the physical systems** (Section 3.4 in the
coordinates of Section 14.4.2): the product over the blocks of the decoded Pauli operators of the
blocks, times the phase. -/
theorem gd_conj_toMatrix (Q : BlockCode (W → F2) Lb Rb) (eb : B' ≃ B × W) (P : Pauli B') :
    gd Q eb * Pauli.toMatrix P * (gd Q eb)ᴴ =
      Complex.I ^ P.phase.val •
        (piKron fun b => Q.D * Pauli.toMatrix (blockPauli eb P b) * Q.Dᴴ).submatrix
          (BlockCode.pairEquiv B Lb Rb).symm (BlockCode.pairEquiv B Lb Rb).symm := by
  classical
  rw [gd_mul_mul_conjTranspose, toMatrix_submatrix_cur, Matrix.mul_smul, Matrix.smul_mul,
    BlockCode.gDec_conj, piKron_conjTranspose, piKron_mul, piKron_mul]

end BlockPauli

end Compile

namespace SegLevel

open HilbertStrip Compile

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' M' : Type} [Fintype B'] [DecidableEq B']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → F2) M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)

/-- **The decoded operator of a Pauli operator of the physical qubits** (Section 3.4 in the
coordinates of Section 14.4.2): the product over the blocks of the decoded Pauli operators of the
blocks, times the phase. -/
theorem regDec_toMatrix (P : Pauli B') :
    H.regDec (Pauli.toMatrix P) = Complex.I ^ P.phase.val •
      (piKron fun b => H.code.D * Pauli.toMatrix (blockPauli H.eb P b) * H.code.Dᴴ).submatrix
        (BlockCode.pairEquiv B Lb Rb).symm (BlockCode.pairEquiv B Lb Rb).symm :=
  gd_conj_toMatrix H.code H.eb P

end SegLevel

end HilbertMB
