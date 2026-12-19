/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryDecode
import FTQCLean.FT.MFUniversal.WireMF
import FTQCSkel.FT.MFUniversal.GadReal

/-!
# The two codes of the measurement-free tower: Steane code and repetition code (Section 15.3.1)

Gottesman, Section 15.3.1, p. 287: the quantum data of a measurement-free protocol is encoded
in a quantum code, here the 7-qubit code, and the classical data in the repetition code, here
of seven bits. Both are written on the same wires of a block (`ECQ2`: seven data wires, and the
workspace of the gadgets), with the workspace in the syndrome register.

The \*-decoder of the repetition code maps the word `y` to its majority and to the syndrome
`(yᵢ + y₀)ᵢ`; the `r`-filter keeps the syndromes of the words within distance `r` of a
codeword.

## Main definitions

* `MFGad.dW`, `MFGad.Wk`, `MFGad.MRb`, `MFGad.wkEquiv`: data wires, workspace, syndrome register.
* `BlockCode.onReg`: a code on another description of its register.
* `MFGad.maj7`, `MFGad.repMap`, `MFGad.repCode`: the repetition code of seven bits.
* `MFGad.mfCodeOf`, `MFGad.mfRd`, `MFGad.mfCode`: the codes of a qubit and of a bit.

## Main statements

* `MFGad.repMap_bijective`, `MFGad.mfRd_of_ne_zero`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Definitions 10.7, 10.8.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip SteaneCh Wire MemTower PauliFrame.TInjection

/-- **A code on another description of its physical register.** -/
def BlockCode.onReg {Y Y' Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
    [DecidableEq Y'] [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]
    (Q : BlockCode Y Lb Rb) (e : Y ≃ Y') : BlockCode Y' Lb Rb where
  D := Q.D.submatrix id e.symm
  D_isometry := by
    rw [conjTranspose_submatrix, ← Equiv.coe_refl, submatrix_mul_equiv, Q.D_isometry,
      submatrix_one_equiv]
  D_unitary := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, Q.D_unitary, submatrix_id_id]
  filt := Q.filt
  filt_isHermitian := Q.filt_isHermitian
  filt_mono := Q.filt_mono
  zero := Q.zero
  filt_zero := Q.filt_zero

namespace MFGad

/-- **The data wire `i` of a block.** -/
def dW (i : Fin 7) : ECQ2 := Sum.inl (Sum.inl (0, i))

/-- **The workspace of a block**: the two ancilla blocks, the record bits, and the wires of the
verifications. -/
abbrev Wk : Type := (Fin 7 → F2) × (Fin 7 → F2) × Rg × (XQ → F2)

/-- **The syndrome register of a block**: the syndrome of the code and the workspace. -/
abbrev MRb : Type := (κS → F2) × Wk

/-- The trivial state of the workspace. -/
def wk0 : Wk := (0, 0, 0, 0)

/-- The register of a block as its data wires and its workspace. -/
def wkEquiv : (Fin 7 → F2) × Wk ≃ Reg2 where
  toFun p := Sum.elim (Sum.elim (gl p.1 p.2.1 p.2.2.1) p.2.2.2.1) p.2.2.2.2
  invFun σ := (b0 (σ ∘ Sum.inl ∘ Sum.inl), b1 (σ ∘ Sum.inl ∘ Sum.inl),
    b2 (σ ∘ Sum.inl ∘ Sum.inl), σ ∘ Sum.inl ∘ Sum.inr, σ ∘ Sum.inr)
  left_inv p := by
    obtain ⟨d, a, b, r, x⟩ := p
    simp [Function.comp_def]
  right_inv σ := by
    simp only
    rw [gl_b]
    funext q
    rcases q with q | q
    · rcases q with q | q <;> rfl
    · rfl

/-! ### The repetition code of seven bits -/

/-- **The majority of seven bits.** -/
def maj7 (y : Fin 7 → F2) : F2 := if 4 ≤ hammingNorm y then 1 else 0

/-- **The majority and the syndrome of a word of seven bits**: the syndrome is `(yᵢ + y₀)ᵢ`. -/
def repMap (y : Fin 7 → F2) : F2 × (Fin 6 → F2) := (maj7 y, fun i => y i.succ + y 0)

/-- Complementing a word of seven bits complements its support: the weights of `y + 1` and `y`
add up to seven. -/
theorem hammingNorm_add_one_add_hammingNorm (y : Fin 7 → F2) :
    hammingNorm (y + 1) + hammingNorm y = 7 := by
  have h : ∀ a : F2, (a + 1 ≠ 0 ↔ ¬a ≠ 0) := by decide
  unfold hammingNorm
  simp only [Pi.add_apply, Pi.one_apply, h]
  rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- Complementing a word of seven bits changes its majority. -/
theorem maj7_add_one_ne (y : Fin 7 → F2) : maj7 (y + 1) ≠ maj7 y := by
  have h := hammingNorm_add_one_add_hammingNorm y
  unfold maj7
  split_ifs <;> first | omega | decide

/-- A word of seven bits is determined by its majority and its syndrome, and all occur. -/
theorem repMap_bijective : Function.Bijective repMap := by
  refine (Fintype.bijective_iff_injective_and_card repMap).2 ⟨fun y y' h => ?_, by simp⟩
  simp only [repMap, Prod.mk.injEq, funext_iff] at h
  obtain ⟨hm, hs⟩ := h
  have k0 : ∀ a c : F2, c = a + (a + c) := by decide
  have k1 : ∀ a b c d : F2, a + b = c + d → c = a + (b + d) := by decide
  have hy : y' = y + fun _ => y 0 + y' 0 := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact k0 _ _
    · exact k1 _ _ _ _ (hs i)
  rcases (show ∀ c : F2, c = 0 ∨ c = 1 by decide) (y 0 + y' 0) with hc | hc
  · rw [hy, hc]
    funext j
    simp
  · rw [hc] at hy
    exact absurd hm.symm (hy ▸ maj7_add_one_ne y)

/-- The syndromes of the repetition code of seven bits are as many as those of the Steane
code. -/
theorem card_synE : Fintype.card (Fin 6 → F2) = Fintype.card (κS → F2) := by
  simp [Steane713.rank_code]

/-- The syndromes of the repetition code as the syndrome register of the Steane code. -/
noncomputable def synE : (Fin 6 → F2) ≃ (κS → F2) := Fintype.equivOfCardEq card_synE

/-- **The decoding of a word of seven bits**: its majority and its syndrome. -/
noncomputable def repEq : (Fin 7 → F2) ≃ F2 × (κS → F2) :=
  (Equiv.ofBijective repMap repMap_bijective).trans (Equiv.prodCongr (Equiv.refl _) synE)

/-- **The weight of a syndrome of the repetition code**: the distance to the nearest codeword
of the words with this syndrome. -/
def repWt (s : Fin 6 → F2) : ℕ := min (hammingNorm s) (7 - hammingNorm s)

/-- **The repetition code of seven bits** (Gottesman, Section 15.3.1), as a code whose logical
register is the bit: the \*-decoder maps a word to its majority and its syndrome, the
`r`-filter keeps the syndromes of weight at most `r`. -/
noncomputable def repCode : BlockCode (Fin 7 → F2) F2 (κS → F2) where
  D := (1 : Matrix (F2 × (κS → F2)) (F2 × (κS → F2)) ℂ).submatrix id repEq
  D_isometry := by
    rw [conjTranspose_submatrix, conjTranspose_one, ← Equiv.coe_refl, submatrix_mul_equiv,
      Matrix.one_mul, submatrix_one_equiv]
  D_unitary := by
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.one_mul,
      submatrix_id_id]
  filt r := Matrix.diagonal fun s => if repWt (synE.symm s) ≤ r then 1 else 0
  filt_isHermitian r := by
    rw [IsHermitian, diagonal_conjTranspose]
    congr 1
    funext s
    simp only [Pi.star_apply]
    split_ifs <;> simp
  filt_mono r r' h := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext s
    by_cases hs : repWt (synE.symm s) ≤ r
    · simp [hs, hs.trans h]
    · simp [hs]
  zero := synE 0
  filt_zero r := by
    rw [diagonal_mulVec_single, Equiv.symm_apply_apply]
    simp [repWt]

/-! ### The codes of a qubit and of a bit on the wires of a block -/

/-- **The code of a qubit (`false`: the Steane code) and of a bit (`true`: the repetition
code)** on the wires of a block: the code on the seven data wires, the workspace in the
syndrome register. -/
noncomputable def mfCodeOf (b : Bool) : BlockCode Reg2 F2 MRb :=
  ((if b then repCode else sCodeF).envExt Wk wk0).onReg wkEquiv

/-- **The classical decoding of the readout of a block**: the majority of the data wires of a
block of a bit, the Hamming decoding of the data wires of a block of a qubit. -/
def mfRd (b : Bool) (y : Reg2) : F2 :=
  if b then maj7 fun i => y (dW i) else decodeBit fun i => y (dW i)

/-- **Decoding a basis state gives the logical basis state of its classical decoding**, for
both codes. -/
theorem mfRd_of_ne_zero (b : Bool) (l : F2) (r : MRb) (y : Reg2)
    (h : (mfCodeOf b).D (l, r) y ≠ 0) : mfRd b y = l := by
  obtain ⟨s, w⟩ := r
  have e : (mfCodeOf b).D (l, (s, w)) y =
      (if b then repCode else sCodeF).D (l, s) (fun i => y (dW i)) *
        (1 : Matrix Wk Wk ℂ) w (wkEquiv.symm y).2 := rfl
  have hz := left_ne_zero_of_mul (e ▸ h)
  by_contra hne
  apply hz
  cases b
  · change star (DepthOne.sFrame.embed DepthOne.sZero (fun i => y (dW i)) (eF l, s)) = 0
    rw [star_eq_zero]
    exact Stab.embed_apply_eq_zero DepthOne.sFrame_zbar DepthOne.sFrame_xbar DepthOne.sFrame_dec
      DepthOne.sZero s hne
  · exact Matrix.one_apply_ne fun he => hne (congrArg Prod.fst he).symm

/-- **The codes of one level of the measurement-free tower** (Gottesman, Section 15.3.1,
p. 287): the 7-qubit code for the qubits, the repetition code of seven bits for the bits. -/
noncomputable def mfCode : WCode ECQ2 MRb where
  code := mfCodeOf
  rd := mfRd
  reads := mfRd_of_ne_zero

end MFGad

end HilbertMB
