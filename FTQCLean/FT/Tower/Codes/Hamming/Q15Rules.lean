/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Hamming.Q15Decoders
import FTQCLean.FT.Tower.Codes.Hamming.CSSData

/-!
# The rules of the gadgets of the `[[15, 7, 3]]` quantum Hamming code `Q_4`

The rules and decoders (`Hamming.Rules 4`) of the gadgets of `Q_4` built from the instruction
lists of `FTQCLean.FT.Tower.Codes.Hamming.Gadgets` (Yamasaki–Koashi, arXiv:2207.08826v3, Section
"Gadgets"; Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 12.3,
12.4 and 13.1), and the CSS data `Q15.data = Hamming.cssData 4 _ Q15.rules`.

The *class* of a string of fifteen outcomes is its Hamming syndrome (four bits) followed by its
seven logical parities along the masks `L_a` (`Q15.clsV`); a word of every class is `Q15.repc`.

* The transversal phase gate is `S` itself (`sPow = 1`): the logical masks have weight `1 mod 4`.
* The preparation of `|0̄…0̄⟩` compares the classes of its two check blocks (the outcomes at the
  positions `144` and `174`); when they agree, the class is the class of the `X` error of the
  data block, which the rule corrects (`Q15.ruleZero`). The preparation of `|+̄…+̄⟩` is the
  conjugate (`Q15.rulePlus`).
* Error correction (`Q15.ruleEC`) reads the syndromes of the two syndrome blocks (positions `204`
  and `423`) and the classes of the four verification blocks (positions `101`, `174`, `320`,
  `393`), as in `tools/hamming_design/design.py`: the `X` correction is the Hamming correction of
  the syndrome of the data plus the class of the `X` error of the `|0̄⟩` ancilla when its checks
  agree; the `Z` correction removes first the class of the `Z` error of the `|+̄⟩` ancilla when
  its checks agree, which reaches the data before the second syndrome is read.
* The decoders are the decoders `Q15.dec 0` of the first logical qubit (the readouts of the
  register gadgets use `Q15.dec a` on the lane `a`).

Every rule is the propagated frame plus a rule read through syndromes, the form required by the
code-specific checks of the register gadgets (`CSS.RChecks`).

## Main definitions

* `FTQCLean.Tower.Hamming.Q15.ruleZero`, `rulePlus`, `ruleEC`: the rules.
* `FTQCLean.Tower.Hamming.Q15.rules`, `FTQCLean.Tower.Hamming.Q15.data`: the rules and the data.
-/

open Matrix

namespace FTQCLean.Tower.Hamming.Q15

open FTQCLean.Tower.CSS _root_.FTQCLean.Tower.Hamming.Gadgets

/-- The block of `Q_4` is nonempty (`2^4 - 1 = 15` qubits). -/
theorem hn : 0 < blockLen 4 := by decide

/-- The block of `Q_4` has fifteen qubits. -/
theorem blockLen_four : blockLen 4 = 15 := rfl

/-! ### Classes -/

/-- The masks of the rows of the class matrix: the four rows of the Hamming matrix, then the
seven logical masks. -/
def clsRow : Fin 11 → ℕ :=
  ![21845, 26214, 30840, 32640, 428, 689, 794, 2198, 2339, 2573, 3008]

/-- The class matrix of `Q_4`: the Hamming matrix stacked on the logical masks (Gottesman,
Section 5.2: the syndrome and the logical value of a string). -/
def clsMat : Matrix (Fin 11) (Fin 15) F2 := Matrix.of fun i j => F2.ofNatBit (clsRow i) j.val

/-- **The class of a string of outcomes**: its Hamming syndrome and its seven logical
parities. -/
def clsV : (Fin 15 → F2) →+ (Fin 11 → F2) := (mulVecLin clsMat).toAddMonoidHom

/-- The Hamming syndrome of a string of outcomes. -/
def synV : (Fin 15 → F2) →+ (Fin 4 → F2) := (mulVecLin hmat).toAddMonoidHom

/-- The syndrome part of a class. -/
def synOf (u : Fin 11 → F2) : Fin 4 → F2 := fun i => u (Fin.castLE (by norm_num) i)

/-- **A word of the class `u`**: the word of weight at most one with its syndrome, plus the
logical vectors that fix its logical parities. -/
def repc (u : Fin 11 → F2) : Fin 15 → F2 :=
  rep1 (synOf u) + lword lvec fun a => u (Fin.natAdd 4 a) + rep1 (synOf u) ⬝ᵥ lvec a

/-- The word of the class `0` is `0`. -/
theorem repc_zero : repc 0 = 0 := by decide

/-- The outcomes of fifteen consecutive locations of a fragment of `n` locations from the position
`s`, as an additive map of records. -/
def strAt (n s : ℕ) : (Fin n → F2) →+ (Fin 15 → F2) where
  toFun ρ j := if h : s + j.val < n then ρ ⟨s + j.val, h⟩ else 0
  map_zero' := by funext j; simp
  map_add' ρ ρ' := by
    funext j
    simp only [Pi.add_apply]
    split_ifs <;> simp

/-- An `X` error on the data block of a preparation. -/
def xOn (w : Fin 15 → F2) : Symp (Fin 1 × Fin (blockLen 4)) F2 := Symp.mk (fun q => w q.2) 0

/-- A `Z` error on the data block of a preparation. -/
def zOn (w : Fin 15 → F2) : Symp (Fin 1 × Fin (blockLen 4)) F2 := Symp.mk 0 (fun q => w q.2)

/-! ### The rules -/

/-- **The rule of the preparation of `|0̄…0̄⟩`** (Gottesman, Section 12.3): the classes of the two
check blocks; when they agree, the `X` correction of their class on the data block. -/
def ruleZero : SynRule ((prepZeroFrag 4 hn).Loc → F2) ((Fin 11 → F2) × (Fin 11 → F2))
    (Symp (Fin 1 × Fin (blockLen 4)) F2) where
  lin := 0
  syn := (clsV.comp (strAt _ 144)).prod (clsV.comp (strAt _ 174))
  corr u := if u.1 = u.2 then xOn (repc u.1) else 0
  corr_zero := by
    simp only [Prod.fst_zero, Prod.snd_zero, ↓reduceIte, repc_zero, xOn]
    funext q; rcases q <;> rfl

/-- **The rule of the preparation of `|+̄…+̄⟩`**, the conjugate of `Q15.ruleZero`. -/
def rulePlus : SynRule ((prepPlusFrag 4 hn).Loc → F2) ((Fin 11 → F2) × (Fin 11 → F2))
    (Symp (Fin 1 × Fin (blockLen 4)) F2) where
  lin := 0
  syn := (clsV.comp (strAt _ 144)).prod (clsV.comp (strAt _ 174))
  corr u := if u.1 = u.2 then zOn (repc u.1) else 0
  corr_zero := by
    simp only [Prod.fst_zero, Prod.snd_zero, ↓reduceIte, repc_zero, zOn]
    funext q; rcases q <;> rfl

/-- The syndromes read by error correction: the syndrome of the block `A`, the classes of its
checks `A₀`, `A₁`, the syndrome of the block `B` and the classes of its checks `B₀`, `B₁`. -/
abbrev ECSyn : Type :=
  (Fin 4 → F2) × (Fin 11 → F2) × (Fin 11 → F2) × (Fin 4 → F2) × (Fin 11 → F2) × (Fin 11 → F2)

/-- The correction of error correction from its syndromes (`tools/hamming_design/design.py`,
`ec_corr`). -/
def ecCorr (u : ECSyn) : Symp (Fin (blockLen 4)) F2 :=
  Symp.mk (rep1 u.1 + if u.2.2.2.2.1 = u.2.2.2.2.2 then repc u.2.2.2.2.1 else 0)
    (if u.2.1 = u.2.2.1 then rep1 (u.2.2.2.1 + synOf u.2.1) + repc u.2.1 else rep1 u.2.2.2.1)

/-- **The rule of Steane's error correction of `Q_4` with verified ancillas** (Gottesman,
Section 12.4): the syndromes of the two syndrome blocks and the classes of their four checks. -/
def ruleEC : SynRule ((ecFrag 4 hn).Loc → F2) ECSyn (Symp (Fin (blockLen 4)) F2) where
  lin := 0
  syn := (synV.comp (strAt _ 204)).prod ((clsV.comp (strAt _ 101)).prod
    ((clsV.comp (strAt _ 174)).prod ((synV.comp (strAt _ 423)).prod
      ((clsV.comp (strAt _ 320)).prod (clsV.comp (strAt _ 393))))))
  corr := ecCorr
  corr_zero := by
    simp only [ecCorr, Prod.fst_zero, Prod.snd_zero, ↓reduceIte, repc_zero, rep1_zero,
      add_zero]
    funext q; rcases q <;> rfl

/-- **The rules and decoders of the gadgets of `Q_4`** (Yamasaki–Koashi, arXiv:2207.08826v3,
Section "Gadgets"): the transversal phase gate `S`, every rule the propagated frame plus a rule
read through syndromes, and the decoders of the first logical qubit. -/
def rules : Rules 4 hn where
  sPow := 1
  trackZero f r := restrictInl ((prepZeroFrag 4 hn).outFrame (extendInl f) 0) +
    ruleZero.eval (r + (prepZeroFrag 4 hn).flipIn (extendInl f) 0)
  trackPlus f r := restrictInl ((prepPlusFrag 4 hn).outFrame (extendInl f) 0) +
    rulePlus.eval (r + (prepPlusFrag 4 hn).flipIn (extendInl f) 0)
  ecTrack f r := restrictInl ((ecFrag 4 hn).outFrame (extendInl f) 0) +
    ruleEC.eval (r + (ecFrag 4 hn).flipIn (extendInl f) 0)
  decZ := dec 0
  decX := dec 0

/-- **The CSS data of the gadgets of `Q_4`**: `Hamming.cssData 4` with the rules `Q15.rules`. -/
abbrev data : CSS.Data := cssData 4 hn rules

/-- The rules of `Q_4` use the phase gate `S` once per qubit, within the bound `sPow ≤ 3` of the
Hamming tower. -/
theorem sPow_data : data.sPow = 1 := rfl

end FTQCLean.Tower.Hamming.Q15
