/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Steane.Meas

/-!
# The tracking rules of the gadgets of the Steane code

The classical rules of the gadgets of the Steane code read their records through syndromes, in
the sense of `FTQCLean.Tower.SynRule`: every rule depends on a block of seven outcomes only
through its class vector `colMat *ᵥ w` (the Hamming syndrome and the parity of `w`).

* The rule of a preparation corrects the frame by the word of the class of its verification
  blocks when the two classes agree (`Steane.gateRule`); its syndrome is the pair of class
  vectors of the two verification blocks.
* The decoder of a measurement is the parity of the outcome string plus the parity of the
  Hamming correction of its syndrome (`Steane.decRule`); its syndrome is the Hamming syndrome
  of the string.
* The rule of error correction is the correction of `Steane.ecT` (`Steane.ecRule`); its
  syndrome is the Hamming syndromes of the two syndrome blocks and the class vectors of the
  three verification blocks.

These are the rules of the checks `Steane.steaneChecks`; the generic layer
(`CSS.Checks.tracked`) proves that they track Pauli frames at the records with trivial
syndromes.

## Main definitions

* `FTQCLean.Tower.Steane.gateRule`, `FTQCLean.Tower.Steane.decRule`,
  `FTQCLean.Tower.Steane.ecRule`: the rules.
-/

open Finset PauliFrame Matrix

namespace FTQCLean.Tower.Steane

open Reflect

/-! ### Class vectors -/

/-- The class vector of a word: its Hamming syndrome in the first three entries and its parity
in the fourth. -/
def clsVec : (Fin 7 → F2) →+ (Fin 4 → F2) := (Matrix.mulVecLin colMat).toAddMonoidHom

/-- The Hamming syndrome of a word. -/
def synVec : (Fin 7 → F2) →+ (Fin 3 → F2) where
  toFun w i := clsVec w i.castSucc
  map_zero' := by funext i; simp
  map_add' a b := by funext i; simp

/-- The number with binary digits the entries of a vector of `F₂³`. -/
def n3 (s : Fin 3 → F2) : ℕ := (s 0).val + 2 * (s 1).val + 4 * (s 2).val

theorem cls_eq_n4 (w : Fin 7 → F2) : cls w = n4 (clsVec w) := rfl

theorem n4_mod_eight (u : Fin 4 → F2) : n4 u % 8 = n3 fun i => u i.castSucc := by
  revert u; decide

theorem cls_mod_eight (w : Fin 7 → F2) : cls w % 8 = n3 (synVec w) := by
  rw [cls_eq_n4, n4_mod_eight]; rfl

/-- The outcomes of seven measurements of error correction, as an additive map of records. -/
def strVHom (s : ℕ) : (Fin ecOps.length → F2) →+ (Fin 7 → F2) where
  toFun ρ := strV ρ s
  map_zero' := strV_zero s
  map_add' ρ ρ' := strV_add ρ ρ' s

/-! ### The rules -/

/-- The correction of a preparation from the class vectors of its verification blocks. -/
def prepCorrOf (k : Kind) (c : ℕ) : Symp (Fin k.arity × Fin 7) F2 :=
  match k with
  | .prep0 => restrictInl ((numG .prep0).dec (c, 0))
  | .prepPlus => restrictInl ((numG .prepPlus).dec (0, c))
  | _ => 0

/-- **The rule of a gate fragment**, read through the class vectors of the verification blocks of
a preparation (which vanish identically for the other kinds). -/
def gateRule (k : Kind) :
    SynRule ((numFrag k).Loc → F2) ((Fin 4 → F2) × (Fin 4 → F2)) (Symp (Fin k.arity × Fin 7) F2)
    where
  lin := 0
  syn := (clsVec.comp (strGHom k 55)).prod (clsVec.comp (strGHom k 69))
  corr u := prepCorrOf k (if n4 u.1 = n4 u.2 then repC (n4 u.1) else 0)
  corr_zero := by cases k <;> first | rfl | decide +kernel

theorem gateRule_eval (k : Kind) (ρ : (numFrag k).Loc → F2) :
    (gateRule k).eval ρ = prepCorr k ρ := by
  rw [SynRule.eval, show (gateRule k).lin ρ = 0 from rfl, zero_add]
  cases k <;> rfl

/-- The parity of the Hamming correction of a syndrome. -/
def corrParity (s : Fin 3 → F2) : F2 := F2.ofBool ((clsOf (decN (n3 s)).testBit).testBit 3)

theorem lvN_n4 (u : Fin 4 → F2) : lvN (n4 u) = u 3 + corrParity fun i => u i.castSucc := by
  revert u; decide

/-- **The decoder of the measurements read through syndromes**: the parity of the string plus
the parity of the Hamming correction of its syndrome. -/
def decRule : SynRule (Fin 7 → F2) (Fin 3 → F2) F2 where
  lin := (LinearMap.proj (R := F2) (φ := fun _ : Fin 4 => F2) 3).toAddMonoidHom.comp clsVec
  syn := synVec
  corr := corrParity
  corr_zero := by decide

theorem logicalValue_eq_eval (u : Fin 7 → F2) : logicalValue u = decRule.eval u := by
  rw [logicalValue_eq, cls_eq_n4, lvN_n4]
  rfl

/-- The correction of error correction from the syndromes and classes of its blocks. -/
def ecCorrOf (u : (Fin 3 → F2) × (Fin 4 → F2) × (Fin 3 → F2) × (Fin 4 → F2) × (Fin 4 → F2)) :
    Symp (Fin 7) F2 :=
  numB.dec (ecCorr (n3 u.1) (n4 u.2.1) (n3 u.2.2.1) (n4 u.2.2.2.1) (n4 u.2.2.2.2))

/-- **The rule of error correction**, read through the Hamming syndromes of the two syndrome
blocks and the class vectors of the three verification blocks. -/
def ecRule : SynRule (Fin ecOps.length → F2)
    ((Fin 3 → F2) × (Fin 4 → F2) × (Fin 3 → F2) × (Fin 4 → F2) × (Fin 4 → F2)) (Symp (Fin 7) F2)
    where
  lin := 0
  syn := (synVec.comp (strVHom 53)).prod ((clsVec.comp (strVHom 39)).prod
    ((synVec.comp (strVHom 143)).prod ((clsVec.comp (strVHom 99)).prod
      (clsVec.comp (strVHom 129)))))
  corr := ecCorrOf
  corr_zero := by decide +kernel

set_option maxRecDepth 2000 in
theorem ecRule_eval (ρ : Fin ecOps.length → F2) : ecRule.eval ρ = ecT ρ := by
  rw [SynRule.eval, show ecRule.lin ρ = 0 from rfl, zero_add, ecT, ← ecCorr_mod, cls_mod_eight,
    cls_mod_eight]
  rfl

/-! ### The tracked frames -/

theorem gateTrack_eq (k : Kind) (f : Symp (Fin k.arity × Fin 7) F2) (r : (numFrag k).Loc → F2) :
    gateTrack k f r = restrictInl ((numFrag k).outFrame (extendInl f) 0) +
      (gateRule k).eval (r + (numFrag k).flipIn (extendInl f) 0) := by
  rw [gateRule_eval]; rfl

set_option maxRecDepth 2000 in
theorem ecTrack_eq (f : Symp (Fin 7) F2) (r : ecFrag.Loc → F2) :
    ecTrack f r = restrictInl (ecFrag.outFrame (extendInl f) 0) +
      ecRule.eval (r + ecFrag.flipIn (extendInl f) 0) := by
  rw [(ec_input f).1, (ec_input f).2]
  exact congrArg (f + ·) (ecRule_eval _).symm

end FTQCLean.Tower.Steane
