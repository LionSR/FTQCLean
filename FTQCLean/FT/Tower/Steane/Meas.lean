/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.Prep

/-!
# The decoder of the measurements of the Steane code

The transversal measurements of the gadgets of the Steane code read the string of outcomes with
the Hamming decoder and return its parity (`Steane.logicalValue`). The generic layer
(`CSS.certificate`) proves MCP and the logical action of the measurements from four identities
of the decoder on the code (Gottesman, Section 13.1), finite checks on the classes of words:

* it ignores the stabilizers: a word of `C₃` has class `0` (`Steane.logicalValue_add_C3`);
* it corrects one error on a word of the Hamming code `H₄` (`Steane.logicalValue_add_small`);
* on a word of `H₄` it reads the parity, the product with the vector `1111111` of the logical
  operators (`Steane.logicalValue_eq_dotL`);
* the vector `1111111` lies in `H₄ = C₃^⊥` (`Steane.ones_mem_dual`).

## Main statements

* `FTQCLean.Tower.Steane.logicalValue_add_C3`, `FTQCLean.Tower.Steane.logicalValue_add_small`,
  `FTQCLean.Tower.Steane.logicalValue_eq_dotL`: the decoder identities.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Steane

open Reflect

/-! ### The logical value of a string -/

/-- The logical value of a string from its class. -/
def lvN (c : ℕ) : F2 := F2.ofBool ((c ^^^ clsOf (decN c).testBit).testBit 3)

theorem logicalValue_eq (w : Fin 7 → F2) : logicalValue w = lvN (cls w) := rfl

/-- The classes of the strings of weight at most one. -/
def Small (c : ℕ) : Prop := c = 0 ∨ 9 ≤ c

instance (c : ℕ) : Decidable (Small c) := by unfold Small; infer_instance

theorem lvN_xor_small (cu cd : ℕ) (hu : cu < 16) (hu8 : cu % 8 = 0) (hd : cd < 16)
    (hs : Small cd) : lvN (cu ^^^ cd) = lvN cu := by
  have key : ∀ cu < 16, cu % 8 = 0 → ∀ cd < 16, Small cd → lvN (cu ^^^ cd) = lvN cu := by
    decide
  exact key cu hu hu8 cd hd hs

theorem strG_add (k : Kind) (ρ ρ' : (numFrag k).Loc → F2) (s : ℕ) :
    strG k (ρ + ρ') s = strG k ρ s + strG k ρ' s := by
  funext i
  by_cases h : s + i.val < (gateOps k).length
  · simp only [strG, h, dite_true, Pi.add_apply]; rfl
  · simp [strG, h]

@[simp] theorem strG_zero (k : Kind) (s : ℕ) : strG k 0 s = 0 := by
  funext i; unfold strG; split_ifs <;> rfl

/-- The outcomes of the seven measurements of a numbered fragment from `s` on, as an additive
map. -/
def strGHom (k : Kind) (s : ℕ) : ((numFrag k).Loc → F2) →+ (Fin 7 → F2) where
  toFun ρ := strG k ρ s
  map_zero' := strG_zero k s
  map_add' ρ ρ' := strG_add k ρ ρ' s

theorem small_of_hammingNorm_le_one :
    ∀ d : Fin 7 → F2, hammingNorm d ≤ 1 → Small (cls d) := by decide +kernel

/-! ### The code -/

theorem C_X_eq : Steane713.css.C_X = Hamming743.code.dual := by
  rw [Steane713.css, CSSCode.ofWeaklySelfDual_C_X]

theorem C_Z_eq : Steane713.css.C_Z = Hamming743.code.dual := by
  rw [Steane713.css, CSSCode.ofWeaklySelfDual_C_Z]

/-! ### The decoder identities -/

/-- **The decoder ignores the stabilizers**: adding a word of `C₃` does not change it. -/
theorem logicalValue_add_C3 (c : Fin 7 → F2) (hc : c ∈ Hamming743.code.dual) (u : Fin 7 → F2) :
    logicalValue (c + u) = logicalValue u := by
  rw [logicalValue_eq, logicalValue_eq, cls_add, (mem_C3_iff c).1 hc, Nat.zero_xor]

/-- **The decoder corrects one error** on a word of the Hamming code. -/
theorem logicalValue_add_small (l : Fin 7 → F2) (hl : l ∈ Hamming743.code.dual.dual)
    (d : Fin 7 → F2) (hd : hammingNorm d ≤ 1) : logicalValue (l + d) = logicalValue l := by
  rw [LinearCode.dual_dual, mem_H4_iff] at hl
  rw [logicalValue_eq, logicalValue_eq, cls_add]
  exact lvN_xor_small _ _ (cls_lt _) hl (cls_lt _) (small_of_hammingNorm_le_one d hd)

/-- The vector `1111111` of the logical operators `X̄ = X^{⊗7}` and `Z̄ = Z^{⊗7}`. -/
def ones : Fin 7 → F2 := fun _ => 1

theorem ones_mem_dual : ones ∈ Hamming743.code.dual.dual := by
  rw [LinearCode.dual_dual, mem_H4_iff]
  decide

theorem logicalValue_eq_dotL_of_cls : ∀ w : Fin 7 → F2, cls w % 8 = 0 →
    logicalValue w = w ⬝ᵥ ones := by
  decide +kernel

/-- **The decoder reads the logical bit** of a word of the Hamming code: its parity, the
product with `1111111`. -/
theorem logicalValue_eq_dotL (l : Fin 7 → F2) (hl : l ∈ Hamming743.code.dual.dual) :
    logicalValue l = CSS.dotL ones l := by
  rw [LinearCode.dual_dual, mem_H4_iff] at hl
  exact logicalValue_eq_dotL_of_cls l hl

end FTQCLean.Tower.Steane
