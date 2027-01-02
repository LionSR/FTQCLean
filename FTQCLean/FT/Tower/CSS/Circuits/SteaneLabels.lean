/-
Copyright (c) 2027 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.Steane
import FTQCLean.Codes.Quantum.Small.SteaneLabels

/-!
# The Steane code of the CSS tower is the canonical one with the positions reversed

The CSS tower (`FTQCLean.FT.Tower.CSS.Circuits.Steane`), on which the Aliferis–Gottesman–Preskill
tower is built, works with the Steane code on words `CSSTower.W7 = Fin 7 → Bool`, with the checks
`CSSTower.syn` whose column of position `i` is the binary expansion of `i + 1`. The canonical
Steane code of the library is `Steane713.css` on `Fin 7 → F2`, with Gottesman's matrix (4.6), whose
column of position `i` is `7 - i`.

This file identifies the two: a word `v` is read as the vector `CSSTower.toF2 v` over `F2`, and
the checks, codewords, corrections and the decoder of the CSS tower are those of
`Hamming743.labelMatrix` and `Steane713.labelCSS`, which are the canonical matrix and code with
the seven positions reversed (`FTQCLean.Codes.Quantum.Small.SteaneLabels`).

## Main statements

* `CSSTower.toF2_syn`: the syndrome is the binary-label syndrome.
* `CSSTower.syn_eq_zero_iff`, `CSSTower.syn_eq_zero_iff_rev`: the words with zero syndrome are the
  binary-label Hamming code, and their reversals are `Hamming743.code`.
* `CSSTower.exact_false_iff`, `CSSTower.exact_false_iff_rev`: the codewords of logical value `0`
  are the stabilizer vectors of `Steane713.labelCSS`, and their reversals those of
  `Steane713.css`.
* `CSSTower.toF2_corr`: the correction is `Hamming743.decoder` read along the reversal.
* `CSSTower.ofBool_dec`: the decoder is the parity of the word corrected by `Hamming743.decoder`
  along the reversal.
-/

open Matrix

namespace CSSTower

/-- A word of the CSS tower as a vector over `F2`. -/
def toF2 (v : W7) : Fin 7 → F2 := fun i => F2.ofBool (v i)

@[simp] theorem toF2_apply (v : W7) (i : Fin 7) : toF2 v i = F2.ofBool (v i) := rfl

theorem toF2_injective : Function.Injective toF2 := fun _ _ h =>
  funext fun i => F2.ofBool_injective (congrFun h i)

/-- The column of position `i` of the checks of the CSS tower is the column of
`Hamming743.labelMatrix`. -/
theorem ofBool_col (i : Fin 7) (k : Fin 3) : F2.ofBool (col i k) = Hamming743.labelMatrix k i := by
  revert i k
  decide

/-- **The syndrome of the CSS tower is the binary-label syndrome.** -/
theorem toF2_syn (v : W7) : (fun k => F2.ofBool (syn v k)) = Hamming743.labelMatrix *ᵥ toF2 v := by
  revert v
  decide +kernel

/-- The syndrome of the CSS tower is the canonical syndrome of the reversed word, in reversed
order. -/
theorem toF2_syn_rev (v : W7) :
    (fun k => F2.ofBool (syn v k)) = (Hamming743.checkMatrix *ᵥ (toF2 v ∘ Fin.rev)) ∘ Fin.rev := by
  rw [toF2_syn, Hamming743.labelMatrix_mulVec]

/-- **The words with zero syndrome are the binary-label Hamming code.** -/
theorem syn_eq_zero_iff (v : W7) : syn v = 0 ↔ toF2 v ∈ Hamming743.labelCode := by
  rw [Hamming743.labelCode, LinearCode.mem_ofCheck, ← toF2_syn]
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    funext k
    exact F2.ofBool_injective (congrFun h k)

/-- The words with zero syndrome are those whose reversal lies in `Hamming743.code`. -/
theorem syn_eq_zero_iff_rev (v : W7) : syn v = 0 ↔ toF2 v ∘ Fin.rev ∈ Hamming743.code := by
  rw [syn_eq_zero_iff, Hamming743.mem_labelCode]

/-- The parity of a word is the parity of its vector. -/
theorem ofBool_par (v : W7) : F2.ofBool (par v) = F2.parity (toF2 v) := by
  revert v
  decide +kernel

/-- **The codewords of logical value `0` are the stabilizer vectors of the binary-label Steane
code.** -/
theorem exact_false_iff (v : W7) : Exact v false ↔ toF2 v ∈ Steane713.labelCSS.C_X := by
  rw [Steane713.labelCSS_C_X, Hamming743.labelCode_dual, LinearCode.mem_ofGenerator]
  revert v
  decide +kernel

/-- The codewords of logical value `0` are the words whose reversal is a stabilizer vector of
`Steane713.css`. -/
theorem exact_false_iff_rev (v : W7) : Exact v false ↔ toF2 v ∘ Fin.rev ∈ Steane713.css.C_X :=
  exact_false_iff v

/-- **The correction of the CSS tower is `Hamming743.decoder` read along the reversal.** -/
theorem toF2_corr (σ : Fin 3 → Bool) :
    toF2 (corr σ) = Hamming743.decoder ((fun k => F2.ofBool (σ k)) ∘ Fin.rev) ∘ Fin.rev := by
  revert σ
  decide

/-- **The decoder of the CSS tower** is the parity of the word corrected by `Hamming743.decoder`
applied to the canonical syndrome of the reversed word. -/
theorem ofBool_dec (v : W7) :
    F2.ofBool (dec v) = F2.parity (toF2 v +
      Hamming743.decoder (Hamming743.checkMatrix *ᵥ (toF2 v ∘ Fin.rev)) ∘ Fin.rev) := by
  revert v
  decide +kernel

end CSSTower
