/-
Copyright (c) 2027 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.QuditEnumerator
import FTQCLean.Symplectic.Pairs

/-!
# Words of site pairs and the per-site commutation kernels

The weight enumerators write a symplectic vector as a word `ι → K × K` of single-site pairs and
write the commutation character as a product of one-site kernels. This file identifies these with
the canonical `Symp.equivPi` and `Symp.form`.

* `Pauli.sympWord` (over `F2`) and `QuditPauli.sympWord` (over `ZMod d`) are `Symp.equivPi`.
* The one-site kernels are characters of the form of two single-site vectors. The qudit kernel
  `ω^(b₂ a₁ - b₁ a₂)` is the character of `form (site b) (site a)`
  (`Symp.form_equivPi_symm_single`, note the order of the letters). The qubit kernels, with
  exponent `a₁ b₂ + a₂ b₁`, are the sign of `form (site a) (site b)`
  (`Symp.form_equivPi_symm_single_of_charTwo`); over `F2` subtraction is addition.

## Main statements

* `QuditPauli.sympWord_eq_equivPi` (the qubit case is `Pauli.sympWord_eq` in
  `FTQCLean.Stabilizer.SyndromeBridges`).
* `Symp.form_equivPi_symm_single`, `Symp.form_equivPi_symm_single_of_charTwo`.
* `Symp.form_eq_sum_equivPi_of_charTwo`, `Pauli.f2Sign_form_eq_prod`.
-/

namespace Symp

variable {ι K : Type*} [CommRing K] [Fintype ι]

/-- **The form of two single-site vectors** at the site `i` is the single-site summand of
`Symp.form_equivPi_symm`. -/
theorem form_equivPi_symm_single [DecidableEq ι] (i : ι) (a b : K × K) :
    form ((equivPi ι K).symm (Pi.single i a)) ((equivPi ι K).symm (Pi.single i b)) =
      a.2 * b.1 - a.1 * b.2 := by
  rw [form_equivPi_symm, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- In characteristic two the form of two single-site vectors is `a₁ b₂ + a₂ b₁`, the exponent
of the one-qubit commutation sign. -/
theorem form_equivPi_symm_single_of_charTwo [DecidableEq ι] [CharP K 2] (i : ι) (a b : K × K) :
    form ((equivPi ι K).symm (Pi.single i a)) ((equivPi ι K).symm (Pi.single i b)) =
      a.1 * b.2 + a.2 * b.1 := by
  rw [form_equivPi_symm_single, CharTwo.sub_eq_add, add_comm]

/-- In characteristic two the form is the sum over the sites of the one-site exponents
`a₁ b₂ + a₂ b₁` of the words of the two vectors. -/
theorem form_eq_sum_equivPi_of_charTwo [CharP K 2] (v w : Symp ι K) :
    form v w = ∑ i, ((equivPi ι K v i).1 * (equivPi ι K w i).2 +
      (equivPi ι K v i).2 * (equivPi ι K w i).1) := by
  conv_lhs => rw [← (equivPi ι K).symm_apply_apply v, ← (equivPi ι K).symm_apply_apply w]
  rw [form_equivPi_symm]
  exact Finset.sum_congr rfl fun i _ => by rw [CharTwo.sub_eq_add, add_comm]

end Symp

namespace Pauli

variable {ι : Type*}

/-- **The commutation sign is the product of the one-qubit commutation signs** over the sites. -/
theorem f2Sign_form_eq_prod [Fintype ι] (v w : Symp ι F2) :
    f2Sign (Symp.form v w) = ∏ i, f2Sign ((Symp.equivPi ι F2 v i).1 * (Symp.equivPi ι F2 w i).2 +
      (Symp.equivPi ι F2 v i).2 * (Symp.equivPi ι F2 w i).1) := by
  rw [Symp.form_eq_sum_equivPi_of_charTwo, AddChar.map_sum_eq_prod]

end Pauli

namespace QuditPauli

/-- The word of a qudit symplectic vector is the canonical `Symp.equivPi`. -/
theorem sympWord_eq_equivPi (ι : Type*) (d : ℕ) :
    sympWord ι d = (Symp.equivPi ι (ZMod d)).toEquiv := rfl

end QuditPauli
