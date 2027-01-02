/-
Copyright (c) 2027 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.Classical.Shannon.PolarBECRate
import FTQCLean.ForMathlib.Combinatorics.BooleanCube.Bonami
import FTQCLean.FT.Limits.Overhead.TimeOverhead
import FTQCLean.FT.Tower.Clifford.Output.Tower
import FTQCLean.Symplectic.Basic

/-!
# Boolean words and binary vectors

Several modules write bit strings as `Bool`-valued functions and use local notions of dot
product, weight and parity. This file identifies them with the canonical ones on words over `F2`,
through `F2.ofBool`.

The arithmetic on `Bool` used here is that of its Boolean ring structure: addition is exclusive
or and multiplication is conjunction.

## Main statements

* `F2.ofBool_add`, `F2.ofBool_mul`, `F2.ofBool_sum`, `F2.ofBool_dotProduct`: `F2.ofBool`
  preserves sums and products.
* `F2.hammingNorm_ofBool`: the Hamming weight of the binary word of a Boolean word.
* `STower.ofBool_sgnI`: the sign bit `STower.sgnI` is the symplectic form `Symp.form`.
* `PolarBEC.ones_eq_hammingNorm`: `PolarBEC.ones` is the Hamming weight.
* `NoisyReads.bit_eq_ofBool`, `NoisyReads.ofBool_parity`: `NoisyReads.bit` is `F2.ofBool`, and
  `NoisyReads.parity` is `F2.parity`.
* `Bonami.wt_eq_hammingNorm`: `Bonami.wt` is the Hamming weight.
-/

open Finset Matrix

namespace F2

/-- The bit of a sum of Booleans (exclusive or) is the sum of the bits. -/
theorem ofBool_add (a b : Bool) : ofBool (a + b) = ofBool a + ofBool b := by
  cases a <;> cases b <;> decide

/-- The bit of a product of Booleans (conjunction) is the product of the bits. -/
theorem ofBool_mul (a b : Bool) : ofBool (a * b) = ofBool a * ofBool b := by
  cases a <;> cases b <;> decide

/-- The bit of a sum of Booleans over a finite set is the sum of the bits. -/
theorem ofBool_sum {ι : Type*} (s : Finset ι) (v : ι → Bool) :
    ofBool (∑ i ∈ s, v i) = ∑ i ∈ s, ofBool (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ofBool_add, ih]

/-- The bit of the dot product of two Boolean words is the dot product of their binary words. -/
theorem ofBool_dotProduct {ι : Type*} [Fintype ι] (v w : ι → Bool) :
    ofBool (v ⬝ᵥ w) = (fun i => ofBool (v i)) ⬝ᵥ (fun i => ofBool (w i)) := by
  simp only [dotProduct, ofBool_sum, ofBool_mul]

/-- The Hamming weight of the binary word of `v` counts the positions where `v` is true. -/
theorem hammingNorm_ofBool {ι : Type*} [Fintype ι] (v : ι → Bool) :
    hammingNorm (fun i => ofBool (v i)) = #{i | v i = true} := by
  simp only [hammingNorm, ofBool_ne_zero_iff]

end F2

namespace STower

/-- The sign bit `sgnI e a a'` is the symplectic form of the error `e` and the operator with the
words `a`, `a'`. -/
theorem ofBool_sgnI {I : Type} [Fintype I] (e : (I → Bool) × (I → Bool)) (a a' : I → Bool) :
    F2.ofBool (sgnI e a a') =
      Symp.form (Symp.mk (fun i => F2.ofBool (e.1 i)) (fun i => F2.ofBool (e.2 i)))
        (Symp.mk (fun i => F2.ofBool (a i)) (fun i => F2.ofBool (a' i))) := by
  rw [sgnI, F2.ofBool_add, F2.ofBool_dotProduct, F2.ofBool_dotProduct, Symp.form_mk,
    sub_eq_add_neg, F2.neg_eq, add_comm]

end STower

namespace PolarBEC

/-- The number of `1`-steps of a word is the Hamming weight of its binary word. -/
theorem ones_eq_hammingNorm {n : ℕ} (v : Fin n → Bool) :
    ones v = hammingNorm (fun i => F2.ofBool (v i)) := by
  rw [F2.hammingNorm_ofBool, card_filter, ones]

end PolarBEC

namespace NoisyReads

/-- The value `bit b` of a bit in `ZMod 2` is `F2.ofBool b`. -/
theorem bit_eq_ofBool (b : Bool) : bit b = F2.ofBool b :=
  rfl

/-- The parity of a Boolean word is the parity of its binary word. -/
theorem ofBool_parity {ι : Type*} [Fintype ι] (x : ι → Bool) :
    F2.ofBool (parity x) = F2.parity (fun i => F2.ofBool (x i)) :=
  F2.ofBool_decide _

end NoisyReads

namespace Bonami

/-- The degree `wt y` of a Walsh character is the Hamming weight of the binary word of `y`. -/
theorem wt_eq_hammingNorm {n : ℕ} (y : Fin n → Bool) :
    wt y = hammingNorm (fun i => F2.ofBool (y i)) := by
  rw [F2.hammingNorm_ofBool]
  rfl

end Bonami
