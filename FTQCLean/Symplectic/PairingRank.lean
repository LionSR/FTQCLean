/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalCentralizer

/-!
# Bounding symplectic rank by two families of representatives

The two coordinates of the pairing can use *different*, possibly
nonlinear, encodings. Modulo radicals the left encoding separates
all inputs, by testing against the right encoding.
-/

open Module

namespace Symp

variable {ι η : Type*} [Fintype ι] [Fintype η]
    {V : Submodule F2 (Symp ι F2)} {W : Submodule F2 (Symp η F2)}

/-- A bound on hyperbolic pairs from a factorization of the form.
Neither map needs to be linear or well defined modulo the radical. -/
theorem ebitNum_le_of_pairing (f g : V → W)
    (h : ∀ x y : V, form (f x).val (g y).val = form x.val y.val) :
    ebitNum V ≤ ebitNum W := by
  let r := Submodule.Quotient.mk (p := radicalSub W)
  obtain ⟨s, hs⟩ := (Submodule.Quotient.mk_surjective (radicalSub V)).hasRightInverse
  have hi : Function.Injective (fun x => r (f (s x))) := by
    intro x y hxy
    rw [← sub_eq_zero]
    apply (quotientForm_nondegenerate V).1
    intro z
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, ← hs x, ← hs y, ← hs z,
      quotientForm_mk, quotientForm_mk, ← h, ← h]
    exact congrArg (fun a => quotientForm W a (r (g (s z)))) hxy
  let : _root_.Finite (W ⧸ radicalSub W) :=
    Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  have hc := Nat.card_le_card_of_injective _ hi
  rw [Module.natCard_eq_pow_finrank (K := F2) (V := V ⧸ radicalSub V),
    Module.natCard_eq_pow_finrank (K := F2) (V := W ⧸ radicalSub W), Nat.card_zmod,
    finrank_quotient_radicalSub, finrank_quotient_radicalSub] at hc
  have hd := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 hc
  have h₁ := finrank_eq_radical_add_two_mul_ebitNum V
  have h₂ := finrank_eq_radical_add_two_mul_ebitNum W
  omega

end Symp
