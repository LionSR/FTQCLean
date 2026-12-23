/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.ArbitraryState

/-!
# Leaving an arbitrary reference system untouched
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def isolate (Q R : Ports) (s : Finset A) :
    Wire (side A R) Q ≃ BadPart Q s × (GoodPart Q s × Wire R Q) :=
  (split A R Q).trans (((siteSplit Q s).prodCongr (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _))

theorem outside_eq (s : Finset A) (M : Act Q (side A R) (side A R)) :
    outside s M = reduceOutside (isolate Q R s) M := rfl

def extend (R : Ports) (E : Act Q A X) : Act Q (side A R) (side X R) :=
  beside E (1 : Act Q R R)

theorem extend_patch (s : Finset A) (d b : BadPart Q s) (R : Ports) (E : Act Q A X) :
    patch (isolate Q R s) d b (extend R E) = extend R (patch (siteSplit Q s) d b E) := by
  ext x i
  obtain ⟨⟨a, r⟩, rfl⟩ := (split A R Q).symm.surjective x
  change (if (siteSplit Q s a).1 = d then
    E ((siteSplit Q s).symm (b, (siteSplit Q s a).2)) ((split X R Q i).1) *
      (1 : Act Q R R) r (split X R Q i).2 else 0) =
    (if (siteSplit Q s a).1 = d then
    E ((siteSplit Q s).symm (b, (siteSplit Q s a).2)) ((split X R Q i).1) else 0) *
      (1 : Act Q R R) r (split X R Q i).2
  split <;> simp

theorem extend_mul (R : Ports) (M : Act Q A B) (E : Act Q B X) :
    extend R M * extend R E = extend R (M * E) := by
  rw [extend, extend, beside_mul, Matrix.one_mul]
  rfl

theorem extend_smul (R : Ports) (z : ℂ) (E : Act Q A X) :
    extend R (z • E) = z • extend R E := by
  rw [extend, extend, beside, Matrix.smul_kronecker, Matrix.submatrix_smul]
  rfl

theorem extend_single (R : Ports) (E : Act Q A X)
    (ρ : Act Q (side X R) (side X R)) :
    withReference (KrausFamily.single E) ρ = extend R E * ρ * (extend R E)ᴴ := by
  rw [withReference, KrausFamily.map_apply]
  change (∑ _ : Unit × Unit, extend R E * ρ * (extend R E)ᴴ) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
