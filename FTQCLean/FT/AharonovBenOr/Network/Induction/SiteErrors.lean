/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Patches
import FTQCLean.Quantum.Register.Support

/-!
# Local matrix units are precisely site errors

This ties the partial-trace test to the register support convention
used by the stabilizer and polynomial code developments.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S : Ports}

theorem placed_unit (s : Finset S) (d b : BadPart Q s) :
    patch (apart Q s) d b (1 : Mat (words S Q) (words S Q)) =
      Matrix.placeOn (X := fun _ : S => Q) s (Matrix.single d b (1 : ℂ)) := by
  let e := apart Q s
  ext x y
  obtain ⟨⟨x, u⟩, rfl⟩ := e.symm.surjective x
  obtain ⟨⟨y, v⟩, rfl⟩ := e.symm.surjective y
  have ht := Matrix.placeOn_cut_apply (X := fun _ : S => Q)
    s (Matrix.single d b (1 : ℂ)) x y u v
  refine Eq.trans ?_ ht.symm
  change (if (e (e.symm (x, u))).1 = d then
    (1 : Mat (words S Q) (words S Q)) (e.symm (b, (e (e.symm (x, u))).2)) (e.symm (y, v))
    else 0) = _
  simp only [Equiv.apply_symm_apply, Matrix.one_apply, e.symm.injective.eq_iff, Prod.mk.injEq,
    Matrix.single_apply]
  simp only [show d = x ↔ x = d from eq_comm]
  by_cases hx : x = d <;> by_cases hy : b = y <;>
    simp [hx, hy]

theorem patch_site (s : Finset S) (d b : BadPart Q s) (E : Mat (words S Q) Q) :
    patch (apart Q s) d b E =
      (show Mat (words S Q) (words S Q) from
        Matrix.placeOn (X := fun _ : S => Q) s (Matrix.single d b (1 : ℂ))) * E := by
  rw [← placed_unit, ← patch_mul, Matrix.one_mul]

theorem covers_of_siteErrors {c : Coding Q S} {ℓ : ℕ}
    (h : ∀ T : Mat (words S Q) (words S Q),
      T ∈ siteErrors (fun _ : S => Q) ℓ → c.cut.write (T * c.encode)) : Covers c ℓ := by
  intro s hs d b
  rw [patch_site]
  exact h _ ((Matrix.isSupportedOn_placeOn _ _).mem_siteErrors hs)

end

end FTQCLean.AharonovBenOr.LevelReduction
