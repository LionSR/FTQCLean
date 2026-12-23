/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Columns
import FTQCLean.Quantum.Code.Erasure

/-!
# Arbitrary supported input operators belong to the derived block sector
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem supported_sector (c : Code Q S) {s : Finset S} (hs : s.card ≤ k)
    {M : Act Q S S} (hm : Matrix.IsSupportedOn (X := fun _ : S => Q) M s) :
    M * c.embed ∈ sector c k := by
  let L : Act Q S S →ₗ[ℂ] Act Q S one :=
    { toFun := fun N => N * c.embed
      map_add' := fun _ _ => Matrix.add_mul _ _ _
      map_smul' := fun a N => Matrix.smul_mul a N _ }
  change M ∈ (sector c k).comap L
  refine Matrix.IsSupportedOn.mem_of_placeOn_single_mem (fun d b => ?_) hm
  change (show Act Q S S from
    Matrix.placeOn (X := fun _ : S => Q) s (Matrix.single d b 1)) * c.embed ∈ sector c k
  have he : (show Act Q S S from
      Matrix.placeOn (X := fun _ : S => Q) s (Matrix.single d b 1)) = (overwrite s d).op (b, ()) :=
    (placed_unit s d b).symm.trans (overwrite_patch s d b).symm
  rw [he, overwrite_action]
  exact patch_mem c hs d b

theorem product_write (c : Code Q S) {s : Finset S} (hs : s.card ≤ k)
    {L : S → Mat Q Q} (hl : ∀ i ∉ s, L i = 1) :
    (cut c k).write ((show Mat (words S Q) (words S Q) from bank L) * outputBlock c.embed) := by
  refine ⟨bank L * c.embed, supported_sector c hs (product_support hl), ?_⟩
  exact Matrix.submatrix_mul_equiv (bank L) c.embed (Equiv.refl _) (Equiv.refl _)
    (oneBasis Q).symm

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
