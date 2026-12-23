/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.ReferenceInput
import FTQCLean.FT.AharonovBenOr.Network.Induction.SiteErrors

/-!
# All site matrix units from trace-preserving erasures

Fixing a new value while recording the old one provides the full set
of patches when the new value varies. No conditional normalization is
needed and the complementary marginal is exactly unchanged.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def overwrite (s : Finset A) (d : BadPart Q s) : Device Q A A :=
  (((SupportedChannel.compute (fun _ : BadPart Q s => d)).channel).prod
    (KrausFamily.single (1 : Matrix (GoodPart Q s) (GoodPart Q s) ℂ))).reindex
      (siteSplit Q s) (siteSplit Q s)

theorem overwrite_tp (s : Finset A) (d : BadPart Q s) : (overwrite s d).IsTP := by
  have h : (KrausFamily.single (1 : Matrix (GoodPart Q s) (GoodPart Q s) ℂ)).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single,
      Matrix.conjTranspose_one, Matrix.one_mul]
  exact ((SupportedChannel.compute (fun _ : BadPart Q s => d)).tp.prod h).reindex _ _

theorem overwrite_patch (s : Finset A) (d b : BadPart Q s) :
    (overwrite s d).op (b, ()) = patch (siteSplit Q s) d b (1 : Act Q A A) := by
  let e := siteSplit Q s
  ext x y
  obtain ⟨⟨a, u⟩, rfl⟩ := e.symm.surjective x
  obtain ⟨⟨c, v⟩, rfl⟩ := e.symm.surjective y
  change Matrix.single d b (1 : ℂ) (e (e.symm (a, u))).1 (e (e.symm (c, v))).1 *
    (1 : Matrix (GoodPart Q s) (GoodPart Q s) ℂ)
      (e (e.symm (a, u))).2 (e (e.symm (c, v))).2 =
    if (e (e.symm (a, u))).1 = d then
      (1 : Act Q A A) (e.symm (b, (e (e.symm (a, u))).2)) (e.symm (c, v)) else 0
  simp only [Equiv.apply_symm_apply, Matrix.one_apply, Matrix.single_apply,
    e.symm.injective.eq_iff, Prod.mk.injEq]
  simp only [show d = a ↔ a = d from eq_comm]
  by_cases ha : a = d <;> by_cases hb : b = c <;> simp [ha, hb]

theorem overwrite_action (s : Finset A) (d b : BadPart Q s) (E : Act Q A X) :
    (overwrite s d).op (b, ()) * E = patch (siteSplit Q s) d b E := by
  rw [overwrite_patch, ← patch_mul, Matrix.one_mul]

theorem overwrite_supported (s : Finset A) (d : BadPart Q s) (i : (overwrite s d).Index) :
    Matrix.IsSupportedOn (X := fun _ : A => Q) ((overwrite s d).op i) s := by
  change BadPart Q s × Unit at i
  obtain ⟨b, ⟨⟩⟩ := i
  have he := (overwrite_patch s d b).trans (placed_unit s d b)
  exact (congrArg (fun M : Act Q A A =>
    Matrix.IsSupportedOn (X := fun _ : A => Q) M s) he).mpr (Matrix.isSupportedOn_placeOn _ _)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
