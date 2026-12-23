/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Damage
import FTQCLean.FT.AharonovBenOr.Computation.Code.Spreading

/-!
# Localized input deviations with the full reference retained
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem overwrite_block (s : Finset A) (d : BadPart Q s) (E : Act Q A X)
    (i j : Wire X Q) (x y : Wire A Q) :
    ((overwrite s d).comp (KrausFamily.single E)).map (Matrix.single i j 1) x y =
      ∑ b, patch (siteSplit Q s) d b E x i * star (patch (siteSplit Q s) d b E y j) := by
  rw [KrausFamily.map_matrixUnit_apply]
  change (∑ k : (BadPart Q s × Unit) × Unit,
    ((overwrite s d).op k.1 * E) x i * star (((overwrite s d).op k.1 * E) y j)) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  refine sum_congr rfl fun b _ => ?_
  rw [← overwrite_action]
  rfl

theorem overwrite_outside (s : Finset A) (d : BadPart Q s) (E : Act Q A X) :
    SameOutside (siteSplit Q s) ((overwrite s d).comp (KrausFamily.single E))
      (KrausFamily.single E) := by
  intro i j x y
  let e := siteSplit Q s
  unfold marginal
  simp_rw [overwrite_block, KrausFamily.map_matrixUnit_apply]
  change _ = ∑ a, ∑ _ : Unit, E (e.symm (a, x)) i * star (E (e.symm (a, y)) j)
  simp only [Fintype.sum_unique]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  change (∑ a, patch e d b E (e.symm (a, x)) i *
      star (patch e d b E (e.symm (a, y)) j)) = _
  rw [sum_eq_single d]
  · simp only [patch, Equiv.apply_symm_apply, ite_true]
  · intro a _ ha
    simp [patch, ha]
  simp

theorem overwrite_deviation [Nonempty Q] {s : Finset A} {p : A → J} (hs : Limited p n s)
    (d : BadPart Q s) (E : Act Q A X) :
    Deviation p (fun _ => n) (probe ((overwrite s d).comp (KrausFamily.single E)))
      (probe (KrausFamily.single E)) :=
  ⟨s, hs, (probe_test _ _ _).mpr (overwrite_outside s d E)⟩

theorem limit_one {s : Finset A} (hs : s.card ≤ n) : Limited (fun _ : A => ()) n s := by
  classical
  have aux {Z : Type} (p : A → Z) : Limited p n s := by
    intro j
    exact (card_filter_le _ _).trans hs
  exact aux _

theorem Limited.card {s : Finset A} (h : Limited (fun _ : A => ()) n s) :
    s.card ≤ n := by
  have same {p : A → Prop} [DecidablePred p] (hp : ∀ j, p j)
      (he : (s.filter p).card ≤ n) : s.card ≤ n := by
    rwa [Finset.filter_true_of_mem (fun j _ => hp j)] at he
  exact @same (fun _ => () = ()) (fun _ => Classical.propDecidable _) (fun _ => rfl) (h ())

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
