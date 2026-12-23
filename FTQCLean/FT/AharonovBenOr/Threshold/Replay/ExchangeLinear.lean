/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.Exchange

/-!
# Pullbacks for the exchange of a clean port

On a fully damaged transition the spare channel is traced out. On
a clean transition the original channel sees only the spare input.
Both reductions hold as linear identities on arbitrary observables.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Switch

variable (a : A → Bool) (b : B → Bool) (x : Wire A Q)

def clip : Pull Q (side A A) (side B B) →ₗ[ℂ] Pull Q A B :=
  (cascade (KrausFamily.embed (enter a x)).adjoint.map).comp
    (cascade.flip (leave b Q).adjoint.map)

def splice : Pull Q A B →ₗ[ℂ] Pull Q A B →ₗ[ℂ] Pull Q A B where
  toFun L := (clip a b x).comp (weaving L)
  map_add' _ _ := by simp only [map_add, LinearMap.comp_add]
  map_smul' _ _ := by simp only [map_smul, LinearMap.comp_smul, RingHom.id_apply]

theorem splice_apply (L R : Pull Q A B) (M : Act Q B B) :
    splice a b x L R M = (pullPair L R (send b M)).submatrix (enter a x) (enter a x) := by
  change (KrausFamily.embed (enter a x)).adjoint.map
    (pullPair L R ((leave b Q).adjoint.map M)) = _
  rw [enter_pull, leave_pull]

theorem swapIn_pull (L R : Device Q A B) :
    (swapIn a b x L R).adjoint.map = splice a b x L.adjoint.map R.adjoint.map := by
  apply LinearMap.ext
  intro M
  rw [swapIn, pull_comp, pull_comp, ← pullPair_pull, splice_apply, enter_pull, leave_pull]

theorem hit (L R : Pull Q A B) (hr : R 1 = 1) :
    splice (fun _ => true) (fun _ => true) x L R = L := by
  apply LinearMap.ext
  intro M
  have he : send (fun _ => true) M = beside M (1 : Act Q B B) := rfl
  rw [splice_apply, he, pullPair_apply, hr]
  ext i j
  change L M i j * (1 : Act Q A A) x x = _
  rw [Matrix.one_apply_eq, mul_one]

theorem clear (L R : Pull Q A B) :
    splice (fun _ => false) (fun _ => false) x L R = L 1 x x • R := by
  apply LinearMap.ext
  intro M
  have he : send (fun _ => false) M = beside (1 : Act Q B B) M := by
    ext i j
    exact mul_comm _ _
  rw [splice_apply, he, pullPair_apply]
  ext i j
  rfl

end Switch

end

end FTQCLean.AharonovBenOr.LevelReduction
