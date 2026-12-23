/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Conditional

/-!
# Inserting raw symbols without changing a quantum spectator
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

open Entrance

def insertion (C : Ports) (y : Wire A Q) : Wire C Q ↪ Wire (side A C) Q where
  toFun := Sum.elim y
  inj' := fun _ _ he => funext fun i => congrFun he (.inr i)

def feed (C : Ports) (y : Wire A Q) : Device Q C (side A C) :=
  (SupportedChannel.embed (insertion C y)).channel

theorem feed_tp (C : Ports) (y : Wire A Q) : (feed C y).IsTP :=
  (SupportedChannel.embed (insertion C y)).tp

theorem feed_pull (C : Ports) (y : Wire A Q) :
    (feed C y).adjoint.map = atWords C y y := by
  apply LinearMap.ext
  intro M
  ext i j
  rw [pull_sum]
  change ((∑ _ : Unit, sandwich
    (Matrix.of fun z v => if z = insertion C y v then (1 : ℂ) else 0)
    (Matrix.of fun z v => if z = insertion C y v then (1 : ℂ) else 0)) M) i j = _
  rw [Fintype.sum_unique, sandwich_apply]
  simp [Matrix.mul_apply, atWords]
  rfl

theorem feed_density (y : Wire A Q) (v : Wire C Q) :
    (feed C y).map (density v) = density (Sum.elim y v : Wire (side A C) Q) := by
  let M : Act Q (side A C) C :=
    Matrix.of fun z w => if z = insertion C y w then 1 else 0
  let w : Wire (side A C) Q := Sum.elim y v
  have he : M * loadWord v = loadWord w := by
    ext i j
    simp [M, Matrix.mul_apply, loadWord]
    rfl
  change (KrausFamily.single M).map (density v) = density w
  rw [density_formula v, density_formula w, KrausFamily.map_single, ← he,
    Matrix.conjTranspose_mul, ← Matrix.mul_assoc M, Matrix.mul_assoc (M * loadWord v)]

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
