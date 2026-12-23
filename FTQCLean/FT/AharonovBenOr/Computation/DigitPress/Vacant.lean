/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.Backend
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.SiteLinear
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Net

/-!
# Canonical hardware substitution for clean preparations with no input pins
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open InputMap

theorem unused (u : Device Q A B) (p : Plan Q A) (ha : IsEmpty A) :
    (first u p).map = u.map := by
  apply map_of_pull
  refine LinearMap.ext fun M => Matrix.ext fun i j => ?_
  have h : ∀ i j : Wire A Q, i = j := fun i j => funext fun a => (ha.false a).elim
  rw [h j i, first_pull, h (value p i) i]

open scoped Classical in
def omitEmpty (G : Alphabet Q) (i : (alphabet G).Symbol) : (alphabet G).Symbol :=
  ⟨i.1, if IsEmpty (G.input i.1) then none else i.2⟩

theorem omitEmpty_map (G : Alphabet Q) (i : (alphabet G).Symbol) :
    ((alphabet G).gate (omitEmpty G i)).map = ((alphabet G).gate i).map := by
  classical
  change (first (G.gate i.1) (if IsEmpty (G.input i.1) then none else i.2)).map =
    (first (G.gate i.1) i.2).map
  split
  · exact (unused _ _ (by assumption)).symm
  rfl

def canonical (Z : JointBackend (alphabet G) H n) : JointBackend (alphabet G) H n where
  blank := Z.blank
  slots := Z.slots
  ticks := Z.ticks
  width := Z.width
  compiler := ⟨fun i => Z.compiler.body (omitEmpty G i)⟩
  schedule := ⟨fun i => Z.schedule.once (omitEmpty G i),
    fun i => Z.schedule.timed (omitEmpty G i), fun i => Z.schedule.ticks (omitEmpty G i),
    fun i => Z.schedule.space (omitEmpty G i)⟩
  calibration := ⟨fun i => Z.calibration.residual (omitEmpty G i),
    fun i => Z.calibration.complete (omitEmpty G i), fun i => by
      have hh := Z.calibration.identity (omitEmpty G i)
      rw [omitEmpty_map] at hh
      exact hh⟩

def Vacant (Z : Implementation (alphabet G) H n) :=
  ∀ (i : G.Symbol) (p : Plan Q (G.input i)), IsEmpty (G.input i) →
    Z.body ⟨i, p⟩ = Z.body ⟨i, none⟩

theorem vacant (Z : JointBackend (alphabet G) H n) : Vacant (canonical Z).compiler := by
  classical
  intro i p h
  exact congrArg (fun t : Plan Q (G.input i) =>
    show Net H (Fin Z.slots) (G.input i) (G.output i) from Z.compiler.body ⟨i, t⟩)
    (show (if IsEmpty (G.input i) then none else p) =
      (if IsEmpty (G.input i) then none else none) from
        (ite_eq_left h).trans (ite_eq_left h).symm)

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
