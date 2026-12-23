/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Extract
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Masks

/-!
# Factor the actual noisy digit measurement into prefix and terminal pulls
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

open Entrance

variable {E : Ports}

theorem matched_outcome [DecidableEq O] (a : Adapter Q (words E T))
    (x : Wire A Q) (g : Wire B Q → O) (y : Wire (grid A E) T)
    {N : Device T (grid A E) (grid B E)} {M : Pull T (grid A E) (grid B E)}
    (he : Point.Matches y (a.load x) N.adjoint.map M) :
    born (g ∘ a.read) (N.map (density y)) =
      Point.outcome (a.input x) (g ∘ a.output) (gather M) := by
  rw [Point.observed, ← Point.grouped]
  funext z
  exact congrArg Complex.re (he _)

theorem measured_tail (a : Adapter Q (words E T)) (z : J → Bool)
    (d : Hardware (InputMap.alphabet (a.gates G)) J) (t : Net G J B B) :
    let N := ((a.expand t).primeInputs none).run z d
    gather N.adjoint.map ∈ LevelReduction.cross ((t.guard a).path z) ∧
      gather N.adjoint.map 1 = 1 := by
  intro N
  constructor
  · have hn := (Net.run_accounts ((a.expand t).primeInputs none) z d).mem
    rw [Net.prime_none] at hn
    exact Net.full_le _ _ (Net.unroll_full z (t.guard a) hn)
  rw [gather_one, pull_one _ (Net.run_tp _ _ _), blocks, Matrix.submatrix_one_equiv]

theorem matched_extend (a : Adapter Q (words E T))
    (x : Wire A Q) (y : Wire (grid A E) T)
    {N : Device T (grid A E) (grid B E)} {M : Pull T (grid A E) (grid B E)}
    (he : Point.Matches y (a.load x) N.adjoint.map M)
    (K : Device T (grid B E) (grid B E)) :
    Point.Matches y (a.load x) (K.comp N).adjoint.map (M.comp K.adjoint.map) := by
  intro Z
  rw [pull_comp]
  exact he _

theorem gather_chain (M : Pull T (grid A E) (grid B E))
    (K : Pull T (grid B E) (grid C E)) :
    gather (M.comp K) = (gather M).comp (gather K) := by
  rfl

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
