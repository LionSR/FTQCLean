/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Transfer
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Digits
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Grid

/-!
# Quantum input and output on the digit registers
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

variable (a : Adapter Q (words X T))

def injectDigits (A : Ports) : KrausFamily (Wire A Q) (Wire (grid A X) T) :=
  (a.pack A).reindex (Equiv.refl _) (collect A X T)

def readDigits (B : Ports) : KrausFamily (Wire (grid B X) T) (Wire B Q) :=
  (a.unpack B).reindex (collect B X T) (Equiv.refl _)

theorem injectDigits_tp (A : Ports) : (injectDigits a A).IsTP :=
  (a.pack_tp _).reindex _ _

theorem readDigits_tp (B : Ports) : (readDigits a B).IsTP :=
  (a.unpack_tp _).reindex _ _

theorem digit_compress (N : Device T (grid A X) (grid B X)) :
    bridgeMap (injectDigits a A) (readDigits a B) N.map = (a.compress (regroup N)).map := by
  rw [bridgeMap_apply]
  apply map_of_pull
  refine LinearMap.ext fun M => ?_
  rw [mixed_pull_comp, mixed_pull_comp, Adapter.compress_pull, ← gather_pull]
  have hi := pull_reindex (a.pack A) (Equiv.refl _) (collect A X T)
    (blocks (A := A) (B := A) (S := X) (N.adjoint.map ((readDigits a B).adjoint.map M)))
  rw [injectDigits]
  refine hi.trans ?_
  have ho := pull_reindex (a.unpack B) (collect B X T) (Equiv.refl _) M
  have hx : (readDigits a B).adjoint.map M =
      ((a.unpack B).adjoint.map M).submatrix (collect B X T) (collect B X T) := ho
  rw [hx]
  rfl

theorem digit_source (u : Net G J A B) :
    bridgeMap (injectDigits a A) (readDigits a B) (a.expand u).ideal.map = u.ideal.map := by
  rw [digit_compress]
  have hu : regroup (a.expand u).ideal = (u.guard a).ideal :=
    (u.guard a).unroll_run (fun _ => false) ((a.gates G).intact _)
  rw [hu]
  apply map_of_pull
  refine LinearMap.ext fun M => ?_
  rw [Adapter.compress_pull, Net.guard_ideal, Adapter.pack_unpack_pull]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
