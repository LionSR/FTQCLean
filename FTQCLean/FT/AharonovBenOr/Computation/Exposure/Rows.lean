/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Mixture
import FTQCLean.FT.AharonovBenOr.Network.Basis.Cost
import FTQCLean.FT.AharonovBenOr.Network.Basis.Law

/-!
# Accuracy of the joint stochastic model at the actual timed rows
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

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype O] [DecidableEq O] {u : Net G J A B}
    {t : Chain m w r (gates (initial J A B))} {s : Chain m w r (gates (final J A B))}

variable [DecidableEq (sites m r ((J ⊕ A) ⊕ B))]

theorem joint_rows (ht : Compares c v P L (front u) (initial J A B) t)
    (hs : Observed c v P R (front u) (Terminal.root _ (final J A B)) s)
    (hn : u.Numbered) (hz : (executed P L R r u).Timed)
    (x : Wire A Q) (f : Wire B Q → O) :
    (fullTimeline P L R r u hz).Accurate (repetition S r x)
      (f ∘ R.ballot r B) (expected u x f) (strength m w) (2 * amount m w r (volume u)) := by
  rw [volume_eq u hn]
  refine mixture t s _ _ _ (expected_dist u x f) ?_
  intro F hF hG d
  rw [← expected_front u]
  exact joint_exact ht hs hF hG x f hz d

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
