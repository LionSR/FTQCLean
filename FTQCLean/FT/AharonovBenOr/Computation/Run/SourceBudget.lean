/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.SourceAllowance

/-!
# Joint bounds on duration, workspace and occupied locations
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open PhysicalClock

variable {ε : ℝ} {p : ℕ} {W : Target.SetUp Q}

open Entrance

variable [Nonempty S] [Nonempty B]
    {P : Book (Target.alphabet W).clocked S m} {R : Reader (Target.alphabet W).clocked S m}

def nativeBudget (W : Target.SetUp Q) (p w m : ℕ) : Budget :=
  charges (maxPorts W) 0 p w m 1 1 1

theorem timed_budget (hk : 0 < k) (hε : 0 < ε) (hp : 1 ≤ p) (hw : 1 ≤ w) (hm : 1 ≤ m)
    {u : Net (Target.alphabet W).clocked J A B}
    (ho : Release.Cost P R w p k (min ε 1 / 2 / 2) r u) :
    (nativeBudget W (max p R.body.space) (w + R.body.ticks) m).Holds
      u (Release.fullTimeline P R r u ho.timed).net u.space ε := by
  have he := Release.fullTimeline_spec P R r u ho.timed
  constructor
  · exact (Nat.cast_le.mpr he.space).trans (ho.space.trans
      (native_charge u hk hε (hp.trans (le_max_left _ _)) (flat_bound _ _ _ _ _)))
  · rw [← he.ticks]
    exact ho.time.trans (native_charge u hk hε (hw.trans (Nat.le_add_right _ _))
      (flat_bound _ _ _ _ _))
  rw [← he.events.length_eq]
  exact ho.size.trans (native_charge u hk hε hm (native_volume u _))

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
