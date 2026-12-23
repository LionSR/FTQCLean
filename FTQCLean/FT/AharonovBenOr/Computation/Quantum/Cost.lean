/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.Certified
import FTQCLean.FT.AharonovBenOr.Computation.Input.LoadedRun
import FTQCLean.FT.AharonovBenOr.Computation.Input.Allowance

/-!
# Count both boundary registers and every timed event
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open PhysicalClock Release Target

variable (Y : NativeCompiler W S 1) [Nonempty B] [Nonempty S] [Fintype I]
    (u : Net (alphabet W).clocked I A B) (hn : u.Numbered) (ht : u.Timed) {ε : ℝ}

include hn ht in
theorem expense (ε : ℝ) :
    Cost Y.book Y.reader Y.period Y.width 1 (precision ε) (depth 1 (volume u) (precision ε)) u :=
  cost Y.book Y.reader Y.schedule Y.goodPeriod Y.goodWidth Y.goodSlots Nat.one_pos _ u hn ht

def stage (ε : ℝ) : LoadedRun W S A B :=
  let r := depth 1 (volume u) (precision ε)
  let ho := expense Y u hn ht ε
  ⟨r, labelsAt Y.slots r (I ⊕ B), fullTimeline Y.book Y.reader r u ho.timed,
    Y.reader.ballot r B⟩

def boundary (W : SetUp Q) (S : Ports) : Entrance.Polylog :=
  Entrance.charge (maxPorts W) 0 (Fintype.card S) 1

theorem costed (hε : 0 < ε) :
    (stage Y u hn ht ε).Costed u Y.budget (boundary W S) ε := by
  let ho := expense Y u hn ht ε
  have he := fullTimeline_spec Y.book Y.reader _ u ho.timed
  refine ⟨he.events.nodup_iff.mp ho.once, he.timed ho.timed,
    timed_budget Nat.one_pos hε Y.goodWidth Y.goodPeriod Y.goodSlots ho, fun X => ?_⟩
  rw [Entrance.region_count]
  exact (resource_at_depth _ Nat.one_pos _ _ _ Fintype.card_pos).trans
    (native_charge u Nat.one_pos hε Fintype.card_pos (Entrance.flat_bound _ _ _ _ _))

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
