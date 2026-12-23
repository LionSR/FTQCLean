/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.Execution

/-!
# The actual output circuit on a numbered input and its polylogarithmic bounds
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock

variable {W : SetUp Q} {ε : ℝ}

namespace NativeCompiler

variable (D : NativeCompiler W S k)

open Release

variable [Nonempty S] [Nonempty B] [Fintype J]
    (hk : 0 < k) (u : Net (alphabet W).clocked J start B) (hn : u.Numbered) (ht : u.Timed)

include hk hn ht in
theorem expense (ε : ℝ) :
    Cost D.book D.reader D.period D.width k (precision ε) (depth k (volume u) (precision ε)) u :=
  Release.cost D.book D.reader D.schedule D.goodPeriod D.goodWidth D.goodSlots hk _ u hn ht

def issue (ε : ℝ) : Execution W S B :=
  let r := depth k (volume u) (precision ε)
  let ho := D.expense hk u hn ht ε
  ⟨r, labelsAt D.slots r (J ⊕ B), fullTimeline D.book D.reader r u ho.timed,
    D.reader.ballot r B⟩

theorem issue_schedule (hε : 0 < ε) :
    let z := D.issue hk u hn ht ε
    z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧ D.budget.Holds u z.rows.net u.space ε := by
  let ho := D.expense hk u hn ht ε
  have he := fullTimeline_spec D.book D.reader _ u ho.timed
  exact ⟨he.events.nodup_iff.mp ho.once, he.timed ho.timed,
    timed_budget hk hε D.goodWidth D.goodPeriod D.goodSlots ho⟩

end NativeCompiler

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
