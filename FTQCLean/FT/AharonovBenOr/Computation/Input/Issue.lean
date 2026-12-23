/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.LoadedRun

/-!
# Build one physical run before the input or observable is known
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

namespace InputCompiler

variable (Y : InputCompiler W S k)
    [Nonempty S] [Nonempty A] [Nonempty B] [Fintype I]
    (hk : 0 < k) (y : Net (alphabet W).clocked I A B) (hn : y.Numbered) (ht : y.Timed)

include hk hn ht in
theorem expense (ε : ℝ) :
    Cost Y.book Y.loader Y.reader Y.period Y.width k (precision ε)
      (depth k (volume y) (precision ε)) y :=
  cost Y.book Y.loader Y.reader Y.schedule Y.goodPeriod Y.goodWidth Y.goodSlots hk _ y hn ht

def issue (ε : ℝ) : LoadedRun W S A B :=
  let r := depth k (volume y) (precision ε)
  let ho := Y.expense hk y hn ht ε
  ⟨r, labelsAt Y.slots r ((I ⊕ A) ⊕ B), fullTimeline Y.book Y.loader Y.reader r y ho.timed,
    Y.reader.ballot r B⟩

theorem issue_costed (hε : 0 < ε) {u : Net K J A B} (h : PriceBound u y w d ε) :
    (Y.issue hk y hn ht ε).Costed u (Y.budget w d) (copies W S w d) ε := by
  let ho := Y.expense hk y hn ht ε
  have he := fullTimeline_spec Y.book Y.loader Y.reader _ y ho.timed
  exact ⟨he.events.nodup_iff.mp ho.once, he.timed ho.timed, Y.costs hk hε h ho,
    fun X => h.register hk hε S X rfl⟩

end InputCompiler

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
