/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Coding.Pull

/-!
# Open channel comparison at every concatenation depth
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

variable [DecidableEq J] [Fintype J] {E : Device Q A C} {D : Device Q F B}
    {u : Net G J A B} {b : Net G (sites m r J) C F} {η : ℝ}
    {t : Chain m w r (univ : Finset J)}

theorem coding_agrees {c : Coding Q S} {P : Book G S m} {R : Companion G}
    (h : P.LocalRule c.cut 1) (hp : P.Aligned R) (hu : Completed R u)
    {t : Chain m 1 r (univ : Finset J)} (ht : Ordinary t) :
    Agrees (c.load r A) (c.unpack r B) u (P.compile r u) t := by
  intro s hs M hm ha
  exact through_exact (coding_pull h hp hu (ht.sparse hs) hm ha)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
