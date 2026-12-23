/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Bill
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Receipt

/-!
# Compile without a transversal action hypothesis or an ideal encoding step
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam Target

variable {Z : Installation W S H} {h : Definition20 (alphabet W) W S q ℓ}

variable [Nonempty S] [Nonempty A] [Nonempty B] {u : Net G J A B}

theorem Receipt.checked [Fintype J] (hz : Z.Ready h) (hg : G.Bounded k)
    (hn : u.Numbered) (ht : u.Timed) (he : 0 < ε) {z : Seam.Panel H A B}
    (hr : Receipt Z k w d u ε z) :
    (bill Z k w d).Holds u z ε ∧ Simulates z u Z.device.threshold ε := by
  obtain ⟨L, hs, ha, hr⟩ := hr
  obtain ⟨hc, hh⟩ := execute hz hg hn ht he hs ha z hr
  exact ⟨invoice Z he (translated_size hg hn w d ε) (priced Z hg hn hs hc), hh⟩

open Entrance

omit [Nonempty S] [Nonempty A] [Nonempty B] in
theorem unnumber {z : Seam.Panel H A B} {C : Cost}
    (hc : C.Holds (canonical u) z ε) (hh : Simulates z (canonical u) μ ε) :
    C.Holds u z ε ∧ Simulates z u μ ε := by
  obtain ⟨ho, ht, ⟨hS, hT, hV⟩, hi, he⟩ := hc
  rw [canonical_space, canonical_length] at hS
  rw [canonical_ticks, canonical_length] at hT
  rw [canonical_length] at hV hi he
  refine ⟨⟨ho, ht, ⟨hS, hT, hV⟩, hi, he⟩, fun b O _ _ f => ?_⟩
  have hr := hh b O f
  rwa [expected, canonical_ideal] at hr

theorem Built.checked (hz : Z.Ready h) (hg : G.Bounded k)
    (ht : u.Timed) (he : 0 < ε) {z : Seam.Panel H A B} (hr : Built Z k w d u ε z) :
    (bill Z k w d).Holds u z (ε / 2) ∧ Simulates z u Z.device.threshold (ε / 2) := by
  obtain ⟨hc, hh⟩ := Receipt.checked hz hg (canonical_numbered u)
    ((canonical_timed u).mpr ht) (show 0 < ε / 2 by positivity) hr
  exact unnumber hc hh

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
