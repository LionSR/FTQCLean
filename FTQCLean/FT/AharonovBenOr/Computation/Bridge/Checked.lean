/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Receipt

/-!
# Error and resource bounds hold for every receipt
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

open Seam

variable {c : Code Q S} {v : Script H S S} {P : Book G S m} {R : Reader G S m}
    {E : Ports}

open Target

variable {W : SetUp Q} {Y : Alphabet T} {ε μ : ℝ} {g : Adapter Q (words E T)}
    {a : Adapter T (words X Q)} {Z : Installation W S H}
    {h : Definition20 (alphabet W) W S q ℓ}

open Launch

variable {D : Backend Z g Y} {V : Alphabet T} {u : Net V J A B}

variable [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X]

theorem Receipt.checked [Fintype J] (hz : Z.Ready h) (hg : V.Bounded b)
    (hn : u.Numbered) (ht : u.Timed) (he : 0 < ε) {z : Seam.Panel Y A B}
    (hr : Receipt D a b w d u ε z) :
    (bill D X (b * Fintype.card X) w d).Holds u z ε ∧ Simulates z u D.threshold ε := by
  obtain ⟨L, hs, ha, hr⟩ := hr
  obtain ⟨hc, hh⟩ := execute hz hg hn ht he hs ha z hr
  exact ⟨invoice a he (translated_size (a.bounded hg) (numbered a hn) w d ε)
    (priced (a.bounded hg) hn hs hc), hh⟩

theorem Built.checked (hz : Z.Ready h) (hg : V.Bounded b)
    (ht : u.Timed) (he : 0 < ε) {z : Seam.Panel Y A B} (hr : Built D a b w d u ε z) :
    (bill D X (b * Fintype.card X) w d).Holds u z (ε / 2) ∧ Simulates z u D.threshold (ε / 2) := by
  obtain ⟨hc, hh⟩ := Receipt.checked hz hg (Entrance.canonical_numbered u)
    ((Entrance.canonical_timed u).mpr ht) (show 0 < ε / 2 by positivity) hr
  exact unnumber hc hh

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
