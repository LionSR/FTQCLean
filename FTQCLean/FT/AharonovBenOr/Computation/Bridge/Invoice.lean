/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Accounting

/-!
# Polylogarithmic overhead in the original event volume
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

def bill (D : Backend Z g Y) (X : Ports) (k w d : ℕ) : Launch.Cost :=
  let C := Launch.base Z k w d
  ⟨⟨fifth C (spacePrice D X), fifth C (4 * D.ticks), fifth C (eventPrice D k)⟩,
    fifth C (inputPrice X E), fifth C (outputPrice X E)⟩

theorem invoice {z : Seam.Panel Y A B} (a : Adapter T (words X Q)) (he : 0 < ε)
    (hv : s ≤ volume k (a.expand u).events.length * scale k w d (a.expand u).events.length ε)
    (hp : Priced D X k (multiplier Z k w d (a.expand u).events.length
      (depth 1 s (precision ε)) ε) u z) : (bill D X k w d).Holds u z ε := by
  rw [a.events] at hv hp
  have hh := (multiplier_polylog Z hv u.events_pos he).trans (larger _ k u.events_pos he)
  exact ⟨hp.once, hp.timed, ⟨times_fifth _ hh hp.width, times_fifth _ hh hp.ticks,
    times_fifth _ hh hp.volume⟩, times_fifth _ hh hp.input, times_fifth _ hh hp.output⟩

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
