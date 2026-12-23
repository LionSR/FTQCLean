/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Station

/-!
# A discard accepts arbitrary damage on the physical path while exposing no output
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

open Target

variable (h : Definition20 (alphabet W) W S q ℓ)

theorem dispose [Nonempty Q] (hk : ℓ ≤ q) (M : Act (words S Q) start A) :
    M ∈ lanes h.code ℓ (Signal.radius ℓ (.quiet : Signal start))
      (Submodule.span ℂ (Set.range (traceWord Q A).op)) := by
  refine Submodule.span_mono ?_ (through_discard h.corrects h.range hk M)
  rintro _ ⟨L, T, D, hl, ht, hd, rfl⟩
  choose L' hr he using fun i => hl i rfl
  choose T' _ he' using fun i => ht i rfl
  exact ⟨L', T', D, hr, fun i => Empty.elim i, hd, by rw [funext he, funext he']⟩

local instance solo : Nonempty one.Carrier := ⟨()⟩

def disposal (hk : ℓ ≤ q) :
    Station (alphabet W).clocked h.code ℓ
      (Submodule.span ℂ (Set.range (traceWord Q one).op)) := by
  let _ := h.sites
  let _ := h.universal.alphabet_size
  let u := discardLine W S
  refine ⟨⟨u.ticks, padInput u, leading_timed (discard_timed W S), leading_ticks u, ?_⟩, ?_⟩
  · intro t n _ M _
    exact through_discard h.corrects h.range hk (blocks M)
  intro t r e a
  exact ⟨.quiet, Nat.zero_le _, fun _ _ _ => dispose h hk _⟩

theorem limit_read {Y : Space Q B A} (hk : k ≤ ℓ) :
    rectangleSpace c ℓ n Y ≤ rectangleSpace c k n Y := by
  refine Submodule.span_mono ?_
  rintro _ ⟨L, T, F, hL, hT, hF, rfl⟩
  exact ⟨L, T, F, fun i U hU => hL i U (sector_mono c hk hU), hT, hF, rfl⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
