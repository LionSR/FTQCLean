/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.PaddedRule
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.BlankColumn
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.DiscardColumn

/-!
# Extending each legal operation to any longer duration
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

structure Tile (G : Alphabet Q) (c : Code Q S) (k : ℕ) (Y : Space Q B A)
    (radius : ℕ := k) where
  duration : ℕ
  make : ℕ → Script G (grid A S) (grid B S)
  timed : ∀ t, (make t).Timed
  ticks : ∀ t, (make t).ticks = duration + t
  protects : ∀ t, Protects c k Y (make t) radius

def Tile.after [Nonempty S] [Nonempty B] {c : Code Q S}
    {u : Script G.clocked (grid A S) (grid B S)} {Y : Space Q B A}
    (ht : u.Timed)
    (h : ∀ {n}, n ≤ k → ∀ {M}, Branch u n M → blocks M ∈ rectangleSpace c k n Y) :
    Tile G.clocked c k Y :=
  ⟨u.ticks, padOutput u, pad_output_timed ht, trailing_ticks u, protects_trailing h⟩

variable {W : Target.SetUp Q}

open Target

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ)

include h in
theorem sites : Nonempty S := Fintype.card_pos_iff.mp
  (lt_of_le_of_lt (Nat.zero_le _) h.margin)

local instance tileOne : Nonempty one.Carrier := ⟨()⟩

def discardTile (hk : k ≤ q) :
    Tile (alphabet W).clocked h.code k (Submodule.span ℂ (Set.range (traceWord Q one).op)) := by
  let _ := h.sites
  let _ := h.universal.alphabet_size
  let u := discardLine W S
  refine ⟨u.ticks, padInput u, leading_timed (discard_timed W S), leading_ticks u, ?_⟩
  intro t n _ M _
  exact through_discard h.corrects h.range hk (blocks M)

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
