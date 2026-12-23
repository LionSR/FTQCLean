/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Coding.Resources

/-!
# Approximation and native protection for an open quantum computation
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

open Entrance

variable {P : Book G S m} {c : Coding Q S} {D : Companion G}
    {ε : ℝ} {a p : ℕ} {u : Net K J A B}

theorem synthesize [Nonempty S] (h : P.LocalRule c.cut 1)
    (hp : P.Aligned D) (hs : P.Schedule a p) (hw : 1 ≤ a) (hb : 1 ≤ p) (hm : 1 ≤ m)
    (complete : ∀ (I : Type) (X Y : Ports) (z : Net G I X Y), Completed D z)
    (hl : Script.Library K G w d) (ht : u.Timed) (hε : 0 < ε) :
    ∃ (r : ℕ) (I : Ports) (z : Rows G I (region S r A) (region S r B)),
      (charges w d p a m 1 1 1).increase.Holds u z.net u.space ε ∧
      (∀ X : Ports, (Fintype.card (region S r X) : ℝ) ≤
        Fintype.card X * (charge w d (Fintype.card S) 1).increase.cost u.events.length ε) ∧
      Channel (c.load r A) (c.unpack r B) z u (strength m 1) ε := by
  classical
  obtain ⟨I, y, he⟩ := Entrance.translate hl u ht (by positivity : 0 < min (ε / 2) 1)
  have he' : 0 < ε / 2 := by positivity
  let r := PhysicalClock.depth 1 y.events.length (precision (ε / 2))
  obtain ⟨ho, hh⟩ := compiled_depth h hp hs hw hb hm (complete I A B y)
    he.numbered he.timed he'
  let z := (P.compile r y).timeline ho.timed
  refine ⟨r, labelsAt m r I, z, (coding_cost he he' hw hb hm ho).half hε,
    fun X => open_registers he hε S X, hh.move he.close ?_⟩
  linarith [min_le_left (ε / 2) (1 : ℝ)]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
