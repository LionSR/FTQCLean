/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Coding.Channel

/-!
# Choose the physical recursion level after translating the open circuit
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
    {ε : ℝ} {a p : ℕ} [Fintype I] {u : Net K J A B} {y : Net G I A B}

theorem compiled_depth (h : P.LocalRule c.cut 1)
    (hp : P.Aligned D) (hs : P.Schedule a p) (hw : 1 ≤ a) (hb : 1 ≤ p) (hm : 1 ≤ m)
    (hy : Completed D y) (hn : y.Numbered) (ht : y.Timed) (hε : 0 < ε) :
    let r := PhysicalClock.depth 1 y.events.length (precision ε)
    let z := P.compile r y
    ∃ ho : P.Overhead a p 1 (precision ε) r y,
      let _ := Classical.typeDecidableEq (sites m r I)
      Channel (c.load r A) (c.unpack r B) (z.timeline ho.timed) y (strength m 1) (ε / 2) := by
  classical
  intro r z
  have ho := hs.overhead hw hb hm Nat.one_pos (precision ε) y hn ht
  obtain ⟨t, h₁⟩ := ordinary m r I
  have hv := (coding_agrees h hp hy h₁).channel (c.load_tp _ _) (c.unpack_tp _ _)
    ho.timed ho.once
  have he : 2 * amount m 1 r (Fintype.card I) ≤ ε / 2 := by
    rw [← hn.count]
    exact amount_at_depth m 1 y.events.length hε
  exact ⟨ho, hv.move (Diamond.refl _) (by rwa [add_zero])⟩

theorem synthesized_volume (h : Translation u y w d (min ε 1)) :
    y.events.length ≤ u.events.length * scale w d u.events.length (min ε 1) :=
  (Nat.le_mul_of_pos_left _ (show 0 < 7 by decide)).trans (scale_bound h.size)

theorem translated_charge (h : Translation u y w d (min ε 1))
    (hε : 0 < ε) (hb : 1 ≤ b)
    {a n : ℕ} (ha : a ≤ n * scale w d u.events.length (min ε 1)) :
    allowance 1 y.events.length (precision ε) a b ≤
      n * (charge w d b 1).cost u.events.length ε := by
  have hs := overhead_bound (synthesized_volume h) ha (lt_min hε zero_lt_one) hb
  have ht := absorb u.events_pos hε w d b 1 n
  rw [Nat.cast_one, mul_one] at ht
  exact hs.trans ht

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
