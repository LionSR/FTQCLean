/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachineSource

/-!
# Checks on source replacement before fault tolerance

The same identifier may be used many times. A zero-wire operation
cannot hide as an idle, and mismatched parallel clocks are rejected.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open TwoBlockSumBoundary.PolynomialFrame PolynomialMachine

attribute [local instance] PolynomialMachine.prime17
attribute [local irreducible] SignedClock.limit

local notation "Q₁" => fieldPorts 17
local notation "G₁" => polynomialAlphabet 17

private def noWires : Alphabet Q₁ where
  Symbol := Unit
  input _ := start
  output _ := start
  gate _ := traceWord Q₁ start
  complete _ := traceWord_tp _ _

example (b : ℕ) : ¬noWires.Bounded b := by
  intro h
  exact (show ¬0 < arity start start by decide) (h ()).1

private def mixed (A : Ports) (D : ℕ → Device (fieldPorts 17) A A)
    (h : ∀ n, (D n).IsTP) : Alphabet Q₁ :=
  ⟨ℕ, fun _ => A, fun _ => A, D, h⟩

variable {X : Ports} [Nonempty X] (D : ℕ → Device (fieldPorts 17) X X)
    (h : ∀ n, (D n).IsTP)

private def gateAt (n : ℕ) : Net (mixed X D h) Unit X X := .gate () n

example : ¬((gateAt D h 0).both ((gateAt D h 1).thenDo (gateAt D h 2))).Timed := by
  simp [Net.Timed, Net.ticks, gateAt]

private def repeated : Net (mixed X D h) Unit X X :=
  (gateAt D h 8).thenDo (gateAt D h 8)

open TwoBlockSumBoundary.PolynomialFrame.Thirteen

local instance sourceInst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

example (he : 0 < ε) :
    ∃ (w d : ℕ) (I : Ports) (v : Net G₁ I X X) (r : ℕ),
      0 < w ∧ v.Numbered ∧ v.ticks = 2 * Entrance.period w d 2 (min ε 1) ∧
      (Entrance.physical sourceBook sourceLoader sourceDecoder r v).Timed ∧
      ∀ (a : Wire X Q₁) (O : Type) [Fintype O] [DecidableEq O] (f : Wire X Q₁ → O),
        ∀ η : ℝ, 0 ≤ η → η < sourceLimit →
        ∀ d : Hardware G₁ (Entrance.Occurrence sourceBook sourceLoader sourceDecoder r v),
          d.Close η →
        let p := Entrance.measured sourceBook sourceLoader sourceDecoder r v a f d
        IsProbDist p ∧ statDist p (Entrance.expected (repeated D h) a f) ≤ ε := by
  obtain ⟨_, _, w, d, hw, hh⟩ := universal_source (Fintype.card X)
  have hn : (mixed X D h).Bounded (Fintype.card X) := by
    intro g
    change 0 < arity X X ∧ arity X X ≤ Fintype.card X
    simpa [arity] using (Fintype.card_pos (α := X))
  obtain ⟨I, v, r, hs⟩ := hh _ hn Unit X X (repeated D h)
    (by simp [repeated, gateAt, Net.Timed]) ε he
  refine ⟨w, d, I, v, r, hw, hs.translation.numbered, ?_, hs.clock, hs.coherent⟩
  simpa [repeated, gateAt, Net.ticks, Net.events] using hs.translation.time

example (he : 0 < ε) (hb : ε ≤ 1) :
    (Entrance.digits k ε : ℝ) ≤ Real.log (2 * ((k : ℝ) + 1) / ε) + 2 :=
  Entrance.digits_upper k he hb

end

end FTQCLean.AharonovBenOr.LevelReduction
