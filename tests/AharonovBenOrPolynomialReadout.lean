/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.ReadCoherent
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.ReadSeparation

/-!
# Physical decoding at every level of a polynomial simulation

Exercise the stochastic and signed conclusions on every clocked
source, including sources with internal discards. Check the shared
location count and a clean codeword on which a raw vote fails.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame PhysicalClock
open TwoBlockSumBoundary.PolynomialFrame.Thirteen

attribute [local instance] Thirteen.prime
attribute [local irreducible] SignedClock.limit
local instance testDecoderPositions : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

example (u : Reader G S m) (h : Fin m → Bool) :
    u.body.fired h + (u.damaged h).card ≤ tally h := u.shared h

example (u : Reader G S m) (e : B ↪ J) [Nonempty B] (i : grid B S) :
    u.below e i ∉ (u.panel e).net.events := u.panel_fresh _ _

example : ∃ x : Fin 13 → ZMod 17, frame.encodeWord x 1 ≠ 0 ∧ frame.reportWord x = 1 ∧
    Reader.voteRow (Q := fieldPorts 17) (positionsOf (Fin 13)) (0 : ZMod 17) x ≠
      frame.reportWord x :=
  frame.raw_vote_fails Thirteen.positive

example : decoder.Correct comparison 1 :=
  frame.actualReader_correct Thirteen.positive Thirteen.radius synchronized.slots

example : decoder.vote = Reader.voteRow (positionsOf (Fin 13)) (Q := fieldPorts 17)
    (0 : ZMod 17) := rfl

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁₇" => fieldPorts 17

variable [Fintype J] [DecidableEq J] [Nonempty B] [Fintype O] [DecidableEq O]

example (u : Net G₁ J start B) (hn : u.Numbered) (ht : u.Timed)
    (g : Wire B Q₁₇ → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Release.volume u) ε
    0 < decoderRate ∧
    ∃ ho : Release.Cost withReader decoder frame.machineTime synchronized.capacity 1 ε r u,
      Fintype.card (Release.Occurrence withReader decoder r u) =
        (Release.executed withReader decoder r u).events.length ∧
      ∀ η : ℝ, 0 ≤ η → η < decoderRate →
      ∀ d : ∀ F : Finset (Release.Occurrence withReader decoder r u),
        Release.Joint withReader decoder r u ho.timed F,
      let out := independent η fun F =>
        Release.conditional withReader decoder r u ho.timed g F (d F)
      IsProbDist out ∧ statDist out (u.expected g) ≤ ε :=
  readout_independent u hn ht g hε

example (u : Net G₁ J start B) (hn : u.Numbered) (ht : u.Timed)
    (g : Wire B Q₁₇ → O) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth 1 (Release.volume u) ε
    0 < decoderLimit ∧
    Release.Cost withReader decoder frame.machineTime synchronized.capacity 1
      (min (ε / 2) (1 / 2)) r u ∧
    (Release.physical withReader decoder r u).Numbered ∧
    (Release.physical withReader decoder r u).Timed ∧
    ∀ η : ℝ, 0 ≤ η → η < decoderLimit →
      ∀ d : PostGate G₁ (Release.Occurrence withReader decoder r u),
        d.Within η →
        let out := Release.measured withReader decoder r u g d.after
        IsProbDist out ∧ statDist out (u.expected g) ≤ ε :=
  readout_coherent u hn ht g hε

end

end FTQCLean.AharonovBenOr.LevelReduction
