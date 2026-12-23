/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Synthesis
import FTQCLean.FT.AharonovBenOr.Network.Implementation.Identical
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.ReductionRotationSeparation

/-!
# Stabilized local noise and both stages of gate synthesis

Test the concrete statement on unrestricted clocked sources. Include a
unitary outside the stochastic mixture model at the same positive
radius. Recompile both sides with an exact implementation.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SignedClock TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame
open TwoBlockSumBoundary.PolynomialFrame.Thirteen

attribute [local instance] Thirteen.prime
attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁₇" => fieldPorts 17

example : 0 < limit synchronized.slots := Thirteen.coherentRate_pos

example : ∃ K : KrausFamily Bool Bool,
    K.IsTP ∧ Diamond (K.map - LinearMap.id) (limit synchronized.slots) ∧
      ∀ η : ℝ, 0 ≤ η → η < 1 → ∀ R : KrausFamily Bool Bool,
        ¬∀ ρ, K.map ρ = ((1 - η : ℝ) : ℂ) • ρ + (η : ℂ) • R.map ρ :=
  rotations_not_mixtures Thirteen.coherentRate_pos

example (v : Net G J A B) (d : Hardware G J) (q μ : ℝ) (hd : d.Close q) (hq : 0 ≤ q)
    (K : Device Q A B) (ha : Diamond (v.ideal.map - K.map) μ) :
    Diamond ((v.run (fun _ => true) d).map - K.map) (v.events.length * q + μ) :=
  v.claim_nine K hd hq ha

variable [DecidableEq J] [Fintype O] [DecidableEq O]

example [Fintype J] (v : Net G₁ J start B) (hn : v.Numbered) (ht : v.Timed)
    (read : Wire B Q₁₇ → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 v.events.length ε
    secured.Overhead frame.machineTime synchronized.capacity 1 (min (ε / 2) (1 / 2)) r v ∧
      (secured.physical r v).Numbered ∧ (secured.physical r v).Timed ∧
      ∀ η : ℝ, 0 ≤ η → η < limit synchronized.slots →
      ∀ d : PostGate G₁ (secured.Occurrence r v), d.Within η →
        let out := secured.executed comparison r v read d.after
        IsProbDist out ∧ statDist out (v.expected read) ≤ ε :=
  (Thirteen.general_noise v hn ht read hε).2

example (v : Net G₁ J start B) (hn : v.events.Nodup) (ht : v.Timed)
    (read : Wire B Q₁₇ → O) {ε : ℝ} (hε : 0 < ε) :
    let L := Implementation.identical G₁
    let r := depth 1 (L.compile v).events.length (ε / 2)
    let z := secured.translate L L r v
    0 < reducedRate (limit synchronized.slots) 0 1 ∧
      z.TranslationCost v 1 1 1 1 1 1 synchronized.slots
        frame.machineTime synchronized.capacity 1 (min (ε / 2 / 2) (1 / 2)) ∧
      z.Reliable (read ∘ comparison.outcome r B) (v.expected read)
        (reducedRate (limit synchronized.slots) 0 1) ε :=
  Thirteen.translated_noise (Implementation.identical_fits _)
    (Implementation.identical_exact _ le_rfl) le_rfl Thirteen.coherentRate_pos v hn ht read hε
    (Implementation.identical_fits _)
    (Implementation.identical_exact _ (sourceTolerance_pos _ hε).le)

end

end FTQCLean.AharonovBenOr.LevelReduction
