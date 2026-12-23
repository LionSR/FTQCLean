/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialRule
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.SectorObstruction
import FTQCLean.FT.AharonovBenOr.Network.Induction.Threshold

/-!
# Stochastic bound with the native polynomial comparison and readout

This specialization still requires the one-level matrix inclusions
and schedule for every symbol in a closed book. It fixes all
comparison data from the polynomial parameters. In particular
neither a decoder nor any recursive assertion is a hypothesis.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

open PhysicalClock

variable {G : Alphabet (fieldPorts p)} {m w b : ℕ} {J O : Type} {Y : Ports}
    [Nonempty I] [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

theorem polynomial_book_threshold (hp : 0 < f.degree) (hk : 0 < f.budget)
    (P : Book G Γi m) (hs : P.Schedule w b) (hw : 1 ≤ w) (hb : 1 ≤ b) (hm : 1 ≤ m)
    (localProof : ∀ (g : G.Symbol) (h : Fin m → Bool), tally h ≤ 1 →
      grouping ((P.recipe g).path h) ≤ f.nativeBoundary.through
        (Clean (G.input g)) (Clean (G.output g)) (alphabetSpace G g))
    (u : Net G J LevelReduction.start Y) (hu : u.Simple) (hn : u.Numbered) (ht : u.Timed)
    (read : LevelReduction.Wire Y Σp → O) {ε : ℝ} (hε : 0 < ε) (μ : ℕ) :
    let r := depth 1 u.events.length ε
    0 < cap m 1 ^ μ ∧ P.Overhead w b 1 ε r u ∧
    ∀ (L Ξ : Type) [Fintype L] [DecidableEq L] [Fintype Ξ]
      (wire : J × Address m r → Option L), ReuseLE wire μ →
      ∀ (law : FaultRecordLaw L Ξ), (∀ a, law.rates a ≤ cap m 1 ^ μ) →
      ∀ (d : Finset L × Ξ → LevelReduction.Hardware G (sites m r J)),
        IsProbDist (P.average (f.polynomialCoding hp hk) r u read wire law d) ∧
          statDist (P.average (f.polynomialCoding hp hk) r u read wire law d)
            (u.expected read) ≤ ε := by
  have hc : P.LocalRule (f.polynomialCoding hp hk).cut 1 := localProof
  exact hc.stochastic_threshold hs hw hb hm (by decide) u hu hn ht read hε μ

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
