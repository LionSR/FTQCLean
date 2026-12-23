/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.LoadedTransfer
import FTQCLean.FT.AharonovBenOr.Computation.Run.NativeExperiments

/-!
# Variation bounds for every external basis input
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

variable {z : LoadedRun W S A B} {u : Net K J A B}
    {C : Budget} {E : Polylog} [Fintype O] [DecidableEq O]

theorem LoadedRun.Simulates.recorded (h : z.Simulates u C E μ ε)
    (x : Wire A Q) (f : Wire B Q → O)
    {Ω : Type} [Fintype Ω] (law : FaultRecordLaw z.rows.net.Live Ω)
    (hp : ∀ i, law.rates i ≤ μ) (d : ∀ F, Ω → z.rows.Fault F) :
    let out := z.rows.law (repetition S z.level x) (f ∘ z.vote) law d
    IsProbDist out ∧ variation out (expected u x f) ≤ ε :=
  (h.output x O f).1.recorded law hp d

theorem LoadedRun.Simulates.experiments (h : z.Simulates u C E μ ε)
    (x : Wire A Q) (f : Wire B Q → O)
    (hμ : μ ≤ 1) (h₀ : 0 ≤ η) (hη : η < μ) :
    (∀ d : ∀ F, z.rows.Fault F,
      let out := z.rows.sampled (repetition S z.level x) (f ∘ z.vote) η d
      IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
    (∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
      let out := z.rows.net.noisy d.after (density (repetition S z.level x)) (f ∘ z.vote)
      IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  obtain ⟨hs, hd⟩ := h.output x O f
  exact ⟨hs.sampled h₀ (hη.le.trans hμ) hη, hd.physical h₀ hη⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
