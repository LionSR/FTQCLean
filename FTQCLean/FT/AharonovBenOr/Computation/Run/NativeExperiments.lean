/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.NativeThreshold

/-!
# Unhalved output bounds for both experiments on the same physical wires
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock

variable {W : SetUp Q} {ε : ℝ}

open Entrance

variable {z : Execution W S B} {u : Net (alphabet W).clocked J start B}
    {C : Budget} {μ η : ℝ} [Fintype O] [DecidableEq O]

theorem Execution.Simulates.recorded (h : z.Simulates u C μ ε) (f : Wire B Q → O)
    {Ω : Type} [Fintype Ω] (law : FaultRecordLaw z.rows.net.Live Ω)
    (hp : ∀ i, law.rates i ≤ μ) (d : ∀ F, Ω → z.rows.Fault F) :
    let out := z.rows.law z.blank (f ∘ z.vote) law d
    IsProbDist out ∧ variation out (u.expected f) ≤ ε :=
  (h.output O f).1.recorded law hp d

theorem Execution.Simulates.experiments (h : z.Simulates u C μ ε) (f : Wire B Q → O)
    (hμ : μ ≤ 1) (h₀ : 0 ≤ η) (hη : η < μ) :
    (∀ d : ∀ F, z.rows.Fault F,
      let out := z.rows.sampled z.blank (f ∘ z.vote) η d
      IsProbDist out ∧ variation out (u.expected f) ≤ ε) ∧
    (∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
      let out := z.rows.net.noisy d.after (density z.blank) (f ∘ z.vote)
      IsProbDist out ∧ variation out (u.expected f) ≤ ε) := by
  obtain ⟨hs, hd⟩ := h.output O f
  exact ⟨hs.sampled h₀ (hη.le.trans hμ) hη, hd.physical h₀ hη⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
