/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Compiler
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.Variation

/-!
# Half the tolerance gives the sum of absolute differences
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam Entrance

def Cost.increase (C : Cost) : Cost := ⟨C.program.increase, C.input.increase, C.output.increase⟩

theorem Cost.Holds.half {u : Net G J A B} {z : Seam.Panel H A B} {C : Cost}
    (h : C.Holds u z (ε / 2)) (he : 0 < ε) : C.increase.Holds u z ε :=
  ⟨h.once, h.timed, h.work.half he,
    h.pins.trans (mul_le_mul_of_nonneg_left (C.input.half u.events_pos he) (by positivity)),
    h.endPins.trans (mul_le_mul_of_nonneg_left (C.output.half u.events_pos he) (by positivity))⟩

def Physical (z : Seam.Panel H A B) (u : Net G J A B) (μ ε : ℝ) :=
  ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.rows.net.Live Ω),
      (∀ i, p.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.rows.Fault F,
      let out := z.rows.law (x ∘ z.source) (f ∘ z.read) p d
      IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
    (∀ η : ℝ, 0 ≤ η → η < μ →
      ∀ d : PostGate H z.names, d.Within η →
      let out := z.rows.net.noisy d.after (density (x ∘ z.source)) (f ∘ z.read)
      IsProbDist out ∧ variation out (expected u x f) ≤ ε)

theorem Simulates.physical {u : Net G J A B} {z : Seam.Panel H A B}
    (h : Simulates z u μ (ε / 2)) : Physical z u μ ε := by
  intro b O _ _ f
  obtain ⟨hs, hc⟩ := h b O f
  exact ⟨fun _ _ p => hs.recorded p, fun _ => hc.physical⟩

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
