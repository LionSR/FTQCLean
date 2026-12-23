/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ReplayLedger
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Variation

/-!
# The physical noise experiment of Definition 8

Each path is weighted on the occupied locations. Conditional on the
whole path a single CPTP map acts on the damaged outputs in each
time step. Both conclusions use the unhalved distance of page 1223.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open SupportedChannel PhysicalClock

namespace Rows

variable [DecidableEq J] [DecidableEq O] (z : Rows G J A B)

def sampled (x : Wire A Q) (f : Wire B Q → O) (η : ℝ)
    (d : ∀ F, z.Fault F) : O → ℝ :=
  independent η fun F => born f ((z.operate (z.flags F) (d F)).map (Entrance.density x))

variable [Fintype O] {z} {x : Wire A Q} {f : Wire B Q → O} {ideal : O → ℝ}

theorem Accurate.recorded (h : z.Accurate x f ideal q (ε / 2))
    {Ω : Type} [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω)
    (hp : ∀ i, p.rates i ≤ q) (d : ∀ F, Ω → z.Fault F) :
    IsProbDist (z.law x f p d) ∧ Entrance.variation (z.law x f p d) ideal ≤ ε := by
  obtain ⟨ho, he⟩ := h Ω p hp d
  exact ⟨ho, Entrance.variation_le he⟩

theorem Accurate.sampled (h : z.Accurate x f ideal q (ε / 2))
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hr : η < q) (d : ∀ F, z.Fault F) :
    IsProbDist (z.sampled x f η d) ∧ Entrance.variation (z.sampled x f η d) ideal ≤ ε := by
  rw [Rows.sampled, independent_eq h₀ h₁]
  exact h.recorded (coins _ η h₀ h₁) (fun _ => hr.le) (fun F _ => d F)

end Rows

theorem Net.LocalOutput.physical [Fintype O] [DecidableEq O]
    {u : Net G J A B} {x : Wire A Q} {f : Wire B Q → O} {ideal : O → ℝ}
    (h : u.LocalOutput x f ideal q (ε / 2)) (h₀ : 0 ≤ η) (hr : η < q)
    (d : PostGate G J) (hd : d.Within η) :
    let out := u.noisy d.after (Entrance.density x) f
    IsProbDist out ∧ Entrance.variation out ideal ≤ ε := by
  obtain ⟨ho, he⟩ := h η h₀ hr d.after (hd.close h₀)
  exact ⟨ho, Entrance.variation_le he⟩

end

end FTQCLean.AharonovBenOr.LevelReduction
