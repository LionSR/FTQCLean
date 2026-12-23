/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Coherent
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Alarm

/-!
# A physical memory of prescribed positive duration for raw classical controls
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

open SignedClock Entrance

/-- All choices of the circuit precede the word, the tested positions
and both noise models. The two probabilities are for the observed
event that every tested output is wrong. -/
theorem stored_symbols (x : Q) (t : ℕ) (ht : 0 < t) :
    ∃ z : Relay x t, ∀ (S : Ports) [Nonempty S],
      let r := z.rows S
      r.net.events.Nodup ∧ r.net.Timed ∧ r.net.ticks = t ∧
      r.net.space ≤ Fintype.card S * allowance t ∧
      r.net.events.length ≤ Fintype.card S * allowance t ∧
      Fintype.card (grid z.pins S) ≤ Fintype.card S * allowance t ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ ceiling →
      Charge z.alarm δ (256 * δ) ∧
      ∀ (b : Wire S Q) (T : Finset S),
        let y := z.coding S b
        let f := wrong b T
        (∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw r.net.Live Ω),
          (∀ i, law.rates i ≤ δ) → ∀ d, IsProbDist (r.law y f law d) ∧
          r.law y f law d true ≤ (128 * δ) ^ T.card) ∧
        ∀ d, Hardware.Close d δ → IsProbDist (r.net.noisy d (density y) f) ∧
          r.net.noisy d (density y) f true ≤ (128 * δ) ^ T.card := by
  obtain ⟨p⟩ := plan_at t ht
  let z := p.relay x
  refine ⟨z, ?_⟩
  intro S _ r
  have hr := z.ordered S
  refine ⟨hr.events.nodup_iff.mp (z.once_net S), hr.timed (z.timed_net S),
    hr.ticks.symm.trans (z.clock_net S), hr.space.trans (z.width_net S),
    hr.events.length_eq.symm.trans_le (z.volume_net S), ?_, ?_⟩
  · change Fintype.card (z.pins × S) ≤ _
    rw [Fintype.card_prod, mul_comm]
    exact Nat.mul_le_mul_left _ z.copies
  intro δ hδ hu
  have hz := p.stable x hδ hu
  exact ⟨z.alarm_charge hz hδ hu, fun b T => ⟨fun _ _ _ hb =>
    z.stochastic S hz hδ b T _ hb, z.coherent S hz hδ b T⟩⟩

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
