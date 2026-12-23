/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.TimedReplacement

/-!
# Transferring the physical synthesis bound

The size and duration multipliers enter the polynomial coefficient
once. Replacement precedes calibration and the choice of the
error threshold.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Alphabet

open Program Script

theorem Replaces.offers (h : H.Replaces G m k) (ht : m ≤ k) (hk : 0 < k)
    {T : Device Q A B} (ho : Offers G T w d) : Offers H T (k * w) d := by
  intro ε hp hb
  obtain ⟨u, hu, hh⟩ := ho ε hp hb
  obtain ⟨v, hv, tv, ev, sv, mv⟩ := h.script u hu.timed
  refine ⟨v, ⟨hv, sv.trans_le (hu.space.trans (Nat.le_mul_of_pos_left _ hk)), ?_, ?_⟩, ?_⟩
  · rw [budget, Nat.mul_assoc, tv]
    exact Nat.mul_le_mul ht hu.time
  · rw [budget, Nat.mul_assoc]
    exact ev.trans (Nat.mul_le_mul_left _ hu.size)
  rw [mv]
  exact hh

def Pulses (H : Alphabet Q) := ∀ A : Ports, Nonempty A → ∃ w, Pulse H A w

theorem Pulses.at_one (hp : H.Pulses) (A B : Ports) :
    ∃ w, 0 < arity A B → Pulse H A w ∨ Pulse H B w := by
  by_cases ha : 0 < arity A B
  · rcases lt_max_iff.mp ha with h | h
    · obtain ⟨z, hz⟩ := hp A (Fintype.card_pos_iff.mp h)
      exact ⟨z, fun _ => .inl hz⟩
    obtain ⟨z, hz⟩ := hp B (Fintype.card_pos_iff.mp h)
    exact ⟨z, fun _ => .inr hz⟩
  exact ⟨0, fun he => (ha he).elim⟩

theorem Replaces.complete (h : H.Replaces G m k) (ht : m ≤ k) (hk : 0 < k) (hp : H.Pulses)
    (hg : Complete G) : Complete H := by
  intro A B
  obtain ⟨w, d, hG⟩ := hg A B
  obtain ⟨z, hz⟩ := hp.at_one A B
  refine ⟨k * w + z + 1, d, by omega, ?_, fun ha =>
    (hz ha).imp (fun u => u.mono (by omega)) (fun u => u.mono (by omega))⟩
  intro T hT
  exact (h.offers ht hk (hG.gates T hT)).mono (by omega) le_rfl

end Alphabet

end

end FTQCLean.AharonovBenOr.LevelReduction
