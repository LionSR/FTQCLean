/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerUniform

/-!
# From clocks for local channels to a synchronized gate library

There is one common clock for the whole gate set. Prices are
uniform over all channels with the allowed arities.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section


variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Script

open Program

def bus (Q A : Ports) : Layout Q (Wire A Q) := ⟨A, Equiv.refl _⟩

theorem on_bus {T : Device Q A B}
    (h : Achieves G (bus Q A) (bus Q B) w d T.map) : Offers G T w d := by
  intro ε hp hb
  obtain ⟨v, hu, he⟩ := h ε hp hb
  exact ⟨v.net, ⟨v.timed, hu.space, hu.time, hu.size⟩, he⟩

theorem pulse_of_line [Nonempty Q] (P : Program G (bus Q A) (bus Q A))
    (ht : P.time = 1) (hp : P.Line 1) : Pulse G A P.charge := by
  have h := P.own_charge
  refine ⟨P.net, ⟨P.timed, h.space, h.time, h.size⟩, ht, ?_⟩
  let : Nonempty (Wire A Q) := ⟨fun _ => Classical.arbitrary Q⟩
  change P.channel.map = _
  rw [hp.channel (by simp)]
  apply LinearMap.ext
  intro M
  simp [KrausFamily.map_single]

theorem complete_of_programs
    (hp : ∀ A : Ports, Nonempty A → ∃ w, Pulse G A w)
    (hc : ∀ A B : Ports, ∃ w d : ℕ, 0 < w ∧ ∀ T : Device Q A B,
      T.IsTP → Achieves G (bus Q A) (bus Q B) w d T.map) :
    Complete G := by
  intro A B
  obtain ⟨w, d, hw, ht⟩ := hc A B
  by_cases ha : 0 < arity A B
  · have hx : ∃ z, Pulse G A z ∨ Pulse G B z := by
      rcases lt_max_iff.mp ha with h | h
      · obtain ⟨z, hz⟩ := hp A (Fintype.card_pos_iff.mp h)
        exact ⟨z, .inl hz⟩
      obtain ⟨z, hz⟩ := hp B (Fintype.card_pos_iff.mp h)
      exact ⟨z, .inr hz⟩
    obtain ⟨z, hz⟩ := hx
    exact ⟨w + z, d, by omega, fun T h => (on_bus (ht T h)).mono (by omega) le_rfl,
      fun _ => hz.imp (fun u => u.mono (by omega)) (fun u => u.mono (by omega))⟩
  exact ⟨w, d, hw, fun T h => on_bus (ht T h), fun h => (ha h).elim⟩

def Library (K G : Alphabet Q) (w d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → let t := budget w d ε
    ∃ L : Implementation K G (slots w t), L.Fits t w ∧ L.Approximates ε

theorem Complete.libraries (hg : Complete G) (b : ℕ) :
    ∃ w d, 0 < w ∧ ∀ K : Alphabet Q, K.Bounded b → Library K G w d := by
  obtain ⟨w, d, hw, h⟩ := hg.uniform b
  refine ⟨w, d, hw, fun K hk ε hp hb => ?_⟩
  choose v hn ht he hs ha using fun g =>
    (h (hk g).2).clocked (hk g).1 (K.gate g) (K.complete g) hp hb
  refine ⟨⟨v⟩, ⟨hn, ht, he, fun g => ?_⟩, ha⟩
  exact (hs g).trans (Nat.le_mul_of_pos_left _ (hk g).1)

theorem Complete.library (hg : Complete G) (hk : K.Bounded b) :
    ∃ w d, 0 < w ∧ Library K G w d := by
  obtain ⟨w, d, hw, h⟩ := hg.libraries b
  exact ⟨w, d, hw, h K hk⟩

end Script

end

end FTQCLean.AharonovBenOr.LevelReduction
