/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Profile
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.PaddedRule

/-!
# Timing waits share the same allowance and only contribute their actual sites
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

def State (c : Code Q S) (ℓ : ℕ) (u : Script G (grid A S) (grid B S)) (Y : Space Q B A) :=
  ∀ {m : ℕ} (e : (Script.tag u).keys → Fin m) (a : Fin m → Bool),
    let z := Script.name u e
    ∃ s : Signal B, s.cost ≤ z.fired a ∧
      (s.cost < 2 → ∀ (d : Hardware G (Fin m)) (j : (z.run a d).Index),
        blocks ((z.run a d).op j) ∈ lanes c (s.demand ℓ) (s.radius ℓ) Y)

variable {u : Script G.clocked (grid A S) (grid B S)} {Y : Space Q B A}

theorem Profile.state (h : Profile c ℓ u Y) (hl : 1 < ℓ) : State c ℓ u Y := by
  intro r e a z
  obtain ⟨n, w, hw, he⟩ := h e a
  obtain ⟨s, hs, hh⟩ := Signal.classify hl n 0 w
  rw [Nat.add_zero, hw] at hs
  refine ⟨s, hs, ?_⟩
  intro h₂ d j
  obtain ⟨hn, hk, hc, hR⟩ := hh h₂
  exact lane_le (he hn hk hc d j) hR

variable [Nonempty B] [Nonempty S]

theorem Profile.padded (h : Profile c ℓ u Y) (hl : 1 < ℓ) (t : ℕ) :
    State c ℓ (padOutput u t) Y := by
  cases t with
  | zero => exact h.state hl
  | succ t =>
    intro r e a
    simp only [padOutput] at e ⊢
    rw [Script.name_seq]
    let g := Script.name (parallelRecovery (passes (delayBlock G S) t) B)
      (fun i => e (.inr i))
    obtain ⟨n, w, hw, he⟩ := h (fun i => e (.inl i)) a
    obtain ⟨s, hs, hh⟩ := Signal.classify hl n (g.fired a) w
    refine ⟨s, ?_, ?_⟩
    · rw [hw] at hs
      simpa only [Net.fired, Net.events, List.filter_append, List.length_append, g] using hs
    intro h₂ d j
    obtain ⟨hn, hk, hc, hR⟩ := hh h₂
    have hg := g.run_branch a d j.1
    rw [show g.forget = _ from Script.name_forget _ _] at hg
    obtain ⟨b, H, hb, hH, he'⟩ := (parallel_runs _ B).split hg
    change blocks (_ * _) ∈ _
    rw [blocks_mul, he']
    refine lane_map (he (by omega) hk hc d j.2) (fun i T hT => ?_)
    apply (waits_limited t (hH i)).act hT
    have := (single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hb.le
    have := hR i
    omega

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
