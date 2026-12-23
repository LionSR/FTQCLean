/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Implementation.ThreeStages

/-!
# Threshold transfer through both changes of gate set

The sufficient hypotheses are quantitative properties of individual
gate compilations. Each is a claim about a finite noiseless circuit.
Uniformity in the hardware error rate follows from choosing the last
compilation once.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w m k r : ℕ} {μ η ε q : ℝ} {P : Book G S m} {c : Coding Q S}
open SignedClock

variable {s₀ t₀ w₀ s₁ t₁ w₁ : ℕ} [DecidableEq J]
    {L : Implementation K G s₀} {U : Implementation G H s₁}

namespace Book

variable [Fintype O] [DecidableEq O] {R : Companion G}

theorem LocalRule.translation (h : P.LocalRule c.cut k) (hs : P.Schedule t w)
    (ht : 1 ≤ t) (hw : 1 ≤ w) (hm : 1 ≤ m) (hk : 0 < k)
    (hu : U.Fits t₁ w₁) (he : U.Approximates μ) (hμ : 0 ≤ μ) (hq : μ < limit m)
    (u : Net K J start B) (hn : u.events.Nodup) (hc : u.Timed)
    (hl : L.Fits t₀ w₀) (ha : L.Approximates (sourceTolerance u.events.length ε))
    (hr : Completed R (L.compile u)) (read : Wire B Q → O) (hε : 0 < ε) :
    let r := depth k (L.compile u).events.length (ε / 2)
    let z := P.translate L U r u
    0 < reducedRate (limit m) μ s₁ ∧
      z.TranslationCost u s₀ t₀ w₀ s₁ t₁ w₁ m t w k (min (ε / 2 / 2) (1 / 2)) ∧
      z.Reliable (read ∘ c.outcome r B) (u.expected read) (reducedRate (limit m) μ s₁) ε := by
  intro r z
  obtain ⟨ha₁, ha₂, _⟩ := hl.compile u hn hc
  obtain ⟨ho, _, _, hh⟩ := h.coherent_threshold hs ht hw hm hk _ hr ha₁ ha₂ read
    (half_pos hε)
  exact ⟨reducedRate_pos _ hq,
    translation_cost hn hc hl hu ho hk hm ht hw (by positivity),
    translated_accuracy hl ha hu he hμ hε hh⟩

end Book

end

end FTQCLean.AharonovBenOr.LevelReduction
