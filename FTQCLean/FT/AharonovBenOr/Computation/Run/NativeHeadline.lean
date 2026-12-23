/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.NativeExperiments

/-!
# Theorems 12 and 13 for the supplied unit-spread library on closed sources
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

/-- The supplied finite self-recursive library, q ≥ 2 correctable sites,
and a closed source. The guarded schedule adds one leading recovery
relative to a single-pass gate rectangle. The second experiment is
tensor-local in space and time as in the signed expansion. -/
theorem Definition20.theorem12_13_native
    (h : Definition20 (alphabet W) W S q 1) (hf : W.letters.Finite) (hq : 2 ≤ q) :
    ∃ (μ : ℝ) (C : Budget), 0 < μ ∧
    ∀ (J : Type) (B : Ports) [Nonempty B] (u : Net (alphabet W).clocked J start B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : Execution W S B,
      z.level = depth 1 (Release.volume u) (precision ε) ∧
      z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧ C.Holds u z.rows.net u.space ε ∧
      ∀ (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O)
        (η : ℝ), 0 ≤ η → η < μ →
      (∀ d : ∀ F, z.rows.Fault F,
        let out := z.rows.sampled z.blank (f ∘ z.vote) η d
        IsProbDist out ∧ variation out (u.expected f) ≤ ε) ∧
      (∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
        let out := z.rows.net.noisy d.after (density z.blank) (f ∘ z.vote)
        IsProbDist out ∧ variation out (u.expected f) ≤ ε) := by
  have hk : 0 < 1 := Nat.zero_lt_one
  have ha : 2 * 1 ≤ q := hq
  let D := h.native hf ha
  refine ⟨D.rate, D.budget, D.rate_pos, ?_⟩
  intro J B _ u ht ε hε
  have hs := h.protect_spec hf hk ha u ht hε
  exact ⟨_, h.protect_level hf hk ha u ht ε, hs.once, hs.timed, hs.cost,
    fun _ _ _ f _ => hs.experiments f D.rate_le⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
