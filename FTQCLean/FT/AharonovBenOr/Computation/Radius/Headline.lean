/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Radius.Execution
import FTQCLean.FT.AharonovBenOr.Computation.Run.NativeExperiments

/-!
# Direct recursive threshold for a supplied computation code of positive spread
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q}

/-- A physical implementation using the supplied code. One faulty location
can leave up to ℓ damaged sites in a good block. The radius assumption
is stronger than the arithmetic premise of Lemma 9 when ℓ exceeds one. -/
theorem Definition20.theorem12_13_radius
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : (ℓ + 1) * ℓ ≤ q) :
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
  let D := h.machine hf hq
  refine ⟨D.rate, D.budget, D.rate_pos, ?_⟩
  intro J B _ u ht ε hε
  have hs := h.radiusRun_spec hf hq u ht hε
  exact ⟨_, h.radiusRun_level hf hq u ht ε, hs.once, hs.timed, hs.cost,
    fun _ _ _ f _ => hs.experiments f D.rate_le⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
