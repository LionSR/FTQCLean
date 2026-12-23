/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.CSS.SourceCheck
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.CSSGatesUniversalThreshold
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.UniversalNativeThreshold

/-!
# Native CSS universality and thresholds

The controls distinguish the inverse pair in (6.19) from a
generating pair, the one-qubit phase from an axis phase and a
three-tick padded implementation from a single operation.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

open PolynomialDensity
open TwoBlockSumBoundary.PolynomialFrame.Thirteen

attribute [local irreducible] SignedClock.limit

local notation "G₂" => CSSGates.alphabet
local notation "K₂" => CSSGates.presentation

example : Fintype.card CSSGates.Gate = 10 := by decide
example : Fintype.card CSSGates.Seed = 5 := by decide

example (a b c : Bool) :
    CSSGates.toffoli ((a, b), c) = ((a, b), c ^^ (a && b)) :=
  CSSGates.toffoli_action a b c

example : (CSSGates.execution .phase true).size = 9 ∧
    (CSSGates.execution .toffoli false).size = 7 := by decide

example : CSSGates.phase3 ≠ axis CSSGates.top Complex.I Complex.norm_I :=
  CSSGates.phase_not_axis

example (U V : Matrix.unitaryGroup CSSGates.Cube ℂ) :
    ¬ ¬ Commute (U * V⁻¹) (V * U⁻¹) :=
  not_not.mpr (CSSGates.printed_commute U V)

example : CSSGates.five.Finite ∧ Universal CSSGates.five :=
  ⟨CSSGates.theorem11.1, CSSGates.theorem11.2.1⟩

example : Alphabet.Replaces G₂ (Target.alphabet K₂) 3 9 := CSSGates.replaces

example : Script.Complete G₂ :=
  CSSGates.replaces.complete (by decide) (by decide) CSSGates.pulses
    (Target.complete K₂ CSSGates.presentation_valid)

-- No gate family, code or synthesis hypothesis. The source is
-- any mixed circuit of the actual nine gates and paid one-site waits.
example :
    ∃ (q : ℝ) (C : Entrance.Budget), 0 < q ∧
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net G₂ J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows G₂ I (bundle r A) (bundle r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : Wire A bit) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B bit → O),
          ∀ η : ℝ, 0 ≤ η → η ≤ 1 → η < q → ∀ d : ∀ F, z.Fault F,
            let out := z.sampled (supply r x) (f ∘ tallyBits r B) η d
            IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε := by
  obtain ⟨q, hq, hs⟩ := css_mixed
  obtain ⟨C, hc⟩ := hs 3
  refine ⟨q, C, hq, ?_⟩
  intro J A B _ _ u ht ε he
  obtain ⟨r, I, z, hn, hv, hw, hy⟩ := hc _ CSSGates.bounded J A B u ht ε he
  exact ⟨r, I, z, hn, hv, hw, fun x O _ _ f => (hy x O f).2.1⟩

-- Inspect a nontrivial class of sources through both the concrete
-- bit adapter and the general finite-dimensional adapter.
example : ∃ q : ℝ, 0 < q ∧ ∃ C : Entrance.Budget,
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K₂) J A B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ (r : ℕ) (I : Ports) (z : Rows G₂ I (bundle r A) (bundle r B)),
      C.Holds u z.net (Fintype.card A) ε ∧
      ∀ (x : Wire A bit) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B bit → O),
        ∀ η : ℝ, 0 ≤ η → η < q → ∀ d : PostGate G₂ I, d.Within η →
          let out := z.net.noisy d.after (Entrance.density (supply r x)) (f ∘ tallyBits r B)
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε := by
  obtain ⟨q, C, hq, hs⟩ := theorem14_css K₂ CSSGates.presentation_valid
  refine ⟨q, hq, C, ?_⟩
  intro J A B u ht ε he
  obtain ⟨r, I, z, _, _, hc, hy⟩ := hs J A B u ht ε he
  exact ⟨r, I, z, hc, fun x O _ _ f => (hy x O f).2.2⟩

example : ∃ q : ℝ, 0 < q ∧ ∃ C : Entrance.Budget,
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K₂) J A B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ (r : ℕ) (I : Ports) (z : Rows G₂ I (ports bit r A) (ports bit r B)),
      C.Holds u z.net (Fintype.card A) ε := by
  obtain ⟨_, _, q, C, hq, hs⟩ := theorem14_native K₂ K₂ CSSGates.presentation_valid
    CSSGates.presentation_valid G₂ CSSGates.replaces (by decide) (by decide) CSSGates.pulses
  refine ⟨q, hq, C, ?_⟩
  intro J A B u ht ε he
  obtain ⟨r, I, z, _, _, hc, _⟩ := hs J A B u ht ε he
  exact ⟨r, I, z, hc⟩

end

end FTQCLean.AharonovBenOr.LevelReduction
