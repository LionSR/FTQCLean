/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Book
import FTQCLean.FT.AharonovBenOr.Computation.Input.Experiments

/-!
# Repeated-input probability and local coherent thresholds at the two-spread bound
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open PhysicalClock Entrance Target

variable {W : SetUp Q}

/-- The gate set implements itself, including the two-site input control.
The level, timing, vote and rate are all independent of the word. -/
theorem Definition20.theorem12_13_spread
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q)
    (D : Control (alphabet W).clocked) (hd : D.Acts h.code W.blank) :
    ∃ (μ : ℝ) (C : Budget) (E : Polylog), 0 < μ ∧
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B]
      (u : Net (alphabet W).clocked J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : LoadedRun W S A B,
      z.level = depth 1 (volume u) (precision ε) ∧
      z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧ C.Holds u z.rows.net u.space ε ∧
      (Fintype.card (region S z.level A) : ℝ) ≤ Fintype.card A * E.cost u.events.length ε ∧
      (Fintype.card (region S z.level B) : ℝ) ≤ Fintype.card B * E.cost u.events.length ε ∧
      ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
        (∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw z.rows.net.Live Ω),
          (∀ i, law.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.rows.Fault F,
          let out := z.rows.law (repetition S z.level x) (f ∘ z.vote) law d
          IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < μ →
          ∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
          let out := z.rows.net.noisy d.after (density (repetition S z.level x)) (f ∘ z.vote)
          IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  let _ := h.sites
  obtain ⟨Y, μ, hp, _, hy⟩ := h.paired_compiler hf hq D hd
  let E := InputCompiler.copies W S 0 0
  refine ⟨μ, Y.budget 0 0, E, hp, ?_⟩
  intro J A B _ _ u ht ε hε
  have hn := canonical_numbered u
  have ht' := (canonical_timed u).mpr ht
  let z := Y.issue Nat.one_pos (canonical u) hn ht' ε
  have hs : z.Simulates u (Y.budget 0 0) E μ ε :=
    ⟨Y.issue_costed Nat.one_pos _ hn ht' hε (price_own u ε),
      (hy _ A B _ hn ht' ε hε).canonical⟩
  refine ⟨z, ?_, hs.once, hs.timed, hs.cost, hs.registers A, hs.registers B, ?_⟩
  · change depth 1 (volume (canonical u)) (precision ε) = _
    rw [canonical_volume]
  intro x O _ _ f
  obtain ⟨hr, hl⟩ := hs.output x O f
  exact ⟨fun _ _ law => hr.recorded law, fun _ => hl.physical⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
