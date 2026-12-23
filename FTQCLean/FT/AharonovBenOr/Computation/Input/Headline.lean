/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.CodeSynthesis

/-!
# Direct repeated-input thresholds for all native timed circuits
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

/-- The declared control is a fixed two-wire operation with a local
action on the encoded blank. The same schedule handles every basis input.
Copies supply the external input, without any quantum cloning step. -/
theorem Definition20.theorem12_13_repeated
    (h : Definition20 (alphabet W) W S q 1) (hf : W.letters.Finite) (hq : 2 ≤ q)
    (D : Control (alphabet W).clocked) (hd : D.Acts h.code W.blank) :
    ∃ (μ : ℝ) (C : Budget) (E : Polylog), 0 < μ ∧
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B]
      (u : Net (alphabet W).clocked J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : LoadedRun W S A B,
      z.level = depth 1 (volume u) (precision ε) ∧
      z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧ C.Holds u z.rows.net u.space ε ∧
      (Fintype.card (region S z.level A) : ℝ) ≤ Fintype.card A * E.cost u.events.length ε ∧
      (Fintype.card (region S z.level B) : ℝ) ≤ Fintype.card B * E.cost u.events.length ε ∧
      ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O)
        (η : ℝ), 0 ≤ η → η < μ →
      (∀ d : ∀ F, z.rows.Fault F,
        let out := z.rows.sampled (repetition S z.level x) (f ∘ z.vote) η d
        IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
      (∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
        let out := z.rows.net.noisy d.after (density (repetition S z.level x)) (f ∘ z.vote)
        IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  have hk : 0 < 1 := Nat.zero_lt_one
  have ha : 2 * 1 ≤ q := hq
  let Y := h.library D hf ha
  refine ⟨Y.rate, Y.budget 0 0, InputCompiler.copies W S 0 0, Y.rate_pos, ?_⟩
  intro J A B _ _ u ht ε hε
  have hs := h.encodeRun_spec D hf hk ha u ht hd hε
  exact ⟨_, h.encodeRun_level D hf hk ha u ht ε, hs.once, hs.timed, hs.cost,
    hs.registers A, hs.registers B, fun x _ _ _ f _ => hs.experiments x f Y.rate_le⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
