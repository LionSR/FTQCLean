/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Universal

/-!
# Universal measured outputs when the circuit prepares its own input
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

/-- No external encoding and no input control equation. -/
theorem Definition20.theorem14_closed
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ b : ℕ, ∃ (C : Budget) (E : Polylog),
    ∀ (K : Alphabet Q), K.Bounded b →
    ∀ (J : Type) (B : Ports) [Nonempty B]
      (u : Net K J start B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : Execution W S B,
      z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧ C.Holds u z.rows.net u.space ε ∧
      (Fintype.card (region S z.level B) : ℝ) ≤ Fintype.card B * E.cost u.events.length ε ∧
      ∀ (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
        (∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw z.rows.net.Live Ω),
          (∀ i, law.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.rows.Fault F,
          let out := z.rows.law z.blank (f ∘ z.vote) law d
          IsProbDist out ∧ variation out (u.expected f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ μ →
          ∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
          let out := z.rows.net.noisy d.after (density z.blank) (f ∘ z.vote)
          IsProbDist out ∧ variation out (u.expected f) ≤ ε) := by
  obtain ⟨μ, hp, all⟩ := h.theorem14_channel hf hq
  refine ⟨μ, hp, fun b => ?_⟩
  obtain ⟨C, E, ha⟩ := all b
  refine ⟨C, E, ?_⟩
  intro K hK J B _ u ht ε hε
  obtain ⟨z, hc, ho, _⟩ := ha K hK J start B u ht ε hε
  refine ⟨Seam.close z, hc.once, hc.timed, hc.cost, hc.registers B, ?_⟩
  intro O _ _ f
  have he := ho 1 Matrix.PosSemidef.one (by rw [closed_identity, Complex.one_re]) O f
  let x : Wire (region S z.level start) Q := fun _ => W.blank
  dsimp only at he
  rw [repeated_closed, ← empty_density x] at he
  constructor
  · intro Ω _ p hq d
    obtain ⟨hd, hd'⟩ := he.1 Ω p hq d
    exact ⟨hd, variation_le hd'⟩
  intro η h₀ h₁ d hd
  obtain ⟨hp', hl⟩ := he.2 d.after ((hd.close h₀).mono h₁)
  exact ⟨hp', variation_le hl⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
