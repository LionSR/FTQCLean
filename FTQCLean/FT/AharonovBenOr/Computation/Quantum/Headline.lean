/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.Closed

/-!
# Native measured thresholds with encoded inputs or internal preparation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open PhysicalClock Entrance Target SupportedChannel

variable {W : SetUp Q}

/-- The state presented at the boundary is the ideal recursive encoding.
The physical circuit includes the noisy terminal decoder and vote. -/
theorem Definition20.theorem12_13_encoded
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) :
    ∃ (μ : ℝ) (C : Budget) (E : Polylog), 0 < μ ∧ μ ≤ 1 ∧
    ∀ (J : Type) (A B : Ports) [Nonempty B]
      (u : Net (alphabet W).clocked J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : LoadedRun W S A B,
      z.level = depth 1 (Release.volume u) (precision ε) ∧ z.Costed u C E ε ∧
      ∀ (ρ : Act Q A A), ρ.PosSemidef → ρ.trace.re = 1 →
      ∀ (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
        let M := (repeatedEncode h.code z.level A).map ρ
        let p := born f (u.ideal.map ρ)
        (∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw z.rows.net.Live Ω),
          (∀ i, law.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.rows.Fault F,
          let out := Seam.stateLaw z.rows M (f ∘ z.vote) law d
          IsProbDist out ∧ variation out p ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ μ →
          ∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
          let out := z.rows.net.noisy d.after M (f ∘ z.vote)
          IsProbDist out ∧ variation out p ≤ ε) := by
  let _ := h.sites
  obtain ⟨Y, w, hy⟩ := Seam.certified h hf hq
  refine ⟨Seam.strength Y.slots w, Y.budget, Seam.boundary W S, Seam.strength_pos _ _,
    Seam.strength_le _ _, ?_⟩
  intro J A B _ u ht ε hε
  obtain ⟨he, hc, ho⟩ := hy.schedule u ht hε
  refine ⟨Seam.output Y u ht ε, he, hc, ?_⟩
  intro ρ hp hs O _ _ f M p
  obtain ⟨ha, hb⟩ := ho ρ hp hs O f
  constructor
  · intro Ω _ law hl d
    obtain ⟨hd, hd'⟩ := ha Ω law hl d
    exact ⟨hd, variation_le hd'⟩
  intro η h₀ h₁ d hd
  obtain ⟨hp', hl⟩ := hb d.after ((hd.close h₀).mono h₁)
  exact ⟨hp', variation_le hl⟩

/-- An empty input domain leaves no ideal preparation at either end.
The protected circuit performs its own preparations. -/
theorem Definition20.theorem12_13_closed
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) :
    ∃ (μ : ℝ) (C : Budget), 0 < μ ∧ μ ≤ 1 ∧
    ∀ (J : Type) (B : Ports) [Nonempty B]
      (u : Net (alphabet W).clocked J start B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : Execution W S B,
      z.level = depth 1 (Release.volume u) (precision ε) ∧ z.Simulates u C μ ε := by
  let _ := h.sites
  obtain ⟨Y, w, hy⟩ := Seam.certified h hf hq
  refine ⟨Seam.strength Y.slots w, Y.budget, Seam.strength_pos _ _, Seam.strength_le _ _, ?_⟩
  intro J B _ u ht ε hε
  obtain ⟨he, hc, ho⟩ := hy.schedule u ht hε
  exact ⟨_, he, ho.closed hc⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
