/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Correlations

/-!
# Theorem 14 in the library's noise model

`theorem14_advNoise` is Theorem 14 of Aharonov and Ben-Or for the adversarial local stochastic noise
of the rest of the library (`Threshold/Replay/SharedNoise.lean`).
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

open ComputationCode Target Entrance SupportedChannel

variable {T : Ports}

/-- A compiled circuit with the estimates of `Launch.Physical` is accurate under every adversarial
local stochastic noise with rates at most `μ`. -/
theorem ComputationCode.Launch.Physical.statDist_advNoise {G H : Alphabet T} {A B : Ports}
    {J : Type} {u : Net G J A B} {z : Seam.Panel H A B} {μ ε : ℝ} (h : Launch.Physical z u μ ε)
    (x : Wire A T) {O : Type} [Fintype O] [DecidableEq O] (f : Wire B T → O) {I : Type}
    [Fintype I] (ν : AdvNoise (z.rows.noisyCircuit (x ∘ z.source) (f ∘ z.read)) I)
    (hν : ∀ l, ν.rate l ≤ μ) : statDist ν.out (expected u x f) ≤ ε := by
  obtain ⟨d, hd⟩ := z.rows.exists_law _ _ ν
  have hh := ((h x O f).1 I (z.rows.record ν) hν d).2
  rw [hd] at hh
  rw [statDist]
  exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)).trans hh

/-- Theorem 14 of Aharonov and Ben-Or, in the noise model of the library: the output law of the
compiled circuit is within `ε` of the ideal one, in statistical distance, under every adversarial
local stochastic noise whose rates are at most the threshold `μ`. The bounds on the compiled
circuit are those of `theorem14`. -/
theorem theorem14_advNoise {Y : SetUp T} (hw : Y.Valid) :
    ∃ (μ : ℝ) (V : VotingRule T T), 0 < μ ∧ ∀ L : SetUp T, L.Valid → ∃ C : Launch.Cost,
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source L) J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
        let n := Fintype.card A
        let v := u.events.length
        ∃ z : Seam.Panel (alphabet Y) A B,
          z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧
          (z.rows.net.space : ℝ) ≤ n * C.program.space.cost v ε ∧
          (z.rows.net.ticks : ℝ) ≤ u.ticks * C.program.time.cost v ε ∧
          (z.rows.net.events.length : ℝ) ≤ v * C.program.size.cost v ε ∧
          (Fintype.card z.pins : ℝ) ≤ n * C.input.cost v ε ∧
          (Fintype.card z.outputs : ℝ) ≤ n * C.output.cost v ε ∧
          (∃ r, V.Reads r z.read) ∧
          ∀ (x : Wire A T) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B T → O)
            (I : Type) [Fintype I]
            (ν : AdvNoise (z.rows.noisyCircuit (x ∘ z.source) (f ∘ z.read)) I),
            (∀ l, ν.rate l ≤ μ) →
            statDist ν.out (expected u x f) ≤ ε := by
  obtain ⟨μ, V, hμ, h⟩ := theorem14 hw
  refine ⟨μ, V, hμ, fun L hl => ?_⟩
  obtain ⟨C, hC⟩ := h L hl
  refine ⟨C, fun J A B u ht ε hε => ?_⟩
  obtain ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hz⟩ := hC J A B u ht ε hε
  exact ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, fun x _ _ _ f _ _ => hz.statDist_advNoise x f⟩

end

end FTQCLean.AharonovBenOr.Network
