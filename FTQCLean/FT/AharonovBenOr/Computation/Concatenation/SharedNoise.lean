/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Threshold
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.SharedNoise

/-!
# Theorem 14 in the library's noise model

`theorem14_advNoise` is Theorem 14 of Aharonov and Ben-Or for the adversarial local stochastic noise
of the rest of the library (`Threshold/Replay/SharedNoise.lean`). `theorem14_decaying` is the
theorem for exponentially decaying correlations: the distribution of the fault paths is arbitrary,
except that a path has probability at most `c` times its probability under independent faults. The
threshold is the same for every `c`. The remarks on the proof are in
`docs/paper-gaps/abo08_correlated_noise.tex`.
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
    (hν : ∀ l, ν.rate l ≤ μ) : totalVariationDistance ν.out (expected u x f) ≤ ε := by
  obtain ⟨d, hd⟩ := z.rows.exists_law _ _ ν
  have hh := ((h x O f).1 I (z.rows.record ν) hν d).2
  rw [hd] at hh
  rw [totalVariationDistance_eq_half_mul]
  exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)).trans hh

/-- A compiled circuit with the estimates of `Launch.Physical` is accurate under exponentially
decaying correlations, with an error larger by the factor `2 * c + 1`. -/
theorem ComputationCode.Launch.Physical.statDist_correlatedNoise {G H : Alphabet T} {A B : Ports}
    {J : Type} {u : Net G J A B} {z : Seam.Panel H A B} {μ ε : ℝ} (h : Launch.Physical z u μ ε)
    (x : Wire A T) {O : Type} [Fintype O] [DecidableEq O] (f : Wire B T → O) {I : Type}
    [Fintype I] {c : ℝ} {p : z.rows.net.Live → ℝ}
    (ν : CorrelatedNoise (z.rows.noisyCircuit (x ∘ z.source) (f ∘ z.read)) I c p)
    (hp₀ : ∀ l, 0 ≤ p l) (hp₁ : ∀ l, p l ≤ 1) (hp : ∀ l, p l ≤ μ) :
    totalVariationDistance ν.out (expected u x f) ≤ (2 * c + 1) * ε :=
  ν.statDist_out_le hp₀ hp₁ ⟨z.rows.passive _⟩ (expected_dist u x f)
    fun ν' hν => h.statDist_advNoise x f ν' (by rwa [hν])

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
            totalVariationDistance ν.out (expected u x f) ≤ ε := by
  obtain ⟨μ, V, hμ, h⟩ := theorem14 hw
  refine ⟨μ, V, hμ, fun L hl => ?_⟩
  obtain ⟨C, hC⟩ := h L hl
  refine ⟨C, fun J A B u ht ε hε => ?_⟩
  obtain ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hz⟩ := hC J A B u ht ε hε
  exact ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, fun x _ _ _ f _ _ => hz.statDist_advNoise x f⟩

/-- Theorem 14 of Aharonov and Ben-Or for exponentially decaying correlations: under independent
faults a path with `k` faults among `v` locations has probability `η ^ k * (1 - η) ^ (v - k)`
(`faultWeight_eq_pow`), and here at most `c` times that. The threshold `μ` is the one of
`theorem14`, for every constant `c`. The constant enters the overhead only through the tolerance
`ε / (2 * c + 1)`. -/
theorem theorem14_decaying {Y : SetUp T} (hw : Y.Valid) :
    ∃ (μ : ℝ) (V : VotingRule T T), 0 < μ ∧ ∀ L : SetUp T, L.Valid → ∃ C : Launch.Cost,
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source L) J A B), u.Timed →
      ∀ ε c : ℝ, 0 < ε → 0 ≤ c →
        let n := Fintype.card A
        let v := u.events.length
        let δ := ε / (2 * c + 1)
        ∃ z : Seam.Panel (alphabet Y) A B,
          z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧
          (z.rows.net.space : ℝ) ≤ n * C.program.space.cost v δ ∧
          (z.rows.net.ticks : ℝ) ≤ u.ticks * C.program.time.cost v δ ∧
          (z.rows.net.events.length : ℝ) ≤ v * C.program.size.cost v δ ∧
          (Fintype.card z.pins : ℝ) ≤ n * C.input.cost v δ ∧
          (Fintype.card z.outputs : ℝ) ≤ n * C.output.cost v δ ∧
          (∃ r, V.Reads r z.read) ∧
          ∀ (x : Wire A T) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B T → O)
            (I : Type) [Fintype I] (p : z.rows.net.Live → ℝ)
            (ν : CorrelatedNoise (z.rows.noisyCircuit (x ∘ z.source) (f ∘ z.read)) I c p),
            (∀ l, 0 ≤ p l) → (∀ l, p l ≤ 1) → (∀ l, p l ≤ μ) →
            totalVariationDistance ν.out (expected u x f) ≤ ε := by
  obtain ⟨μ, V, hμ, h⟩ := theorem14 hw
  refine ⟨μ, V, hμ, fun L hl => ?_⟩
  obtain ⟨C, hC⟩ := h L hl
  refine ⟨C, fun J A B u ht ε c hε hc => ?_⟩
  have hc' : 0 < 2 * c + 1 := by positivity
  obtain ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hz⟩ := hC J A B u ht _ (div_pos hε hc')
  refine ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, fun x O _ _ f I _ p ν hp₀ hp₁ hp => ?_⟩
  have hh := hz.statDist_correlatedNoise x f ν hp₀ hp₁ hp
  rwa [mul_div_cancel₀ _ hc'.ne'] at hh

end

end FTQCLean.AharonovBenOr.Network
