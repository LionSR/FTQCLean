/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Correlations
import FTQCLean.FT.Threshold.NoisyCircuit

/-!
# Theorem 14 in the library's noise model

The rest of the library states threshold theorems for a `NoisyCircuit` under `AdvNoise`:
adversarial local stochastic noise with a hidden variable (Gottesman, Definition 14.1). A compiled
circuit of Aharonov and Ben-Or is such a noisy circuit (`Seam.Panel.noisyCircuit`), and
`theorem14_advNoise` is their Theorem 14 for this noise.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

open ComputationCode Target Entrance SupportedChannel

variable {T : Ports} {J I O : Type} {H G : Alphabet T} {A B : Ports}

variable [Nonempty T] [Fintype O] [DecidableEq O]

/-- A compiled circuit on a classical input, with a function `f` of its output, as a noisy
circuit. Its locations are the gates and waits. The noise of a fault path is one arbitrary joint
channel on the struck wires and an environment in every time step. The environment is blank at the
start and persists between the time steps. -/
def ComputationCode.Seam.Panel.noisyCircuit (z : Seam.Panel H A B) (x : Wire A T)
    (f : Wire B T → O) :
    NoisyCircuit z.rows.net.Live O where
  Real F := z.rows.Strategy F
  out {F} d := born (f ∘ z.read) (d.channel.map (density (x ∘ z.source)))
  ideal := born (f ∘ z.read) (z.rows.net.ideal.map (density (x ∘ z.source)))
  isProbDist_out d := Rows.Strategy.output_dist _ _ d
  isProbDist_ideal := expected_dist z.rows.net _ _
  out_empty d := by rw [quiet_channel z.rows d.channel_tp d.channel_mem]

variable [Fintype I]

/-- The law of the fault path and the hidden variable. -/
def ComputationCode.Seam.Panel.record (z : Seam.Panel H A B) {x : Wire A T} {f : Wire B T → O}
    (ν : AdvNoise (z.noisyCircuit x f) I) : FaultRecordLaw z.rows.net.Live I where
  joint F i := if ν.path i = F then ν.w i else 0
  rates := ν.rate
  joint_nonneg F i := by
    split
    · exact ν.w_nonneg i
    · exact le_rfl
  stochastic := by
    convert ν.isLocalStochastic_pathWeight using 2 with F
    exact (sum_filter _ _).symm

/-- Noise with a hidden variable is one of the laws in `Launch.Physical`. -/
theorem ComputationCode.Seam.Panel.exists_law (z : Seam.Panel H A B) (x : Wire A T)
    (f : Wire B T → O)
    (ν : AdvNoise (z.noisyCircuit x f) I) :
    ∃ d : ∀ F, I → z.rows.Strategy F,
      z.rows.law (x ∘ z.source) (f ∘ z.read) (z.record ν) d = ν.out := by
  let d (F) (i : I) : z.rows.Strategy F :=
    if h : ν.path i = F then h ▸ ν.real i else z.rows.passive _
  refine ⟨d, funext fun o => ?_⟩
  rw [Rows.law, PhysicalClock.mix, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (ν.path i)]
  · have h : d (ν.path i) i = ν.real i := dite_eq_left rfl
    simp only [record, ite_true, h]
    rfl
  · intro F _ hF
    simp only [record, ite_eq_right hF.symm, zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- Theorem 14 of Aharonov and Ben-Or, in the noise model of the library: the output law of the
compiled circuit is within `ε` of the ideal one, in statistical distance, under every adversarial
local stochastic noise whose rates are at most the threshold `μ`. The bounds on the compiled
circuit are those of `theorem14`. -/
theorem theorem14_advNoise {Y : SetUp T} (hw : Y.Valid) :
    ∃ (μ : ℝ) (V : Transit.VotingRule T), 0 < μ ∧ ∀ L : SetUp T, L.Valid → ∃ C : Launch.Cost,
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
          (∃ r, V.Reads r z) ∧
          ∀ (x : Wire A T) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B T → O)
            (I : Type) [Fintype I] (ν : AdvNoise (z.noisyCircuit x f) I), (∀ l, ν.rate l ≤ μ) →
            statDist ν.out (expected u x f) ≤ ε := by
  obtain ⟨μ, V, hμ, h⟩ := theorem14 hw
  refine ⟨μ, V, hμ, fun L hl => ?_⟩
  obtain ⟨C, hC⟩ := h L hl
  refine ⟨C, fun J A B u ht ε hε => ?_⟩
  obtain ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hz⟩ := hC J A B u ht ε hε
  refine ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, fun x O _ _ f I _ ν hν => ?_⟩
  obtain ⟨d, hd⟩ := z.exists_law x f ν
  have hh := ((hz x O f).1 I (z.record ν) hν d).2
  rw [hd] at hh
  rw [statDist]
  exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)).trans hh

end

end FTQCLean.AharonovBenOr.LevelReduction
