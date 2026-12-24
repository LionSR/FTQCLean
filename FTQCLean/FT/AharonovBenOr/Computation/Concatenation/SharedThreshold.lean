/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.FaultSpan
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.SharedNoise
import FTQCLean.FT.Threshold.AccuracyFamily

/-!
# The threshold of Theorem 14 as the threshold of a protocol family

Gottesman, Definition 14.10, defines the threshold of a family of fault-tolerant protocols as the
supremum of the noise rates for which every circuit has an accurate simulation with
polylogarithmic overhead (`ProtocolFamily.threshold`). Theorem 14 of Aharonov and Ben-Or gives such
a family for every universal gate set, and its threshold is positive (`theorem14_threshold`). The
bound on the threshold depends only on the gate set of the noisy circuit, not on the gate set of
the circuits which are simulated.

The level `0` of the family is the circuit itself, and the level `k + 1` is a simulation of it with
error at most `2 ^ (-(k + 1))` (`ProtocolFamily.ofAccurate`).
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

open ComputationCode Target Entrance SupportedChannel

variable {T : Ports}

/-- A timed circuit with a basis state as input and a function of its measured output. -/
structure Task (G : Alphabet T) where
  /-- The input wires. -/
  start : Ports
  /-- The output wires. -/
  stop : Ports
  /-- The circuit. -/
  circuit : Script G start stop
  timed : circuit.Timed
  /-- The input. -/
  word : Wire start T
  /-- The possible results. -/
  Result : Type
  [finite : Fintype Result]
  [decidable : DecidableEq Result]
  /-- The result for a measured output. -/
  result : Wire stop T → Result

attribute [instance] Task.finite Task.decidable

namespace Task

variable {G H : Alphabet T}

/-- The circuit of a task as a noisy circuit. -/
def noisy (C : Task G) :
    NoisyCircuit (schedule C.circuit C.timed).net.Live C.Result :=
  (schedule C.circuit C.timed).noisyCircuit C.word C.result

theorem noisy_ideal (C : Task G) : C.noisy.ideal = expected C.circuit C.word C.result :=
  congrArg (fun K : _ →ₗ[ℂ] _ => born C.result (K (density C.word))) (schedule_ideal C.timed)

/-- The locations of a task are the gates and waits of its circuit. -/
theorem card_locations (C : Task G) :
    Fintype.card (schedule C.circuit C.timed).net.Live = C.circuit.events.length := by
  have e : Reorders (Script.place C.circuit le_rfl) (schedule C.circuit C.timed).net :=
    Net.timeline_spec _ _
  have h := congrArg (fun u => (Net.events u).length) (Script.place_forget C.circuit le_rfl)
  rw [Net.forget, Net.events_index, List.length_map] at h
  rw [Fintype.card_coe, List.toFinset_card_of_nodup (schedule_once _ C.timed),
    ← e.events.length_eq, h]

theorem locations_pos (C : Task G) :
    0 < Fintype.card (schedule C.circuit C.timed).net.Live := by
  rw [card_locations]
  obtain ⟨i, hi⟩ := C.circuit.has_event
  exact List.length_pos_of_mem hi

end Task

/-- Simulations of tasks over the gate set `G` by circuits over the gate set `H`. The level `0` is
the task itself. -/
abbrev simulationFamily {G H : Alphabet T} (z : ∀ C : Task G, ℕ → Seam.Panel H C.start C.stop) :
    ProtocolFamily :=
  .ofAccurate Task.noisy
    fun C k => (z C k).rows.noisyCircuit (C.word ∘ (z C k).source) (C.result ∘ (z C k).read)

/-- **Theorem 14 of Aharonov and Ben-Or, for the threshold of a protocol family** (Gottesman,
Definition 14.10). For every universal gate set `Y` there is a `μ > 0` such that the circuits over
any universal gate set `L` on the same letters have simulations over `Y` which form a protocol
family with threshold at least `μ`. The outputs are read by a recursive vote `V`, which depends on
`Y` only. -/
theorem theorem14_threshold {Y : SetUp T} (hw : Y.Valid) :
    ∃ (μ : ℝ) (V : VotingRule T T), 0 < μ ∧ ∀ L : SetUp T, L.Valid →
      ∃ z : ∀ C : Task (Target.source L), ℕ → Seam.Panel (alphabet Y) C.start C.stop,
        (∀ C k, ∃ r, V.Reads r (z C k).read) ∧ μ ≤ (simulationFamily z).threshold := by
  obtain ⟨μ, V, hμ, h⟩ := theorem14_advNoise hw
  refine ⟨min μ 1, V, lt_min hμ one_pos, fun L hl => ?_⟩
  obtain ⟨E, hE⟩ := h L hl
  choose z hz using fun (C : Task (Target.source L)) (k : ℕ) =>
    hE Unit C.start C.stop C.circuit C.timed ((1 / 2) ^ (k + 1)) (by positivity)
  refine ⟨z, fun C k => (hz C k).2.2.2.2.2.2.2.1,
    ProtocolFamily.le_threshold (le_min hμ.le zero_le_one) (min_le_right _ _)
      (ProtocolFamily.tolerates_ofAccurate E.program.size.pos.le Task.locations_pos
        (d := E.program.size.degree) (fun C k => ?_) fun C k I _ ν hν => ?_)⟩
  · obtain ⟨hn, -, -, -, hs, -⟩ := hz C k
    have hx : ((1 : ℝ) / 2) ^ (k + 1) ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) k.succ_ne_zero
    rw [Polylog.cost, logSize, min_eq_left hx] at hs
    rwa [C.card_locations, Fintype.card_coe, List.toFinset_card_of_nodup hn]
  obtain ⟨-, -, -, -, -, -, -, -, ha⟩ := hz C k
  rw [C.noisy_ideal]
  exact ha C.word C.Result C.result I ν fun l => (hν l).trans (min_le_left _ _)

end

end FTQCLean.AharonovBenOr.Network
