/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.SharedThreshold
import FTQCLean.FT.AharonovBenOr.Lattice.Main

/-!
# The threshold of Theorem 15 as the threshold of a protocol family

Theorem 15 of Aharonov and Ben-Or gives, for every universal gate set and every dimension at least
one, families of protocols on the lattice with a positive threshold in the sense of Gottesman,
Definition 14.10 (`Lattice.theorem15_threshold`). The simulations of a circuit are laid out on its
sites, stretched in one direction by a polylogarithmic factor.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

namespace Lattice

open Target Program Entrance ComputationCode

variable {X T : Ports} {d b : ℕ}

/-- A circuit on the lattice of dimension `d + 1`, with gates on at most `b` consecutive sites of a
line, an input and a function of its measured output. -/
structure Problem (X : Ports) (d b : ℕ) where
  /-- The gate set. -/
  alphabet : Alphabet X
  /-- The lines of the gates. -/
  lines : Lines alphabet d
  length : ∀ g, 0 < lines.len g ∧ lines.len g ≤ b
  /-- The circuit with its input. -/
  task : Task alphabet
  [inputs : Nonempty task.start]
  [outputs : Nonempty task.stop]
  /-- The sites of the circuit. -/
  sites : Set (Lattice d)
  /-- The sites of the input. -/
  first : task.start → Lattice d
  /-- The sites of the output. -/
  last : task.stop → Lattice d
  laid : LaidOut lines.shape task.circuit sites first last

attribute [instance] Problem.inputs Problem.outputs

/-- A circuit over the gate set `V` and SWAP on the sites of the circuit `C`, stretched by a factor
in the direction `0`. The input letters of `C` are encoded and its output letters are read in their
own segments. -/
structure Stretched (V : SetUp T) (C : Problem X d b) where
  /-- The factor of the stretching. -/
  factor : ℕ
  /-- The labels of the events. -/
  names : Ports
  /-- The input sites. -/
  start : Ports
  /-- The output sites. -/
  stop : Ports
  /-- The circuit. -/
  rows : Rows (latticeAlphabet V d) names start stop
  /-- The sites of the input. -/
  first : start → Lattice d
  /-- The sites of the output. -/
  last : stop → Lattice d
  /-- The physical input. -/
  load : Wire C.task.start X → Wire start T
  /-- The logical output. -/
  read : Wire stop T → Wire C.task.stop X
  timed : rows.net.Timed
  laid : LaidOut (lines V d).shape rows.net (⋃ x ∈ C.sites, tile factor x) first last
  input : DependsOn load fun i j => first j ∈ tile factor (C.first i)
  output : DependsOn read fun i j => last i ∈ tile factor (C.last j)

/-- Simulations of circuits on the lattice. The level `0` is the circuit itself. -/
abbrev simulationFamily {V : SetUp T} (z : ∀ C : Problem X d b, ℕ → Stretched V C) :
    ProtocolFamily :=
  .ofAccurate (fun C => C.task.noisy)
    (fun C k => (z C k).rows.noisyCircuit ((z C k).load C.task.word) (C.task.result ∘ (z C k).read))
    (fun _ => ⟨Rows.passive _ _⟩) fun _ _ => ⟨Rows.passive _ _⟩

/-- **Theorem 15 of Aharonov and Ben-Or, for the threshold of a protocol family** (Gottesman,
Definition 14.10), on lattices of dimension `d + 1`. The threshold is at least a positive number
`η` which depends on the gate set `V` and on `d` only. The outputs are read by a recursive vote `O`,
which is the same for all circuits with the letters `X`. The stretching of the simulation at the
level `k + 1`, whose error is at most `2 ^ (-(k + 1))`, is polylogarithmic. -/
theorem theorem15_threshold (V : SetUp T) (hV : V.Valid) (d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (X : Ports) [Nonempty X], ∃ O : VotingRule T X, ∀ b : ℕ,
      ∃ (z : ∀ C : Problem X d b, ℕ → Stretched V C) (σ : Polylog),
        (∀ C k, (∃ r, O.Reads r (z C k).read) ∧ 0 < (z C k).factor ∧
          ((z C k).factor : ℝ) ≤ σ.cost C.task.circuit.events.length ((1 / 2) ^ (k + 1))) ∧
        η ≤ (simulationFamily z).threshold := by
  obtain ⟨η, hη, h⟩ := theorem15 V hV d
  refine ⟨min η 1, lt_min hη one_pos, fun X _ => ?_⟩
  obtain ⟨O, h⟩ := h X
  refine ⟨O, fun b => ?_⟩
  obtain ⟨E, σ, hE⟩ := h b
  choose N I A' B' z p q load read hs ho hN hσ hc using fun (C : Problem X d b) (k : ℕ) =>
    hE C.alphabet C.lines C.length Unit C.task.start C.task.stop C.task.circuit C.task.timed
      C.sites C.first C.last C.laid ((1 / 2) ^ (k + 1)) (by positivity)
  let s (C : Problem X d b) (k : ℕ) : Stretched V C :=
    ⟨N C k, I C k, A' C k, B' C k, z C k, p C k, q C k, load C k, read C k, (hs C k).timed,
      (hs C k).laid, (hs C k).input, (hs C k).output⟩
  refine ⟨s, σ, fun C k => ⟨ho C k, hN C k, hσ C k⟩,
    ProtocolFamily.le_threshold (le_min hη.le zero_le_one) (min_le_right _ _)
      (ProtocolFamily.tolerates_ofAccurate E.size.pos.le (fun C => C.task.locations_pos)
        (d := E.size.degree) (fun C k => ?_) fun C k I _ ν hν => ?_)⟩
  · have hh := (hc C k).size
    have hx : ((1 : ℝ) / 2) ^ (k + 1) ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) k.succ_ne_zero
    rw [Polylog.cost, logSize, min_eq_left hx] at hh
    rwa [C.task.card_locations, Fintype.card_coe, List.toFinset_card_of_nodup (hs C k).once]
  rw [C.task.noisy_ideal]
  exact ((hs C k).statDist_advNoise C.task.word C.task.result ν
    fun l => (hν l).trans (min_le_left _ _)).trans (half_le_self (by positivity))

end Lattice

end

end FTQCLean.AharonovBenOr.Network
