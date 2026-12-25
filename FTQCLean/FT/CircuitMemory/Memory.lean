/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Degree

/-!
# The circuit-level `Z`-memory of a fixed schedule

The memory experiment repeats the same schedule `S` in each of its `T + 1` rounds, so its circuit
is the time-varying extraction circuit of the constant schedule `TSched.ofSched S T`
(`FT/CircuitTV/Extraction.lean`), with the fault model of `FT/CircuitTV/Memory.lean`: an arbitrary
single-qubit Pauli on every data qubit at the start of every round, an arbitrary two-qubit Pauli
after every `CNOT` slot, an arbitrary Pauli on every fresh ancilla, and a readout flip of every
`Z`-ancilla measurement and every final data readout.

The detectors `detectors S T zL` are the first `Z`-check outcome of every check, the change of
every `Z`-check outcome between consecutive rounds, and the comparison of the last outcome with
the parity of the final data readouts on the check; the observable is the parity of the final
data readouts on the logical vector `zL` (Fowler–Mariantoni–Martinis–Cleland `1208.0928`,
Section IV; Gidney `2103.02202`, the `memory_z` detector layout). The `X`-check ancillas are
measured but their outcomes are not used by the `Z`-memory detectors.

This file states the facts about time-varying circuits for a fixed schedule.

## Main results

* `CSSExtraction.detCond_detRow`: every detector is deterministic, the first one of a check
  provided the check is a `Z`-stabilizer of the input.
* `CSSExtraction.detectors_isStateDeterministic`: the detectors and the observable are
  deterministic on `stateCode A`.
* `CSSExtraction.degree_memDem_le`: the degree of `memDem S T zL` is at most
  `memDelta S.W cX cZ`.
-/

open Matrix FlatCircuit TVExtraction

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

/-- The flat circuit of the `(T + 1)`-round `Z`-basis memory experiment. -/
noncomputable abbrev circ (S : Sched V) (T : ℕ) : FlatCircuit (Qb V S T) :=
  circT (.ofSched S T)

/-- Every instruction of the circuit is a `Z`-instruction. -/
theorem isZInstr_circ : ∀ instr ∈ circ S T, instr.IsZInstr :=
  isZInstr_circT (S := .ofSched S T)

/-- **The circuit-level fault model** of the `Z`-memory experiment. -/
noncomputable abbrev faultModel (S : Sched V) (T : ℕ) : FaultModel (circ S T) :=
  faultModelT (.ofSched S T)

/-- The detectors and the logical observable of the `Z`-memory experiment. -/
noncomputable abbrev detectors (S : Sched V) (T : ℕ) (zL : V → F2) :
    DetectorData (circ S T) (Fin (T + 2) × Fin S.nZ) Unit :=
  detectorsT (.ofSched S T) ∅ (obsRow zL)

/-- **The detector error model of the circuit-level `Z`-memory.** -/
noncomputable abbrev memDem (S : Sched V) (T : ℕ) (zL : V → F2) :
    DistProblem (Fin (T + 2) × Fin S.nZ) Unit (Mech V S.nX S.nZ S.W T) :=
  memDemT (.ofSched S T) ∅ (obsRow zL)

/-! ### Determinism -/

/-- **Every measurement of the memory circuit is Hermitian.** -/
theorem measHermitian_circ : MeasHermitian (circ S T) :=
  measHermitian_circT

/-- Every detector of a fixed schedule with orthogonal checks is deterministic; the first detector
of a check needs the check to lie in `A^⊥`. -/
theorem detCond_detRow (A : LinearCode F2 V) (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0)
    (d : Fin (T + 2) × Fin S.nZ) (h0 : d.1 = 0 → S.hZ d.2 ∈ A.dual) :
    DetCond A (detRow d : Fin (circ S T).numMeas → F2) := by
  obtain ⟨⟨t, ht⟩, b⟩ := d
  rcases t with _ | t
  · exact detCond_detRow_zero (S := .ofSched S T) A b (h0 rfl) fun a => horth a b
  · by_cases h : t + 1 ≤ T
    · exact detCond_detRow_eq (S := .ofSched S T) A t h b rfl fun a => horth a b
    · obtain rfl : t = T := by omega
      exact detCond_detRow_last (S := .ofSched S t) A b

/-- **The detectors and the observable of the circuit-level `Z`-memory are deterministic** on the
input state `stateCode A`, provided the `Z`-checks and `zL` lie in `A^⊥` and commute with every
`X`-check. -/
theorem detectors_isStateDeterministic (A : LinearCode F2 V) (zL : V → F2)
    (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) (hZA : ∀ b, S.hZ b ∈ A.dual)
    (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) (hzLA : zL ∈ A.dual) :
    (detectors S T zL).IsStateDeterministic (stateCode A) :=
  detectorsTM_isStateDeterministic A _ _ (fun d _ => detCond_detRow A horth d fun _ => hZA _)
    fun _ => TVExtraction.detCond_obsRow (S := .ofSched S T) A zL hzLA fun _ => hzL

/-- Every detector of the memory is a commuting check. -/
theorem isCommutingCheck_det (zL : V → F2) (d : Fin (T + 2) × Fin S.nZ) :
    IsCommutingCheck (circ S T) ((detectors S T zL).det.row d) :=
  isCommutingCheck_of_zSupp (S := .ofSched S T) (zSupp_detRowE (S := .ofSched S T) ∅ d)

/-- The observable of the memory is a commuting check. -/
theorem isCommutingCheck_obs (zL : V → F2) (o : Unit) :
    IsCommutingCheck (circ S T) ((detectors S T zL).obs.row o) :=
  isCommutingCheck_of_zSupp (S := .ofSched S T) (zSupp_obsRow zL)

/-! ### Degree -/

/-- **The degree of the circuit-level `Z`-memory detector error model** is at most
`memDelta W cX cZ`, uniformly in the number of rounds and the size of the code. -/
theorem degree_memDem_le (zL : V → F2) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.nX × Fin S.W => S.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.nZ × Fin S.W => S.sZ p.1 p.2 = some q).card ≤ cZ)
    (μ : Mech V S.nX S.nZ S.W T) :
    ((memDem S T zL).adjGraph.neighborFinset μ).card ≤ memDelta S.W cX cZ :=
  degree_memDemTM_le (S := .ofSched S T) (isSub_ofSched S T) ∅ (fun d _ => constAt_ofSched S T d) _
    hX hZ μ

end CSSExtraction
