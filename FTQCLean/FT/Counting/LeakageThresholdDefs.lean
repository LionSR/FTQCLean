/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricCircuitThreshold

/-!
# Definitions of the leakage model for the toric extraction circuit

The definitions that the statements of `Toric.Extraction.Leakage.failureMass_le`,
`Toric.Extraction.Leakage.failureMass_tendsto_zero` and
`Toric.Extraction.Leakage.le_mul_card_of_logical` use, kept apart from the proofs in
`FTQCLean.FT.Counting.LeakageThreshold` so that a reader can check the statements in
`comparator/FTQCComparator/LeakageThreshold/Challenge.lean` against this file and the
circuit model of `FTQCLean.FT.Counting.ToricCircuitThreshold`.

The model: a *fault mechanism* `x` has a *footprint* `fp x`, a set of hardware locations of the
toric syndrome-extraction circuit. A history `A` (a Pauli or readout label, or none, at every
location) is *explained* by a set `M` of mechanisms when every occupied location of `A` lies in
the footprint of a mechanism of `M`; the labels are arbitrary and may be chosen adversarially.
This is the Pauli-mixture model of leakage: a leaked qubit acts on the locations that touch it as
an arbitrary, adversarially chosen Pauli fault (for example after Pauli twirling); coherent
non-Pauli action is not covered. Aliferis and Terhal, *Fault-tolerant quantum computation for
local leakage faults*, quant-ph/0511065, Section 4, treat leakage in this way for concatenated
codes; Fowler, arXiv:1308.6642, Section I, notes that threshold proofs for topological codes
assume no leakage.

## Main definitions

* `Mechanism.Explains`: a set of mechanisms explains a labelled history.
* `Mechanism.estimate`: the minimum-mechanism estimate from the record, by exhaustive search.
  Its definition needs `Mechanism.exists_minimum`, which is therefore proved here.
* `Mechanism.mechanismLaw`, `Mechanism.failureMass`: the law of the mechanisms and the
  probability of a logical failure of the estimate.
* `Leakage.Mech`, `Leakage.footprint`: ordinary faults at single locations and leakage events of
  a wire in a round, whose footprint is every location touching that wire for `ℓ` rounds.
* `Leakage.degreeBound`, `Leakage.rate`: the degree bound `Δℓ` and the rates `p`, `pL`.
-/

open Finset

namespace Toric.Extraction

variable {L T : ℕ}

namespace Mechanism

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A set `M` of mechanisms *explains* the labelled history `A` when every occupied location of
`A` lies in the footprint of a mechanism of `M`. The labels themselves are arbitrary. -/
def Explains (fp : X → Finset (ChargedLocation L T)) (A : FaultAssignment L T)
    (M : Finset X) : Prop :=
  occupiedSites A ⊆ M.biUnion fp

omit [Fintype X] [DecidableEq X] in
/-- Among the explained histories with a given attainable record, one has the fewest
mechanisms. -/
theorem exists_minimum (hL : 2 ≤ L) (fp : X → Finset (ChargedLocation L T))
    {rs : List (Anc L → F2)}
    (h : ∃ (F : FaultAssignment L T) (M : Finset X), Explains fp F M ∧
      records hL (assignedRounds F) 1 = rs) :
    ∃ (B : FaultAssignment L T) (MB : Finset X), Explains fp B MB ∧
      records hL (assignedRounds B) 1 = rs ∧
      ∀ (F : FaultAssignment L T) (M : Finset X), Explains fp F M →
        records hL (assignedRounds F) 1 = rs → MB.card ≤ M.card := by
  classical
  let P (n : ℕ) := ∃ (F : FaultAssignment L T) (M : Finset X), Explains fp F M ∧
    records hL (assignedRounds F) 1 = rs ∧ M.card = n
  have hex : ∃ n, P n := by
    obtain ⟨F, M, hF, hr⟩ := h
    exact ⟨_, F, M, hF, hr, rfl⟩
  obtain ⟨B, MB, hB, hr, hc⟩ := Nat.find_spec hex
  exact ⟨B, MB, hB, hr, fun F M hF hrF => hc ▸ Nat.find_min' hex ⟨F, M, hF, hrF, rfl⟩⟩

/-- A record-only estimate that knows the footprints: an explained history with the fewest
mechanisms on attainable records, and the empty assignment on all other inputs. It is defined by
exhaustive search; no efficient algorithm is claimed. -/
noncomputable def estimate (hL : 2 ≤ L) (fp : X → Finset (ChargedLocation L T))
    (rs : List (Anc L → F2)) : FaultAssignment L T := by
  classical
  exact if h : ∃ (F : FaultAssignment L T) (M : Finset X), Explains fp F M ∧
      records hL (assignedRounds F) 1 = rs then
    (exists_minimum hL fp h).choose else emptyAssignment L T

/-- Probability of each set of mechanisms under a finite ensemble of histories. -/
noncomputable def mechanismLaw {Ω : Type*} [Fintype Ω] (M : Ω → Finset X) (w : Ω → ℝ)
    (S : Finset X) : ℝ :=
  ∑ ω with M ω = S, w ω

/-- Failure of the minimum-mechanism estimate: the final data differs from the estimate by more
than a stabilizer and a global phase. -/
noncomputable def failureMass (hL : 2 ≤ L) (fp : X → Finset (ChargedLocation L T))
    {Ω : Type*} [Fintype Ω] (A : Ω → FaultAssignment L T) (w : Ω → ℝ) : ℝ := by
  classical
  exact ∑ ω with CircuitLogicalFailure hL (A ω)
    (estimate hL fp (records hL (assignedRounds (A ω)) 1)), w ω

end Mechanism

namespace Leakage

/-- The wires on which a hardware location acts. A CNOT acts on its ancilla and on its data
partner. -/
def touched : Slot L → Finset (Wire L)
  | .prep w => {w}
  | .cnot d a => {.inl a, .inr (partner d a)}
  | .read a => {.inl a}
  | .readIdle e => {.inr e}
  | .finalIdle e => {.inr e}

/-- Mechanisms: an ordinary fault at one location, or a leakage event `(w, t)` of wire `w` in
round `t`. -/
abbrev Mech (L T : ℕ) := ChargedLocation L T ⊕ (Wire L × Fin T)

instance : DecidableEq (Mech L T) := instDecidableEqSum

/-- Footprints for leakage of lifetime `ℓ`. An ordinary fault charges its location. A leakage
event `(w, t)` charges every location that acts on `w` in the rounds `t, …, t + ℓ - 1`: the
leaked qubit may corrupt every gate, idle, preparation and readout that touches it until the
leakage-reduction unit at the end of round `t + ℓ - 1`. -/
def footprint (ℓ : ℕ) : Mech L T → Finset (ChargedLocation L T)
  | .inl i => {i}
  | .inr (w, t) => univ.filter fun i =>
      t.val ≤ i.val.1.val ∧ i.val.1.val < t.val + ℓ ∧ w ∈ touched i.val.2

/-- The degree bound `Δℓ = 7 ℓ * 115201 * (2 ℓ + 1)` of the overlap graph of leakage
footprints. -/
def degreeBound (ℓ : ℕ) : ℕ := 7 * ℓ * (115200 + 1) * (2 * ℓ + 1)

/-- Rate `p` for ordinary faults and `pL` for leakage events. -/
def rate (p pL : ℝ) : Mech L T → ℝ
  | .inl _ => p
  | .inr _ => pL

end Leakage

end Toric.Extraction
