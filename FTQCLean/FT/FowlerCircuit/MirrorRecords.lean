/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.LayeredMirror
import FTQCLean.FT.FowlerCircuit.LayeredRecords

/-!
# Detection events of the `X`-checks

For the circuit `ParallelSched.circX`, which ends with the measurement of `X` on every data qubit,
this file defines the detection events of the `X`-checks and the parities of the final readouts, and
computes which of them a Pauli error flips. The results of `LayeredRecords.lean` are applied to the
circuit of the exchanged schedule, whose measurements happen at the same steps.

## Main definitions

* `ParallelSched.measEquiv`: the measurements of the two circuits correspond to each other.
* `ParallelSched.eventRowX`, `ParallelSched.readoutRowX`: the measurement masks of a detection event
  of an `X`-check and of a parity of the final `X` readouts.

## Main results

* `ParallelSched.eventRowX_dotProduct`, `ParallelSched.readoutRowX_dotProduct`: the flips by a Pauli
  error, in terms of its `Z` part.
* `ParallelSched.eventZ_layer`: a data error triggers the detection event of a neighbouring check in
  the round `r` or in the round `r + 1`, depending on the layer in which the check sees it.
-/

open Matrix FlatCircuit Finset

namespace ParallelSched

variable {V A B : Type} {T : ℕ}
variable [Fintype V] [Fintype A] [Fintype B] [DecidableEq V] [DecidableEq A] [DecidableEq B]
variable (S : ParallelSched V A B) (O : Serialization V A B T)

/-! ### The measurements of the two circuits -/

theorem exists_measStep_swap (m : Fin (S.circX O).numMeas) :
    ∃ m' : Fin (S.swap.circ O.swap).numMeas,
      ((S.swap.circ O.swap).measStep m').val = ((S.circX O).measStep m).val := by
  have hk := ((S.circX O).measStep m).isLt
  have hk' : ((S.circX O).measStep m).val < (S.swap.circ O.swap).length :=
    hk.trans_eq (by rw [length_circX, length_circ, card_slot_swap])
  have h := S.isHadamardImage_getElem O hk hk'
  rw [getElem_measStep] at h
  rcases h' : (S.swap.circ O.swap)[((S.circX O).measStep m).val] with g | P
  · rw [h'] at h
    exact h.elim
  · obtain ⟨m', hm'⟩ := exists_measStep_eq (S.swap.circ O.swap) (k := ⟨_, hk'⟩) h'
    exact ⟨m', congrArg Fin.val hm'.1⟩

theorem exists_measStep_circX (m' : Fin (S.swap.circ O.swap).numMeas) :
    ∃ m : Fin (S.circX O).numMeas,
      ((S.swap.circ O.swap).measStep m').val = ((S.circX O).measStep m).val := by
  have hk' := ((S.swap.circ O.swap).measStep m').isLt
  have hk : ((S.swap.circ O.swap).measStep m').val < (S.circX O).length :=
    hk'.trans_eq (by rw [length_circX, length_circ, card_slot_swap])
  have h := S.isHadamardImage_getElem O hk hk'
  rw [getElem_measStep] at h
  rcases h' : (S.circX O)[((S.swap.circ O.swap).measStep m').val] with g | P
  · rw [h'] at h
    exact h.elim
  · obtain ⟨m, hm⟩ := exists_measStep_eq (S.circX O) (k := ⟨_, hk⟩) h'
    exact ⟨m, (congrArg Fin.val hm.1).symm⟩

/-- **The measurements of the two circuits**: a measurement corresponds to the one at the same
step. -/
noncomputable def measEquiv : Fin (S.circX O).numMeas ≃ Fin (S.swap.circ O.swap).numMeas :=
  Equiv.ofBijective (fun m => (S.exists_measStep_swap O m).choose) <| by
    have hs := fun m => (S.exists_measStep_swap O m).choose_spec
    constructor
    · intro m m' h
      refine measStep_injective _ (Fin.ext ?_)
      rw [← hs m, ← hs m']
      exact congrArg (fun k => ((S.swap.circ O.swap).measStep k).val) h
    · intro m'
      obtain ⟨m, hm⟩ := S.exists_measStep_circX O m'
      exact ⟨m, measStep_injective _ (Fin.ext ((hs m).trans hm.symm))⟩

theorem measStep_measEquiv (m : Fin (S.circX O).numMeas) :
    ((S.swap.circ O.swap).measStep (S.measEquiv O m)).val = ((S.circX O).measStep m).val :=
  (S.exists_measStep_swap O m).choose_spec

/-- The start of layer `κ`, as a step of the circuit with the final measurement of `X`. -/
def layerFinX (κ : ℕ) : Fin ((S.circX O).length + 1) :=
  ⟨layerStep O κ, by rw [length_circX]; exact Nat.lt_succ_of_le (layerStep_le_card O κ)⟩

/-- A parity of outcomes is flipped by an error exactly if the corresponding parity of the circuit
of the exchanged schedule is flipped by the transformed error. -/
theorem comp_measEquiv_dotProduct (w : Fin (S.swap.circ O.swap).numMeas → F2) (κ : ℕ)
    (E : Pauli (Qb V A B T)) :
    (w ∘ S.measEquiv O) ⬝ᵥ (S.circX O).pauliFlipVec (S.layerFinX O κ) E =
      w ⬝ᵥ (S.swap.circ O.swap).pauliFlipVec (S.swap.layerFin O.swap κ) (hadamard E) := by
  refine Fintype.sum_equiv (S.measEquiv O) _ _ fun m => ?_
  rw [Function.comp_apply]
  refine congrArg _ (S.pauliFlipVec_circX O ?_ (S.measStep_measEquiv O m).symm E).symm
  exact (layerStep_swap O κ).symm

/-! ### Detection events and final parities -/

/-- The mask of the parity `Σ_q z q · M_q` of the final readouts of `X`. -/
noncomputable def readoutRowX (z : V → F2) : Fin (S.circX O).numMeas → F2 :=
  S.swap.readoutRow O.swap z ∘ S.measEquiv O

/-- The mask of the detection event `t` of the `X`-check `a`: the change between the outcomes of
rounds `t - 1` and `t`, where the outcome before the first round is fixed and the outcome after the
last round is the parity of the final readouts of `X` on the check. -/
noncomputable def eventRowX (t : Fin (T + 1)) (a : A) : Fin (S.circX O).numMeas → F2 :=
  S.swap.eventRow O.swap t a ∘ S.measEquiv O

/-- The effect of a Pauli error on a parity of the final readouts of `X`: only the `Z` part counts,
and the ancillas of the `Z`-checks spread it to the data qubits. -/
theorem readoutRowX_dotProduct (z : V → F2) {κ : ℕ} (hκ : κ ≤ 5 * T) (E : Pauli (Qb V A B T)) :
    S.readoutRowX O z ⬝ᵥ (S.circX O).pauliFlipVec (S.layerFinX O κ) E =
      ∑ q, E.z (dq q) * z q +
        ∑ r : Fin T, ∑ b, E.z (zb r b) * S.swap.spread (fun _ => z) κ r.val b := by
  rw [readoutRowX, comp_measEquiv_dotProduct, S.swap.readoutRow_dotProduct O.swap z hκ]
  rfl

/-- **The flip of a detection event of an `X`-check** by a Pauli error at the start of layer
`κ`. -/
theorem eventRowX_dotProduct (t : Fin (T + 1)) (a : A) {κ : ℕ} (hκ : κ ≤ 5 * T)
    (E : Pauli (Qb V A B T)) :
    S.eventRowX O t a ⬝ᵥ (S.circX O).pauliFlipVec (S.layerFinX O κ) E =
      ∑ q, E.z (dq q) * S.swap.eventZ t.val a κ q +
      ∑ r : Fin T, ∑ b, E.z (zb r b) * S.swap.spread (S.swap.eventZ t.val a) κ r.val b +
      ∑ r : Fin T, E.z (xa r a) *
        ((if t.val = r.val ∧ κ ≤ 5 * r.val + 4 then 1 else 0) +
          if t.val = r.val + 1 ∧ κ ≤ 5 * r.val + 4 then 1 else 0) := by
  rw [eventRowX, comp_measEquiv_dotProduct, S.swap.eventRow_dotProduct O.swap t a hκ]
  rfl

omit [Fintype V] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- An `X` on a data qubit before layer `j` of round `r` triggers the detection event of a
neighbouring check in round `r` if the check acts on the qubit in layer `j` or later, and in round
`r + 1` otherwise. -/
theorem eventZ_layer (t : ℕ) (b : B) (r j : ℕ) (hj : j ≤ 4) (q : V) :
    S.eventZ t b (5 * r + j) q =
      ∑ k : Fin 4, if S.sZ b k = some q ∧ t = r + (if k.val < j then 1 else 0) then 1 else 0 := by
  have h1 : S.eventZ t b (5 * r + j) q =
      ∑ k : Fin 4, ((if 5 * r + j ≤ 5 * t + k.val ∧ S.sZ b k = some q then (1 : F2) else 0) +
        if 0 < t ∧ 5 * r + j ≤ 5 * (t - 1) + k.val ∧ S.sZ b k = some q then 1 else 0) := by
    rw [sum_add_distrib]
    unfold eventZ outZ
    congr 1
    by_cases ht : 0 < t
    · simp only [ht, ite_true, true_and]
    · simp only [ht, ite_false, false_and, sum_const_zero]
  rw [h1]
  refine sum_congr rfl fun k _ => ?_
  by_cases hq : S.sZ b k = some q
  · have hk := k.isLt
    simp only [hq, and_true, true_and]
    split_ifs <;> first | omega | rfl
  · simp [hq]

end ParallelSched
