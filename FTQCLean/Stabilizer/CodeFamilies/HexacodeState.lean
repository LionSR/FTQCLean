/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.LinearProgramming
import FTQCLean.Stabilizer.Measurement.GraphState

/-!
# The hexacode state `[[6, 0, 4]]`

The hexacode state is the six-qubit stabilizer state of the hexacode (Calderbank, Rains, Shor,
Sloane, *Quantum error correction via codes over GF(4)*, arXiv:quant-ph/9608006; a `((6, 1, 4))`
code in Rains, *Nonbinary quantum codes*, arXiv:quant-ph/9703048, remark after Theorem 2). Up to
local Cliffords and a permutation of the qubits it is the graph state of the wheel graph: the
cycle `0 – 1 – 2 – 3 – 4 – 0` and a hub `5` joined to every other vertex. Its stabilizer has the
six generators `K_v = X_v ∏_{u ~ v} Z_u`, and every element other than the identity acts on at
least four qubits.

It is the counterexample to Gottesman L5616–5617 for `k = 0`: with `n = 6`, `k = 0` and
`d = 4` it saturates the quantum Singleton bound, `n - k = 6 = 2(d - 1)`, and it is neither an
`[[n, n - 2, 2]]` code nor the five-qubit code (see the **Book erratum** of
`QCode.mds_classification` in `FTQCLean/Quantum/Code/AME/QuantumMDSQubit.lean`).

## Main statements

* `HexacodeState.four_le_weight`: every element of the stabilizer other than the identity has
  weight at least `4`.
* `HexacodeState.isPure_codeSpace`: the code space is pure to weight `4`.
* `HexacodeState.saturates`: the code space is a one-dimensional qubit code of distance at least
  `4` and pure distance `4` with `K 4^3 = 2^6`.
-/

open Module

namespace HexacodeState

/-- The wheel graph on six vertices: the cycle `0 – 1 – 2 – 3 – 4 – 0` and the hub `5` joined to
every other vertex. -/
def wheel : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ (u = 5 ∨ v = 5 ∨ (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel wheel.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (u = 5 ∨ v = 5 ∨ (u.val + 1) % 5 = v.val ∨
    (v.val + 1) % 5 = u.val)))

/-- The stabilizer of the hexacode state: the six generators `K_v = X_v ∏_{u ~ v} Z_u` of the
graph state of `HexacodeState.wheel` (Gottesman, Section 5.3, for graph states). -/
def stab : StabCode (Fin 6) := StabCode.ofGraph wheel

/-- The hexacode stabilizer encodes no qubit. -/
theorem numLogical_stab : stab.numLogical = 0 := StabCode.numLogical_ofGraph wheel

/-- The code space of the hexacode stabilizer is one-dimensional. -/
theorem finrank_codeSpace : finrank ℂ stab.codeSpace = 1 := StabCode.finrank_codeSpace_ofGraph wheel

private theorem sum_toSymp_inl (c : Fin 6 → F2) (w : Fin 6) :
    (∑ i, c i • (Pauli.graphGen wheel i).toSymp) (Sum.inl w) = c w := by
  simp [Finset.sum_apply, GenPauli.toSymp, Pi.single_apply]

private theorem sum_toSymp_inr (c : Fin 6 → F2) (w : Fin 6) :
    (∑ i, c i • (Pauli.graphGen wheel i).toSymp) (Sum.inr w) =
      ∑ i, c i * if wheel.Adj i w then 1 else 0 := by
  simp [Finset.sum_apply, GenPauli.toSymp]

/-- The `63` nonzero combinations of the generators: each acts on at least four qubits. -/
private theorem weight_table : ∀ c : Fin 6 → F2, c ≠ 0 → 4 ≤ ∑ w : Fin 6,
    if c w ≠ 0 ∨ (∑ i, c i * if wheel.Adj i w then (1 : F2) else 0) ≠ 0 then 1 else 0 := by
  decide

/-- Every nonzero class of the hexacode stabilizer has weight at least `4`. -/
theorem four_le_weight_of_mem_hat {v : Symp (Fin 6) F2} (hv : v ∈ stab.hat) (h0 : v ≠ 0) :
    4 ≤ Symp.weight v := by
  rw [stab, (StabCode.isBasis_graphGen_ofGraph wheel).isGeneratedBy.hat_eq] at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hv
  have hc : c ≠ 0 := by
    rintro rfl
    simp at h0
  rw [Symp.weight_eq_sum]
  simp only [sum_toSymp_inl, sum_toSymp_inr]
  exact weight_table c hc

/-- **Every element of the hexacode stabilizer other than the identity acts on at least four
qubits.** -/
theorem four_le_weight {P : Pauli (Fin 6)} (hP : P ∈ stab) (h1 : P ≠ 1) : 4 ≤ P.weight :=
  four_le_weight_of_mem_hat (StabCode.toSymp_mem_hat hP) fun h =>
    h1 (stab.eq_one_of_toSymp_eq_zero hP h)

/-- **The hexacode state is pure to weight `4`**: `A_j = B_j = 0` for `0 < j < 4`. Since no
qubit is encoded, the normalizer classes are the stabilizer classes. -/
theorem isPure_codeSpace : stab.codeSpace.IsPure 4 := by
  rw [StabCode.isPure_codeSpace_iff]
  have hdual : Symp.dual stab.hat = stab.hat :=
    (StabCode.numLogical_eq_zero_iff _).1 numLogical_stab
  have hempty : ∀ j, 0 < j → j < 4 →
      {v : Symp (Fin 6) F2 | v ∈ stab.hat ∧ Symp.weight v = j} = ∅ := by
    intro j hj0 hj4
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hv hw
    have h0 : v ≠ 0 := by
      rintro rfl
      simp at hw
      omega
    have := four_le_weight_of_mem_hat hv h0
    omega
  intro j hj0 hj4
  refine ⟨?_, ?_⟩
  · rw [StabCode.weightCount, hempty j hj0 hj4, Set.ncard_empty]
  · rw [StabCode.dualWeightCount, hdual, hempty j hj0 hj4, Set.ncard_empty]

/-- **The hexacode state saturates the quantum Singleton bound** (the counterexample to
Gottesman L5616–5617 for `k = 0`): its code space is a one-dimensional (`k = 0`) code on
`n = 6` qubits with `K 4^3 = 2^6`, that is `n - k = 2(d - 1)` for `d = 4`, of distance at least
`4` and pure to weight `4`. Distance at least `4` holds for every one-dimensional code with
the book's definition of distance (`QCode.mem_detectable_of_finrank_le_one`); purity, from
`HexacodeState.four_le_weight`, is the content. It is not an `[[n, n - 2, 2]]` code
(`K = 1 ≠ 2^4`) and not the five-qubit code (`n = 6`). -/
theorem saturates :
    finrank ℂ stab.codeSpace = 1 ∧
      finrank ℂ stab.codeSpace * 2 ^ (2 * 3) = 2 ^ Fintype.card (Fin 6) ∧
      QCode.DistGE (X := fun _ : Fin 6 => F2) stab.codeSpace 4 ∧ stab.codeSpace.IsPure 4 := by
  refine ⟨finrank_codeSpace, by rw [finrank_codeSpace]; simp, ?_, isPure_codeSpace⟩
  exact QCode.distGE_iff_opWeight.2 fun E _ =>
    QCode.mem_detectable_of_finrank_le_one finrank_codeSpace.le E

end HexacodeState
