/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.LayeredCircuit
import FTQCLean.Circuit.Dem
import FTQCLean.FT.Transversal
import FTQCLean.Pauli.Tensor

/-!
# Exchanging the two types of checks of a syndrome extraction circuit

`LayeredCircuit.lean` describes circuits that end with the measurement of `Z` on every data qubit.
The experiment that protects the logical `X` operator uses the same rounds and ends with the
measurement of `X` on every data qubit. A Hadamard gate on every qubit exchanges `X` and `Z` and
reverses every `CNOT` gate. It turns this circuit into the circuit of the schedule in which the
`X`-checks and the `Z`-checks have changed places, which ends with measurements of `Z`. So all
results on the layered circuits hold for both experiments.

This file proves the correspondence: the instructions of the two circuits are related by the
Hadamard gates one by one, and an error flips an outcome in one circuit exactly if the transformed
error flips the outcome of the same instruction in the other circuit.

## Main definitions

* `ParallelSched.swap S`: the schedule with the two types of checks exchanged.
* `ParallelSched.Serialization.swap O`: the same order of the instructions.
* `ParallelSched.circX S O`: the rounds of `S.circ O`, followed by the measurement of `X` on every
  data qubit.
* `ParallelSched.hadamard`: the action of the Hadamard gates on Pauli operators, together with the
  exchange of the two families of ancillas.

## Main results

* `ParallelSched.isHadamardImage_slotInstr`: the instructions correspond to each other.
* `ParallelSched.pauliFlipVec_circX`: **an error flips the same outcomes in both circuits**.
-/

open Matrix FlatCircuit

namespace ParallelSched

variable {V A B : Type} {T : ℕ}

/-- The schedule with the roles of the `X`-checks and the `Z`-checks exchanged. -/
def swap (S : ParallelSched V A B) : ParallelSched V B A where
  sX := S.sZ
  sZ := S.sX
  eq_of_sX := S.eq_of_sZ
  eq_of_sZ := S.eq_of_sX
  sX_ne_sZ h h' := S.sX_ne_sZ h' h

/-- The instructions of the exchanged schedule. -/
def slotSwap : Slot V A B T ≃ Slot V B A T where
  toFun
    | Sum.inl (r, Sum.inl a) => Sum.inl (r, Sum.inr (Sum.inl a))
    | Sum.inl (r, Sum.inr (Sum.inl b)) => Sum.inl (r, Sum.inl b)
    | Sum.inl (r, Sum.inr (Sum.inr (Sum.inl a))) => Sum.inl (r, Sum.inr (Sum.inr (Sum.inr a)))
    | Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b))) => Sum.inl (r, Sum.inr (Sum.inr (Sum.inl b)))
    | Sum.inr q => Sum.inr q
  invFun
    | Sum.inl (r, Sum.inl a) => Sum.inl (r, Sum.inr (Sum.inl a))
    | Sum.inl (r, Sum.inr (Sum.inl b)) => Sum.inl (r, Sum.inl b)
    | Sum.inl (r, Sum.inr (Sum.inr (Sum.inl a))) => Sum.inl (r, Sum.inr (Sum.inr (Sum.inr a)))
    | Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b))) => Sum.inl (r, Sum.inr (Sum.inr (Sum.inl b)))
    | Sum.inr q => Sum.inr q
  left_inv := by rintro (⟨r, _ | _ | _ | _⟩ | q) <;> rfl
  right_inv := by rintro (⟨r, _ | _ | _ | _⟩ | q) <;> rfl

theorem time_slotSwap (σ : Slot V A B T) : time (slotSwap σ) = time σ := by
  rcases σ with ⟨r, _ | _ | _ | _⟩ | q <;> rfl

/-- The qubits of the exchanged schedule. -/
def qubitSwap : Qb V A B T ≃ Qb V B A T := Equiv.sumCongr (Equiv.refl V) (Equiv.sumComm _ _)

section Fintype

variable [Fintype V] [Fintype A] [Fintype B]

theorem card_slot_swap : Fintype.card (Slot V A B T) = Fintype.card (Slot V B A T) :=
  Fintype.card_congr slotSwap

/-- The same order of the instructions for the exchanged schedule. -/
def Serialization.swap (O : Serialization V A B T) : Serialization V B A T where
  pos := (slotSwap.symm.trans O.pos).trans (finCongr card_slot_swap)
  pos_lt σ σ' h := by
    have h2 : ∀ σ : Slot V B A T, time (slotSwap.symm σ : Slot V A B T) = time σ := fun σ => by
      rw [← time_slotSwap (slotSwap.symm σ), Equiv.apply_symm_apply]
    exact O.pos_lt (slotSwap.symm σ) (slotSwap.symm σ') (by rwa [h2, h2])

theorem Serialization.code_swap (O : Serialization V A B T) (σ : Slot V A B T) :
    O.swap.code (slotSwap σ) = O.code σ := by
  simp [Serialization.swap, Serialization.code]

theorem layerStep_swap (O : Serialization V A B T) (κ : ℕ) :
    layerStep O.swap κ = layerStep O κ := by
  refine (Finset.card_bij (fun σ _ => slotSwap σ) (fun σ h => ?_)
    (fun σ _ σ' _ h => slotSwap.injective h) fun σ h => ⟨slotSwap.symm σ, ?_, by simp⟩).symm
  · simpa [time_slotSwap] using h
  · have h1 := time_slotSwap (slotSwap.symm σ)
    rw [Equiv.apply_symm_apply] at h1
    simpa [← h1] using h

/-- **The Hadamard gates on all qubits**, acting on Pauli operators by conjugation, followed by the
exchange of the two families of ancillas. -/
def hadamard : Pauli (Qb V A B T) ≃* Pauli (Qb V B A T) :=
  (MulEquiv.mk' (⟨Pauli.transversalHFun, Pauli.transversalHFun, Pauli.transversalHFun_invol,
    Pauli.transversalHFun_invol⟩ : Pauli (Qb V A B T) ≃ Pauli (Qb V A B T))
    Pauli.transversalHFun_mul).trans (GenPauli.reindex qubitSwap)

theorem hadamard_x (P : Pauli (Qb V A B T)) : (hadamard P).x = P.z ∘ qubitSwap.symm := rfl

theorem hadamard_z (P : Pauli (Qb V A B T)) : (hadamard P).z = P.x ∘ qubitSwap.symm := rfl

theorem form_hadamard (P Q : Pauli (Qb V A B T)) :
    Symp.form (hadamard P).toSymp (hadamard Q).toSymp = Symp.form P.toSymp Q.toSymp := by
  change Symp.form (GenPauli.reindex qubitSwap (Pauli.transversalHFun P)).toSymp
    (GenPauli.reindex qubitSwap (Pauli.transversalHFun Q)).toSymp = _
  rw [GenPauli.toSymp_reindex, GenPauli.toSymp_reindex, Symp.form_reindex, Symp.form_comm]
  simp only [Symp.form_apply, Pauli.transversalHFun, GenPauli.toSymp, Symp.x_mk, Symp.z_mk]
  rw [dotProduct_comm Q.z, dotProduct_comm Q.x]

variable [DecidableEq V] [DecidableEq A] [DecidableEq B]

/-- The Hadamard gates exchange the operators `X` and `Z` of a qubit. -/
theorem hadamard_single (q : Qb V A B T) (b : Bool) :
    hadamard (if b then Pauli.Z q else Pauli.X q) =
      if b then Pauli.X (qubitSwap q) else Pauli.Z (qubitSwap q) := by
  have hs : (Pi.single q 1 : Qb V A B T → F2) ∘ qubitSwap.symm = Pi.single (qubitSwap q) 1 := by
    funext j
    obtain ⟨j, rfl⟩ := qubitSwap.surjective j
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.single_apply,
      EmbeddingLike.apply_eq_iff_eq]
  cases b
  · ext1
    · rfl
    · exact hs
    · change 0 + F2.toPhase (Pi.single q 1 ⬝ᵥ 0) = 0
      rw [dotProduct_zero, map_zero, add_zero]
  · ext1
    · exact hs
    · rfl
    · change 0 + F2.toPhase (0 ⬝ᵥ Pi.single q 1) = 0
      rw [zero_dotProduct, map_zero, add_zero]

/-- The Hadamard gates reverse a `CNOT` gate. -/
theorem cnotFun_hadamard {c t : Qb V A B T} (h : c ≠ t) (P : Pauli (Qb V A B T)) :
    Pauli.cnotFun (qubitSwap t) (qubitSwap c) (hadamard P) = hadamard (Pauli.cnotFun c t P) := by
  have hu : ∀ {ι : Type} [DecidableEq ι] (f : ι → F2) (i : ι) (a : F2),
      Function.update f i (f i + a) = f + Pi.single i a := by
    intro ι _ f i a
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hph : (Pauli.cnotFun c t P).x ⬝ᵥ (Pauli.cnotFun c t P).z = P.x ⬝ᵥ P.z := by
    simp only [Pauli.cnotFun, hu, dotProduct_add, dotProduct_single, add_dotProduct,
      single_dotProduct, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
    rw [add_assoc, mul_comm (P.x c), CharTwo.add_self_eq_zero, add_zero]
  ext1
  · funext j
    obtain ⟨j, rfl⟩ := qubitSwap.surjective j
    simp only [Pauli.cnotFun, hadamard_x, Function.update_apply, Function.comp_apply,
      Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
  · funext j
    obtain ⟨j, rfl⟩ := qubitSwap.surjective j
    simp only [Pauli.cnotFun, hadamard_z, Function.update_apply, Function.comp_apply,
      Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
  · change P.phase + F2.toPhase (P.x ⬝ᵥ P.z) = P.phase + F2.toPhase _
    rw [hph]

/-- The instruction `I'` is the image of `I` under the Hadamard gates: gates act in the
corresponding way on corresponding Pauli operators, and corresponding operators are measured. -/
def IsHadamardImage : CircuitInstr (Qb V A B T) → CircuitInstr (Qb V B A T) → Prop
  | .gate g, .gate g' => ∀ P, g'.toPauliAut (hadamard P) = hadamard (g.toPauliAut P)
  | .mpp P, .mpp P' => P' = hadamard P
  | _, _ => False

variable (S : ParallelSched V A B)

/-- The instructions of the experiment for the logical `X` operator: those of the rounds of `S`, and
the measurement of `X` on every data qubit. -/
def slotInstrX : Slot V A B T → CircuitInstr (Qb V A B T)
  | Sum.inl σ => S.slotInstr (Sum.inl σ)
  | Sum.inr q => .mpp (Pauli.X (dq q))

variable (O : Serialization V A B T)

/-- The circuit of `T` rounds of parallel syndrome extraction, followed by the measurement of `X` on
every data qubit. -/
def circX : FlatCircuit (Qb V A B T) :=
  List.ofFn fun i : Fin (Fintype.card (Slot V A B T)) => S.slotInstrX (O.pos.symm i)

@[simp] theorem length_circX : (S.circX O).length = Fintype.card (Slot V A B T) := by
  simp only [circX, List.length_ofFn]

/-- **The Hadamard gates turn the circuit with the final measurement of `X` into the circuit of the
exchanged schedule**, instruction by instruction. -/
theorem isHadamardImage_slotInstr (σ : Slot V A B T) :
    IsHadamardImage (S.slotInstrX σ) (S.swap.slotInstr (slotSwap σ)) := by
  have hone : IsHadamardImage (V := V) (A := A) (B := B) (T := T) (.gate (.pauli 1))
      (.gate (.pauli 1)) := by
    intro P
    change 1 * hadamard P * 1⁻¹ = hadamard (1 * P * 1⁻¹)
    simp
  rcases σ with ⟨r, ⟨a, k⟩ | ⟨b, k⟩ | a | b⟩ | q
  · change IsHadamardImage (S.slotInstr (xSlot r a k)) (S.swap.slotInstr (zSlot r a k))
    rcases h : S.sX a k with _ | q
    · simpa only [slotInstr, swap, h] using hone
    · simp only [slotInstr, swap, h]
      exact fun P => cnotFun_hadamard (c := xa r a) (t := dq q) Sum.inr_ne_inl P
  · change IsHadamardImage (S.slotInstr (zSlot r b k)) (S.swap.slotInstr (xSlot r b k))
    rcases h : S.sZ b k with _ | q
    · simpa only [slotInstr, swap, h] using hone
    · simp only [slotInstr, swap, h]
      exact fun P => cnotFun_hadamard (c := dq q) (t := zb r b) Sum.inl_ne_inr P
  · exact (hadamard_single (xa r a) false).symm
  · exact (hadamard_single (zb r b) true).symm
  · exact (hadamard_single (dq q) false).symm

/-- The instructions of the two circuits at the same step correspond to each other. -/
theorem isHadamardImage_getElem {k : ℕ} (hk : k < (S.circX O).length)
    (hk' : k < (S.swap.circ O.swap).length) :
    IsHadamardImage (S.circX O)[k] (S.swap.circ O.swap)[k] := by
  have h := S.isHadamardImage_slotInstr (O.pos.symm ⟨k, by simpa using hk⟩)
  simp only [circX, circ, List.getElem_ofFn]
  exact h

/-- Errors propagate in the corresponding way through the two circuits. -/
theorem cliffordBetween_circX {s t : ℕ} (hs : s ≤ Fintype.card (Slot V A B T))
    (ht : t ≤ Fintype.card (Slot V A B T)) (P : Pauli (Qb V A B T)) :
    (S.swap.circ O.swap).cliffordBetween s t (hadamard P) =
      hadamard ((S.circX O).cliffordBetween s t P) := by
  have key : ∀ t ≤ Fintype.card (Slot V A B T), ∀ P : Pauli (Qb V A B T),
      (S.swap.circ O.swap).cliffordPrefix t (hadamard P) =
        hadamard ((S.circX O).cliffordPrefix t P) := by
    intro t
    induction t with
    | zero => intro _ P; rfl
    | succ t ih =>
      intro ht P
      have h1 : t < (S.circX O).length := by rw [length_circX]; omega
      have h2 : t < (S.swap.circ O.swap).length := by rw [length_circ, ← card_slot_swap]; omega
      have h3 := S.isHadamardImage_getElem O h1 h2
      rw [cliffordPrefix_succ _ h1, cliffordPrefix_succ _ h2, PauliAut.mul_apply,
        PauliAut.mul_apply, ih (by omega)]
      generalize (S.circX O)[t] = I at h3
      generalize (S.swap.circ O.swap)[t] = I' at h3
      rcases I with g | Q <;> rcases I' with g' | Q'
      · exact h3 _
      · exact h3.elim
      · exact h3.elim
      · rfl
  rw [cliffordBetween, cliffordBetween, PauliAut.mul_apply, PauliAut.mul_apply, ← key t ht]
  refine congrArg _ ?_
  have h := key s hs (((S.circX O).cliffordPrefix s)⁻¹ P)
  rw [PauliAut.apply_inv_apply] at h
  rw [← h, PauliAut.inv_apply_apply]

/-- **An error flips the same outcomes in both circuits**: the error `E` before step `s` flips the
measurement `m` of the circuit with the final measurement of `X` exactly if the transformed error
flips the measurement `m'` at the same step of the circuit of the exchanged schedule. -/
theorem pauliFlipVec_circX {s : Fin ((S.circX O).length + 1)}
    {s' : Fin ((S.swap.circ O.swap).length + 1)} (hs : s.val = s'.val)
    {m : Fin (S.circX O).numMeas} {m' : Fin (S.swap.circ O.swap).numMeas}
    (hm : ((S.circX O).measStep m).val = ((S.swap.circ O.swap).measStep m').val)
    (E : Pauli (Qb V A B T)) :
    (S.swap.circ O.swap).pauliFlipVec s' (hadamard E) m' = (S.circX O).pauliFlipVec s E m := by
  have h1 := getElem_measStep (S.circX O) m
  have h2 := getElem_measStep (S.swap.circ O.swap) m'
  have hlt : ((S.circX O).measStep m).val < (S.swap.circ O.swap).length :=
    hm ▸ ((S.swap.circ O.swap).measStep m').isLt
  have h3 := S.isHadamardImage_getElem O ((S.circX O).measStep m).isLt hlt
  have h4 : (S.swap.circ O.swap)[((S.circX O).measStep m).val] =
      .mpp ((S.swap.circ O.swap).measPauli m') := by
    rw [← h2]
    simp only [hm]
  rw [h1, h4] at h3
  have hs1 : s.val ≤ Fintype.card (Slot V A B T) :=
    (Nat.lt_succ_iff.1 s.isLt).trans_eq (S.length_circX O)
  have hm1 : ((S.circX O).measStep m).val ≤ Fintype.card (Slot V A B T) :=
    ((S.circX O).measStep m).isLt.le.trans_eq (S.length_circX O)
  simp only [pauliFlipVec, ← hs, ← hm]
  rw [S.cliffordBetween_circX O hs1 hm1, h3, form_hadamard]

end Fintype

end ParallelSched
