/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.FlipSteps
import FTQCLean.FT.FowlerCircuit.LayeredMirror

/-!
# Syndrome extraction with ancillas that are measured and not reset

In the circuit of `1009.3686`, Fig. 1, every check has one ancilla. The ancilla is measured in every
round without being destroyed and is used again in the next round without a new preparation. The
circuit of `LayeredCircuit.lean` has a new ancilla in every round instead. This file defines the
circuit with the same ancillas in all rounds and shows that corresponding errors have the same
effect in both circuits.

The outcome of a check in a round is the change of the measured value of its ancilla from the round
before. A detection event of the circuit with new ancillas is a parity of the outcomes of the checks
and of the final readouts. The same parity of the outcomes of the checks in the circuit with the
same ancillas is flipped by the same errors: an error of an ancilla in round `r` corresponds to the
error of the ancilla of round `r`.

The reason is as follows. In the circuit with new ancillas, an error that is left on an ancilla
after its measurement has no effect. In the circuit with the same ancillas it enters the next round.
If it commutes with the measured operator, it acts at the start of the next round like a check on
the data qubits and has no effect. Otherwise it changes the measured value in this round and in all
later rounds, and hence no later change of the value.

## Main definitions

* `ParallelSched.circR S O τ`: the circuit in which all rounds use the same ancillas, with a final
  measurement of `τ` on all data qubits.
* `ParallelSched.checkOutcomes`: the outcomes of the checks from the measured values.
* `ParallelSched.reuseMask w`: the parity `w` of the outcomes of the checks, as a parity of the
  measured values.
* `ParallelSched.lift r E`: an error `E` in round `r`, as an error of the circuit with new ancillas.

## Main results

* `ParallelSched.reuseMask_dotProduct`: the two descriptions of a parity agree.
* `ParallelSched.flipParity_reuseMask`: **corresponding errors flip the same parities**, and
  `ParallelSched.isCommutingCheck_reuseMask`: the parities commute with all measurements. Both are
  proved in `FTQCLean.FT.FowlerCircuit.ReusedEquivalence`.
-/

open Matrix FlatCircuit Finset

namespace ParallelSched

variable {V A B : Type} {T : ℕ}

/-! ### The circuit -/

/-- The qubits of the circuit in which all rounds use the same ancillas: the data qubits and one
ancilla for every check. -/
abbrev QbR (V A B : Type) : Type := V ⊕ A ⊕ B

section Circuit

variable [DecidableEq V] [DecidableEq A] [DecidableEq B] (S : ParallelSched V A B)

/-- The instruction in a slot, if all rounds use the same ancillas and `τ` is measured on every data
qubit at the end. The measurement of an ancilla does not destroy it, and there is no preparation. -/
def slotInstrR (τ : SinglePauliType) : Slot V A B T → CircuitInstr (QbR V A B)
  | Sum.inl (_, Sum.inl (a, k)) =>
      match S.sX a k with
      | some q => .gate (.CNOT (Sum.inr (Sum.inl a)) (Sum.inl q) Sum.inr_ne_inl)
      | none => .gate (.pauli 1)
  | Sum.inl (_, Sum.inr (Sum.inl (b, k))) =>
      match S.sZ b k with
      | some q => .gate (.CNOT (Sum.inl q) (Sum.inr (Sum.inr b)) Sum.inl_ne_inr)
      | none => .gate (.pauli 1)
  | Sum.inl (_, Sum.inr (Sum.inr (Sum.inl a))) => .mpp (Pauli.X (Sum.inr (Sum.inl a)))
  | Sum.inl (_, Sum.inr (Sum.inr (Sum.inr b))) => .mpp (Pauli.Z (Sum.inr (Sum.inr b)))
  | Sum.inr q => .mpp (τ.toPauli (Sum.inl q))

/-- The instructions `I` are those of the circuit with new ancillas in every round and a final
measurement of `τ` on every data qubit. -/
structure IsFresh (τ : SinglePauliType) (I : Slot V A B T → CircuitInstr (Qb V A B T)) : Prop where
  round : ∀ σ, I (Sum.inl σ) = S.slotInstr (Sum.inl σ)
  final : ∀ q, I (Sum.inr q) = .mpp (τ.toPauli (dq q))

theorem isFresh_slotInstr : S.IsFresh (T := T) .Z S.slotInstr := ⟨fun _ => rfl, fun _ => rfl⟩

theorem isFresh_slotInstrX : S.IsFresh (T := T) .X S.slotInstrX := ⟨fun _ => rfl, fun _ => rfl⟩

variable [Fintype V] [Fintype A] [Fintype B] (O : Serialization V A B T)

/-- **The circuit in which all rounds use the same ancillas**: `T` rounds of parallel syndrome
extraction, in which every ancilla is measured at the end of the round and never reset, followed by
the measurement of `τ` on every data qubit. -/
abbrev circR (τ : SinglePauliType) : FlatCircuit (QbR V A B) := O.flat (S.slotInstrR τ)

end Circuit

/-! ### The outcomes of the checks -/

/-- The measurement of the same ancilla in the next round. -/
def nextSlot : Slot V A B T → Option (Slot V A B T)
  | Sum.inl (r, Sum.inr (Sum.inr a)) =>
      if h : r.val + 1 < T then some (Sum.inl (⟨r.val + 1, h⟩, Sum.inr (Sum.inr a))) else none
  | _ => none

/-- The measurement of the same ancilla in the round before. -/
def prevSlot : Slot V A B T → Option (Slot V A B T)
  | Sum.inl (r, Sum.inr (Sum.inr a)) =>
      if 0 < r.val then some (Sum.inl (⟨r.val - 1, by omega⟩, Sum.inr (Sum.inr a))) else none
  | _ => none

theorem nextSlot_eq_some_iff {σ σ' : Slot V A B T} :
    nextSlot σ = some σ' ↔ prevSlot σ' = some σ := by
  rcases σ with ⟨⟨r, hr⟩, x | x | x⟩ | q <;> rcases σ' with ⟨⟨r', hr'⟩, x' | x' | x'⟩ | q' <;>
    simp only [nextSlot, prevSlot, reduceCtorEq, Option.dite_none_right_eq_some,
      Option.ite_none_right_eq_some, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, Fin.mk.injEq, exists_and_left, exists_prop,
      and_false]
  constructor
  · rintro ⟨h1, h2, rfl⟩; exact ⟨by omega, by omega, rfl⟩
  · rintro ⟨h1, h2, rfl⟩; exact ⟨by omega, by omega, rfl⟩

section Masks

variable [Fintype V] [Fintype A] [Fintype B] (O : Serialization V A B T) {Q Q' : Type}
variable {I : Slot V A B T → CircuitInstr Q} {I' : Slot V A B T → CircuitInstr Q'}

/-- **The outcomes of the checks** from the measured values `x` of the ancillas: the outcome of a
check in a round is the measured value plus the measured value of the round before, if there is one.
The final readouts of the data qubits stay the same. -/
def checkOutcomes (x : Fin (O.flat I').numMeas → F2) : Fin (O.flat I).numMeas → F2 := fun m =>
  maskAt O x (slotOf O m) + (prevSlot (slotOf O m)).elim 0 (maskAt O x)

/-- The parity `w` of the outcomes of the checks and of the final readouts, as a parity of the
measured values: the value of an ancilla in a round belongs to the outcome of the check in this
round and in the next one. -/
def reuseMask (w : Fin (O.flat I).numMeas → F2) : Fin (O.flat I').numMeas → F2 := fun m =>
  maskAt O w (slotOf O m) + (nextSlot (slotOf O m)).elim 0 (maskAt O w)

open Classical in
theorem elim_maskAt (w : Fin (O.flat I).numMeas → F2) (o : Option (Slot V A B T)) :
    o.elim 0 (maskAt O w) = ∑ m, if o = some (slotOf O m) then w m else 0 := by
  cases o with
  | none => simp
  | some σ =>
    rw [Option.elim_some, maskAt]
    refine sum_congr rfl fun m _ => ?_
    have h : ((O.flat I).measStep m).val = O.code σ ↔ some σ = some (slotOf O m) := by
      rw [← code_slotOf, Option.some.injEq, eq_comm]
      exact ⟨fun h => O.code_injective h, fun h => congrArg _ h⟩
    simp only [h]

/-- **A parity of the outcomes of the checks** is the corresponding parity of the measured
values. -/
theorem reuseMask_dotProduct (w : Fin (O.flat I).numMeas → F2)
    (x : Fin (O.flat I').numMeas → F2) :
    reuseMask O w ⬝ᵥ x = w ⬝ᵥ checkOutcomes O x := by
  classical
  have h1 : ∀ m' : Fin (O.flat I').numMeas, reuseMask O w m' = ∑ m, w m *
      ((if slotOf O m = slotOf O m' then 1 else 0) +
        if nextSlot (slotOf O m') = some (slotOf O m) then 1 else 0) := fun m' => by
    have h := elim_maskAt O w (some (slotOf O m'))
    rw [Option.elim_some] at h
    rw [reuseMask, h, elim_maskAt, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    simp only [Option.some.injEq, eq_comm (a := slotOf O m'), mul_add, mul_ite, mul_one, mul_zero]
  have h2 : ∀ m : Fin (O.flat I).numMeas, checkOutcomes O x m = ∑ m', x m' *
      ((if slotOf O m = slotOf O m' then 1 else 0) +
        if nextSlot (slotOf O m') = some (slotOf O m) then 1 else 0) := fun m => by
    have h := elim_maskAt O x (some (slotOf O m))
    rw [Option.elim_some] at h
    rw [checkOutcomes, h, elim_maskAt, ← sum_add_distrib]
    refine sum_congr rfl fun m' _ => ?_
    simp only [Option.some.injEq, nextSlot_eq_some_iff, mul_add, mul_ite, mul_one, mul_zero]
  simp only [dotProduct, h1, h2, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun m' _ => by ring

theorem maskAt_reuseMask (w : Fin (O.flat I).numMeas → F2) {σ : Slot V A B T} {P : Pauli Q'}
    (h : I' σ = .mpp P) : maskAt O (reuseMask (I' := I') O w) σ =
      maskAt O w σ + (nextSlot σ).elim 0 (maskAt O w) := by
  obtain ⟨m, rfl⟩ := exists_slotOf_eq O h
  rw [maskAt_slotOf, reuseMask]

end Masks

/-! ### Corresponding errors -/

/-- A vector on the qubits in round `r`, extended by zero to the ancillas of the other rounds. -/
def liftV (r : ℕ) (v : QbR V A B → F2) : Qb V A B T → F2
  | Sum.inl q => v (Sum.inl q)
  | Sum.inr (Sum.inl (r', a)) => if r'.val = r then v (Sum.inr (Sum.inl a)) else 0
  | Sum.inr (Sum.inr (r', b)) => if r'.val = r then v (Sum.inr (Sum.inr b)) else 0

/-- **The error `E` in round `r`** as an error of the circuit with new ancillas in every round: it
acts on the data qubits and on the ancillas of round `r`. -/
def lift (r : ℕ) (E : Pauli (QbR V A B)) : Pauli (Qb V A B T) :=
  ⟨liftV r E.x, liftV r E.z, E.phase⟩

/-- The part of the error on the ancillas of round `r` that changes the measured values. -/
def flipPart (r : ℕ) (E : Pauli (QbR V A B)) : Pauli (Qb V A B T) where
  x
    | Sum.inr (Sum.inr (r', b)) => if r'.val = r then E.x (Sum.inr (Sum.inr b)) else 0
    | _ => 0
  z
    | Sum.inr (Sum.inl (r', a)) => if r'.val = r then E.z (Sum.inr (Sum.inl a)) else 0
    | _ => 0
  phase := 0

/-- The part of the error on the ancillas of round `r` that commutes with the measured operators. -/
def fixPart (r : ℕ) (E : Pauli (QbR V A B)) : Pauli (Qb V A B T) where
  x
    | Sum.inr (Sum.inl (r', a)) => if r'.val = r then E.x (Sum.inr (Sum.inl a)) else 0
    | _ => 0
  z
    | Sum.inr (Sum.inr (r', b)) => if r'.val = r then E.z (Sum.inr (Sum.inr b)) else 0
    | _ => 0
  phase := 0

/-- An error splits into its part on the data qubits, which is `lift T E`, and its two parts on the
ancillas. -/
theorem lift_split [Fintype V] [Fintype A] [Fintype B] (r : ℕ) (E : Pauli (QbR V A B)) :
    (lift r E : Pauli (Qb V A B T)).x =
        ((lift T E : Pauli (Qb V A B T)) * (flipPart r E * fixPart r E)).x ∧
      (lift r E : Pauli (Qb V A B T)).z =
        ((lift T E : Pauli (Qb V A B T)) * (flipPart r E * fixPart r E)).z := by
  have h : ∀ r' : Fin T, r'.val ≠ T := fun r' => r'.isLt.ne
  constructor <;> funext j <;> rcases j with q | ⟨r', a⟩ | ⟨r', b⟩ <;>
    simp [lift, liftV, flipPart, fixPart, h]

section Decidable

variable [DecidableEq V] [DecidableEq A] [DecidableEq B]

theorem liftV_update_data (r : ℕ) (v : QbR V A B → F2) (q : V) (u : F2) :
    (liftV r (Function.update v (Sum.inl q) u) : Qb V A B T → F2) =
      Function.update (liftV r v) (dq q) u := by
  funext j
  rcases j with q' | ⟨r', a⟩ | ⟨r', b⟩ <;> simp [liftV, Function.update_apply]

theorem liftV_update_xa (r : Fin T) (v : QbR V A B → F2) (a : A) (u : F2) :
    (liftV r.val (Function.update v (Sum.inr (Sum.inl a)) u) : Qb V A B T → F2) =
      Function.update (liftV r.val v) (xa r a) u := by
  funext j
  rcases j with q' | ⟨r', a'⟩ | ⟨r', b⟩ <;> simp [liftV, Function.update_apply, Fin.val_inj]
  by_cases h1 : r' = r <;> by_cases h2 : a' = a <;> simp [h1, h2]

theorem liftV_update_zb (r : Fin T) (v : QbR V A B → F2) (b : B) (u : F2) :
    (liftV r.val (Function.update v (Sum.inr (Sum.inr b)) u) : Qb V A B T → F2) =
      Function.update (liftV r.val v) (zb r b) u := by
  funext j
  rcases j with q' | ⟨r', a'⟩ | ⟨r', b'⟩ <;> simp [liftV, Function.update_apply, Fin.val_inj]
  by_cases h1 : r' = r <;> by_cases h2 : b' = b <;> simp [h1, h2]

variable [Fintype V] [Fintype A] [Fintype B]

theorem toPauliAut_pauli_one {Q : Type} [Fintype Q] [DecidableEq Q] (P : Pauli Q) :
    (CliffordGate.pauli (1 : Pauli Q)).toPauliAut P = P := by
  change 1 * P * 1⁻¹ = P
  simp

/-- A `CNOT` gate does not change an error without `X` on the control and `Z` on the target. -/
theorem toPauliAut_cnot_eq_self {Q : Type} [Fintype Q] [DecidableEq Q] {a b : Q} (h : a ≠ b)
    {P : Pauli Q} (hx : P.x a = 0) (hz : P.z b = 0) :
    (CliffordGate.CNOT a b h).toPauliAut P = P := by
  change PauliAut.cnot a b h P = P
  rw [PauliAut.cnot_apply]
  ext i
  · simp [Pauli.cnotFun, hx]
  · simp [Pauli.cnotFun, hz]
  · rfl

theorem form_X {Q : Type} [Fintype Q] [DecidableEq Q] (E : Pauli Q) (j : Q) :
    Symp.form E.toSymp (Pauli.X j : Pauli Q).toSymp = E.z j := by
  simp [Symp.form_apply, GenPauli.toSymp, GenPauli.X_def, GenPauli.ofX]

theorem form_Z {Q : Type} [Fintype Q] [DecidableEq Q] (E : Pauli Q) (j : Q) :
    Symp.form E.toSymp (Pauli.Z j : Pauli Q).toSymp = E.x j := by
  simp [Symp.form_apply, GenPauli.toSymp, GenPauli.Z_def, GenPauli.ofZ]

theorem form_toPauli {Q : Type} [Fintype Q] [DecidableEq Q] (E : Pauli Q) (τ : SinglePauliType)
    (j : Q) : Symp.form E.toSymp (τ.toPauli j : Pauli Q).toSymp =
      (if τ = .Z then 0 else E.z j) + if τ = .X then 0 else E.x j := by
  cases τ with
  | X => simpa [SinglePauliType.toPauli] using form_X E j
  | Z => simpa [SinglePauliType.toPauli] using form_Z E j
  | Y =>
    simp [SinglePauliType.toPauli, Symp.form_apply, GenPauli.toSymp, Pauli.Y, CharTwo.sub_eq_add,
      add_comm]

variable (S : ParallelSched V A B) {τ : SinglePauliType}
variable {I : Slot V A B T → CircuitInstr (Qb V A B T)}

/-- In the gate layers of round `r` corresponding gates act in the same way. -/
theorem IsFresh.exists_gate (hI : S.IsFresh τ I) {r : ℕ} (hr : r < T) {σ : Slot V A B T}
    (h1 : 5 * r ≤ time σ) (h2 : time σ < 5 * r + 4) :
    ∃ g g', I σ = .gate g ∧ S.slotInstrR τ σ = .gate g' ∧
      ∀ E, (lift r (g'.toPauliAut E) : Pauli (Qb V A B T)) = g.toPauliAut (lift r E) := by
  rcases σ with ⟨r', ⟨a, k⟩ | ⟨b, k⟩ | a | b⟩ | q
  · have hr' : r'.val = r := by simp only [time] at h1 h2; omega
    subst hr'
    rw [hI.round]
    rcases hq : S.sX a k with _ | q
    · refine ⟨.pauli 1, .pauli 1, by simp only [slotInstr, hq], by simp only [slotInstrR, hq],
        fun E => ?_⟩
      rw [toPauliAut_pauli_one, toPauliAut_pauli_one]
    · refine ⟨.CNOT (xa r' a) (dq q) Sum.inr_ne_inl, .CNOT (Sum.inr (Sum.inl a)) (Sum.inl q)
        Sum.inr_ne_inl, by simp only [slotInstr, hq], by simp only [slotInstrR, hq], fun E => ?_⟩
      change lift r'.val (Pauli.cnotFun _ _ E) = Pauli.cnotFun _ _ (lift r'.val E)
      simp [lift, Pauli.cnotFun, liftV_update_data, liftV_update_xa, liftV]
  · have hr' : r'.val = r := by simp only [time] at h1 h2; omega
    subst hr'
    rw [hI.round]
    rcases hq : S.sZ b k with _ | q
    · refine ⟨.pauli 1, .pauli 1, by simp only [slotInstr, hq], by simp only [slotInstrR, hq],
        fun E => ?_⟩
      rw [toPauliAut_pauli_one, toPauliAut_pauli_one]
    · refine ⟨.CNOT (dq q) (zb r' b) Sum.inl_ne_inr, .CNOT (Sum.inl q) (Sum.inr (Sum.inr b))
        Sum.inl_ne_inr, by simp only [slotInstr, hq], by simp only [slotInstrR, hq], fun E => ?_⟩
      change lift r'.val (Pauli.cnotFun _ _ E) = Pauli.cnotFun _ _ (lift r'.val E)
      simp [lift, Pauli.cnotFun, liftV_update_data, liftV_update_zb, liftV]
  · simp only [time] at h1 h2; omega
  · simp only [time] at h1 h2; omega
  · simp only [time] at h1 h2; omega

end Decidable

end ParallelSched
