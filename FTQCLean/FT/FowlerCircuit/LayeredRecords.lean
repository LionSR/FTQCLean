/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.LayeredCircuit

/-!
# How errors flip the records of a parallel syndrome-extraction circuit

A Pauli error `E` at the start of layer `κ` of the circuit of `LayeredCircuit.lean` flips a `Z`-type
measurement according to the overlap of its `X` part with the measured operator pulled back to that
layer. An `X` on a data qubit `q` flips the outcome of a `Z`-check whose gate on `q` comes later. An
`X` on the ancilla of an `X`-check is copied by the remaining gates of this ancilla to their data
qubits, from where it acts like errors on these qubits (Fowler `1206.0800`, Fig. 3a). An `X` on the
ancilla of a `Z`-check flips the outcome of this ancilla.

The *detection events* of a `Z`-check `b` (Fowler `1206.0800`, p. 2) are the changes between
consecutive outcomes: event `t = 0` is the first outcome, event `0 < t < T` compares the outcomes of
rounds `t - 1` and `t`, and event `t = T` compares the last outcome with the parity of the final
readouts of the data qubits of `b`.

## Main definitions

* `ParallelSched.outZ S t b κ q`: the flip of the outcome of `Z`-check `b` in round `t` by an `X`
  on `q` at the start of layer `κ`.
* `ParallelSched.spread S f κ r a`: the total effect of the copies of an `X` on an `X`-ancilla.
* `ParallelSched.eventRow`, `ParallelSched.readoutRow`: the measurement masks of a detection event
  and of a parity of final readouts.

## Main results

* `ParallelSched.eventRow_dotProduct`: the flip of a detection event by a Pauli error.
* `ParallelSched.readoutRow_dotProduct`: the flip of a parity of final readouts by a Pauli error.
-/

open Matrix FlatCircuit

namespace ParallelSched

variable {V A B : Type} {T : ℕ} [DecidableEq V] [DecidableEq A] [DecidableEq B]
  (S : ParallelSched V A B)

section Defs

/-- The flip of the outcome of the `Z`-check `b` in round `t` by an `X` on the data qubit `q` at the
start of layer `κ`: the parity of the gates of `b` on `q` in round `t` from layer `κ` on. -/
def outZ (t : ℕ) (b : B) (κ : ℕ) (q : V) : F2 :=
  ∑ k : Fin 4, if κ ≤ 5 * t + k.val ∧ S.sZ b k = some q then 1 else 0

/-- The parity of the gates of the `Z`-check `b` on the data qubit `q`. -/
def hZ (b : B) (q : V) : F2 := ∑ k : Fin 4, if S.sZ b k = some q then 1 else 0

/-- The effect of an `X` on the ancilla of the `X`-check `a` of round `r` at the start of layer `κ`,
if `f κ' q` is the effect of an `X` on the data qubit `q` at the start of layer `κ'`: every later
gate of the ancilla copies the error to its data qubit. -/
def spread (f : ℕ → V → F2) (κ r : ℕ) (a : A) : F2 :=
  ∑ k : Fin 4, if κ ≤ 5 * r + k.val then (S.sX a k).elim 0 (f (5 * r + k.val + 1)) else 0

omit [DecidableEq V] [DecidableEq A] [DecidableEq B] in
theorem spread_congr {f g : ℕ → V → F2} {κ r : ℕ} {a : A}
    (h : ∀ k : Fin 4, ∀ q, f (5 * r + k.val + 1) q = g (5 * r + k.val + 1) q) :
    S.spread f κ r a = S.spread g κ r a := by
  unfold spread
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show f (5 * r + k.val + 1) = g (5 * r + k.val + 1) from funext (h k)]

omit [DecidableEq V] [DecidableEq A] [DecidableEq B] in
theorem spread_add (f g : ℕ → V → F2) (κ r : ℕ) (a : A) :
    S.spread (fun κ' q => f κ' q + g κ' q) κ r a = S.spread f κ r a + S.spread g κ r a := by
  unfold spread
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · rcases S.sX a k with _ | q <;> simp
  · simp

omit [DecidableEq V] [DecidableEq A] [DecidableEq B] in
theorem spread_zero (κ r : ℕ) (a : A) : S.spread (fun _ _ => 0) κ r a = 0 := by
  unfold spread
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases S.sX a k with _ | q <;> simp

end Defs

variable [Fintype V] [Fintype A] [Fintype B] (O : Serialization V A B T)

/-! ### Coordinates of pulled-back operators -/

omit [DecidableEq V] [DecidableEq A] [DecidableEq B] in
/-- Sums over instructions, split by the kind of instruction. -/
theorem sum_slot {M : Type*} [AddCommMonoid M] (f : Slot V A B T → M) :
    ∑ σ, f σ =
      (∑ r, ∑ a, ∑ k, f (xSlot r a k)) + (∑ r, ∑ b, ∑ k, f (zSlot r b k)) +
      (∑ r, ∑ a, f (xMeas r a)) + (∑ r, ∑ b, f (zMeas r b)) + ∑ q : V, f (Sum.inr q) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib, add_assoc]

section CtrlVal

omit [Fintype V] [Fintype A] [Fintype B]

variable (r r' : Fin T) (a a' : A) (b b' : B) (k : Fin 4) (q : V) (z : Qb V A B T → F2)

theorem ctrlVal_xSlot_dq : (S.slotInstr (xSlot r a k)).ctrlVal (dq q) z = 0 := by
  simp only [slotInstr]; split <;> simp [CircuitInstr.ctrlVal]

theorem ctrlVal_xSlot_zb : (S.slotInstr (xSlot r a k)).ctrlVal (zb r' b) z = 0 := by
  simp only [slotInstr]; split <;> simp [CircuitInstr.ctrlVal]

theorem ctrlVal_xSlot_xa : (S.slotInstr (xSlot r a k)).ctrlVal (xa r' a') z =
    if r = r' ∧ a = a' then (S.sX a k).elim 0 fun q => z (dq q) else 0 := by
  simp only [slotInstr]
  split
  · next q hq => simp [CircuitInstr.ctrlVal, hq, xa]
  · next hq => simp [CircuitInstr.ctrlVal, hq]

theorem ctrlVal_zSlot_xa : (S.slotInstr (zSlot r b k)).ctrlVal (xa r' a) z = 0 := by
  simp only [slotInstr]; split <;> simp [CircuitInstr.ctrlVal]

theorem ctrlVal_zSlot_zb : (S.slotInstr (zSlot r b k)).ctrlVal (zb r' b') z = 0 := by
  simp only [slotInstr]; split <;> simp [CircuitInstr.ctrlVal]

theorem ctrlVal_zSlot_dq : (S.slotInstr (zSlot r b k)).ctrlVal (dq q) z =
    if S.sZ b k = some q then z (zb r b) else 0 := by
  simp only [slotInstr]
  split
  · next q' hq => simp [CircuitInstr.ctrlVal, hq, dq]
  · next hq => simp [CircuitInstr.ctrlVal, hq]

theorem ctrlVal_xMeas (j : Qb V A B T) : (S.slotInstr (xMeas r a)).ctrlVal j z = 0 := rfl

theorem ctrlVal_zMeas (j : Qb V A B T) : (S.slotInstr (zMeas r b)).ctrlVal j z = 0 := rfl

theorem ctrlVal_final (j : Qb V A B T) :
    (S.slotInstr (Sum.inr q : Slot V A B T)).ctrlVal j z = 0 := rfl

end CtrlVal

variable {s e : ℕ}

/-- No gate is controlled by the ancilla of a `Z`-check. -/
theorem zR_circ_zb (hse : s ≤ e) (v : Qb V A B T → F2) (r : Fin T) (b : B) :
    (S.circ O).zR s (e - s) v (zb r b) = v (zb r b) := by
  rw [zR_circ_apply S O hse, sum_slot]
  simp only [ctrlVal_xSlot_zb, ctrlVal_zSlot_zb, ctrlVal_xMeas, ctrlVal_zMeas, ctrlVal_final,
    ite_self, Finset.sum_const_zero, add_zero]

/-- The data coordinates: every gate of a `Z`-check on `q` adds the coordinate of its ancilla. -/
theorem zR_circ_dq (hse : s ≤ e) (v : Qb V A B T → F2) (q : V) :
    (S.circ O).zR s (e - s) v (dq q) = v (dq q) +
      ∑ r : Fin T, ∑ b : B, ∑ k : Fin 4,
        if s ≤ O.code (zSlot r b k) ∧ O.code (zSlot r b k) < e ∧ S.sZ b k = some q then
          v (zb r b) else 0 := by
  rw [zR_circ_apply S O hse, sum_slot]
  simp only [ctrlVal_xSlot_dq, ctrlVal_zSlot_dq, ctrlVal_xMeas, ctrlVal_zMeas, ctrlVal_final,
    ite_self, Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : s ≤ O.code (zSlot r b k : Slot V A B T) ∧ O.code (zSlot r b k : Slot V A B T) < e
  · rw [ite_eq_left h1, zR_circ_zb S O h1.2]
    by_cases h2 : S.sZ b k = some q
    · rw [ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2, h2⟩]
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.2.2]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 ⟨h.1, h.2.1⟩]

/-- The coordinates of an `X`-ancilla: every gate of the ancilla adds the coordinate of its data
qubit after the gate. -/
theorem zR_circ_xa (hse : s ≤ e) (v : Qb V A B T → F2) (r : Fin T) (a : A) :
    (S.circ O).zR s (e - s) v (xa r a) = v (xa r a) +
      ∑ k : Fin 4, if s ≤ O.code (xSlot r a k) ∧ O.code (xSlot r a k) < e then
        (S.sX a k).elim 0 fun q => (S.circ O).zR (O.code (xSlot r a k) + 1)
          (e - (O.code (xSlot r a k) + 1)) v (dq q) else 0 := by
  rw [zR_circ_apply S O hse, sum_slot]
  simp only [ctrlVal_xSlot_xa, ctrlVal_zSlot_xa, ctrlVal_xMeas, ctrlVal_zMeas, ctrlVal_final,
    ite_self, Finset.sum_const_zero, add_zero]
  congr 1
  rw [Finset.sum_eq_single r, Finset.sum_eq_single a]
  · simp only [and_self, ite_true]
  · intro a' _ ha'
    simp [ha']
  · simp
  · intro r' _ hr'
    simp [hr']
  · simp

/-! ### The measured operators pulled back to the start of a layer -/

/-- The operator of the `Z`-type measurement `ℓ` pulled back to the start of layer `κ` (zero if the
measurement comes before that layer). -/
noncomputable def back (ℓ : MLabel V B T) (κ : ℕ) : Qb V A B T → F2 :=
  if κ ≤ time (ℓ.slot A) then
    (S.circ O).zR (layerStep O κ) (O.code (ℓ.slot A) - layerStep O κ) (Pi.single (ℓ.qubit A) 1)
  else 0

/-- The start of layer `κ`, as a step of the circuit. -/
def layerFin (κ : ℕ) : Fin ((S.circ O).length + 1) :=
  ⟨layerStep O κ, by rw [length_circ]; exact Nat.lt_succ_of_le (layerStep_le_card O κ)⟩

/-- **The flip of a `Z`-type measurement** by a Pauli error at the start of layer `κ`. -/
theorem pauliFlipVec_mIdx (κ : ℕ) (E : Pauli (Qb V A B T)) (ℓ : MLabel V B T) :
    (S.circ O).pauliFlipVec (S.layerFin O κ) E (S.mIdx O ℓ) = E.x ⬝ᵥ S.back O ℓ κ := by
  have hZ : (S.circ O).measPauli (S.mIdx O ℓ) =
      (Pauli.ofZ (Pi.single (ℓ.qubit A) 1) : Pauli (Qb V A B T)) := by
    rw [measPauli_mIdx]; rfl
  rw [pauliFlipVec_apply_of_ofZ _ (S.isZInstr_circ O) _ _ _ hZ, measStep_mIdx]
  unfold back
  change (if layerStep O κ ≤ O.code (ℓ.slot A) then _ else _) = _
  by_cases h : κ ≤ time (ℓ.slot A)
  · rw [ite_eq_left h, ite_eq_left ((layerStep_le_code_iff O κ _).2 h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((layerStep_le_code_iff O κ _).1 h'),
      dotProduct_zero]

theorem back_check_zb (r : Fin T) (b : B) (κ : ℕ) (r' : Fin T) (b' : B) :
    S.back O (Sum.inl (r, b)) κ (zb r' b') =
      if κ ≤ 5 * r.val + 4 ∧ r' = r ∧ b' = b then 1 else 0 := by
  unfold back
  by_cases h : κ ≤ time (MLabel.slot A (Sum.inl (r, b) : MLabel V B T))
  · rw [ite_eq_left h, zR_circ_zb S O ((layerStep_le_code_iff O κ _).2 h)]
    have h' : κ ≤ 5 * r.val + 4 := h
    simp [MLabel.qubit, Pi.single_apply, h', zb]
  · have h' : ¬ κ ≤ 5 * r.val + 4 := h
    simp [h, h']

/-- The data coordinates of the ancilla measurement of `b`, pulled back to any step `s`. -/
theorem zR_check_dq (r : Fin T) (b : B) {s : ℕ} (hs : s ≤ O.code (zMeas r b)) (q : V) :
    (S.circ O).zR s (O.code (zMeas r b) - s) (Pi.single (zb r b) 1) (dq q) =
      ∑ k : Fin 4, if s ≤ O.code (zSlot r b k) ∧ S.sZ b k = some q then 1 else 0 := by
  rw [zR_circ_dq S O hs]
  have h0 : (Pi.single (zb r b) 1 : Qb V A B T → F2) (dq q) = 0 := by simp
  rw [h0, zero_add, Finset.sum_eq_single r, Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hlt : O.code (zSlot r b k) < O.code (zMeas r b) :=
      O.code_lt_code (by simp only [time]; omega)
    simp [hlt]
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hb']
  · simp
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun k _ => ?_
    simp [hr']
  · simp

theorem back_check_dq (r : Fin T) (b : B) (κ : ℕ) (q : V) :
    S.back O (Sum.inl (r, b)) κ (dq q) = S.outZ r.val b κ q := by
  unfold back outZ
  by_cases h : κ ≤ time (MLabel.slot A (Sum.inl (r, b) : MLabel V B T))
  · rw [ite_eq_left h]
    refine (S.zR_check_dq O r b ((layerStep_le_code_iff O κ _).2 h) q).trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [layerStep_le_code_iff]
    rfl
  · rw [ite_eq_right h]
    have h' : ¬ κ ≤ 5 * r.val + 4 := h
    symm
    refine Finset.sum_eq_zero fun k _ => ite_eq_right ?_
    rintro ⟨h1, -⟩
    omega

theorem back_check_xa (r : Fin T) (b : B) (κ : ℕ) (r' : Fin T) (a : A) :
    S.back O (Sum.inl (r, b)) κ (xa r' a) = S.spread (S.outZ r.val b) κ r'.val a := by
  unfold back spread
  have h0 : (Pi.single (zb r b) 1 : Qb V A B T → F2) (xa r' a) = 0 := by simp
  by_cases h : κ ≤ time (MLabel.slot A (Sum.inl (r, b) : MLabel V B T))
  · rw [ite_eq_left h]
    refine (S.zR_circ_xa O ((layerStep_le_code_iff O κ _).2 h) _ r' a).trans ?_
    simp only [MLabel.qubit, MLabel.slot, h0, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [layerStep_le_code_iff]
    change (if κ ≤ 5 * r'.val + k.val ∧ _ then _ else _) = _
    by_cases hk : κ ≤ 5 * r'.val + k.val
    · rcases hX : S.sX a k with _ | q
      · by_cases hc : O.code (xSlot r' a k : Slot V A B T) < O.code (zMeas r b) <;>
          simp [hk, hc]
      · simp only [hk, true_and, Option.elim_some, ite_true]
        by_cases hc : O.code (xSlot r' a k : Slot V A B T) < O.code (zMeas r b)
        · rw [ite_eq_left hc, S.zR_check_dq O r b hc]
          unfold outZ
          refine Finset.sum_congr rfl fun k' _ => ?_
          by_cases hq : S.sZ b k' = some q
          · have hne : time (xSlot r' a k : Slot V A B T) ≠
                time (zSlot r b k' : Slot V A B T) := by
              simp only [time]
              intro heq
              have hkk : k = k' := Fin.ext (by omega)
              subst hkk
              exact S.sX_ne_sZ hX hq
            have hiff : O.code (xSlot r' a k : Slot V A B T) + 1 ≤ O.code (zSlot r b k') ↔
                5 * r'.val + k.val + 1 ≤ 5 * r.val + k'.val := by
              rcases lt_or_gt_of_ne hne with hlt | hlt
              · have h1 := O.code_lt_code hlt
                simp only [time] at hlt
                omega
              · have h1 := O.code_lt_code hlt
                simp only [time] at hlt
                omega
            simp only [hiff]
          · simp [hq]
        · rw [ite_eq_right hc]
          symm
          unfold outZ
          refine Finset.sum_eq_zero fun k' _ => ite_eq_right ?_
          rintro ⟨h1, -⟩
          exact hc (O.code_lt_code (by simp only [time]; omega))
    · simp [hk]
  · rw [ite_eq_right h]
    have h' : ¬ κ ≤ 5 * r.val + 4 := h
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hk
    · rcases S.sX a k with _ | q
      · rfl
      · rw [Option.elim_some]
        refine Finset.sum_eq_zero fun k' _ => ite_eq_right ?_
        rintro ⟨h1, -⟩
        omega
    · rfl

/-! ### Final readouts -/

theorem back_final_zb (q₀ : V) (κ : ℕ) (r : Fin T) (b : B) :
    S.back O (Sum.inr q₀) κ (zb r b) = 0 := by
  unfold back
  split_ifs with h
  · rw [zR_circ_zb S O ((layerStep_le_code_iff O κ _).2 h)]
    simp [MLabel.qubit]
  · rfl

/-- The data coordinates of a final readout, pulled back to any step `s`. -/
theorem zR_final_dq (q₀ : V) {s : ℕ} (hs : s ≤ O.code (Sum.inr q₀)) (q : V) :
    (S.circ O).zR s (O.code (Sum.inr q₀) - s) (Pi.single (dq q₀) 1) (dq q) =
      if q = q₀ then 1 else 0 := by
  rw [zR_circ_dq S O hs]
  simp [Pi.single_apply, dq]

theorem back_final_dq (q₀ : V) {κ : ℕ} (hκ : κ ≤ 5 * T) (q : V) :
    S.back O (Sum.inr q₀) κ (dq q) = if q = q₀ then 1 else 0 := by
  have h : κ ≤ time (MLabel.slot A (Sum.inr q₀ : MLabel V B T)) := hκ
  unfold back
  rw [ite_eq_left h]
  exact S.zR_final_dq O q₀ ((layerStep_le_code_iff O κ _).2 h) q

theorem back_final_xa (q₀ : V) {κ : ℕ} (hκ : κ ≤ 5 * T) (r : Fin T) (a : A) :
    S.back O (Sum.inr q₀) κ (xa r a) =
      S.spread (fun _ q => if q = q₀ then 1 else 0) κ r.val a := by
  have h : κ ≤ time (MLabel.slot A (Sum.inr q₀ : MLabel V B T)) := hκ
  unfold back spread
  rw [ite_eq_left h]
  refine (S.zR_circ_xa O ((layerStep_le_code_iff O κ _).2 h) _ r a).trans ?_
  have h0 : (Pi.single (dq q₀) 1 : Qb V A B T → F2) (xa r a) = 0 := by simp
  simp only [MLabel.qubit, MLabel.slot, h0, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : O.code (xSlot r a k) < O.code (Sum.inr q₀) :=
    O.code_lt_code (by simp only [time]; omega)
  simp only [layerStep_le_code_iff, hc, and_true, S.zR_final_dq O q₀ hc]
  rfl

/-! ### Detection events and final parities -/

/-- The mask of the parity `Σ_q z q · M_q` of the final readouts. -/
noncomputable def readoutRow (z : V → F2) : Fin (S.circ O).numMeas → F2 :=
  ∑ q, z q • Pi.single (S.mIdx O (Sum.inr q)) 1

/-- The mask of the detection event `t` of the `Z`-check `b`: the change between the outcomes of
rounds `t - 1` and `t`, where the outcome before the first round is fixed and the outcome after the
last round is the parity of the final readouts on the check. -/
noncomputable def eventRow (t : Fin (T + 1)) (b : B) : Fin (S.circ O).numMeas → F2 :=
  (if h : t.val < T then Pi.single (S.mIdx O (Sum.inl (⟨t.val, h⟩, b))) 1
    else S.readoutRow O (S.hZ b)) +
  (if h : 0 < t.val then Pi.single (S.mIdx O (Sum.inl (⟨t.val - 1, by omega⟩, b))) 1 else 0)

/-- The effect on the detection event `t` of the `Z`-check `b` of an `X` on the data qubit `q` at
the start of layer `κ`. -/
def eventZ (t : ℕ) (b : B) (κ : ℕ) (q : V) : F2 :=
  S.outZ t b κ q + if 0 < t then S.outZ (t - 1) b κ q else 0

/-- The effect on a parity of final readouts: the `X` part of an error at the start of layer
`κ` against the pulled-back parity. -/
theorem readoutRow_dotProduct (z : V → F2) {κ : ℕ} (hκ : κ ≤ 5 * T) (E : Pauli (Qb V A B T)) :
    S.readoutRow O z ⬝ᵥ (S.circ O).pauliFlipVec (S.layerFin O κ) E =
      ∑ q, E.x (dq q) * z q + ∑ r : Fin T, ∑ a, E.x (xa r a) * S.spread (fun _ => z) κ r.val a := by
  have h1 : S.readoutRow O z ⬝ᵥ (S.circ O).pauliFlipVec (S.layerFin O κ) E =
      E.x ⬝ᵥ ∑ q, z q • S.back O (Sum.inr q) κ := by
    simp only [readoutRow, sum_dotProduct, smul_dotProduct, single_dotProduct, one_mul,
      pauliFlipVec_mIdx, dotProduct_sum, dotProduct_smul]
  have h2 : ∀ q, (∑ q₀, z q₀ • S.back O (Sum.inr q₀) κ) (dq q) = z q := by
    intro q
    simp [back_final_dq S O _ hκ]
  have h3 : ∀ r a, (∑ q₀, z q₀ • S.back O (Sum.inr q₀) κ) (xa r a) =
      S.spread (fun _ => z) κ r.val a := by
    intro r a
    simp only [Finset.sum_apply, Pi.smul_apply, back_final_xa S O _ hκ, smul_eq_mul, spread,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rcases S.sX a k with _ | q
      · simp
      · simp
    · simp
  have h4 : ∀ r b, (∑ q₀, z q₀ • S.back O (Sum.inr q₀) κ) (zb r b) = 0 := by
    intro r b
    simp [back_final_zb]
  rw [h1]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, h2, h3, h4, mul_zero,
    Finset.sum_const_zero, add_zero]

/-- **The flip of a detection event** by a Pauli error at the start of layer `κ`. -/
theorem eventRow_dotProduct (t : Fin (T + 1)) (b : B) {κ : ℕ} (hκ : κ ≤ 5 * T)
    (E : Pauli (Qb V A B T)) :
    S.eventRow O t b ⬝ᵥ (S.circ O).pauliFlipVec (S.layerFin O κ) E =
      ∑ q, E.x (dq q) * S.eventZ t.val b κ q +
      ∑ r : Fin T, ∑ a, E.x (xa r a) * S.spread (S.eventZ t.val b) κ r.val a +
      ∑ r : Fin T, E.x (zb r b) *
        ((if t.val = r.val ∧ κ ≤ 5 * r.val + 4 then 1 else 0) +
          if t.val = r.val + 1 ∧ κ ≤ 5 * r.val + 4 then 1 else 0) := by
  have hcheck : ∀ r : Fin T, (Pi.single (S.mIdx O (Sum.inl (r, b))) 1 : _ → F2) ⬝ᵥ
      (S.circ O).pauliFlipVec (S.layerFin O κ) E =
      ∑ q, E.x (dq q) * S.outZ r.val b κ q +
      ∑ r' : Fin T, ∑ a, E.x (xa r' a) * S.spread (S.outZ r.val b) κ r'.val a +
      ∑ r' : Fin T, E.x (zb r' b) * (if r.val = r'.val ∧ κ ≤ 5 * r'.val + 4 then 1 else 0) := by
    intro r
    rw [single_dotProduct, one_mul, pauliFlipVec_mIdx]
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, back_check_dq,
      back_check_xa, back_check_zb, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [hb']) (by simp)]
    by_cases hr : r' = r
    · subst hr; simp
    · have : ¬ r.val = r'.val := fun h => hr (Fin.ext h.symm)
      simp [hr, this]
  have hfirst : (if h : t.val < T then
      (Pi.single (S.mIdx O (Sum.inl (⟨t.val, h⟩, b))) 1 : Fin (S.circ O).numMeas → F2)
        else S.readoutRow O (S.hZ b)) ⬝ᵥ (S.circ O).pauliFlipVec (S.layerFin O κ) E =
      ∑ q, E.x (dq q) * S.outZ t.val b κ q +
      ∑ r' : Fin T, ∑ a, E.x (xa r' a) * S.spread (S.outZ t.val b) κ r'.val a +
      ∑ r' : Fin T, E.x (zb r' b) * (if t.val = r'.val ∧ κ ≤ 5 * r'.val + 4 then 1 else 0) := by
    by_cases h : t.val < T
    · rw [dite_eq_left h]
      exact hcheck ⟨t.val, h⟩
    · rw [dite_eq_right h, readoutRow_dotProduct S O _ hκ]
      have ht : t.val = T := by omega
      have h1 : ∀ κ', κ' ≤ 5 * T → S.outZ t.val b κ' = S.hZ b := by
        intro κ' hκ'
        funext q
        refine Finset.sum_congr rfl fun k _ => ?_
        have : κ' ≤ 5 * t.val + k.val := by omega
        simp [this]
      have h2 : ∀ (r' : Fin T) a, S.spread (fun _ => S.hZ b) κ r'.val a =
          S.spread (S.outZ t.val b) κ r'.val a := fun r' a =>
        S.spread_congr fun k q => by rw [h1 _ (by omega)]
      have h3 : ∀ r' : Fin T, ¬ t.val = r'.val := fun r' => by omega
      simp [h1 κ hκ, h2, h3]
  have hsecond : (if h : 0 < t.val then
      (Pi.single (S.mIdx O (Sum.inl (⟨t.val - 1, by omega⟩, b))) 1 : Fin (S.circ O).numMeas → F2)
        else 0) ⬝ᵥ (S.circ O).pauliFlipVec (S.layerFin O κ) E =
      ∑ q, E.x (dq q) * (if 0 < t.val then S.outZ (t.val - 1) b κ q else 0) +
      ∑ r' : Fin T, ∑ a, E.x (xa r' a) *
        S.spread (fun κ' q => if 0 < t.val then S.outZ (t.val - 1) b κ' q else 0) κ r'.val a +
      ∑ r' : Fin T, E.x (zb r' b) *
        (if t.val = r'.val + 1 ∧ κ ≤ 5 * r'.val + 4 then 1 else 0) := by
    by_cases h : 0 < t.val
    · rw [dite_eq_left h, hcheck ⟨t.val - 1, by omega⟩]
      have h3 : ∀ r' : Fin T, t.val - 1 = r'.val ↔ t.val = r'.val + 1 := fun r' => by omega
      simp only [h, ite_true, h3]
    · have h3 : ∀ r' : Fin T, ¬ t.val = r'.val + 1 := fun r' => by omega
      simp [h, h3, spread_zero]
  rw [eventRow, add_dotProduct, hfirst, hsecond]
  have hspread : ∀ (r' : Fin T) a, S.spread (S.eventZ t.val b) κ r'.val a =
      S.spread (S.outZ t.val b) κ r'.val a +
        S.spread (fun κ' q => if 0 < t.val then S.outZ (t.val - 1) b κ' q else 0) κ r'.val a :=
    fun r' a => S.spread_add _ _ κ r'.val a
  simp only [eventZ, hspread, mul_add, Finset.sum_add_distrib]
  abel

end ParallelSched
