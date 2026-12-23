/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.PlanarLines
import FTQCLean.FT.FowlerCircuit.MatchingFailure

/-!
# Every single error triggers the detection events at the ends of its line

For the circuit of `PlanarFaults.lean` this file proves that a single error flips exactly the
detection events at the two ends of the line assigned to it in `PlanarLines.lean` (ends on the
boundary do not count), and that it flips the logical readout exactly if the line has an end on the
left boundary. So the detector error model of the circuit is the matching graph of Fowler
(`1206.0800`, p. 2: an error leads to at most two detection events).

## Main definitions

* `PlanarCode.IsEndSum δ f`: the effect `f` of `X` errors on data qubits is the sum of a weight `δ`
  of vertices over the ends of the corresponding lines.
* `PlanarCode.vtx`: the vertex of a detection event.

## Main results

* `PlanarCode.IsEndSum.effect_fault`: the effect of any single error is the sum of the weight over
  the ends of its line.
* `PlanarCode.dem_H_eq`, `PlanarCode.dem_L_eq`: the detector error model of the circuit in terms of
  the lines.
-/

open Matrix ParallelSched FlatCircuit Finset

namespace PlanarCode

variable {m C T : ℕ}

/-! ### Effects of errors as sums over line ends -/

/-- The effect `f κ q` of an `X` on the data qubit `q` before layer `κ` is the sum of the weight `δ`
of the vertices over the ends of a line: the one between the `Z`-checks on both sides of `q`, each
taken in the first round in which it sees the error. On the left boundary the weight is constant,
and on the right boundary it vanishes. -/
structure IsEndSum (C : ℕ) (δ : ℕ → ℕ → ℕ → F2) (f : ℕ → Data m C → F2) : Prop where
  /-- Horizontal data qubits: the western check acts in layer `2`, the eastern one in layer `1`. -/
  horizontal : ∀ r j i c, j ≤ 4 → f (5 * r + j) (Sum.inl (i, c)) =
    δ i c (r + if 2 < j then 1 else 0) + δ i (c + 1) (r + if 1 < j then 1 else 0)
  /-- Vertical data qubits: the northern check acts in layer `3`, the southern one in layer `0`. -/
  vertical : ∀ r j i c, j ≤ 4 → f (5 * r + j) (Sum.inr (i, c)) =
    δ i (c + 1) (r + if 3 < j then 1 else 0) + δ (i + 1) (c + 1) (r + if 0 < j then 1 else 0)
  /-- The weight is constant on the left boundary. -/
  left : ∀ i i' t t', δ i 0 t = δ i' 0 t'
  /-- The weight vanishes on the right boundary. -/
  right : ∀ i t, δ i (C + 1) t = 0

/-- The effect of an `X` error on any qubit, given the effect `f` of errors on data qubits and the
weight `δ`. -/
def effect (δ : ℕ → ℕ → ℕ → F2) (f : ℕ → Data m C → F2) (κ : ℕ) : Qubit m C T → F2
  | Sum.inl q => f κ q
  | Sum.inr (Sum.inl (r, a)) => (sched m C).spread f κ r.val a
  | Sum.inr (Sum.inr (r, b)) =>
      if κ ≤ 5 * r.val + 4 then δ b.1 (b.2 + 1) r.val + δ b.1 (b.2 + 1) (r.val + 1) else 0

/-- The weight `δ` summed over the two ends of a line. -/
def endSum (δ : ℕ → ℕ → ℕ → F2) (e : Line m C T) : F2 :=
  δ (ends e).1.1 (ends e).1.2.1 (ends e).1.2.2 + δ (ends e).2.1 (ends e).2.2.1 (ends e).2.2.2

namespace IsEndSum

variable {δ : ℕ → ℕ → ℕ → F2} {f : ℕ → Data m C → F2}

/-- After its last gate, an `X` on the ancilla of an `X`-check has no effect. -/
theorem spread_four (r : ℕ) (a : XCheck m C) : (sched m C).spread f (5 * r + 4) r a = 0 := by
  simp [ParallelSched.spread, Fin.sum_univ_four]

/-- An `X` on the ancilla of an `X`-check before its southern gate. -/
theorem spread_three (hf : IsEndSum C δ f) (r : ℕ) (i : Fin m) (c : Fin (C + 1)) :
    (sched m C).spread f (5 * r + 3) r (i, c) =
      δ (i + 1) c (r + 1) + δ (i + 1) (c + 1) (r + 1) := by
  have h := hf.horizontal r 4 i.succ c le_rfl
  simp only [ParallelSched.spread, Fin.sum_univ_four, sched]
  simp [xData_south]
  simpa using h

/-- An `X` on the ancilla of an `X`-check before its eastern gate. -/
theorem spread_two (hf : IsEndSum C δ f) (r : ℕ) (i : Fin m) (c : Fin (C + 1)) :
    (sched m C).spread f (5 * r + 2) r (i, c) = δ i (c + 1) r + δ (i + 1) c (r + 1) := by
  have h1 : (sched m C).spread f (5 * r + 2) r (i, c) =
      (xData (i, c) 2).elim 0 (f (5 * r + 3)) + (sched m C).spread f (5 * r + 3) r (i, c) := by
    simp [ParallelSched.spread, Fin.sum_univ_four, sched]
  have h2 : (xData (i, c) 2).elim 0 (f (5 * r + 3)) =
      δ i (c + 1) r + δ (i + 1) (c + 1) (r + 1) := by
    refine Fin.lastCases ?_ (fun c' => ?_) c
    · rw [xData_east_last]
      simp [hf.right]
    · rw [xData_east_castSucc]
      simpa using hf.vertical r 3 i c' (by norm_num)
  rw [h1, h2, hf.spread_three]
  grind

/-- An `X` on the ancilla of an `X`-check before its western gate. -/
theorem spread_one (hf : IsEndSum C δ f) (r : ℕ) (i : Fin m) (c : Fin (C + 1)) :
    (sched m C).spread f (5 * r + 1) r (i, c) = δ i c r + δ i (c + 1) r := by
  have h1 : (sched m C).spread f (5 * r + 1) r (i, c) =
      (xData (i, c) 1).elim 0 (f (5 * r + 2)) + (sched m C).spread f (5 * r + 2) r (i, c) := by
    simp [ParallelSched.spread, Fin.sum_univ_four, sched]
    ring
  have h2 : (xData (i, c) 1).elim 0 (f (5 * r + 2)) = δ i c r + δ (i + 1) c (r + 1) := by
    refine Fin.cases ?_ (fun c' => ?_) c
    · rw [xData_west_zero, Option.elim_none, Fin.val_zero, hf.left i (i + 1) r (r + 1)]
      grind
    · rw [xData_west_succ]
      simpa using hf.vertical r 2 i c' (by norm_num)
  rw [h1, h2, hf.spread_two]
  grind

/-- An `X` on the ancilla of an `X`-check before its first gate is a stabilizer and has no
effect. -/
theorem spread_zero (hf : IsEndSum C δ f) (r : ℕ) (i : Fin m) (c : Fin (C + 1)) :
    (sched m C).spread f (5 * r) r (i, c) = 0 := by
  have h1 : (sched m C).spread f (5 * r) r (i, c) =
      f (5 * r + 1) (Sum.inl (i.castSucc, c)) + (sched m C).spread f (5 * r + 1) r (i, c) := by
    simp [ParallelSched.spread, Fin.sum_univ_four, sched, xData_north]
    ring
  have h2 := hf.horizontal r 1 i.castSucc c (by norm_num)
  rw [h1, h2, hf.spread_one]
  simp only [Fin.val_castSucc]
  grind

end IsEndSum

/-! ### The effect of a single error -/

/-- The overlap of the `X` part of a single-qubit Pauli error with a vector. -/
theorem toPauli_x_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : SinglePauliType) (j : ι)
    (w : ι → F2) : (τ.toPauli j).x ⬝ᵥ w = if hasX (some τ) then w j else 0 := by
  cases τ <;> simp [SinglePauliType.toPauli, hasX, GenPauli.X_def, GenPauli.Z_def, Pauli.Y,
    GenPauli.ofX, GenPauli.ofZ, single_dotProduct]

/-- The overlap of the `X` part of an optional Pauli error with a vector. -/
theorem optPauli_x_dotProduct (o : Option SinglePauliType) (j : Qubit m C T)
    (w : Qubit m C T → F2) : (optPauli o j).x ⬝ᵥ w = if hasX o then w j else 0 := by
  cases o with
  | none => simp [optPauli, hasX]
  | some τ => exact toPauli_x_dotProduct τ j w

section Effect

variable {δ : ℕ → ℕ → ℕ → F2} {f : ℕ → Data m C → F2}

/-- The effect of an `X` on an ancilla before the first `CNOT` layer. -/
theorem IsEndSum.effect_anc_zero (hf : IsEndSum C δ f) (r : Fin T) (a : Anc m C) :
    effect δ f (5 * r.val) (ancQubit r a) = (ancLine r a).elim 0 (endSum δ) := by
  rcases a with ⟨i, c⟩ | ⟨i, c⟩
  · exact hf.spread_zero r.val i c
  · simp [effect, ancQubit, ancLine, endSum, ends]

/-- The effect of an `X` on an ancilla after the last `CNOT` layer. -/
theorem effect_anc_four (r : Fin T) (a : Anc m C) :
    effect δ f (5 * r.val + 4) (ancQubit r a) = (ancLine r a).elim 0 (endSum δ) := by
  rcases a with ⟨i, c⟩ | ⟨i, c⟩
  · exact IsEndSum.spread_four r.val (i, c)
  · simp [effect, ancQubit, ancLine, endSum, ends]

theorem IsEndSum.effect_data_zero (hf : IsEndSum C δ f) (t : Fin (T + 1)) (q : Data m C) :
    f (5 * t.val) q = endSum δ (dataLine t q) := by
  rcases q with ⟨i, c⟩ | ⟨i, c⟩
  · simpa [endSum, ends, dataLine] using hf.horizontal t.val 0 i c (by norm_num)
  · simpa [endSum, ends, dataLine] using hf.vertical t.val 0 i c (by norm_num)

/-- **The effect of an error after a gate** is the sum of the weight over the ends of its line. -/
theorem IsEndSum.effect_gate (hf : IsEndSum C δ f) (r : Fin T) (g : Gate m C) (x y : Bool) :
    (if x then effect δ f (5 * r.val + g.layer.val + 1) (ancQubit r g.anc) else 0) +
      (if y then f (5 * r.val + g.layer.val + 1) g.data else 0) =
      (g.line r x y).elim 0 (endSum δ) := by
  cases g with
  | xN i c =>
    have hd := hf.horizontal r.val 1 i.castSucc c (by norm_num)
    have ha := hf.spread_one r.val i c
    simp only [Gate.layer, Gate.anc, Gate.data, ancQubit, effect] at hd ha ⊢
    cases x <;> cases y <;> simp [Gate.line, endSum, ends, hd, ha]
    grind
  | xW i c =>
    have hd := hf.vertical r.val 2 i c (by norm_num)
    have ha := hf.spread_two r.val i c.succ
    simp only [Gate.layer, Gate.anc, Gate.data, ancQubit, effect] at hd ha ⊢
    cases x <;> cases y <;> simp [Gate.line, endSum, ends, hd, ha]
    grind
  | xE i c =>
    have hd := hf.vertical r.val 3 i c (by norm_num)
    have ha := hf.spread_three r.val i c.castSucc
    simp only [Gate.layer, Gate.anc, Gate.data, ancQubit, effect] at hd ha ⊢
    cases x <;> cases y <;> simp [Gate.line, endSum, ends, hd, ha]
    grind
  | xS i c =>
    have hd := hf.horizontal r.val 4 i.succ c (by norm_num)
    have ha := IsEndSum.spread_four (f := f) r.val (i, c)
    simp only [Gate.layer, Gate.anc, Gate.data, ancQubit, effect] at hd ha ⊢
    cases x <;> cases y <;> simp [Gate.line, endSum, ends, hd, ha]
  | zN i c =>
    have hd := hf.vertical r.val 1 i c (by norm_num)
    simp only [Gate.layer, Gate.anc, Gate.data, ancQubit, effect] at hd ⊢
    cases x <;> cases y <;> simp [Gate.line, endSum, ends, hd]
    grind
  | zW i c =>
    have hd := hf.horizontal r.val 2 i c.castSucc (by norm_num)
    simp only [Gate.layer, Gate.anc, Gate.data, ancQubit, effect] at hd ⊢
    cases x <;> cases y <;> simp [Gate.line, endSum, ends, hd]
    grind
  | zE i c =>
    have hd := hf.horizontal r.val 3 i c.succ (by norm_num)
    simp only [Gate.layer, Gate.anc, Gate.data, ancQubit, effect] at hd ⊢
    cases x <;> cases y <;> simp [Gate.line, endSum, ends, hd]
    grind
  | zS i c =>
    have hd := hf.vertical r.val 4 i c (by norm_num)
    simp only [Gate.layer, Gate.anc, Gate.data, ancQubit, effect] at hd ⊢
    cases x <;> cases y <;> simp [Gate.line, endSum, ends, hd]
    grind

/-- **The effect of an error on a resting boundary qubit** is the sum of the weight over the ends of
its line. -/
theorem IsEndSum.effect_rest (hf : IsEndSum C δ f) (r : Fin T) (ρ : Rest m C) :
    effect δ f (5 * r.val + ρ.layer.val + 1) (Sum.elim Sum.inl (ancQubit r) ρ.qubit) =
      endSum δ (ρ.line r) := by
  have hl := hf.left
  have hr := hf.right
  cases ρ with
  | xW i =>
    have h := hf.spread_two r.val i 0
    simpa [Rest.layer, Rest.qubit, Rest.line, ancQubit, effect, endSum, ends] using h
  | xE i =>
    have h := hf.spread_three r.val i (Fin.last C)
    have h1 := hr i r.val
    have h2 := hr (i + 1) (r.val + 1)
    simpa [Rest.layer, Rest.qubit, Rest.line, ancQubit, effect, endSum, ends, h1, h2] using h
  | zN c => simp [Rest.layer, Rest.qubit, Rest.line, ancQubit, effect, endSum, ends]
  | zS c => simp [Rest.layer, Rest.qubit, Rest.line, ancQubit, effect, endSum, ends]
  | dN c =>
    have h := hf.horizontal r.val 1 (Fin.last m) c (by norm_num)
    simpa [Rest.layer, Rest.qubit, Rest.line, effect, endSum, ends] using h
  | dW i =>
    have h := hf.horizontal r.val 2 i (Fin.last C) (by norm_num)
    simpa [Rest.layer, Rest.qubit, Rest.line, effect, endSum, ends] using h
  | dE i =>
    have h := hf.horizontal r.val 3 i 0 (by norm_num)
    have h1 := hl i i r.val (r.val + 1)
    simpa [Rest.layer, Rest.qubit, Rest.line, effect, endSum, ends, h1] using h
  | dS c =>
    have h := hf.horizontal r.val 4 0 c (by norm_num)
    simpa [Rest.layer, Rest.qubit, Rest.line, effect, endSum, ends] using h

/-- **The effect of any single error is the sum of the weight over the ends of its line.** -/
theorem IsEndSum.effect_fault (hf : IsEndSum C δ f) {cyc : Cycle} (μ : Fault cyc m C T) :
    μ.pauli.x ⬝ᵥ effect δ f μ.layer = μ.line.elim 0 (endSum δ) := by
  cases μ with
  | idle r i q τ =>
    simp only [Fault.pauli, Fault.layer, Fault.line, toPauli_x_dotProduct]
    split_ifs
    · exact hf.effect_data_zero r.castSucc q
    · rfl
  | prep r i a =>
    simp only [Fault.pauli, Fault.layer, Fault.line, toPauli_x_dotProduct, hf.effect_anc_zero]
    rcases a with a | a <;> simp [ancFlip, hasX, ancLine]
  | before r i a τ =>
    simp only [Fault.pauli, Fault.layer, Fault.line, toPauli_x_dotProduct, hf.effect_anc_zero]
    split_ifs <;> rfl
  | cnot r g τ =>
    simp only [Fault.pauli, Fault.layer, Fault.line, GenPauli.mul_x, add_dotProduct,
      optPauli_x_dotProduct]
    exact hf.effect_gate r g _ _
  | rest r ρ τ =>
    simp only [Fault.pauli, Fault.layer, Fault.line, toPauli_x_dotProduct, hf.effect_rest]
    split_ifs <;> rfl
  | after r i a τ =>
    simp only [Fault.pauli, Fault.layer, Fault.line, toPauli_x_dotProduct, effect_anc_four]
    split_ifs <;> rfl
  | outcome r a =>
    simp only [Fault.pauli, Fault.layer, Fault.line, toPauli_x_dotProduct, effect_anc_four]
    rcases a with a | a <;> simp [ancFlip, hasX, ancLine]
  | final q =>
    simp only [Fault.pauli, Fault.layer, Fault.line, toPauli_x_dotProduct]
    exact hf.effect_data_zero (Fin.last T) q

end Effect

/-! ### Detection events and the logical readout -/

/-- The weight that counts the ends of a line at the detection event `(t, b)`. -/
def eventWeight (d : Fin (T + 1) × ZCheck m C) (i c t : ℕ) : F2 :=
  if i = d.2.1.val ∧ c = d.2.2.val + 1 ∧ t = d.1.val then 1 else 0

/-- An `X` on a data qubit before layer `j` of round `r` triggers the detection event of a
neighbouring check in round `r` if the check acts on the qubit in layer `j` or later, and in round
`r + 1` otherwise. -/
theorem eventZ_eq (t : ℕ) (b : ZCheck m C) (r j : ℕ) (hj : j ≤ 4) (q : Data m C) :
    (sched m C).eventZ t b (5 * r + j) q =
      ∑ k : Fin 4, if zData b k = some q ∧ t = r + (if k.val < j then 1 else 0) then 1 else 0 := by
  have h1 : (sched m C).eventZ t b (5 * r + j) q =
      ∑ k : Fin 4, ((if 5 * r + j ≤ 5 * t + k.val ∧ zData b k = some q then (1 : F2) else 0) +
        if 0 < t ∧ 5 * r + j ≤ 5 * (t - 1) + k.val ∧ zData b k = some q then 1 else 0) := by
    rw [sum_add_distrib]
    unfold eventZ outZ
    congr 1
    by_cases ht : 0 < t
    · simp only [ht, ite_true, true_and]
      rfl
    · simp only [ht, ite_false, false_and, sum_const_zero]
  rw [h1]
  refine sum_congr rfl fun k _ => ?_
  by_cases hq : zData b k = some q
  · have hk := k.isLt
    simp only [hq, and_true, true_and]
    by_cases hkj : k.val < j
    · simp only [hkj, ite_true]
      by_cases h2 : t = r + 1
      · subst h2
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl, add_zero]
      · rw [ite_eq_right h2]
        by_cases h3 : 5 * r + j ≤ 5 * t + k.val
        · rw [ite_eq_left h3, ite_eq_left (by omega)]; rfl
        · rw [ite_eq_right h3, ite_eq_right (by omega), add_zero]
    · simp only [hkj, ite_false, add_zero]
      by_cases h2 : t = r
      · subst h2
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl, add_zero]
      · rw [ite_eq_right h2]
        by_cases h3 : 5 * r + j ≤ 5 * t + k.val
        · rw [ite_eq_left h3, ite_eq_left (by omega)]; rfl
        · rw [ite_eq_right h3, ite_eq_right (by omega), add_zero]
  · simp [hq]

/-- The effect of an `X` error on a detection event is a sum over line ends. -/
theorem isEndSum_event (d : Fin (T + 1) × ZCheck m C) :
    IsEndSum C (eventWeight d) ((sched m C).eventZ d.1.val d.2) where
  horizontal r j i c hj := by
    obtain ⟨t, i', c'⟩ := d
    have h1 : zData (i', c') 1 = some (Sum.inl (i, c)) ↔ i.val = i'.val ∧ c.val = c'.val := by
      simp [zData_west, Fin.ext_iff, eq_comm]
    have h2 : zData (i', c') 2 = some (Sum.inl (i, c)) ↔ i.val = i'.val ∧ c.val = c'.val + 1 := by
      simp [zData_east, Fin.ext_iff, eq_comm]
    have h0 : ¬ zData (i', c') 0 = some (Sum.inl (i, c)) := by simp [zData_eq_some_iff]
    have h3 : ¬ zData (i', c') 3 = some (Sum.inl (i, c)) := by simp [zData_eq_some_iff]
    rw [eventZ_eq _ _ _ _ hj, Fin.sum_univ_four]
    simp only [h0, h1, h2, h3, eventWeight, false_and, ite_false]
    grind
  vertical r j i c hj := by
    obtain ⟨t, i', c'⟩ := d
    have h0 : zData (i', c') 0 = some (Sum.inr (i, c)) ↔ i.val + 1 = i'.val ∧ c.val = c'.val := by
      rw [zData_eq_some_iff]
      constructor
      · rintro (⟨-, r, h, h'⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
          simp only at h
          rw [h, h'.1, h'.2]
          exact ⟨rfl, rfl⟩
        all_goals exact absurd h (by decide)
      · rintro ⟨h, h'⟩
        refine Or.inl ⟨rfl, i, Fin.ext h.symm, ?_⟩
        rw [Fin.ext h']
    have h3 : zData (i', c') 3 = some (Sum.inr (i, c)) ↔ i.val = i'.val ∧ c.val = c'.val := by
      rw [zData_eq_some_iff]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, r, h, h'⟩)
        rotate_right
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
          simp only at h
          rw [h, h'.1, h'.2]
          exact ⟨rfl, rfl⟩
        all_goals exact absurd h (by decide)
      · rintro ⟨h, h'⟩
        refine Or.inr (Or.inr (Or.inr ⟨rfl, i, Fin.ext h.symm, ?_⟩))
        rw [Fin.ext h']
    have h1 : ¬ zData (i', c') 1 = some (Sum.inr (i, c)) := by simp [zData_west]
    have h2 : ¬ zData (i', c') 2 = some (Sum.inr (i, c)) := by simp [zData_east]
    rw [eventZ_eq _ _ _ _ hj, Fin.sum_univ_four]
    simp only [h0, h1, h2, h3, eventWeight, false_and, ite_false]
    grind
  left i i' t t' := by simp [eventWeight]
  right i t := by
    have := d.2.2.isLt
    simp only [eventWeight]
    rw [ite_eq_right (by omega)]

/-- The effect of an `X` error on the logical readout is a sum over line ends, counting the ends on
the left boundary. -/
theorem isEndSum_leftColumn :
    IsEndSum C (fun _ c _ => if c = 0 then 1 else 0) (fun _ => leftColumn (m := m) (C := C)) where
  horizontal r j i c _ := by simp [leftColumn]
  vertical r j i c _ := by simp [leftColumn]
  left i i' t t' := rfl
  right i t := by simp

/-- The vertex of the detection event `(t, b)`. -/
def vtx (d : Fin (T + 1) × ZCheck m C) : Vertex m C T := (d.2.1, d.2.2.castSucc.succ, d.1)

/-- The left boundary vertices. -/
def IsLeft (v : Vertex m C T) : Prop := v.2.1 = 0

/-- The right boundary vertices. -/
def IsRight (v : Vertex m C T) : Prop := v.2.1 = Fin.last (C + 1)

instance : DecidablePred (IsLeft : Vertex m C T → Prop) := fun v =>
  inferInstanceAs (Decidable (v.2.1 = 0))

theorem endSum_eventWeight (d : Fin (T + 1) × ZCheck m C) (e : Line m C T) :
    endSum (eventWeight d) e = Fowler.lineInc ends e (vtx d) := by
  simp only [endSum, eventWeight, Fowler.lineInc, vtx, Prod.ext_iff, Fin.ext_iff, Fin.val_succ,
    Fin.val_castSucc]

theorem endSum_left (e : Line m C T) :
    endSum (fun _ c _ => if c = 0 then 1 else 0) e =
      ∑ v : Vertex m C T with IsLeft v, Fowler.lineInc ends e v := by
  simp only [endSum, Fowler.lineInc, sum_add_distrib, sum_ite_eq, mem_filter, mem_univ,
    true_and, IsLeft, Fin.ext_iff, Fin.val_zero]

/-! ### The detector error model -/

variable (O : Serialization (Data m C) (XCheck m C) (ZCheck m C) T) (cyc : Cycle)

/-- **A single error triggers exactly the detection events at the ends of its line.** -/
theorem dem_H_eq (d : Fin (T + 1) × ZCheck m C) (μ : Fault cyc m C T) :
    (dem (circuit O) (detectors O) (faultModel O cyc)).H d μ =
      μ.line.elim 0 fun e => Fowler.lineInc ends e (vtx d) := by
  have h1 : (dem (circuit O) (detectors O) (faultModel O cyc)).H d μ =
      (sched m C).eventRow O d.1 d.2 ⬝ᵥ
        (circuit O).pauliFlipVec ((sched m C).layerFin O μ.layer) μ.pauli := by
    refine (dem_H_apply (circuit O) (detectors O) (faultModel O cyc) d μ).trans ?_
    change (sched m C).eventRow O d.1 d.2 ⬝ᵥ (_ + (0 : Fin (circuit O).numMeas → F2)) = _
    rw [add_zero]
    rfl
  have h2 := (isEndSum_event d).effect_fault μ
  rw [funext (endSum_eventWeight d)] at h2
  refine h1.trans ?_
  rw [eventRow_dotProduct _ O _ _ μ.layer_le, ← h2]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, effect, add_assoc]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl
    (Finset.sum_congr rfl fun r _ => ?_)))
  rw [Finset.sum_eq_single d.2.1 (fun i _ hi => ?_) (by simp),
    Finset.sum_eq_single d.2.2 (fun c _ hc => ?_) (by simp)]
  · change _ = μ.pauli.x (zb r d.2) * _
    by_cases hκ : μ.layer ≤ 5 * r.val + 4 <;> simp [eventWeight, hκ, eq_comm]
  · have hc' : c.val ≠ d.2.2.val := fun h => hc (Fin.ext h)
    simp [eventWeight, hc']
  · have hi' : i.val ≠ d.2.1.val := fun h => hi (Fin.ext h)
    simp [eventWeight, hi']

/-- **A single error flips the logical readout exactly if its line ends on the left boundary.** -/
theorem dem_L_eq (u : Unit) (μ : Fault cyc m C T) :
    (dem (circuit O) (detectors O) (faultModel O cyc)).L u μ =
      μ.line.elim 0 fun e => ∑ v with IsLeft v, Fowler.lineInc ends e v := by
  have h1 : (dem (circuit O) (detectors O) (faultModel O cyc)).L u μ =
      (sched m C).readoutRow O leftColumn ⬝ᵥ
        (circuit O).pauliFlipVec ((sched m C).layerFin O μ.layer) μ.pauli := by
    refine (dem_L_apply (circuit O) (detectors O) (faultModel O cyc) u μ).trans ?_
    change (sched m C).readoutRow O leftColumn ⬝ᵥ (_ + (0 : Fin (circuit O).numMeas → F2)) = _
    rw [add_zero]
    rfl
  have h2 := (isEndSum_leftColumn (m := m) (C := C)).effect_fault μ
  rw [funext (endSum_left (m := m) (C := C) (T := T))] at h2
  refine h1.trans ?_
  rw [readoutRow_dotProduct _ O _ μ.layer_le, ← h2]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, effect, add_assoc]
  simp

end PlanarCode
