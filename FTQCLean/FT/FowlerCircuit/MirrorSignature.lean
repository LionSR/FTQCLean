/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.MirrorLines
import FTQCLean.FT.FowlerCircuit.PlanarSignature

/-!
# Every single error triggers the detection events of the `X`-checks at the ends of its line

This file is the counterpart of `PlanarSignature.lean` for the circuit that ends with the
measurement of `X` on every data qubit. A single error flips exactly the detection events of the
`X`-checks at the two ends of its line in the matching graph of `MirrorLines.lean`, where ends on
the boundary do not count, and it flips the logical `X` readout exactly if the line has an end on
the left boundary, which represents the first row of the code.

## Main definitions

* `PlanarCode.IsEndSumX δ f`: the effect `f` of `Z` errors on data qubits is the sum of a weight `δ`
  of vertices over the ends of the corresponding lines.
* `PlanarCode.vtxX`: the vertex of a detection event of an `X`-check.

## Main results

* `PlanarCode.IsEndSumX.effect_fault`: the effect of any single error is the sum of the weight over
  the ends of its line.
* `PlanarCode.demX_H_eq`, `PlanarCode.demX_L_eq`: the detector error model of the circuit in terms
  of the lines.
-/

open Matrix ParallelSched FlatCircuit Finset

namespace PlanarCode

variable {m C T : ℕ}

/-! ### Effects of errors as sums over line ends -/

/-- The effect `f κ q` of a `Z` on the data qubit `q` before layer `κ` is the sum of the weight `δ`
of the vertices over the ends of a line: the one between the `X`-checks on both sides of `q`, each
taken in the first round in which it sees the error. On the left boundary the weight is constant,
and on the right boundary it vanishes. -/
structure IsEndSumX (m : ℕ) (δ : ℕ → ℕ → ℕ → F2) (f : ℕ → Data m C → F2) : Prop where
  /-- Horizontal data qubits: the northern check acts in layer `3`, the southern one in layer
  `0`. -/
  horizontal : ∀ r j i c, j ≤ 4 → f (5 * r + j) (Sum.inl (i, c)) =
    δ c i (r + if 3 < j then 1 else 0) + δ c (i + 1) (r + if 0 < j then 1 else 0)
  /-- Vertical data qubits: the western check acts in layer `2`, the eastern one in layer `1`. -/
  vertical : ∀ r j i c, j ≤ 4 → f (5 * r + j) (Sum.inr (i, c)) =
    δ c (i + 1) (r + if 2 < j then 1 else 0) + δ (c + 1) (i + 1) (r + if 1 < j then 1 else 0)
  /-- The weight is constant on the left boundary. -/
  left : ∀ i i' t t', δ i 0 t = δ i' 0 t'
  /-- The weight vanishes on the right boundary. -/
  right : ∀ i t, δ i (m + 1) t = 0

/-- The effect of a `Z` error on any qubit, given the effect `f` of errors on data qubits and the
weight `δ`. -/
def effectX (δ : ℕ → ℕ → ℕ → F2) (f : ℕ → Data m C → F2) (κ : ℕ) : Qubit m C T → F2
  | Sum.inl q => f κ q
  | Sum.inr (Sum.inl (r, a)) =>
      if κ ≤ 5 * r.val + 4 then δ a.2 (a.1 + 1) r.val + δ a.2 (a.1 + 1) (r.val + 1) else 0
  | Sum.inr (Sum.inr (r, b)) => (sched m C).swap.spread f κ r.val b

/-- The weight `δ` summed over the two ends of a line. -/
def endSumX (δ : ℕ → ℕ → ℕ → F2) (e : Line C m T) : F2 :=
  δ (endsX e).1.1 (endsX e).1.2.1 (endsX e).1.2.2 +
    δ (endsX e).2.1 (endsX e).2.2.1 (endsX e).2.2.2

namespace IsEndSumX

variable {δ : ℕ → ℕ → ℕ → F2} {f : ℕ → Data m C → F2}

/-- After its last gate, a `Z` on the ancilla of a `Z`-check has no effect. -/
theorem spread_four (r : ℕ) (b : ZCheck m C) :
    (sched m C).swap.spread f (5 * r + 4) r b = 0 := by
  simp [ParallelSched.spread, Fin.sum_univ_four]

/-- A `Z` on the ancilla of a `Z`-check before its southern gate. -/
theorem spread_three (hf : IsEndSumX m δ f) (r : ℕ) (i : Fin (m + 1)) (c : Fin C) :
    (sched m C).swap.spread f (5 * r + 3) r (i, c) =
      δ c (i + 1) (r + 1) + δ (c + 1) (i + 1) (r + 1) := by
  have h1 : (sched m C).swap.spread f (5 * r + 3) r (i, c) =
      (zData (i, c) 3).elim 0 (f (5 * r + 4)) := by
    simp [ParallelSched.spread, Fin.sum_univ_four, sched, swap]
  rw [h1]
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · rw [zData_south_last]
    simp [hf.right]
  · rw [zData_south_castSucc]
    simpa using hf.vertical r 4 i' c le_rfl

/-- A `Z` on the ancilla of a `Z`-check before its eastern gate. -/
theorem spread_two (hf : IsEndSumX m δ f) (r : ℕ) (i : Fin (m + 1)) (c : Fin C) :
    (sched m C).swap.spread f (5 * r + 2) r (i, c) = δ c (i + 1) (r + 1) + δ (c + 1) i r := by
  have h1 : (sched m C).swap.spread f (5 * r + 2) r (i, c) =
      f (5 * r + 3) (Sum.inl (i, c.succ)) + (sched m C).swap.spread f (5 * r + 3) r (i, c) := by
    simp [ParallelSched.spread, Fin.sum_univ_four, sched, swap, zData_east]
  have h2 := hf.horizontal r 3 i c.succ (by norm_num)
  rw [h1, h2, hf.spread_three]
  simp only [Fin.val_succ]
  grind

/-- A `Z` on the ancilla of a `Z`-check before its western gate. -/
theorem spread_one (hf : IsEndSumX m δ f) (r : ℕ) (i : Fin (m + 1)) (c : Fin C) :
    (sched m C).swap.spread f (5 * r + 1) r (i, c) = δ c i r + δ (c + 1) i r := by
  have h1 : (sched m C).swap.spread f (5 * r + 1) r (i, c) =
      f (5 * r + 2) (Sum.inl (i, c.castSucc)) +
        (sched m C).swap.spread f (5 * r + 2) r (i, c) := by
    simp [ParallelSched.spread, Fin.sum_univ_four, sched, swap, zData_west]
    ring
  have h2 := hf.horizontal r 2 i c.castSucc (by norm_num)
  rw [h1, h2, hf.spread_two]
  simp only [Fin.val_castSucc]
  grind

/-- A `Z` on the ancilla of a `Z`-check before its first gate is a stabilizer and has no effect. -/
theorem spread_zero (hf : IsEndSumX m δ f) (r : ℕ) (i : Fin (m + 1)) (c : Fin C) :
    (sched m C).swap.spread f (5 * r) r (i, c) = 0 := by
  have h1 : (sched m C).swap.spread f (5 * r) r (i, c) =
      (zData (i, c) 0).elim 0 (f (5 * r + 1)) +
        (sched m C).swap.spread f (5 * r + 1) r (i, c) := by
    simp [ParallelSched.spread, Fin.sum_univ_four, sched, swap]
    ring
  rw [h1, hf.spread_one]
  refine Fin.cases ?_ (fun i' => ?_) i
  · rw [zData_north_zero, Option.elim_none, Fin.val_zero, hf.left c (c + 1) r r]
    grind
  · rw [zData_north_succ]
    have h := hf.vertical r 1 i' c (by norm_num)
    simp only [Option.elim_some, h, Fin.val_succ]
    grind

end IsEndSumX

/-! ### The effect of a single error -/

/-- The overlap of the `Z` part of a single-qubit Pauli error with a vector. -/
theorem toPauli_z_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : SinglePauliType) (j : ι)
    (w : ι → F2) : (τ.toPauli j).z ⬝ᵥ w = if hasZ (some τ) then w j else 0 := by
  cases τ <;> simp [SinglePauliType.toPauli, hasZ, GenPauli.X_def, GenPauli.Z_def, Pauli.Y,
    GenPauli.ofX, GenPauli.ofZ, single_dotProduct]

/-- The overlap of the `Z` part of an optional Pauli error with a vector. -/
theorem optPauli_z_dotProduct (o : Option SinglePauliType) (j : Qubit m C T)
    (w : Qubit m C T → F2) : (optPauli o j).z ⬝ᵥ w = if hasZ o then w j else 0 := by
  cases o with
  | none => simp [optPauli, hasZ]
  | some τ => exact toPauli_z_dotProduct τ j w

section Effect

variable {δ : ℕ → ℕ → ℕ → F2} {f : ℕ → Data m C → F2}

/-- The effect of a `Z` on an ancilla before the first `CNOT` layer. -/
theorem IsEndSumX.effect_anc_zero (hf : IsEndSumX m δ f) (r : Fin T) (a : Anc m C) :
    effectX δ f (5 * r.val) (ancQubit r a) = (ancLineX r a).elim 0 (endSumX δ) := by
  rcases a with ⟨i, c⟩ | ⟨i, c⟩
  · simp [effectX, ancQubit, ancLineX, endSumX, endsX, ends]
  · exact hf.spread_zero r.val i c

/-- The effect of a `Z` on an ancilla after the last `CNOT` layer. -/
theorem effectX_anc_four (r : Fin T) (a : Anc m C) :
    effectX δ f (5 * r.val + 4) (ancQubit r a) = (ancLineX r a).elim 0 (endSumX δ) := by
  rcases a with ⟨i, c⟩ | ⟨i, c⟩
  · simp [effectX, ancQubit, ancLineX, endSumX, endsX, ends]
  · exact IsEndSumX.spread_four r.val (i, c)

theorem IsEndSumX.effect_data_zero (hf : IsEndSumX m δ f) (t : Fin (T + 1)) (q : Data m C) :
    f (5 * t.val) q = endSumX δ (dataLineX t q) := by
  rcases q with ⟨i, c⟩ | ⟨i, c⟩
  · simpa [endSumX, endsX, ends, dataLineX] using hf.horizontal t.val 0 i c (by norm_num)
  · simpa [endSumX, endsX, ends, dataLineX] using hf.vertical t.val 0 i c (by norm_num)

/-- **The effect of an error after a gate** is the sum of the weight over the ends of its line. -/
theorem IsEndSumX.effect_gate (hf : IsEndSumX m δ f) (r : Fin T) (g : Gate m C) (x y : Bool) :
    (if x then effectX δ f (5 * r.val + g.layer.val + 1) (ancQubit r g.anc) else 0) +
      (if y then f (5 * r.val + g.layer.val + 1) g.data else 0) =
      (g.lineX r x y).elim 0 (endSumX δ) := by
  cases g with
  | xN i c =>
    have hd := hf.horizontal r.val 1 i.castSucc c (by norm_num)
    simp only [Gate.layer, Gate.anc, Gate.data, ancQubit, effectX] at hd ⊢
    cases x <;> cases y <;> simp [Gate.lineX, endSumX, endsX, ends, hd]
    grind
  | xW i c =>
    have hd := hf.vertical r.val 2 i c (by norm_num)
    simp only [Gate.layer, Gate.anc, Gate.data, ancQubit, effectX] at hd ⊢
    cases x <;> cases y <;> simp [Gate.lineX, endSumX, endsX, ends, hd]
    grind
  | xE i c =>
    have hd := hf.vertical r.val 3 i c (by norm_num)
    simp only [Gate.layer, Gate.anc, Gate.data, ancQubit, effectX] at hd ⊢
    cases x <;> cases y <;> simp [Gate.lineX, endSumX, endsX, ends, hd]
    grind
  | xS i c =>
    have hd := hf.horizontal r.val 4 i.succ c (by norm_num)
    simp only [Gate.layer, Gate.anc, Gate.data, ancQubit, effectX] at hd ⊢
    cases x <;> cases y <;> simp [Gate.lineX, endSumX, endsX, ends, hd]
    grind
  | zN i c =>
    have hd := hf.vertical r.val 1 i c (by norm_num)
    have ha := hf.spread_one r.val i.succ c
    simp only [Gate.layer, Gate.anc, Gate.data, ancQubit, effectX] at hd ha ⊢
    cases x <;> cases y <;> simp [Gate.lineX, endSumX, endsX, ends, hd, ha]
    grind
  | zW i c =>
    have hd := hf.horizontal r.val 2 i c.castSucc (by norm_num)
    have ha := hf.spread_two r.val i c
    simp only [Gate.layer, Gate.anc, Gate.data, ancQubit, effectX] at hd ha ⊢
    cases x <;> cases y
    · simp [Gate.lineX]
    · simp [Gate.lineX, endSumX, endsX, ends, hd]
    · simp [Gate.lineX, endSumX, endsX, ha]
      grind
    · rw [show 5 * r.val + (1 : Fin 4).val + 1 = 5 * r.val + 2 from rfl, ha, hd]
      refine Fin.cases ?_ (fun j => ?_) i
      · have h := hf.left (c + 1) c r.val r.val
        simp [Gate.lineX, h]
        grind
      · simp [Gate.lineX, endSumX, endsX, ends]
        grind
  | zE i c =>
    have hd := hf.horizontal r.val 3 i c.succ (by norm_num)
    have ha := hf.spread_three r.val i c
    simp only [Gate.layer, Gate.anc, Gate.data, ancQubit, effectX] at hd ha ⊢
    cases x <;> cases y
    · simp [Gate.lineX]
    · simp [Gate.lineX, endSumX, endsX, ends, hd]
    · rw [show 5 * r.val + (2 : Fin 4).val + 1 = 5 * r.val + 3 from rfl, ha]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Gate.lineX, hf.right]
      · simp [Gate.lineX, endSumX, endsX, ends]
    · simp [Gate.lineX, endSumX, endsX, hd, ha]
      grind
  | zS i c =>
    have hd := hf.vertical r.val 4 i c (by norm_num)
    have ha := IsEndSumX.spread_four (f := f) r.val (i.castSucc, c)
    simp only [Gate.layer, Gate.anc, Gate.data, ancQubit, effectX] at hd ha ⊢
    cases x <;> cases y <;> simp [Gate.lineX, endSumX, endsX, ends, hd, ha]

/-- **The effect of an error on a resting boundary qubit** is the sum of the weight over the ends of
its line. -/
theorem IsEndSumX.effect_rest (hf : IsEndSumX m δ f) (r : Fin T) (ρ : Rest m C) :
    effectX δ f (5 * r.val + ρ.layer.val + 1) (Sum.elim Sum.inl (ancQubit r) ρ.qubit) =
      (ρ.lineX r).elim 0 (endSumX δ) := by
  have hl := hf.left
  have hr := hf.right
  cases ρ with
  | xW i => simp [Rest.layer, Rest.qubit, Rest.lineX, ancQubit, effectX, endSumX, endsX, ends]
  | xE i => simp [Rest.layer, Rest.qubit, Rest.lineX, ancQubit, effectX, endSumX, endsX, ends]
  | zN c =>
    have h := hf.spread_one r.val 0 c
    have h1 := hl c (c + 1) r.val r.val
    simpa [Rest.layer, Rest.qubit, Rest.lineX, ancQubit, effectX, h1,
      CharTwo.add_self_eq_zero] using h
  | zS c => exact IsEndSumX.spread_four (f := f) r.val (Fin.last m, c)
  | dN c =>
    have h := hf.horizontal r.val 1 (Fin.last m) c (by norm_num)
    simpa [Rest.layer, Rest.qubit, Rest.lineX, effectX, endSumX, endsX, ends] using h
  | dW i =>
    have h := hf.horizontal r.val 2 i (Fin.last C) (by norm_num)
    simpa [Rest.layer, Rest.qubit, Rest.lineX, effectX, endSumX, endsX, ends] using h
  | dE i =>
    have h := hf.horizontal r.val 3 i 0 (by norm_num)
    simpa [Rest.layer, Rest.qubit, Rest.lineX, effectX, endSumX, endsX, ends] using h
  | dS c =>
    have h := hf.horizontal r.val 4 0 c (by norm_num)
    simpa [Rest.layer, Rest.qubit, Rest.lineX, effectX, endSumX, endsX, ends] using h

/-- **The effect of any single error is the sum of the weight over the ends of its line.** -/
theorem IsEndSumX.effect_fault (hf : IsEndSumX m δ f) {cyc : Cycle} (μ : Fault cyc m C T) :
    μ.pauliX.z ⬝ᵥ effectX δ f μ.layer = μ.lineX.elim 0 (endSumX δ) := by
  cases μ with
  | idle r i q τ =>
    simp only [Fault.pauliX, Fault.pauli, Fault.layer, Fault.lineX, toPauli_z_dotProduct]
    split_ifs
    · exact hf.effect_data_zero r.castSucc q
    · rfl
  | prep r i a =>
    simp only [Fault.pauliX, Fault.pauli, Fault.layer, Fault.lineX, toPauli_z_dotProduct,
      hf.effect_anc_zero]
    rcases a with a | a <;> simp [ancFlip, hasZ, ancLineX]
  | before r i a τ =>
    simp only [Fault.pauliX, Fault.pauli, Fault.layer, Fault.lineX, toPauli_z_dotProduct,
      hf.effect_anc_zero]
    split_ifs <;> rfl
  | cnot r g τ =>
    simp only [Fault.pauliX, Fault.pauli, Fault.layer, Fault.lineX, GenPauli.mul_z, add_dotProduct,
      optPauli_z_dotProduct]
    exact hf.effect_gate r g _ _
  | rest r ρ τ =>
    simp only [Fault.pauliX, Fault.pauli, Fault.layer, Fault.lineX, toPauli_z_dotProduct,
      hf.effect_rest]
    split_ifs <;> rfl
  | after r i a τ =>
    simp only [Fault.pauliX, Fault.pauli, Fault.layer, Fault.lineX, toPauli_z_dotProduct,
      effectX_anc_four]
    split_ifs <;> rfl
  | outcome r a =>
    simp only [Fault.pauliX, Fault.pauli, Fault.layer, Fault.lineX, toPauli_z_dotProduct,
      effectX_anc_four]
    rcases a with a | a <;> simp [ancFlip, hasZ, ancLineX]
  | final q =>
    simp only [Fault.pauliX, Fault.layer, Fault.lineX, toPauli_z_dotProduct]
    exact hf.effect_data_zero (Fin.last T) q

end Effect

/-! ### Detection events and the logical readout -/

/-- The vertex of the detection event `(t, a)` of the `X`-check `a = (i, c)`: row `c`, column
`i + 1`. -/
def vtxX (d : Fin (T + 1) × XCheck m C) : Vertex C m T := vtx (d.1, d.2.swap)

/-- The effect of a `Z` error on a detection event is a sum over line ends. -/
theorem isEndSumX_event (d : Fin (T + 1) × XCheck m C) :
    IsEndSumX m (eventWeight ((d.1, d.2.swap) : Fin (T + 1) × ZCheck C m))
      ((sched m C).swap.eventZ d.1.val d.2) where
  horizontal r j i c hj := by
    obtain ⟨t, i', c'⟩ := d
    have h0 : xData (i', c') 0 = some (Sum.inl (i, c)) ↔ i.val = i'.val ∧ c.val = c'.val := by
      simp [xData_north, Fin.ext_iff, eq_comm]
    have h3 : xData (i', c') 3 = some (Sum.inl (i, c)) ↔ i.val = i'.val + 1 ∧ c.val = c'.val := by
      simp [xData_south, Fin.ext_iff, eq_comm]
    have h1 : ¬ xData (i', c') 1 = some (Sum.inl (i, c)) := by simp [xData_eq_some_iff]
    have h2 : ¬ xData (i', c') 2 = some (Sum.inl (i, c)) := by simp [xData_eq_some_iff]
    rw [eventZ_layer _ _ _ _ _ hj, Fin.sum_univ_four]
    change (if xData (i', c') 0 = _ ∧ _ then _ else _) + (if xData (i', c') 1 = _ ∧ _ then _ else _)
      + (if xData (i', c') 2 = _ ∧ _ then _ else _) + (if xData (i', c') 3 = _ ∧ _ then _ else _) =
      _
    simp only [h0, h1, h2, h3, eventWeight, Prod.swap, false_and, ite_false]
    grind
  vertical r j i c hj := by
    obtain ⟨t, i', c'⟩ := d
    have h1 : xData (i', c') 1 = some (Sum.inr (i, c)) ↔ i.val = i'.val ∧ c.val + 1 = c'.val := by
      rw [xData_eq_some_iff]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, r, h, h'⟩ | ⟨h, -⟩ | ⟨h, -⟩)
        · exact absurd h (by decide)
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
          simp only at h
          rw [h, h'.1, h'.2]
          exact ⟨rfl, rfl⟩
        all_goals exact absurd h (by decide)
      · rintro ⟨h, h'⟩
        refine Or.inr (Or.inl ⟨rfl, c, Fin.ext h'.symm, ?_⟩)
        rw [Fin.ext h]
    have h2 : xData (i', c') 2 = some (Sum.inr (i, c)) ↔ i.val = i'.val ∧ c.val = c'.val := by
      rw [xData_eq_some_iff]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, r, h, h'⟩ | ⟨h, -⟩)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
          simp only at h
          rw [h, h'.1, h'.2]
          exact ⟨rfl, rfl⟩
        · exact absurd h (by decide)
      · rintro ⟨h, h'⟩
        refine Or.inr (Or.inr (Or.inl ⟨rfl, c, Fin.ext h'.symm, ?_⟩))
        rw [Fin.ext h]
    have h0 : ¬ xData (i', c') 0 = some (Sum.inr (i, c)) := by simp [xData_north]
    have h3 : ¬ xData (i', c') 3 = some (Sum.inr (i, c)) := by simp [xData_south]
    rw [eventZ_layer _ _ _ _ _ hj, Fin.sum_univ_four]
    change (if xData (i', c') 0 = _ ∧ _ then _ else _) + (if xData (i', c') 1 = _ ∧ _ then _ else _)
      + (if xData (i', c') 2 = _ ∧ _ then _ else _) + (if xData (i', c') 3 = _ ∧ _ then _ else _) =
      _
    simp only [h0, h1, h2, h3, eventWeight, Prod.swap, false_and, ite_false]
    grind
  left i i' t t' := by simp [eventWeight]
  right i t := by
    have := d.2.1.isLt
    simp only [eventWeight, Prod.swap]
    rw [ite_eq_right (by omega)]

/-- The effect of a `Z` error on the logical readout is a sum over line ends, counting the ends on
the left boundary. -/
theorem isEndSumX_firstRow :
    IsEndSumX m (fun _ c _ => if c = 0 then 1 else 0) (fun _ => firstRow (m := m) (C := C)) where
  horizontal r j i c _ := by simp [firstRow]
  vertical r j i c _ := by simp [firstRow]
  left i i' t t' := rfl
  right i t := by simp

theorem endSumX_eventWeight (d : Fin (T + 1) × XCheck m C) (e : Line C m T) :
    endSumX (eventWeight ((d.1, d.2.swap) : Fin (T + 1) × ZCheck C m)) e =
      Fowler.lineInc endsX e (vtxX d) := by
  simp only [endSumX, eventWeight, Fowler.lineInc, vtxX, vtx, Prod.ext_iff, Fin.ext_iff,
    Fin.val_succ, Fin.val_castSucc]

theorem endSumX_left (e : Line C m T) :
    endSumX (fun _ c _ => if c = 0 then 1 else 0) e =
      ∑ v : Vertex C m T with IsLeft v, Fowler.lineInc endsX e v := by
  simp only [endSumX, Fowler.lineInc, sum_add_distrib, sum_ite_eq, mem_filter, mem_univ,
    true_and, IsLeft, Fin.ext_iff, Fin.val_zero]

/-! ### The detector error model -/

variable (O : Serialization (Data m C) (XCheck m C) (ZCheck m C) T) (cyc : Cycle)

/-- **A single error triggers exactly the detection events of the `X`-checks at the ends of its
line.** -/
theorem demX_H_eq (d : Fin (T + 1) × XCheck m C) (μ : Fault cyc m C T) :
    (dem (circuitX O) (detectorsX O) (faultModelX O cyc)).H d μ =
      μ.lineX.elim 0 fun e => Fowler.lineInc endsX e (vtxX d) := by
  have h1 : (dem (circuitX O) (detectorsX O) (faultModelX O cyc)).H d μ =
      (sched m C).eventRowX O d.1 d.2 ⬝ᵥ
        (circuitX O).pauliFlipVec ((sched m C).layerFinX O μ.layer) μ.pauliX := by
    refine (dem_H_apply (circuitX O) (detectorsX O) (faultModelX O cyc) d μ).trans ?_
    change (sched m C).eventRowX O d.1 d.2 ⬝ᵥ (_ + (0 : Fin (circuitX O).numMeas → F2)) = _
    rw [add_zero]
    rfl
  have h2 := (isEndSumX_event d).effect_fault μ
  rw [funext (endSumX_eventWeight d)] at h2
  refine h1.trans ?_
  rw [eventRowX_dotProduct _ O _ _ μ.layer_le, ← h2]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, effectX, add_assoc]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
  rw [add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_) rfl
  rw [Finset.sum_eq_single d.2.1 (fun i _ hi => ?_) (by simp),
    Finset.sum_eq_single d.2.2 (fun c _ hc => ?_) (by simp)]
  · change _ = μ.pauliX.z (xa r d.2) * _
    by_cases hκ : μ.layer ≤ 5 * r.val + 4 <;> simp [eventWeight, hκ, eq_comm]
  · have hc' : c.val ≠ d.2.2.val := fun h => hc (Fin.ext h)
    simp [eventWeight, hc']
  · have hi' : i.val ≠ d.2.1.val := fun h => hi (Fin.ext h)
    simp [eventWeight, hi']

/-- **A single error flips the logical `X` readout exactly if its line ends on the left
boundary.** -/
theorem demX_L_eq (u : Unit) (μ : Fault cyc m C T) :
    (dem (circuitX O) (detectorsX O) (faultModelX O cyc)).L u μ =
      μ.lineX.elim 0 fun e => ∑ v with IsLeft v, Fowler.lineInc endsX e v := by
  have h1 : (dem (circuitX O) (detectorsX O) (faultModelX O cyc)).L u μ =
      (sched m C).readoutRowX O firstRow ⬝ᵥ
        (circuitX O).pauliFlipVec ((sched m C).layerFinX O μ.layer) μ.pauliX := by
    refine (dem_L_apply (circuitX O) (detectorsX O) (faultModelX O cyc) u μ).trans ?_
    change (sched m C).readoutRowX O firstRow ⬝ᵥ (_ + (0 : Fin (circuitX O).numMeas → F2)) = _
    rw [add_zero]
    rfl
  have h2 := (isEndSumX_firstRow (m := m) (C := C)).effect_fault μ
  rw [funext (endSumX_left (m := m) (C := C) (T := T))] at h2
  refine h1.trans ?_
  rw [readoutRowX_dotProduct _ O _ μ.layer_le, ← h2]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, effectX]
  simp

end PlanarCode
