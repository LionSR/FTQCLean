/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.LayeredCircuit

/-!
# The effect of an error, step by step

An error before a step of a circuit of `CNOT` gates and Pauli measurements flips some measurement
outcomes (Fowler `1206.0800`, p. 2). This file follows the parity of the flipped outcomes in a mask
`w` through the circuit: a gate replaces the error by its image, and a measurement adds the outcome
that the error flips. If all gates between two layers leave the error unchanged, then the parity is
the sum over the measurements between the layers and the parity from the second layer on.

## Main definitions

* `FlatCircuit.flipParity c w s E`: the parity, over the mask `w`, of the outcomes flipped by the
  error `E` before step `s`.
* `ParallelSched.Serialization.flat O I`: the circuit with the instruction `I σ` in the slot `σ`.
* `ParallelSched.maskAt O w σ`: the value of the mask `w` at the measurement in the slot `σ`.

## Main results

* `FlatCircuit.flipParity_gate`, `FlatCircuit.flipParity_mpp`: one step.
* `ParallelSched.flipParity_layer`: from one layer to a later one, for an unchanged error.
-/

open Matrix Finset

namespace FlatCircuit

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The parity, over the measurements in the mask `w`, of the outcomes that the error `E` before
step `s` flips. -/
def flipParity (c : FlatCircuit Q) (w : Fin c.numMeas → F2) (s : ℕ) (E : Pauli Q) : F2 :=
  ∑ m, w m * if s ≤ (c.measStep m).val then
    Symp.form (c.cliffordBetween s (c.measStep m).val E).toSymp (c.measPauli m).toSymp else 0

variable (c : FlatCircuit Q) (w : Fin c.numMeas → F2)

theorem dotProduct_pauliFlipVec (s : Fin (c.length + 1)) (E : Pauli Q) :
    w ⬝ᵥ c.pauliFlipVec s E = c.flipParity w s.val E := rfl

theorem flipParity_mul (s : ℕ) (E E' : Pauli Q) :
    c.flipParity w s (E * E') = c.flipParity w s E + c.flipParity w s E' := by
  rw [flipParity, flipParity, flipParity, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [map_mul, GenPauli.toSymp_mul, map_add, LinearMap.add_apply, mul_add]
  · simp

/-- Only the `X` part and the `Z` part of the error count. -/
theorem flipParity_congr (s : ℕ) {E E' : Pauli Q} (hx : E.x = E'.x) (hz : E.z = E'.z) :
    c.flipParity w s E = c.flipParity w s E' := by
  have h : E.toSymp = E'.toSymp := by simp only [GenPauli.toSymp, hx, hz]
  refine sum_congr rfl fun m _ => ?_
  rw [PauliAut.toSymp_apply, PauliAut.toSymp_apply, h]

/-- An error after the last instruction flips nothing. -/
theorem flipParity_of_length_le {s : ℕ} (hs : c.length ≤ s) (E : Pauli Q) :
    c.flipParity w s E = 0 :=
  sum_eq_zero fun m _ => by
    rw [ite_eq_right (not_le.2 ((c.measStep m).isLt.trans_le hs)), mul_zero]

/-- **An error before a gate** has the same effect as its image after the gate. -/
theorem flipParity_gate {s : ℕ} (hs : s < c.length) {g : CliffordGate Q} (hg : c[s] = .gate g)
    (E : Pauli Q) : c.flipParity w s E = c.flipParity w (s + 1) (g.toPauliAut E) := by
  refine sum_congr rfl fun m _ => ?_
  have hne : (c.measStep m).val ≠ s := by
    intro h
    have h1 := getElem_measStep c m
    simp only [h, hg] at h1
    cases h1
  have h1 : c.cliffordBetween s (s + 1) = g.toPauliAut := by
    rw [cliffordBetween_succ_right c s hs, hg, cliffordBetween_self, mul_one]
    rfl
  by_cases h : s ≤ (c.measStep m).val
  · rw [ite_eq_left h, ite_eq_left (by omega : s + 1 ≤ (c.measStep m).val), ← h1,
      ← PauliAut.mul_apply, cliffordBetween_mul_cliffordBetween]
  · rw [ite_eq_right h, ite_eq_right (by omega : ¬ s + 1 ≤ (c.measStep m).val)]

/-- **An error before a measurement** flips its outcome if it anticommutes with the measured
operator, and has the same effect as after the measurement on all other outcomes. -/
theorem flipParity_mpp {s : ℕ} (hs : s < c.length) {P : Pauli Q} (hP : c[s] = .mpp P)
    (E : Pauli Q) :
    c.flipParity w s E = (∑ m, if (c.measStep m).val = s then w m else 0) *
      Symp.form E.toSymp P.toSymp + c.flipParity w (s + 1) E := by
  rw [flipParity, flipParity, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : (c.measStep m).val = s
  · have h1 := getElem_measStep c m
    simp only [hm, hP, CircuitInstr.mpp.injEq] at h1
    rw [ite_eq_left hm.ge, ite_eq_left hm, ite_eq_right (by omega), hm, cliffordBetween_self, h1]
    simp
  · have h1 : c.cliffordBetween s (s + 1) = 1 := by
      rw [cliffordBetween_succ_right c s hs, hP, cliffordBetween_self, mul_one]
      rfl
    rw [ite_eq_right hm, zero_mul, zero_add]
    by_cases h : s ≤ (c.measStep m).val
    · rw [ite_eq_left h, ite_eq_left (by omega : s + 1 ≤ (c.measStep m).val),
        ← cliffordBetween_mul_cliffordBetween c s (s + 1), h1, mul_one]
    · rw [ite_eq_right h, ite_eq_right (by omega : ¬ s + 1 ≤ (c.measStep m).val)]

end FlatCircuit

namespace ParallelSched

open FlatCircuit

variable {V A B : Type} {T : ℕ} [Fintype V] [Fintype A] [Fintype B] (O : Serialization V A B T)
variable {Q : Type}

/-- The circuit with the instruction `I σ` in the slot `σ`, in the order `O`. -/
def Serialization.flat (I : Slot V A B T → CircuitInstr Q) : FlatCircuit Q :=
  List.ofFn fun i : Fin (Fintype.card (Slot V A B T)) => I (O.pos.symm i)

variable (I : Slot V A B T → CircuitInstr Q)

@[simp] theorem Serialization.length_flat : (O.flat I).length = Fintype.card (Slot V A B T) := by
  simp only [Serialization.flat, List.length_ofFn]

theorem Serialization.getElem_flat_code (σ : Slot V A B T) (h : O.code σ < (O.flat I).length) :
    (O.flat I)[O.code σ] = I σ := by
  simp [Serialization.flat, Serialization.code]

/-- The start of layer `κ`, as a step of the circuit. -/
def Serialization.start (κ : ℕ) : Fin ((O.flat I).length + 1) :=
  ⟨layerStep O κ, by
    rw [Serialization.length_flat]; exact Nat.lt_succ_of_le (layerStep_le_card O κ)⟩

theorem Serialization.exists_code_eq {s : ℕ} (hs : s < Fintype.card (Slot V A B T)) :
    ∃ σ : Slot V A B T, O.code σ = s :=
  ⟨O.pos.symm ⟨s, hs⟩, by simp [Serialization.code]⟩

theorem layerStep_mono {κ κ' : ℕ} (h : κ ≤ κ') : layerStep O κ ≤ layerStep O κ' :=
  card_le_card fun σ hσ => by
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    omega

/-- All instructions belong to the layers `0, …, 5 T`. -/
theorem layerStep_last : layerStep O (5 * T + 1) = Fintype.card (Slot V A B T) := by
  rw [layerStep, filter_true_of_mem, card_univ]
  rintro (⟨r, ⟨a, k⟩ | ⟨b, k⟩ | a | b⟩ | q) - <;> simp only [time] <;> omega

variable {I} [DecidableEq Q] [Fintype Q]

/-- The value of the mask `w` at the measurement in the slot `σ`, and zero if the slot contains a
gate. -/
def maskAt (w : Fin (O.flat I).numMeas → F2) (σ : Slot V A B T) : F2 :=
  ∑ m, if ((O.flat I).measStep m).val = O.code σ then w m else 0

/-- The slot of a measurement. -/
def slotOf (m : Fin (O.flat I).numMeas) : Slot V A B T :=
  O.pos.symm ⟨((O.flat I).measStep m).val,
    ((O.flat I).measStep m).isLt.trans_eq (O.length_flat I)⟩

omit [DecidableEq Q] [Fintype Q] in
theorem code_slotOf (m : Fin (O.flat I).numMeas) :
    O.code (slotOf O m) = ((O.flat I).measStep m).val := by
  simp [slotOf, Serialization.code]

omit [DecidableEq Q] [Fintype Q] in
theorem apply_slotOf (m : Fin (O.flat I).numMeas) :
    I (slotOf O m) = .mpp ((O.flat I).measPauli m) := by
  rw [← getElem_measStep]
  have h := O.getElem_flat_code I (slotOf O m) (by rw [code_slotOf]; exact Fin.isLt _)
  simp only [code_slotOf] at h
  exact h.symm

omit [DecidableEq Q] [Fintype Q] in
theorem maskAt_slotOf (w : Fin (O.flat I).numMeas → F2) (m : Fin (O.flat I).numMeas) :
    maskAt O w (slotOf O m) = w m := by
  rw [maskAt, sum_eq_single m]
  · rw [code_slotOf, ite_eq_left rfl]
  · intro m' _ hm'
    rw [code_slotOf, ite_eq_right fun h => hm' (measStep_injective _ (Fin.ext h))]
  · exact fun h => absurd (mem_univ m) h

omit [DecidableEq Q] [Fintype Q] in
theorem exists_slotOf_eq {σ : Slot V A B T} {P : Pauli Q} (h : I σ = .mpp P) :
    ∃ m : Fin (O.flat I).numMeas, slotOf O m = σ := by
  have hlt : O.code σ < (O.flat I).length := (O.code_lt σ).trans_eq (O.length_flat I).symm
  obtain ⟨m, hm⟩ := exists_measStep_eq (O.flat I) (k := ⟨O.code σ, hlt⟩)
    ((O.getElem_flat_code I σ hlt).trans h)
  exact ⟨m, O.code_injective (by rw [code_slotOf, hm.1])⟩

/-- The outcome that the error `E` flips in the slot `σ`, weighted by the mask. -/
def slotFlip (w : Fin (O.flat I).numMeas → F2) (E : Pauli Q) (σ : Slot V A B T) : F2 :=
  match I σ with
  | .gate _ => 0
  | .mpp P => maskAt O w σ * Symp.form E.toSymp P.toSymp

variable (w : Fin (O.flat I).numMeas → F2)

/-- **The effect of an error that the gates between two steps do not change** is the sum over the
measurements between the steps, plus the effect from the second step on. -/
theorem flipParity_steps (E : Pauli Q) {s₂ : ℕ} (hs₂ : s₂ ≤ Fintype.card (Slot V A B T)) :
    ∀ {s₁ : ℕ}, s₁ ≤ s₂ →
      (∀ σ g, s₁ ≤ O.code σ → O.code σ < s₂ → I σ = .gate g → g.toPauliAut E = E) →
      (O.flat I).flipParity w s₁ E =
        ∑ σ, (if s₁ ≤ O.code σ ∧ O.code σ < s₂ then slotFlip O w E σ else 0) +
          (O.flat I).flipParity w s₂ E := by
  intro s₁ h
  induction h using Nat.decreasingInduction with
  | self =>
    intro _
    rw [sum_eq_zero fun σ _ => ite_eq_right (by omega), zero_add]
  | of_succ s₁ h ih =>
    intro hfix
    obtain ⟨σ₀, hσ₀⟩ := O.exists_code_eq (h.trans_le hs₂)
    have hlt : s₁ < (O.flat I).length := (h.trans_le hs₂).trans_eq (O.length_flat I).symm
    have hget : (O.flat I)[s₁] = I σ₀ := by
      have h1 := O.getElem_flat_code I σ₀ (hσ₀ ▸ hlt)
      simpa only [hσ₀] using h1
    have ih' := ih fun σ g h1 h2 => hfix σ g (by omega) h2
    have hsum : ∑ σ, (if s₁ ≤ O.code σ ∧ O.code σ < s₂ then slotFlip O w E σ else 0) =
        slotFlip O w E σ₀ +
          ∑ σ, if s₁ + 1 ≤ O.code σ ∧ O.code σ < s₂ then slotFlip O w E σ else 0 := by
      have h1 : slotFlip O w E σ₀ = ∑ σ, if O.code σ = s₁ then slotFlip O w E σ else 0 := by
        rw [sum_eq_single σ₀]
        · rw [ite_eq_left hσ₀]
        · exact fun σ _ hσ => ite_eq_right fun h2 => hσ (O.code_injective (h2.trans hσ₀.symm))
        · exact fun h2 => absurd (mem_univ _) h2
      rw [h1, ← sum_add_distrib]
      refine sum_congr rfl fun σ _ => ?_
      by_cases h2 : O.code σ = s₁
      · rw [ite_eq_left (by omega), ite_eq_left h2, ite_eq_right (by omega), add_zero]
      · rw [ite_eq_right h2, zero_add]
        exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
    rw [hsum, add_assoc, ← ih']
    rcases hI : I σ₀ with g | P
    · rw [flipParity_gate _ w hlt (hget.trans hI), hfix σ₀ g hσ₀.ge (hσ₀ ▸ h) hI]
      simp only [slotFlip, hI, zero_add]
    · rw [flipParity_mpp _ w hlt (hget.trans hI)]
      simp only [slotFlip, hI, maskAt, hσ₀]

/-- `flipParity_steps` from the start of layer `κ₁` to the start of layer `κ₂`. -/
theorem flipParity_layer (E : Pauli Q) {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂)
    (hfix : ∀ σ g, κ₁ ≤ time σ → time σ < κ₂ → I σ = .gate g → g.toPauliAut E = E) :
    (O.flat I).flipParity w (layerStep O κ₁) E =
      ∑ σ, (if κ₁ ≤ time σ ∧ time σ < κ₂ then slotFlip O w E σ else 0) +
        (O.flat I).flipParity w (layerStep O κ₂) E := by
  have h1 : ∀ κ σ, O.code σ < layerStep O κ ↔ time σ < κ := fun κ σ => by
    rw [← not_le, ← not_le, layerStep_le_code_iff]
  rw [flipParity_steps O w E (layerStep_le_card O κ₂) (layerStep_mono O hκ) fun σ g h2 h3 =>
    hfix σ g ((layerStep_le_code_iff O κ₁ σ).1 h2) ((h1 κ₂ σ).1 h3)]
  simp only [layerStep_le_code_iff, h1]

/-- The effect of an error that no later gate changes is the sum over the later measurements. -/
theorem flipParity_of_fixed (E : Pauli Q) {κ : ℕ} (hκ : κ ≤ 5 * T + 1)
    (hfix : ∀ σ g, κ ≤ time σ → I σ = .gate g → g.toPauliAut E = E) :
    (O.flat I).flipParity w (layerStep O κ) E =
      ∑ σ, if κ ≤ time σ then slotFlip O w E σ else 0 := by
  rw [flipParity_layer O w E hκ fun σ g h1 _ => hfix σ g h1, layerStep_last,
    flipParity_of_length_le _ _ (O.length_flat I).le, add_zero]
  refine sum_congr rfl fun σ _ => ite_congr (propext ⟨And.left, fun h => ⟨h, ?_⟩⟩)
    (fun _ => rfl) fun _ => rfl
  rcases σ with ⟨r, ⟨a, k⟩ | ⟨b, k⟩ | a | b⟩ | q <;> simp only [time] <;> omega

end ParallelSched
