/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.ZBack
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# Syndrome extraction with parallel layers of `CNOT` gates

In the surface-code circuits of Fowler (`1206.0800`, Figs. 2 and 3) all stabilizers are measured at
the same time: in every round there are four layers of `CNOT` gates (north, west, east, south), each
layer containing one gate of every check, whether of type `X` or of type `Z`, and the gates of a
layer act on disjoint qubits. This file builds this circuit for a schedule `S` that assigns to every
check and every layer the data qubit on which the ancilla of the check acts, if any.

* The ancilla of an `X`-check starts in `|+⟩`, is the control of its `CNOT` gates and is measured in
  the `X` basis. The ancilla of a `Z`-check starts in `|0⟩`, is the target of its `CNOT` gates and
  is measured in the `Z` basis. Every round uses fresh ancillas. Ancillas that are measured without
  being reset, the outcome of a round being compared with the previous outcome of the same ancilla,
  give the same distribution of detection events and logical readout (`PlanarCode.outcomeLawR_eq`).
  After the last round every data qubit is measured in the `Z` basis.
* A flat circuit is a list of instructions. The gates of one layer are listed in an arbitrary order:
  a `Serialization` is any order of the instructions in which earlier layers come first, and all
  results hold for every serialization.

## Main definitions

* `ParallelSched V A B`: schedules with four layers, `X`-checks `A` and `Z`-checks `B`.
* `ParallelSched.Slot`, `ParallelSched.time`: the instructions and their layers. Round `r` occupies
  the layers `5 r, …, 5 r + 4`: four layers of gates and one of measurements.
* `ParallelSched.Serialization`, `ParallelSched.circ`: the flat circuit of a serialization.
* `ParallelSched.layerStep O κ`: the step at which layer `κ` starts.
* `ParallelSched.mIdx`: the measurement index of a `Z`-type measurement.

## Main results

* `ParallelSched.nonempty_serialization`: serializations exist.
* `ParallelSched.layerStep_le_code_iff`: an instruction comes after the start of layer `κ` exactly
  if its layer is at least `κ`.
* `ParallelSched.zR_circ_apply`: the pull-back of a `Z`-type operator as a sum over instructions.
-/

open FlatCircuit

/-- A syndrome-extraction schedule with four parallel layers of `CNOT` gates, for the data qubits
`V`, the `X`-checks `A` and the `Z`-checks `B`. The gates of one layer act on disjoint qubits. -/
structure ParallelSched (V A B : Type) where
  /-- The data qubit on which the ancilla of an `X`-check acts in a layer, if any. -/
  sX : A → Fin 4 → Option V
  /-- The data qubit on which the ancilla of a `Z`-check acts in a layer, if any. -/
  sZ : B → Fin 4 → Option V
  /-- Two `X`-checks never use the same data qubit in the same layer. -/
  eq_of_sX : ∀ {a a' k q}, sX a k = some q → sX a' k = some q → a = a'
  /-- Two `Z`-checks never use the same data qubit in the same layer. -/
  eq_of_sZ : ∀ {b b' k q}, sZ b k = some q → sZ b' k = some q → b = b'
  /-- An `X`-check and a `Z`-check never use the same data qubit in the same layer. -/
  sX_ne_sZ : ∀ {a b k q}, sX a k = some q → sZ b k ≠ some q

namespace ParallelSched

variable {V A B : Type}

/-- The qubits: the data qubits and the ancillas of the `X`-checks and of the `Z`-checks in every
round. -/
abbrev Qb (V A B : Type) (T : ℕ) : Type := V ⊕ (Fin T × A) ⊕ (Fin T × B)

/-- The instructions of one round: the slots `(a, k)` of the `X`-checks and `(b, k)` of the
`Z`-checks in layer `k`, and the measurements of the ancillas. -/
abbrev RSlot (A B : Type) : Type := (A × Fin 4) ⊕ (B × Fin 4) ⊕ A ⊕ B

/-- The instructions: those of the `T` rounds and the final readout of every data qubit. -/
abbrev Slot (V A B : Type) (T : ℕ) : Type := (Fin T × RSlot A B) ⊕ V

variable {T : ℕ}

/-- The data qubit `q`. -/
abbrev dq (q : V) : Qb V A B T := Sum.inl q

/-- The ancilla of the `X`-check `a` in round `r`. -/
abbrev xa (r : Fin T) (a : A) : Qb V A B T := Sum.inr (Sum.inl (r, a))

/-- The ancilla of the `Z`-check `b` in round `r`. -/
abbrev zb (r : Fin T) (b : B) : Qb V A B T := Sum.inr (Sum.inr (r, b))

/-- The slot of the `X`-check `a` in layer `k` of round `r`. -/
abbrev xSlot (r : Fin T) (a : A) (k : Fin 4) : Slot V A B T := Sum.inl (r, Sum.inl (a, k))

/-- The slot of the `Z`-check `b` in layer `k` of round `r`. -/
abbrev zSlot (r : Fin T) (b : B) (k : Fin 4) : Slot V A B T :=
  Sum.inl (r, Sum.inr (Sum.inl (b, k)))

/-- The measurement of the ancilla of the `X`-check `a` in round `r`. -/
abbrev xMeas (r : Fin T) (a : A) : Slot V A B T := Sum.inl (r, Sum.inr (Sum.inr (Sum.inl a)))

/-- The measurement of the ancilla of the `Z`-check `b` in round `r`. -/
abbrev zMeas (r : Fin T) (b : B) : Slot V A B T := Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b)))

/-- The layer of an instruction: round `r` has the gate layers `5 r, …, 5 r + 3` and the
measurement layer `5 r + 4`; the final readout is layer `5 T`. -/
def time : Slot V A B T → ℕ
  | Sum.inl (r, Sum.inl (_, k)) => 5 * r.val + k.val
  | Sum.inl (r, Sum.inr (Sum.inl (_, k))) => 5 * r.val + k.val
  | Sum.inl (r, Sum.inr (Sum.inr _)) => 5 * r.val + 4
  | Sum.inr _ => 5 * T

section Serialization

variable [Fintype V] [Fintype A] [Fintype B]

variable (V A B T) in
/-- A **serialization** of the layers: an order of the instructions in which every instruction comes
after all instructions of earlier layers. The order within a layer is arbitrary. -/
structure Serialization where
  /-- The position of every instruction. -/
  pos : Slot V A B T ≃ Fin (Fintype.card (Slot V A B T))
  /-- Earlier layers come first. -/
  pos_lt : ∀ σ σ', time σ < time σ' → pos σ < pos σ'

variable (V A B T) in
/-- Serializations exist: order the instructions by their layers and break ties arbitrarily. -/
theorem nonempty_serialization : Nonempty (Serialization V A B T) := by
  classical
  let f : Slot V A B T → ℕ ×ₗ Fin (Fintype.card (Slot V A B T)) :=
    fun σ => toLex (time σ, Fintype.equivFin _ σ)
  have hf : Function.Injective f := fun σ σ' h =>
    (Fintype.equivFin _).injective (congrArg (fun x => (ofLex x).2) h)
  let I : Finset (ℕ ×ₗ Fin (Fintype.card (Slot V A B T))) := Finset.univ.image f
  have hI : I.card = Fintype.card (Slot V A B T) := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  let g : Slot V A B T ≃ I :=
    Equiv.ofBijective (fun σ => ⟨f σ, Finset.mem_image_of_mem f (Finset.mem_univ σ)⟩)
      ⟨fun σ σ' h => hf (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
        obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨σ, rfl⟩⟩
  refine ⟨⟨g.trans (I.orderIsoOfFin hI).symm.toEquiv, fun σ σ' h => ?_⟩⟩
  refine (I.orderIsoOfFin hI).symm.lt_iff_lt.2 ?_
  exact (Prod.Lex.lt_iff).2 (Or.inl h)

variable (O : Serialization V A B T)

/-- The step of an instruction. -/
def Serialization.code (σ : Slot V A B T) : ℕ := (O.pos σ).val

theorem Serialization.code_lt (σ : Slot V A B T) :
    O.code σ < Fintype.card (Slot V A B T) := (O.pos σ).isLt

theorem Serialization.code_injective : Function.Injective O.code :=
  fun _ _ h => O.pos.injective (Fin.ext h)

theorem Serialization.code_lt_code {σ σ' : Slot V A B T} (h : time σ < time σ') :
    O.code σ < O.code σ' := O.pos_lt σ σ' h

/-- The step at which layer `κ` starts: the number of instructions of earlier layers. -/
def layerStep (_O : Serialization V A B T) (κ : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Slot V A B T => time σ < κ).card

theorem layerStep_le_card (κ : ℕ) : layerStep O κ ≤ Fintype.card (Slot V A B T) :=
  Finset.card_le_univ _

/-- An instruction comes after the start of layer `κ` exactly if its layer is at least `κ`. -/
theorem layerStep_le_code_iff (κ : ℕ) (σ : Slot V A B T) :
    layerStep O κ ≤ O.code σ ↔ κ ≤ time σ := by
  classical
  have hcard : ∀ s : Finset (Slot V A B T), (s.image O.code).card = s.card := fun s =>
    Finset.card_image_of_injective _ O.code_injective
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hsub : Finset.range (O.code σ + 1) ⊆
        (Finset.univ.filter fun σ' : Slot V A B T => time σ' < κ).image O.code := by
      intro n hn
      have hn' := Finset.mem_range.1 hn
      have hlt' : n < Fintype.card (Slot V A B T) := by have := O.code_lt σ; omega
      refine Finset.mem_image.2 ⟨O.pos.symm ⟨n, hlt'⟩, ?_, by simp [Serialization.code]⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_lt ?_ hlt⟩
      by_contra hc
      have h1 := O.code_lt_code (not_le.1 hc)
      simp only [Serialization.code, Equiv.apply_symm_apply] at h1 hn'
      omega
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_range, hcard] at h2
    unfold layerStep at h
    omega
  · intro h
    have hsub : (Finset.univ.filter fun σ' : Slot V A B T => time σ' < κ).image O.code ⊆
        Finset.range (O.code σ) := by
      intro n hn
      obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_range.2 (O.code_lt_code (lt_of_lt_of_le (Finset.mem_filter.1 hσ').2 h))
    have h2 := Finset.card_le_card hsub
    rwa [Finset.card_range, hcard] at h2

end Serialization

/-! ### The circuit -/

variable [DecidableEq V] [DecidableEq A] [DecidableEq B] (S : ParallelSched V A B)

/-- The instruction in a slot. A check without data qubit in a layer does nothing in this layer. -/
def slotInstr : Slot V A B T → CircuitInstr (Qb V A B T)
  | Sum.inl (r, Sum.inl (a, k)) =>
      match S.sX a k with
      | some q => .gate (.CNOT (xa r a) (dq q) Sum.inr_ne_inl)
      | none => .gate (.pauli 1)
  | Sum.inl (r, Sum.inr (Sum.inl (b, k))) =>
      match S.sZ b k with
      | some q => .gate (.CNOT (dq q) (zb r b) Sum.inl_ne_inr)
      | none => .gate (.pauli 1)
  | Sum.inl (r, Sum.inr (Sum.inr (Sum.inl a))) => .mpp (Pauli.X (xa r a))
  | Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b))) => .mpp (Pauli.Z (zb r b))
  | Sum.inr q => .mpp (Pauli.Z (dq q))

variable [Fintype V] [Fintype A] [Fintype B] (O : Serialization V A B T)

/-- The flat circuit of the `T` rounds of parallel syndrome extraction. -/
def circ : FlatCircuit (Qb V A B T) :=
  List.ofFn fun i : Fin (Fintype.card (Slot V A B T)) => S.slotInstr (O.pos.symm i)

@[simp] theorem length_circ : (S.circ O).length = Fintype.card (Slot V A B T) := by
  simp only [circ, List.length_ofFn]

/-- The instruction at the step of a slot is the instruction of the slot. -/
theorem getElem_circ_code (σ : Slot V A B T) (h : O.code σ < (S.circ O).length) :
    (S.circ O)[O.code σ] = S.slotInstr σ := by
  simp [circ, Serialization.code]

theorem isZInstr_circ : ∀ instr ∈ S.circ O, instr.IsZInstr := by
  intro instr h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
  rcases O.pos.symm i with ⟨r, (⟨a, k⟩ | ⟨b, k⟩ | a | b)⟩ | q
  · simp only [slotInstr]; split <;> trivial
  · simp only [slotInstr]; split <;> trivial
  · trivial
  · trivial
  · trivial

theorem ctrlStep_code (e : ℕ) (v : Qb V A B T → F2) (j : Qb V A B T) (σ : Slot V A B T) :
    (S.circ O).ctrlStep j e v (O.code σ) =
      (S.slotInstr σ).ctrlVal j ((S.circ O).zR (O.code σ + 1) (e - (O.code σ + 1)) v) := by
  have hlt : O.code σ < (S.circ O).length := by rw [length_circ]; exact O.code_lt σ
  simp only [ctrlStep, dite_eq_left hlt, getElem_circ_code, Nat.sub_sub]

/-- **Pull-back coordinates as sums over instructions**: coordinate `j` of `Z^v` pulled back from
step `e` to step `s` is `v j` plus the contributions of the `CNOT` gates in between that are
controlled by `j`. -/
theorem zR_circ_apply {s e : ℕ} (hse : s ≤ e) (v : Qb V A B T → F2) (j : Qb V A B T) :
    (S.circ O).zR s (e - s) v j = v j +
      ∑ σ : Slot V A B T, if s ≤ O.code σ ∧ O.code σ < e then
        (S.slotInstr σ).ctrlVal j ((S.circ O).zR (O.code σ + 1) (e - (O.code σ + 1)) v) else 0 := by
  rw [zR_apply]
  congr 1
  have h1 := Finset.sum_Ico_eq_sum_range (fun i => (S.circ O).ctrlStep j (s + (e - s)) v i) s e
  rw [← h1, Nat.add_sub_cancel' hse, ← Finset.sum_filter]
  refine (Finset.sum_bij_ne_zero (fun σ _ _ => O.code σ) ?_ ?_ ?_ ?_).symm
  · intro σ hσ _
    exact Finset.mem_Ico.2 (Finset.mem_filter.1 hσ).2
  · intro σ _ _ σ' _ _ h
    exact O.code_injective h
  · intro i hi hne
    have hlt : i < Fintype.card (Slot V A B T) := by
      by_contra hge
      exact hne (dite_eq_right (by rw [length_circ]; exact hge))
    obtain ⟨σ, rfl⟩ : ∃ σ, O.code σ = i := ⟨O.pos.symm ⟨i, hlt⟩, by simp [Serialization.code]⟩
    refine ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_Ico.1 hi⟩, ?_, rfl⟩
    rwa [ctrlStep_code] at hne
  · intro σ _ _
    exact (S.ctrlStep_code O e v j σ).symm

/-! ### Measurement indices -/

/-- The `Z`-type measurements: the ancilla of the `Z`-check `b` in round `r`, and the final readout
of the data qubit `q`. -/
abbrev MLabel (V B : Type) (T : ℕ) : Type := (Fin T × B) ⊕ V

omit [DecidableEq V] [DecidableEq A] [DecidableEq B] [Fintype V] [Fintype A] [Fintype B] in
variable (A) in
/-- The instruction of a `Z`-type measurement. -/
def MLabel.slot : MLabel V B T → Slot V A B T
  | Sum.inl (r, b) => zMeas r b
  | Sum.inr q => Sum.inr q

variable (A) in
/-- The qubit measured by a `Z`-type measurement. -/
def MLabel.qubit : MLabel V B T → Qb V A B T
  | Sum.inl (r, b) => zb r b
  | Sum.inr q => dq q

omit [DecidableEq V] [DecidableEq A] [DecidableEq B] [Fintype V] [Fintype A] [Fintype B] in
theorem MLabel.slot_injective :
    Function.Injective (MLabel.slot A : MLabel V B T → Slot V A B T) := by
  rintro (⟨r, b⟩ | q) (⟨r', b'⟩ | q') h <;> simp_all [MLabel.slot]

theorem exists_mIdx (ℓ : MLabel V B T) :
    ∃ m : Fin (S.circ O).numMeas, ((S.circ O).measStep m).val = O.code (ℓ.slot A) ∧
      (S.circ O).measPauli m = Pauli.Z (ℓ.qubit A) := by
  have hlt : O.code (ℓ.slot A) < (S.circ O).length := by rw [length_circ]; exact O.code_lt _
  obtain ⟨m, hm, hP⟩ := exists_measStep_eq (S.circ O) (k := ⟨O.code (ℓ.slot A), hlt⟩)
    (P := Pauli.Z (ℓ.qubit A)) (by
      simp only [getElem_circ_code]
      rcases ℓ with ⟨r, b⟩ | q <;> rfl)
  exact ⟨m, congrArg Fin.val hm, hP⟩

/-- The measurement index of a `Z`-type measurement. -/
noncomputable def mIdx (ℓ : MLabel V B T) : Fin (S.circ O).numMeas :=
  Classical.choose (S.exists_mIdx O ℓ)

theorem measStep_mIdx (ℓ : MLabel V B T) :
    ((S.circ O).measStep (S.mIdx O ℓ)).val = O.code (ℓ.slot A) :=
  (Classical.choose_spec (S.exists_mIdx O ℓ)).1

theorem measPauli_mIdx (ℓ : MLabel V B T) :
    (S.circ O).measPauli (S.mIdx O ℓ) = Pauli.Z (ℓ.qubit A) :=
  (Classical.choose_spec (S.exists_mIdx O ℓ)).2

theorem mIdx_injective : Function.Injective (S.mIdx O) := by
  intro ℓ ℓ' h
  have h1 := S.measStep_mIdx O ℓ
  rw [h, measStep_mIdx] at h1
  exact MLabel.slot_injective (O.code_injective h1.symm)

end ParallelSched
