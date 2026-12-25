/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Layout

/-!
# Syndrome extraction with round-dependent schedules

A memory experiment measures the same checks in every round. Lattice surgery, patch growth and
patch splitting change the measured checks from round to round. A *time-varying schedule*
`TSched V T` keeps the layout of a schedule `sh` (the numbers of `X`- and `Z`-checks and of slots,
hence the qubits, the slots and the step indices of the circuit), but lets the data qubit acted on
in slot `k` of a check depend on the round: `tX r a k`, `tZ r b k`. A check whose slots are all
empty in a round is idle: its ancilla is prepared and measured without coupling to the data. The
memory experiment is the constant schedule `TSched.ofSched S T` (`FT/CircuitMemory/Memory.lean`).

All facts about the layout (`CSSExtraction.code`, `CSSExtraction.off`, the order of the steps)
are those of `sh`; this file defines the circuit `circT S` and pulls back `Z`-vectors through it.

## Main definitions

* `TVExtraction.TSched`: a time-varying schedule; `TVExtraction.TSched.ofSched`: a fixed one.
* `TVExtraction.circT`: the circuit.

## Main results

* `TVExtraction.zR_circT_zb`, `zR_circT_dq`, `zR_circT_xa`: the pull-back of `Z`-vectors.
-/

open Matrix FlatCircuit CSSExtraction

namespace TVExtraction

/-- A **time-varying syndrome-extraction schedule** over `T + 1` rounds: the layout `sh` (only its
numbers of checks and slots matter) and, for every round, the data qubit acted on by the ancilla of
each `X`- and `Z`-check in each slot. -/
structure TSched (V : Type) (T : ℕ) where
  /-- The layout: the numbers of `X`-checks, `Z`-checks and slots. -/
  sh : Sched V
  /-- The data qubit acted on by the ancilla of `X`-check `a` in slot `k` of round `r`. -/
  tX : Fin (T + 1) → Fin sh.nX → Fin sh.W → Option V
  /-- The data qubit acted on by the ancilla of `Z`-check `b` in slot `k` of round `r`. -/
  tZ : Fin (T + 1) → Fin sh.nZ → Fin sh.W → Option V

/-- The fixed schedule `S`, in every round. -/
abbrev TSched.ofSched {V : Type} (S : Sched V) (T : ℕ) : TSched V T :=
  ⟨S, fun _ => S.sX, fun _ => S.sZ⟩

namespace TSched

variable {V : Type} {T : ℕ} [DecidableEq V] (S : TSched V T)

/-- The `X`-check vector of check `a` in round `r`. -/
def hX (r : Fin (T + 1)) (a : Fin S.sh.nX) : V → F2 :=
  fun q => ∑ k, if S.tX r a k = some q then 1 else 0

/-- The `Z`-check vector of check `b` in round `r`. -/
def hZ (r : Fin (T + 1)) (b : Fin S.sh.nZ) : V → F2 :=
  fun q => ∑ k, if S.tZ r b k = some q then 1 else 0

end TSched

variable {V : Type} {T : ℕ} {S : TSched V T}

/-! ### The circuit -/

variable [DecidableEq V]

/-- The instruction in a slot. -/
def slotInstr : Slot V S.sh T → CircuitInstr (Qb V S.sh T)
  | Sum.inl (r, Sum.inl (a, k)) =>
      match S.tX r a k with
      | some q => .gate (.CNOT (xa r a) (dq q) (xa_ne_dq r a q))
      | none => idleInstr
  | Sum.inl (r, Sum.inr (Sum.inl (b, k))) =>
      match S.tZ r b k with
      | some q => .gate (.CNOT (dq q) (zb r b) (dq_ne_zb q r b))
      | none => idleInstr
  | Sum.inl (r, Sum.inr (Sum.inr (Sum.inl a))) => .mpp (Pauli.X (xa r a))
  | Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b))) => .mpp (Pauli.Z (zb r b))
  | Sum.inr q => .mpp (Pauli.Z (dq q))

variable [Fintype V]

variable (S) in
/-- **The flat circuit of `T + 1` rounds of time-varying syndrome extraction**, followed by the
transversal `Z`-readout of the data. -/
noncomputable def circT : FlatCircuit (Qb V S.sh T) :=
  List.ofFn fun i : Fin (numSteps S.sh T) => slotInstr (S := S) (slotEquiv.symm i)

@[simp] theorem length_circT : (circT S).length = numSteps S.sh T := by
  simp [circT]

theorem getElem_circT (i : ℕ) (hi : i < (circT S).length) :
    (circT S)[i] = slotInstr (slotEquiv.symm ⟨i, by simpa using hi⟩) := by
  simp [circT]

theorem getElem_circT_code (σ : Slot V S.sh T) (h : code σ < (circT S).length) :
    (circT S)[code σ] = slotInstr σ := by
  rw [getElem_circT]
  congr 1
  rw [Equiv.symm_apply_eq]
  rfl

theorem exists_code_eq (i : ℕ) (hi : i < (circT S).length) :
    ∃ σ : Slot V S.sh T, code σ = i ∧ (circT S)[i] = slotInstr σ :=
  ⟨slotEquiv.symm ⟨i, by simpa using hi⟩, by simp [CSSExtraction.code], getElem_circT i hi⟩

omit [Fintype V] in
theorem isZInstr_slotInstr (σ : Slot V S.sh T) : (slotInstr σ).IsZInstr := by
  rcases σ with ⟨r, (⟨a, k⟩ | ⟨b, k⟩ | a | b)⟩ | q
  · simp only [slotInstr]; split <;> trivial
  · simp only [slotInstr]; split <;> trivial
  · trivial
  · trivial
  · trivial

/-- Every instruction of the circuit is a `Z`-instruction. -/
theorem isZInstr_circT : ∀ instr ∈ circT S, instr.IsZInstr := by
  intro instr h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  obtain ⟨σ, -, hσ⟩ := exists_code_eq i hi
  rw [hσ]
  exact isZInstr_slotInstr σ

/-- **Pull-back coordinates as sums over slots.** -/
theorem zR_circT_apply (s n : ℕ) (v : Qb V S.sh T → F2) (j : Qb V S.sh T) :
    (circT S).zR s n v j = v j +
      ∑ σ : Slot V S.sh T, if s ≤ code σ ∧ code σ < s + n then
        (slotInstr σ).ctrlVal j ((circT S).zR (code σ + 1) (s + n - code σ - 1) v) else 0 := by
  rw [zR_apply, sum_range_eq_sum_slot (S := S.sh) (T := T)]
  · congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs
    · have hlt : code σ < (circT S).length := by rw [length_circT]; exact code_lt σ
      simp only [ctrlStep, dite_eq_left hlt, getElem_circT_code σ hlt]
    · rfl
  · intro i hi
    simp only [ctrlStep, length_circT]
    split_ifs with h
    · omega
    · rfl

section CtrlVal

omit [Fintype V]

variable (r r' : Fin (T + 1)) (a a' : Fin S.sh.nX) (b b' : Fin S.sh.nZ) (k : Fin S.sh.W) (q : V)
  (z : Qb V S.sh T → F2)

theorem ctrlVal_xs_dq :
    (slotInstr (S := S) (Sum.inl (r, Sum.inl (a, k)))).ctrlVal (dq q) z = 0 := by
  simp only [slotInstr]; split <;> simp [CircuitInstr.ctrlVal, idleInstr]

theorem ctrlVal_xs_zb :
    (slotInstr (S := S) (Sum.inl (r, Sum.inl (a, k)))).ctrlVal (zb r' b) z = 0 := by
  simp only [slotInstr]; split <;> simp [CircuitInstr.ctrlVal, idleInstr]

theorem ctrlVal_xs_xa :
    (slotInstr (S := S) (Sum.inl (r, Sum.inl (a, k)))).ctrlVal (xa r' a') z =
      if r = r' ∧ a = a' then zAt (fun q => z (dq q)) (S.tX r a k) else 0 := by
  simp only [slotInstr]
  split
  · next q hq =>
    by_cases h : r = r' ∧ a = a'
    · obtain ⟨rfl, rfl⟩ := h
      simp [CircuitInstr.ctrlVal, hq]
    · rw [ite_eq_right h]
      simp only [CircuitInstr.ctrlVal]
      rw [ite_eq_right]
      intro heq
      exact h (by simpa using heq)
  · next hq => simp [CircuitInstr.ctrlVal, idleInstr, hq]

theorem ctrlVal_zs_xa :
    (slotInstr (S := S) (Sum.inl (r, Sum.inr (Sum.inl (b, k))))).ctrlVal (xa r' a) z = 0 := by
  simp only [slotInstr]; split <;> simp [CircuitInstr.ctrlVal, idleInstr]

theorem ctrlVal_zs_zb :
    (slotInstr (S := S) (Sum.inl (r, Sum.inr (Sum.inl (b, k))))).ctrlVal (zb r' b') z = 0 := by
  simp only [slotInstr]; split <;> simp [CircuitInstr.ctrlVal, idleInstr]

theorem ctrlVal_zs_dq :
    (slotInstr (S := S) (Sum.inl (r, Sum.inr (Sum.inl (b, k))))).ctrlVal (dq q) z =
      if S.tZ r b k = some q then z (zb r b) else 0 := by
  simp only [slotInstr]
  split
  · next q' hq =>
    by_cases h : q' = q
    · subst h; simp [CircuitInstr.ctrlVal, hq]
    · simp [CircuitInstr.ctrlVal, hq, h]
  · next hq => simp [CircuitInstr.ctrlVal, idleInstr, hq]

theorem ctrlVal_xm (j : Qb V S.sh T) :
    (slotInstr (S := S) (Sum.inl (r, Sum.inr (Sum.inr (Sum.inl a))))).ctrlVal j z = 0 := rfl

theorem ctrlVal_zm (j : Qb V S.sh T) :
    (slotInstr (S := S) (Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b))))).ctrlVal j z = 0 := rfl

theorem ctrlVal_fin (j : Qb V S.sh T) :
    (slotInstr (S := S) (Sum.inr q)).ctrlVal j z = 0 := rfl

end CtrlVal

/-- No instruction is a `CNOT` controlled by a `Z`-check ancilla. -/
theorem zR_circT_zb (s n : ℕ) (v : Qb V S.sh T → F2) (r : Fin (T + 1)) (b : Fin S.sh.nZ) :
    (circT S).zR s n v (zb r b) = v (zb r b) := by
  rw [zR_circT_apply, sum_slot]
  simp only [ctrlVal_xs_zb, ctrlVal_zs_zb, ctrlVal_xm, ctrlVal_zm, ctrlVal_fin, ite_self,
    Finset.sum_const_zero, add_zero]

/-- **Data coordinate**: pulling back adds `v (zb r b)` for every `CNOT(q → zb r b)` in range. -/
theorem zR_circT_dq (s n : ℕ) (v : Qb V S.sh T → F2) (q : V) :
    (circT S).zR s n v (dq q) = v (dq q) +
      ∑ r : Fin (T + 1), ∑ b : Fin S.sh.nZ, ∑ k : Fin S.sh.W,
        if s ≤ code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S.sh T) ∧
            code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S.sh T) < s + n ∧
            S.tZ r b k = some q then v (zb r b) else 0 := by
  rw [zR_circT_apply, sum_slot]
  simp only [ctrlVal_xs_dq, ctrlVal_zs_dq, ctrlVal_xm, ctrlVal_zm, ctrlVal_fin, ite_self,
    Finset.sum_const_zero, add_zero, zero_add, zR_circT_zb]
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : s ≤ code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S.sh T) ∧
      code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S.sh T) < s + n
  · by_cases h2 : S.tZ r b k = some q
    · simp [h2]
    · simp [h2]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩)]

/-- **`X`-ancilla coordinate**: pulling back adds, for every `CNOT(xa r a → q)` in range, the data
coordinate `q` of the pull-back through the later steps. -/
theorem zR_circT_xa (s n : ℕ) (v : Qb V S.sh T → F2) (r : Fin (T + 1)) (a : Fin S.sh.nX) :
    (circT S).zR s n v (xa r a) = v (xa r a) +
      ∑ k : Fin S.sh.W,
        if s ≤ code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) ∧
            code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) < s + n then
          zAt (fun q => (circT S).zR (code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) + 1)
                (s + n - code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) - 1) v (dq q))
            (S.tX r a k)
        else 0 := by
  rw [zR_circT_apply, sum_slot]
  simp only [ctrlVal_xs_xa, ctrlVal_zs_xa, ctrlVal_xm, ctrlVal_zm, ctrlVal_fin, ite_self,
    Finset.sum_const_zero, add_zero]
  congr 1
  rw [Finset.sum_eq_single r, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [and_self, ite_true]
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [ha']
  · simp
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun k _ => ?_
    simp [hr']
  · simp

end TVExtraction
