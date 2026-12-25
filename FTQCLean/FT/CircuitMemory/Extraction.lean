/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.ZBack

/-!
# Circuit-level CSS syndrome extraction with `CNOT` gates

This file builds the flat stabilizer circuit of a `Z`-basis memory experiment for a CSS code whose
checks are measured with ancilla qubits and `CNOT` gates (Dennis–Kitaev–Landahl–Preskill
`quant-ph/0110143`, Section 7.3; Fowler–Mariantoni–Martinis–Cleland `1208.0928`, Section IV).

A *schedule* `S : Sched V` on data qubits `V` gives, for every `X`-check `a` and every `Z`-check
`b`, `W` time slots `S.sX a k, S.sZ b k : Option V`: in slot `k` the ancilla of the check acts on
that data qubit (or idles). The check vectors are `S.hX a q = #{k | S.sX a k = some q} mod 2` and
`S.hZ b q`.

In each of the `T + 1` rounds, a fresh ancilla `xa r a` (prepared in `|+⟩`) is the control of the
`CNOT` gates of the `X`-check `a`, a fresh ancilla `zb r b` (prepared in `|0⟩`) is the target of the
`CNOT` gates of the `Z`-check `b`, and then `X (xa r a)` and `Z (zb r b)` are measured. After the
last round every data qubit is measured in the `Z` basis.

The instructions are indexed by *slots* (`Slot S T`), ordered round by round: in round `r` first all
`X`-check gates (check by check, slot by slot), then all `Z`-check gates, then the `X`-ancilla
measurements, then the `Z`-ancilla measurements; the final data readouts come last.

## Main definitions

* `CSSExtraction.Sched`, `Sched.hX`, `Sched.hZ`: schedules and their check vectors.
* `CSSExtraction.Qb`: data qubits and the fresh ancillas of every round.
* `CSSExtraction.Slot`, `CSSExtraction.code`: instruction slots and their step indices.
* `CSSExtraction.circ`: the flat circuit.
* `CSSExtraction.mIdx`: the measurement index of a measurement slot.

## Main results

* `CSSExtraction.getElem_circ_code`: the instruction at step `code σ` is `slotInstr σ`.
* `CSSExtraction.isZInstr_circ`: every instruction is a `CNOT`, an idle Pauli gate or a
  measurement, so `Z`-type operators pull back to `Z`-type operators.
* `CSSExtraction.sum_range_eq_sum_slot`: sums over steps become sums over slots.
-/

open Matrix FlatCircuit

namespace CSSExtraction

/-- A CSS syndrome-extraction schedule on the data qubits `V`: `nX` `X`-checks and `nZ` `Z`-checks,
each with `W` slots; in slot `k` the ancilla of check `a` acts on the data qubit `sX a k` (or idles
when it is `none`). -/
structure Sched (V : Type) where
  /-- The number of `X`-checks. -/
  nX : ℕ
  /-- The number of `Z`-checks. -/
  nZ : ℕ
  /-- The number of slots of every check. -/
  W : ℕ
  /-- The data qubit acted on by the ancilla of `X`-check `a` in slot `k`. -/
  sX : Fin nX → Fin W → Option V
  /-- The data qubit acted on by the ancilla of `Z`-check `b` in slot `k`. -/
  sZ : Fin nZ → Fin W → Option V

namespace Sched

variable {V : Type} [DecidableEq V] (S : Sched V)

/-- The `X`-check vector of check `a`: the parity of the number of slots on each data qubit. -/
def hX (a : Fin S.nX) : V → F2 := fun q => ∑ k, if S.sX a k = some q then 1 else 0

/-- The `Z`-check vector of check `b`. -/
def hZ (b : Fin S.nZ) : V → F2 := fun q => ∑ k, if S.sZ b k = some q then 1 else 0

end Sched

/-- The number of instruction slots in one round. -/
def Sched.K {V : Type} (S : Sched V) : ℕ := S.nX * S.W + (S.nZ * S.W + (S.nX + S.nZ))

/-- The qubits of the memory experiment: the data qubits, the `X`-check ancillas `(r, a)` and the
`Z`-check ancillas `(r, b)` of every round `r`. -/
abbrev Qb (V : Type) (S : Sched V) (T : ℕ) : Type :=
  V ⊕ (Fin (T + 1) × Fin S.nX) ⊕ (Fin (T + 1) × Fin S.nZ)

variable {V : Type} {S : Sched V} {T : ℕ}

/-- The data qubit `q`. -/
abbrev dq (q : V) : Qb V S T := Sum.inl q

/-- The ancilla of `X`-check `a` in round `r`. -/
abbrev xa (r : Fin (T + 1)) (a : Fin S.nX) : Qb V S T := Sum.inr (Sum.inl (r, a))

/-- The ancilla of `Z`-check `b` in round `r`. -/
abbrev zb (r : Fin (T + 1)) (b : Fin S.nZ) : Qb V S T := Sum.inr (Sum.inr (r, b))

theorem xa_ne_dq (r : Fin (T + 1)) (a : Fin S.nX) (q : V) : (xa r a : Qb V S T) ≠ dq q :=
  Sum.inr_ne_inl

theorem dq_ne_zb (q : V) (r : Fin (T + 1)) (b : Fin S.nZ) : (dq q : Qb V S T) ≠ zb r b :=
  Sum.inl_ne_inr

/-- The slots of one round: `X`-check gates `(a, k)`, `Z`-check gates `(b, k)`, `X`-ancilla
measurements and `Z`-ancilla measurements. -/
abbrev RSlot (S : Sched V) : Type :=
  (Fin S.nX × Fin S.W) ⊕ (Fin S.nZ × Fin S.W) ⊕ Fin S.nX ⊕ Fin S.nZ

/-- The instruction slots: the slots of every round, then the final readout of every data qubit. -/
abbrev Slot (V : Type) (S : Sched V) (T : ℕ) : Type := (Fin (T + 1) × RSlot S) ⊕ V

/-- The position of a slot within its round. -/
def rEquiv (S : Sched V) : RSlot S ≃ Fin S.K :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr finProdFinEquiv finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

/-- The offset of a slot within its round. -/
def off (o : RSlot S) : ℕ := (rEquiv S o).val

theorem off_lt (o : RSlot S) : off o < S.K := (rEquiv S o).isLt

@[simp] theorem off_xs (a : Fin S.nX) (k : Fin S.W) :
    off (Sum.inl (a, k) : RSlot S) = k.val + S.W * a.val := by
  rfl

@[simp] theorem off_zs (b : Fin S.nZ) (k : Fin S.W) :
    off (Sum.inr (Sum.inl (b, k)) : RSlot S) = S.nX * S.W + (k.val + S.W * b.val) := by
  rfl

@[simp] theorem off_xm (a : Fin S.nX) :
    off (Sum.inr (Sum.inr (Sum.inl a)) : RSlot S) = S.nX * S.W + (S.nZ * S.W + a.val) := by
  rfl

@[simp] theorem off_zm (b : Fin S.nZ) :
    off (Sum.inr (Sum.inr (Sum.inr b)) : RSlot S) =
      S.nX * S.W + (S.nZ * S.W + (S.nX + b.val)) := by
  rfl

theorem off_xs_lt (a : Fin S.nX) (k : Fin S.W) :
    off (Sum.inl (a, k) : RSlot S) < S.nX * S.W := by
  rw [off_xs]
  have h1 : k.val + S.W * a.val < S.W * (a.val + 1) := by
    rw [Nat.mul_succ]; have := k.isLt; omega
  exact lt_of_lt_of_le h1 (by rw [Nat.mul_comm S.nX]; exact Nat.mul_le_mul_left _ a.isLt)

theorem off_zs_lt (b : Fin S.nZ) (k : Fin S.W) :
    off (Sum.inr (Sum.inl (b, k)) : RSlot S) < S.nX * S.W + S.nZ * S.W := by
  rw [off_zs]
  have h1 : k.val + S.W * b.val < S.W * (b.val + 1) := by
    rw [Nat.mul_succ]; have := k.isLt; omega
  have h2 : S.W * (b.val + 1) ≤ S.nZ * S.W := by
    rw [Nat.mul_comm S.nZ]; exact Nat.mul_le_mul_left _ b.isLt
  omega

/-- The total number of instructions. -/
def numSteps (S : Sched V) (T : ℕ) [Fintype V] : ℕ := (T + 1) * S.K + Fintype.card V

/-- The step index of every slot. -/
noncomputable def slotEquiv [Fintype V] : Slot V S T ≃ Fin (numSteps S T) :=
  (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) (rEquiv S)).trans finProdFinEquiv)
    (Fintype.equivFin V)).trans finSumFinEquiv

/-- The step index of a slot. -/
noncomputable def code [Fintype V] (σ : Slot V S T) : ℕ := (slotEquiv σ).val

@[simp] theorem code_round [Fintype V] (r : Fin (T + 1)) (o : RSlot S) :
    code (Sum.inl (r, o) : Slot V S T) = off o + S.K * r.val := by
  rfl

@[simp] theorem code_fin [Fintype V] (q : V) :
    code (Sum.inr q : Slot V S T) = (T + 1) * S.K + (Fintype.equivFin V q).val := by
  rfl

theorem code_lt [Fintype V] (σ : Slot V S T) : code σ < numSteps S T := (slotEquiv σ).isLt

theorem code_injective [Fintype V] : Function.Injective (code : Slot V S T → ℕ) :=
  fun _ _ h => slotEquiv.injective (Fin.ext h)

/-- Comparison of two in-round positions `o + K * r` and `o' + K * r'` is lexicographic. -/
theorem lt_iff_of_off {K o o' r r' : ℕ} (ho : o < K) (ho' : o' < K) :
    o + K * r < o' + K * r' ↔ r < r' ∨ (r = r' ∧ o < o') := by
  constructor
  · intro h
    rcases lt_trichotomy r r' with hlt | rfl | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have : K * (r' + 1) ≤ K * r := Nat.mul_le_mul_left _ hgt
      rw [Nat.mul_succ] at this
      omega
  · rintro (hlt | ⟨rfl, hlt⟩)
    · have : K * (r + 1) ≤ K * r' := Nat.mul_le_mul_left _ hlt
      rw [Nat.mul_succ] at this
      omega
    · omega

theorem le_iff_of_off {K o o' r r' : ℕ} (ho : o < K) (ho' : o' < K) :
    o + K * r ≤ o' + K * r' ↔ r < r' ∨ (r = r' ∧ o ≤ o') := by
  rw [← not_lt, lt_iff_of_off ho' ho]
  constructor
  · intro h
    rcases lt_trichotomy r r' with hlt | rfl | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, by omega⟩
    · exact absurd (Or.inl hgt) h
  · rintro (hlt | ⟨rfl, hle⟩) (hlt' | ⟨heq, hlt'⟩) <;> omega

/-- Every round slot comes before every final readout. -/
theorem code_round_lt_code_fin [Fintype V] (r : Fin (T + 1)) (o : RSlot S) (q : V) :
    code (Sum.inl (r, o) : Slot V S T) < code (Sum.inr q : Slot V S T) := by
  rw [code_round, code_fin]
  have h1 := off_lt o
  have h2 : S.K * (r.val + 1) ≤ S.K * (T + 1) := Nat.mul_le_mul_left _ r.isLt
  rw [Nat.mul_succ] at h2
  rw [Nat.mul_comm (T + 1)]
  omega

/-! ### The circuit -/

variable [DecidableEq V]

/-- The idle instruction (the identity Pauli gate) used in empty slots. -/
def idleInstr : CircuitInstr (Qb V S T) := .gate (.pauli 1)

/-- The instruction in a slot. -/
def slotInstr : Slot V S T → CircuitInstr (Qb V S T)
  | Sum.inl (r, Sum.inl (a, k)) =>
      match S.sX a k with
      | some q => .gate (.CNOT (xa r a) (dq q) (xa_ne_dq r a q))
      | none => idleInstr
  | Sum.inl (r, Sum.inr (Sum.inl (b, k))) =>
      match S.sZ b k with
      | some q => .gate (.CNOT (dq q) (zb r b) (dq_ne_zb q r b))
      | none => idleInstr
  | Sum.inl (r, Sum.inr (Sum.inr (Sum.inl a))) => .mpp (Pauli.X (xa r a))
  | Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b))) => .mpp (Pauli.Z (zb r b))
  | Sum.inr q => .mpp (Pauli.Z (dq q))

variable [Fintype V]

/-- The flat circuit of the `(T + 1)`-round `Z`-basis memory experiment. -/
noncomputable def circ (S : Sched V) (T : ℕ) : FlatCircuit (Qb V S T) :=
  List.ofFn fun i : Fin (numSteps S T) => slotInstr (slotEquiv.symm i)

@[simp] theorem length_circ : (circ S T).length = numSteps S T := by
  simp [circ]

theorem getElem_circ (i : ℕ) (hi : i < (circ S T).length) :
    (circ S T)[i] = slotInstr (slotEquiv.symm ⟨i, by simpa using hi⟩) := by
  simp [circ]

/-- The instruction at step `code σ` is `slotInstr σ`. -/
theorem getElem_circ_code (σ : Slot V S T) (h : code σ < (circ S T).length) :
    (circ S T)[code σ] = slotInstr σ := by
  rw [getElem_circ]
  congr 1
  rw [Equiv.symm_apply_eq]
  rfl

/-- Every step of the circuit is the step of a slot. -/
theorem exists_code_eq (i : ℕ) (hi : i < (circ S T).length) :
    ∃ σ : Slot V S T, code σ = i ∧ (circ S T)[i] = slotInstr σ :=
  ⟨slotEquiv.symm ⟨i, by simpa using hi⟩, by simp [code], getElem_circ i hi⟩

omit [Fintype V] in
theorem isZInstr_slotInstr (σ : Slot V S T) : (slotInstr σ).IsZInstr := by
  rcases σ with ⟨r, (⟨a, k⟩ | ⟨b, k⟩ | a | b)⟩ | q
  · simp only [slotInstr]; split <;> trivial
  · simp only [slotInstr]; split <;> trivial
  · trivial
  · trivial
  · trivial

/-- Every instruction of the circuit is a `Z`-instruction. -/
theorem isZInstr_circ : ∀ instr ∈ circ S T, instr.IsZInstr := by
  intro instr h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  obtain ⟨σ, -, hσ⟩ := exists_code_eq i hi
  rw [hσ]
  exact isZInstr_slotInstr σ

omit [DecidableEq V] in
/-- **Sums over steps as sums over slots.** -/
theorem sum_range_eq_sum_slot {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (hf : ∀ i, numSteps S T ≤ i → f i = 0) (s n : ℕ) :
    ∑ i ∈ Finset.range n, f (s + i) =
      ∑ σ : Slot V S T, if s ≤ code σ ∧ code σ < s + n then f (code σ) else 0 := by
  classical
  have hIco := Finset.sum_Ico_eq_sum_range f s (s + n)
  rw [Nat.add_sub_cancel_left] at hIco
  rw [← hIco]
  have hsplit : ∑ i ∈ Finset.Ico s (s + n), f i =
      ∑ i ∈ (Finset.Ico s (s + n)).filter (· < numSteps S T), f i := by
    rw [Finset.sum_filter_of_ne]
    intro i _ hne
    by_contra hge
    exact hne (hf i (Nat.le_of_not_lt hge))
  rw [hsplit]
  refine Finset.sum_bij_ne_zero (fun i hi _ => slotEquiv.symm ⟨i, (Finset.mem_filter.1 hi).2⟩)
    ?_ ?_ ?_ ?_
  · intro i hi hne
    have hmem := Finset.mem_filter.1 hi
    have hcode : code (slotEquiv.symm ⟨i, hmem.2⟩ : Slot V S T) = i := by simp [code]
    simp only [Finset.mem_univ]
  · intro i₁ hi₁ _ i₂ hi₂ _ h
    have := congrArg (fun σ => (slotEquiv σ : Fin (numSteps S T)).val) h
    simpa using this
  · intro σ _ hne
    have hcond : s ≤ code σ ∧ code σ < s + n := by
      by_contra hc
      exact hne (ite_eq_right hc)
    refine ⟨code σ, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 hcond, code_lt σ⟩, ?_, ?_⟩
    · rw [ite_eq_left hcond] at hne
      exact hne
    · apply slotEquiv.injective
      simp [code]
  · intro i hi hne
    have hmem := Finset.mem_filter.1 hi
    have hcode : code (slotEquiv.symm ⟨i, hmem.2⟩ : Slot V S T) = i := by simp [code]
    rw [hcode, ite_eq_left (Finset.mem_Ico.1 hmem.1)]

/-! ### Coordinates of pulled-back `Z` vectors -/

omit [DecidableEq V] [Fintype V] in
/-- Evaluation of `z` at an optional data qubit (`0` at `none`). -/
def zAt {M : Type*} [Zero M] (z : V → M) : Option V → M
  | none => 0
  | some q => z q

omit [DecidableEq V] [Fintype V] in
@[simp] theorem zAt_none {M : Type*} [Zero M] (z : V → M) : zAt z none = 0 := rfl

omit [DecidableEq V] [Fintype V] in
@[simp] theorem zAt_some {M : Type*} [Zero M] (z : V → M) (q : V) : zAt z (some q) = z q := rfl

/-- **Pull-back coordinates as sums over slots.** -/
theorem zR_circ_apply (s n : ℕ) (v : Qb V S T → F2) (j : Qb V S T) :
    (circ S T).zR s n v j = v j +
      ∑ σ : Slot V S T, if s ≤ code σ ∧ code σ < s + n then
        (slotInstr σ).ctrlVal j ((circ S T).zR (code σ + 1) (s + n - code σ - 1) v) else 0 := by
  rw [zR_apply, sum_range_eq_sum_slot (S := S) (T := T)]
  · congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs
    · have hlt : code σ < (circ S T).length := by rw [length_circ]; exact code_lt σ
      simp only [ctrlStep, dite_eq_left hlt, getElem_circ_code σ hlt]
    · rfl
  · intro i hi
    simp only [ctrlStep, length_circ]
    split_ifs with h
    · omega
    · rfl

section CtrlVal

omit [Fintype V]

variable (r r' : Fin (T + 1)) (a a' : Fin S.nX) (b b' : Fin S.nZ) (k : Fin S.W) (q : V)
  (z : Qb V S T → F2)

theorem ctrlVal_xs_dq :
    (slotInstr (Sum.inl (r, Sum.inl (a, k))) : CircuitInstr (Qb V S T)).ctrlVal (dq q) z = 0 := by
  simp only [slotInstr]; split <;> simp [CircuitInstr.ctrlVal, idleInstr]

theorem ctrlVal_xs_zb :
    (slotInstr (Sum.inl (r, Sum.inl (a, k))) : CircuitInstr (Qb V S T)).ctrlVal (zb r' b) z =
      0 := by
  simp only [slotInstr]; split <;> simp [CircuitInstr.ctrlVal, idleInstr]

theorem ctrlVal_xs_xa :
    (slotInstr (Sum.inl (r, Sum.inl (a, k))) : CircuitInstr (Qb V S T)).ctrlVal (xa r' a') z =
      if r = r' ∧ a = a' then zAt (fun q => z (dq q)) (S.sX a k) else 0 := by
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
    (slotInstr (Sum.inl (r, Sum.inr (Sum.inl (b, k)))) : CircuitInstr (Qb V S T)).ctrlVal
      (xa r' a) z = 0 := by
  simp only [slotInstr]; split <;> simp [CircuitInstr.ctrlVal, idleInstr]

theorem ctrlVal_zs_zb :
    (slotInstr (Sum.inl (r, Sum.inr (Sum.inl (b, k)))) : CircuitInstr (Qb V S T)).ctrlVal
      (zb r' b') z = 0 := by
  simp only [slotInstr]; split <;> simp [CircuitInstr.ctrlVal, idleInstr]

theorem ctrlVal_zs_dq :
    (slotInstr (Sum.inl (r, Sum.inr (Sum.inl (b, k)))) : CircuitInstr (Qb V S T)).ctrlVal
      (dq q) z = if S.sZ b k = some q then z (zb r b) else 0 := by
  simp only [slotInstr]
  split
  · next q' hq =>
    by_cases h : q' = q
    · subst h; simp [CircuitInstr.ctrlVal, hq]
    · simp [CircuitInstr.ctrlVal, hq, h]
  · next hq => simp [CircuitInstr.ctrlVal, idleInstr, hq]

theorem ctrlVal_xm (j : Qb V S T) :
    (slotInstr (Sum.inl (r, Sum.inr (Sum.inr (Sum.inl a)))) : CircuitInstr (Qb V S T)).ctrlVal
      j z = 0 := rfl

theorem ctrlVal_zm (j : Qb V S T) :
    (slotInstr (Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b)))) : CircuitInstr (Qb V S T)).ctrlVal
      j z = 0 := rfl

theorem ctrlVal_fin (j : Qb V S T) :
    (slotInstr (Sum.inr q) : CircuitInstr (Qb V S T)).ctrlVal j z = 0 := rfl

end CtrlVal

omit [DecidableEq V] in
/-- Splitting a sum over slots by slot kind. -/
theorem sum_slot {M : Type*} [AddCommMonoid M] (f : Slot V S T → M) :
    ∑ σ, f σ =
      (∑ r : Fin (T + 1), ∑ a : Fin S.nX, ∑ k : Fin S.W, f (Sum.inl (r, Sum.inl (a, k)))) +
      (∑ r : Fin (T + 1), ∑ b : Fin S.nZ, ∑ k : Fin S.W,
        f (Sum.inl (r, Sum.inr (Sum.inl (b, k))))) +
      (∑ r : Fin (T + 1), ∑ a : Fin S.nX, f (Sum.inl (r, Sum.inr (Sum.inr (Sum.inl a))))) +
      (∑ r : Fin (T + 1), ∑ b : Fin S.nZ, f (Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b))))) +
      ∑ q : V, f (Sum.inr q) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib, add_assoc]

/-- No instruction is a `CNOT` controlled by a `Z`-check ancilla. -/
theorem zR_circ_zb (s n : ℕ) (v : Qb V S T → F2) (r : Fin (T + 1)) (b : Fin S.nZ) :
    (circ S T).zR s n v (zb r b) = v (zb r b) := by
  rw [zR_circ_apply, sum_slot]
  simp only [ctrlVal_xs_zb, ctrlVal_zs_zb, ctrlVal_xm, ctrlVal_zm, ctrlVal_fin, ite_self,
    Finset.sum_const_zero, add_zero]

/-- **Data coordinate**: pulling back adds `v (zb r b)` for every `CNOT(q → zb r b)` in range. -/
theorem zR_circ_dq (s n : ℕ) (v : Qb V S T → F2) (q : V) :
    (circ S T).zR s n v (dq q) = v (dq q) +
      ∑ r : Fin (T + 1), ∑ b : Fin S.nZ, ∑ k : Fin S.W,
        if s ≤ code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S T) ∧
            code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S T) < s + n ∧
            S.sZ b k = some q then v (zb r b) else 0 := by
  rw [zR_circ_apply, sum_slot]
  simp only [ctrlVal_xs_dq, ctrlVal_zs_dq, ctrlVal_xm, ctrlVal_zm, ctrlVal_fin, ite_self,
    Finset.sum_const_zero, add_zero, zero_add, zR_circ_zb]
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : s ≤ code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S T) ∧
      code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S T) < s + n
  · by_cases h2 : S.sZ b k = some q
    · simp [h2]
    · simp [h2]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩)]

/-- **`X`-ancilla coordinate**: pulling back adds, for every `CNOT(xa r a → q)` in range, the data
coordinate `q` of the pull-back through the later steps. -/
theorem zR_circ_xa (s n : ℕ) (v : Qb V S T → F2) (r : Fin (T + 1)) (a : Fin S.nX) :
    (circ S T).zR s n v (xa r a) = v (xa r a) +
      ∑ k : Fin S.W,
        if s ≤ code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T) ∧
            code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T) < s + n then
          zAt (fun q => (circ S T).zR (code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T) + 1)
                (s + n - code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T) - 1) v (dq q)) (S.sX a k)
        else 0 := by
  rw [zR_circ_apply, sum_slot]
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

end CSSExtraction
