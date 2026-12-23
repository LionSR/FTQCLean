/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.ZRegion

/-!
# Timed circuits

Circuit-level noise acts in every time step on every qubit, also on the qubits that wait. A *timed
circuit* therefore lists the operations of every step: preparations, Hadamard gates, `CNOT` gates,
measurements and waiting (idle) qubits. Operations of one step act on disjoint sets of qubits, so
their order within the step does not matter.

A timed circuit has a flat circuit `flat` (`Circuit/Dem.lean`), its sequence of gates and
measurements. Preparations are in `|0⟩` and act on fresh qubits, so they are part of the input
state.

The main result evaluates the detecting region of a `Z`-type parity step by step. A family of
vectors `R n` that satisfies the pull-back rule of every step is the region at the start of step `n`
(`TimedCircuit.IsRegion.zRegion_tail`).

## Main definitions

* `TimedOp`: the operations.
* `TimedCircuit`: the operations of every step.
* `TimedCircuit.flat`: the flat circuit; `TimedCircuit.tail n`: its part from step `n` on.
* `TimedCircuit.IsRegion u R`: `R` satisfies the pull-back rule for the parity `u`.
-/

open Matrix Finset FlatCircuit

/-- An operation of a timed circuit. -/
inductive TimedOp (ι : Type*) where
  /-- Prepare the qubit `q` in `|0⟩`. -/
  | prep (q : ι)
  /-- The qubit `q` waits. -/
  | idle (q : ι)
  /-- A Hadamard gate. -/
  | had (q : ι)
  /-- A `CNOT` gate with control `c` and target `t`. -/
  | cnot (c t : ι)
  /-- Measure `Z` on the qubit `q`. -/
  | meas (q : ι)
  deriving DecidableEq, Fintype

namespace TimedOp

variable {ι : Type*} [DecidableEq ι]

/-- The qubits of an operation. -/
def support : TimedOp ι → Finset ι
  | prep q | idle q | had q | meas q => {q}
  | cnot c t => {c, t}

/-- The gates and measurements of an operation. -/
def instrs : TimedOp ι → FlatCircuit ι
  | prep _ | idle _ => []
  | had q => [.gate (.H q)]
  | cnot c t => if h : c ≠ t then [.gate (.CNOT c t h)] else []
  | meas q => [.mpp (Pauli.Z q)]

/-- The change of the detecting region of the parity `u` at the qubit `q` when it is pulled back
through an operation: the control of a `CNOT` gate picks up the value of the target, a measured
qubit that belongs to the parity starts its region. -/
def pull (u v : ι → F2) (q : ι) : TimedOp ι → F2
  | prep _ | idle _ | had _ => 0
  | cnot c t => if q = c then v t else 0
  | meas q' => if q = q' then u q else 0

theorem pull_eq_zero {u v : ι → F2} {q : ι} {op : TimedOp ι} (h : q ∉ op.support) :
    op.pull u v q = 0 := by
  cases op <;> simp_all [pull, support]

theorem pull_congr {u v v' : ι → F2} {q : ι} {op : TimedOp ι} (h : ∀ i ∈ op.support, v i = v' i) :
    op.pull u v q = op.pull u v' q := by
  cases op with
  | cnot c t => simp [pull, h t (by simp [support])]
  | _ => rfl

end TimedOp

/-- A **timed circuit** on the qubits `ι`: `N` steps, each with a set of operations on disjoint
qubits. -/
structure TimedCircuit (ι : Type*) [DecidableEq ι] where
  /-- The number of steps. -/
  N : ℕ
  /-- The operations of step `n`, for `n < N`. -/
  ops : ℕ → Finset (TimedOp ι)
  /-- The operations of a step act on disjoint qubits. -/
  disjoint : ∀ n, ∀ op ∈ ops n, ∀ op' ∈ ops n, op ≠ op' → Disjoint op.support op'.support
  /-- The control and the target of a `CNOT` gate are different. -/
  cnot_ne : ∀ n c t, .cnot c t ∈ ops n → c ≠ t

namespace TimedCircuit

variable {ι : Type*} [DecidableEq ι] (C : TimedCircuit ι)

/-- The flat circuit from step `n` on. -/
noncomputable def tail (n : ℕ) : FlatCircuit ι :=
  (List.range' n (C.N - n)).flatMap fun k => (C.ops k).toList.flatMap TimedOp.instrs

/-- The flat circuit. -/
noncomputable def flat : FlatCircuit ι := C.tail 0

theorem tail_of_le {n : ℕ} (h : C.N ≤ n) : C.tail n = [] := by
  simp [tail, Nat.sub_eq_zero_of_le h]

theorem tail_of_lt {n : ℕ} (h : n < C.N) :
    C.tail n = (C.ops n).toList.flatMap TimedOp.instrs ++ C.tail (n + 1) := by
  obtain ⟨k, hk⟩ : ∃ k, C.N - n = k + 1 := ⟨C.N - n - 1, by omega⟩
  rw [tail, hk, List.range'_succ, List.flatMap_cons, tail, show C.N - (n + 1) = k by omega]

theorem tail_suffix_flat {n : ℕ} (h : n ≤ C.N) : C.tail n <:+ C.flat := by
  induction n with
  | zero => exact List.suffix_rfl
  | succ n ih =>
    refine List.IsSuffix.trans ?_ (ih (by omega))
    rw [C.tail_of_lt h]
    exact List.suffix_append _ _

/-- The position of step `n` in the flat circuit. -/
noncomputable def pos (n : ℕ) : Fin (C.flat.length + 1) :=
  ⟨C.flat.length - (C.tail n).length, by omega⟩

theorem drop_pos {n : ℕ} (h : n ≤ C.N) : C.flat.drop (C.pos n) = C.tail n :=
  (List.suffix_iff_eq_drop.1 (C.tail_suffix_flat h)).symm

/-- At most one operation of a step contains a given qubit, so sums over the operations of a
step that only see this qubit have at most one term. -/
theorem sum_ops_eq {M : Type*} [AddCommMonoid M] {n : ℕ} {q : ι} {f : TimedOp ι → M}
    (hf : ∀ op, q ∉ op.support → f op = 0) {op : TimedOp ι} (hop : op ∈ C.ops n)
    (hq : q ∈ op.support) : ∑ op ∈ C.ops n, f op = f op := by
  refine sum_eq_single op (fun op' hop' hne => hf _ fun hq' => ?_) fun h => (h hop).elim
  exact disjoint_left.1 (C.disjoint n op' hop' op hop hne) hq' hq

/-- A bound for the operation that contains `q` bounds the sum over the operations of a step. -/
theorem sum_ops_le {M : Type*} [AddCommMonoid M] [PartialOrder M] {n : ℕ} {q : ι}
    {f : TimedOp ι → M} (hf : ∀ op, q ∉ op.support → f op = 0) {B : M} (hB : 0 ≤ B)
    (h : ∀ op ∈ C.ops n, q ∈ op.support → f op ≤ B) : ∑ op ∈ C.ops n, f op ≤ B := by
  by_cases hq : ∃ op ∈ C.ops n, q ∈ op.support
  · obtain ⟨op, hop, hq⟩ := hq
    exact (C.sum_ops_eq hf hop hq).trans_le (h op hop hq)
  · push Not at hq
    exact (sum_eq_zero fun op hop => hf op (hq op hop)).trans_le hB

variable {C} in
/-- The pull-back through a step in which `q` is the control of a `CNOT` gate. -/
theorem sum_pull_cnot {u v : ι → F2} {n : ℕ} {q t : ι} (h : .cnot q t ∈ C.ops n) :
    ∑ op ∈ C.ops n, op.pull u v q = v t := by
  rw [C.sum_ops_eq (f := fun op => op.pull u v q) (fun _ => TimedOp.pull_eq_zero) h
    (by simp [TimedOp.support])]
  simp [TimedOp.pull]

variable {C} in
/-- The pull-back through a step in which `q` is measured. -/
theorem sum_pull_meas {u v : ι → F2} {n : ℕ} {q : ι} (h : .meas q ∈ C.ops n) :
    ∑ op ∈ C.ops n, op.pull u v q = u q := by
  rw [C.sum_ops_eq (f := fun op => op.pull u v q) (fun _ => TimedOp.pull_eq_zero) h
    (by simp [TimedOp.support])]
  simp [TimedOp.pull]

variable {C} in
/-- The region does not change at `q` in a step in which `q` is neither a control nor measured. -/
theorem sum_pull_eq_zero {u v : ι → F2} {n : ℕ} {q : ι} (h : ∀ t, .cnot q t ∉ C.ops n)
    (h' : .meas q ∉ C.ops n) : ∑ op ∈ C.ops n, op.pull u v q = 0 := by
  refine sum_eq_zero fun op hop => ?_
  cases op with
  | cnot c t => exact ite_eq_right fun hc : q = c => h t (hc ▸ hop)
  | meas q' => exact ite_eq_right fun hc : q = q' => h' (hc ▸ hop)
  | _ => rfl

variable [Fintype ι]

/-- **The pull-back rule**: `R n` is the region of the parity `u` at the start of step `n`. It is
empty at the end, it changes in every step by the rule `TimedOp.pull`, and it vanishes on a qubit on
which a Hadamard gate acts. -/
structure IsRegion (u : ι → F2) (R : ℕ → ι → F2) : Prop where
  /-- At the end of the circuit the region is empty. -/
  last : R C.N = 0
  /-- The pull-back through one step. -/
  step : ∀ n < C.N, ∀ q, R n q = R (n + 1) q + ∑ op ∈ C.ops n, op.pull u (R (n + 1)) q
  /-- The region vanishes under Hadamard gates. -/
  had : ∀ n < C.N, ∀ q, .had q ∈ C.ops n → R (n + 1) q = 0

/-- The pull-back through a list of operations on disjoint qubits. -/
theorem _root_.FlatCircuit.zRegion_flatMap_instrs {u : ι → F2} {l : List (TimedOp ι)}
    (hl : l.Nodup) (hdis : ∀ op ∈ l, ∀ op' ∈ l, op ≠ op' → Disjoint op.support op'.support)
    (hne : ∀ c t, .cnot c t ∈ l → c ≠ t) {c : FlatCircuit ι} (hc : ZClosed u c)
    (hhad : ∀ q, .had q ∈ l → zRegion u c q = 0) :
    ZClosed u (l.flatMap TimedOp.instrs ++ c) ∧
      ∀ q, zRegion u (l.flatMap TimedOp.instrs ++ c) q =
        zRegion u c q + (l.map fun op => op.pull u (zRegion u c) q).sum := by
  induction l with
  | nil => exact ⟨hc, by simp⟩
  | cons op l ih =>
    obtain ⟨hop, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨h1, h2⟩ := ih hl (fun a ha b hb => hdis a (by simp [ha]) b (by simp [hb]))
      (fun c t h => hne c t (by simp [h])) fun q h => hhad q (by simp [h])
    set c' := l.flatMap TimedOp.instrs ++ c
    have hout : ∀ i ∈ op.support, zRegion u c' i = zRegion u c i := by
      intro i hi
      rw [h2, add_eq_left]
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨op', hop', rfl⟩ := List.mem_map.1 hy
      refine TimedOp.pull_eq_zero fun hi' => ?_
      exact disjoint_left.1 (hdis op (by simp) op' (by simp [hop'])
        fun h => hop (h ▸ hop')) hi hi'
    have key : ZClosed u (op.instrs ++ c') ∧ ∀ q, zRegion u (op.instrs ++ c') q =
        zRegion u c' q + op.pull u (zRegion u c') q := by
      cases op with
      | prep q => exact ⟨h1, fun _ => by simp [TimedOp.instrs, TimedOp.pull]⟩
      | idle q => exact ⟨h1, fun _ => by simp [TimedOp.instrs, TimedOp.pull]⟩
      | had q =>
        refine ⟨⟨?_, h1⟩, fun _ => by simp [TimedOp.instrs, TimedOp.pull, FlatCircuit.zRegion]⟩
        change zRegion u c' q = 0
        rw [hout q (by simp [TimedOp.support])]
        exact hhad q (by simp)
      | cnot a t =>
        have hat := hne a t (by simp)
        simp only [TimedOp.instrs, hat, ne_eq, not_false_eq_true, dite_true]
        refine ⟨⟨trivial, h1⟩, fun q => ?_⟩
        change Function.update (zRegion u c') a _ q = _
        by_cases hq : q = a
        · subst hq; simp [TimedOp.pull]
        · simp [TimedOp.pull, hq]
      | meas q =>
        refine ⟨⟨rfl, h1⟩, fun q' => ?_⟩
        change zRegion u c' q' + (u ⬝ᵥ (Pauli.Z q).z) * (Pauli.Z q).z q' = _
        by_cases hq : q' = q
        · subst hq; simp [TimedOp.pull, GenPauli.Z, GenPauli.ofZ]
        · simp [TimedOp.pull, GenPauli.Z, GenPauli.ofZ, hq]
    refine ⟨by simpa [List.append_assoc, c'] using key.1, fun q => ?_⟩
    rw [List.flatMap_cons, List.append_assoc, key.2, h2, TimedOp.pull_congr hout, List.map_cons,
      List.sum_cons]
    ring

variable {C}

theorem IsRegion.zRegion_tail_and_zClosed {u : ι → F2} {R : ℕ → ι → F2} (h : C.IsRegion u R)
    {n : ℕ} (hn : n ≤ C.N) : zRegion u (C.tail n) = R n ∧ ZClosed u (C.tail n) := by
  induction hn using Nat.decreasingInduction with
  | self => rw [C.tail_of_le le_rfl, h.last]; exact ⟨rfl, trivial⟩
  | of_succ n hn ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨h1, h2⟩ := FlatCircuit.zRegion_flatMap_instrs (u := u) (C.ops n).nodup_toList
      (fun a ha b hb => C.disjoint n a (mem_toList.1 ha) b (mem_toList.1 hb))
      (fun c t h => C.cnot_ne n c t (mem_toList.1 h)) ih2
      fun q hq => by rw [ih1]; exact h.had n hn q (mem_toList.1 hq)
    rw [C.tail_of_lt hn]
    refine ⟨funext fun q => ?_, h1⟩
    rw [h2, ih1, h.step n hn q, sum_map_toList]

/-- The detecting region at the start of step `n`. -/
theorem IsRegion.zRegion_tail {u : ι → F2} {R : ℕ → ι → F2} (h : C.IsRegion u R)
    {n : ℕ} (hn : n ≤ C.N) : zRegion u (C.tail n) = R n :=
  (h.zRegion_tail_and_zClosed hn).1

/-- **A fault before step `n` flips the parity `u` iff it anticommutes with the region `R n`.** -/
theorem IsRegion.parityMask_dotProduct_pauliFlipVec {u : ι → F2} {R : ℕ → ι → F2}
    (h : C.IsRegion u R) {n : ℕ} (hn : n ≤ C.N) (E : Pauli ι) :
    FlatCircuit.parityMask u C.flat ⬝ᵥ C.flat.pauliFlipVec (C.pos n) E = E.x ⬝ᵥ R n := by
  rw [FlatCircuit.parityMask_dotProduct_pauliFlipVec u C.flat
    (h.zRegion_tail_and_zClosed (Nat.zero_le _)).2, C.drop_pos hn, h.zRegion_tail hn]

end TimedCircuit
