/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Semantics.CheckRegion

/-!
# Timed circuits

Circuit-level noise acts in every time step on every qubit, also on the qubits that wait. A *timed
circuit* therefore lists the operations of every step: preparations, Hadamard gates, `CNOT` gates,
measurements and waiting (idle) qubits. Operations of one step act on disjoint sets of qubits, so
their order within the step does not matter.

A timed circuit has a flat circuit `flat` (`Circuit/Dem.lean`), its sequence of gates and
measurements. Preparations are in `|0⟩` or `|+⟩` and act on fresh qubits, so they are part of the
input state.

The main result evaluates the detecting region of a parity step by step. A family of frames `φ n`
and of sets `R n` that satisfies the pull-back rule of every operation is the region at the start of
step `n` (`TimedCircuit.IsRegion.hasRegion_tail`).

## Main definitions

* `TimedOp`: the operations.
* `TimedCircuit`: the operations of every step.
* `TimedCircuit.flat`: the flat circuit; `TimedCircuit.tail n`: its part from step `n` on.
* `TimedCircuit.IsRegion φ u R`: `R` satisfies the pull-back rule for the parity `u` in the
  frames `φ`.

## Main statements

* `TimedCircuit.IsRegion.parityMask_dotProduct_pauliFlipVec`: a fault flips the parity iff it
  anticommutes with the region at its time.
* `TimedCircuit.cleanDetObsProb_eq`: without noise, detectors and observables whose regions at the
  start are fixed by the input state are `0`.
-/

open Matrix Finset FlatCircuit QuantumCircuit

/-- An operation of a timed circuit. -/
inductive TimedOp (ι : Type*) where
  /-- Prepare the qubit `q` in `|0⟩` (basis `Z`) or `|+⟩` (basis `X`). -/
  | prep (b : CheckBasis) (q : ι)
  /-- The qubit `q` waits. -/
  | idle (q : ι)
  /-- A Hadamard gate. -/
  | had (q : ι)
  /-- A `CNOT` gate with control `c` and target `t`. -/
  | cnot (c t : ι)
  /-- Measure the qubit `q` in the basis `b`. -/
  | meas (b : CheckBasis) (q : ι)
  deriving DecidableEq, Fintype

namespace TimedOp

variable {ι : Type*} [DecidableEq ι]

/-- The qubits of an operation. -/
def support : TimedOp ι → Finset ι
  | prep _ q | idle q | had q | meas _ q => {q}
  | cnot c t => {c, t}

/-- The gates and measurements of an operation. -/
def instrs : TimedOp ι → FlatCircuit ι
  | prep _ _ | idle _ => []
  | had q => [.gate (.H q)]
  | cnot c t => if h : c ≠ t then [.gate (.CNOT c t h)] else []
  | meas b q => [.mpp (b.op q)]

/-- **The pull-back rule** of an operation for the region of the parity `u`: the frame and the
region are `φ` and `r` before the operation, `φ'` and `r'` after it. A Hadamard gate changes the
frame, or its qubit is not in the region. A `CNOT` gate acts on qubits with the same frame; the
control picks up the target in the frame `Z`, and the target picks up the control in the frame `X`.
A measured qubit that belongs to the parity starts its region. -/
def Pull (u : ι → F2) (φ φ' : ι → CheckBasis) (r r' : ι → F2) : TimedOp ι → Prop
  | prep _ q | idle q => φ q = φ' q ∧ r q = r' q
  | had q => (φ q = φ' q → r q = 0) ∧ r q = r' q
  | cnot c t => φ c = φ' c ∧ φ t = φ' t ∧ φ' c = φ' t ∧
      r c = r' c + (if φ' c = .Z then r' t else 0) ∧
      r t = r' t + if φ' c = .Z then 0 else r' c
  | meas b q => φ q = φ' q ∧ r q = r' q + u q ∧ (φ' q ≠ b → u q = 0 ∧ r' q = 0)

theorem Pull.congr {u : ι → F2} {φ φ' ψ ψ' : ι → CheckBasis} {r r' s s' : ι → F2}
    {op : TimedOp ι} (h : op.Pull u φ φ' r r')
    (h1 : ∀ q ∈ op.support, φ q = ψ q ∧ φ' q = ψ' q ∧ r q = s q ∧
      r' q = s' q) : op.Pull u ψ ψ' s s' := by
  cases op with
  | cnot c t =>
    obtain ⟨a1, a2, a3, a4⟩ := h1 c (by simp [support])
    obtain ⟨b1, b2, b3, b4⟩ := h1 t (by simp [support])
    simpa only [Pull, a1, a2, a3, a4, b1, b2, b3, b4] using h
  | _ =>
    obtain ⟨a1, a2, a3, a4⟩ := h1 _ (mem_singleton_self _)
    simpa only [Pull, a1, a2, a3, a4] using h

omit [DecidableEq ι] in
/-- Regions with the same frames can be added. -/
theorem Pull.sum_smul {κ : Type*} [Fintype κ] [Nonempty κ] (s : κ → F2) {u : κ → ι → F2}
    {φ φ' : ι → CheckBasis} {r r' : κ → ι → F2} {op : TimedOp ι}
    (h : ∀ k, op.Pull (u k) φ φ' (r k) (r' k)) :
    op.Pull (∑ k, s k • u k) φ φ' (∑ k, s k • r k) (∑ k, s k • r' k) := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have hadd : ∀ {a b c : κ → F2}, (∀ k, a k = b k + c k) →
      ∑ k, s k * a k = ∑ k, s k * b k + ∑ k, s k * c k := fun h => by
    simp only [h, mul_add, sum_add_distrib]
  have h0 : ∀ {a : κ → F2}, (∀ k, a k = 0) → ∑ k, s k * a k = 0 := fun h => by simp [h]
  cases op with
  | prep b q | idle q =>
    simp only [Pull, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    exact ⟨(h k₀).1, by simp only [(h _).2]⟩
  | had q =>
    simp only [Pull, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    exact ⟨fun hq => h0 fun k => (h k).1 hq, by simp only [(h _).2]⟩
  | cnot c t =>
    simp only [Pull, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    refine ⟨(h k₀).1, (h k₀).2.1, (h k₀).2.2.1, ?_, ?_⟩
    · rw [hadd fun k => (h k).2.2.2.1]
      split_ifs <;> simp
    · rw [hadd fun k => (h k).2.2.2.2]
      split_ifs <;> simp
  | meas b q =>
    simp only [Pull, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    exact ⟨(h k₀).1, hadd fun k => (h k).2.1, fun hb =>
      ⟨h0 fun k => ((h k).2.2 hb).1, h0 fun k => ((h k).2.2 hb).2⟩⟩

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

end TimedCircuit

section Region

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- The pull-back through one operation. -/
theorem TimedOp.Pull.hasRegion {u : ι → F2} {φ φ' : ι → CheckBasis} {r r' : ι → F2}
    {op : TimedOp ι} (h : op.Pull u φ φ' r r') (hne : ∀ c t, op = .cnot c t → c ≠ t)
    (hout : ∀ q ∉ op.support, φ q = φ' q ∧ r q = r' q) {c : FlatCircuit ι}
    (hc : HasRegion u c φ' r') : HasRegion u (op.instrs ++ c) φ r := by
  have hsame : ∀ q, (φ q = φ' q ∧ r q = r' q) → (∀ i ≠ q, φ i = φ' i ∧ r i = r' i) →
      φ = φ' ∧ r = r' := fun q hq h => by
    constructor <;> funext i <;> by_cases hi : i = q
    · exact hi ▸ hq.1
    · exact (h i hi).1
    · exact hi ▸ hq.2
    · exact (h i hi).2
  cases op with
  | prep b q | idle q =>
    obtain ⟨rfl, rfl⟩ := hsame q h fun i hi => hout i (by simpa [support] using hi)
    exact hc
  | had q =>
    have hr : r = r' := funext fun i => by
      by_cases hi : i = q
      · exact hi ▸ h.2
      · exact (hout i (by simpa [support] using hi)).2
    subst hr
    exact hc.had h.1 fun i hi => (hout i (by simpa [support] using hi)).1
  | cnot a t =>
    have hat := hne a t rfl
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have hφ : φ = φ' := funext fun i => by
      by_cases hi : i = a
      · exact hi ▸ h1
      by_cases hi' : i = t
      · exact hi' ▸ h2
      exact (hout i (by simp [support, hi, hi'])).1
    subst hφ
    simp only [instrs, hat, ne_eq, not_false_eq_true, dite_true]
    exact hc.cnot hat h3 h4 h5 fun i hi hi' => (hout i (by simp [support, hi, hi'])).2
  | meas b q =>
    obtain ⟨h1, h2, h3⟩ := h
    have hφ : φ = φ' := funext fun i => by
      by_cases hi : i = q
      · exact hi ▸ h1
      · exact (hout i (by simpa [support] using hi)).1
    subst hφ
    exact hc.mpp h3 h2 fun i hi => (hout i (by simpa [support] using hi)).2

open Classical in
/-- The pull-back through a list of operations on disjoint qubits. -/
theorem FlatCircuit.HasRegion.flatMap_instrs {u : ι → F2} {φ φ' : ι → CheckBasis} {r r' : ι → F2}
    {l : List (TimedOp ι)} (hl : l.Nodup)
    (hdis : ∀ op ∈ l, ∀ op' ∈ l, op ≠ op' → Disjoint op.support op'.support)
    (hne : ∀ c t, .cnot c t ∈ l → c ≠ t) (h : ∀ op ∈ l, op.Pull u φ φ' r r')
    {c : FlatCircuit ι} (hc : HasRegion u c φ' r') :
    HasRegion u (l.flatMap TimedOp.instrs ++ c)
      (fun q => if ∃ op ∈ l, q ∈ op.support then φ q else φ' q)
      (fun q => if ∃ op ∈ l, q ∈ op.support then r q else r' q) := by
  induction l with
  | nil => simpa using hc
  | cons op l ih =>
    obtain ⟨hop, hl⟩ := List.nodup_cons.1 hl
    have h1 := ih hl (fun a ha b hb => hdis a (by simp [ha]) b (by simp [hb]))
      (fun c t h => hne c t (by simp [h])) fun op h' => h op (by simp [h'])
    have hout : ∀ q ∈ op.support, ¬ ∃ op' ∈ l, q ∈ op'.support := by
      rintro q hq ⟨op', hop', hq'⟩
      exact disjoint_left.1 (hdis op (by simp) op' (by simp [hop'])
        fun h => hop (h ▸ hop')) hq hq'
    rw [List.flatMap_cons, List.append_assoc]
    refine TimedOp.Pull.hasRegion ((h op (by simp)).congr fun q hq => ?_)
      (fun a t h => hne a t (by simp [h])) (fun q hq => ?_) h1
    · have h2 : ∃ op' ∈ op :: l, q ∈ op'.support := ⟨op, by simp, hq⟩
      simp only [ite_eq_left h2, ite_eq_right (hout q hq), and_self]
    · simp only [List.mem_cons, exists_eq_or_imp, hq, false_or, and_self]

namespace TimedCircuit

variable {C : TimedCircuit ι} {φ : ℕ → ι → CheckBasis} {u : ι → F2} {R : ℕ → ι → F2}

variable (C) in
/-- **A family of regions**: `R n` is the region of the parity `u` at the start of step `n`, in the
frame `φ n`. It is empty at the end and changes in every step by the rule `TimedOp.Pull`. -/
structure IsRegion (φ : ℕ → ι → CheckBasis) (u : ι → F2) (R : ℕ → ι → F2) : Prop where
  /-- At the end of the circuit the region is empty. -/
  last : R C.N = 0
  /-- The pull-back through an operation. -/
  pull : ∀ n < C.N, ∀ op ∈ C.ops n, op.Pull u (φ n) (φ (n + 1)) (R n) (R (n + 1))
  /-- Nothing changes on a qubit without operation. -/
  stay : ∀ n < C.N, ∀ q, (∀ op ∈ C.ops n, q ∉ op.support) →
    φ n q = φ (n + 1) q ∧ R n q = R (n + 1) q

/-- **The region at the start of step `n`** is `R n`. -/
theorem IsRegion.hasRegion_tail (h : C.IsRegion φ u R) {n : ℕ} (hn : n ≤ C.N) :
    HasRegion u (C.tail n) (φ n) (R n) := by
  classical
  induction hn using Nat.decreasingInduction with
  | self => rw [C.tail_of_le le_rfl, h.last]; exact hasRegion_nil u _
  | of_succ n hn ih =>
    have h1 := ih.flatMap_instrs (C.ops n).nodup_toList
      (fun a ha b hb => C.disjoint n a (mem_toList.1 ha) b (mem_toList.1 hb))
      (fun c t h => C.cnot_ne n c t (mem_toList.1 h))
      fun op hop => h.pull n hn op (mem_toList.1 hop)
    rw [C.tail_of_lt hn]
    convert h1 using 1 <;> funext q <;> split_ifs with hq
    · rfl
    · exact (h.stay n hn q fun op hop hq' => hq ⟨op, mem_toList.2 hop, hq'⟩).1
    · rfl
    · exact (h.stay n hn q fun op hop hq' => hq ⟨op, mem_toList.2 hop, hq'⟩).2

/-- **A fault before step `n` flips the parity `u` iff it anticommutes with the region `R n`.** -/
theorem IsRegion.parityMask_dotProduct_pauliFlipVec (h : C.IsRegion φ u R) {n : ℕ} (hn : n ≤ C.N)
    (E : Pauli ι) : parityMask u C.flat ⬝ᵥ C.flat.pauliFlipVec (C.pos n) E =
      ∑ q, (φ n q).flips (E.x q, E.z q) * R n q := by
  rw [FlatCircuit.parityMask_dotProduct_pauliFlipVec, C.drop_pos hn,
    (h.hasRegion_tail hn).backProp, Pauli.form_toSymp_framed]

omit [Fintype ι] in
/-- Regions with the same frames can be added. -/
theorem IsRegion.sum_smul {κ : Type*} [Fintype κ] [Nonempty κ] (s : κ → F2) {u : κ → ι → F2}
    {R : κ → ℕ → ι → F2} (h : ∀ k, C.IsRegion φ (u k) (R k)) :
    C.IsRegion φ (∑ k, s k • u k) (fun n => ∑ k, s k • R k n) where
  last := sum_eq_zero fun k _ => by rw [(h k).last, smul_zero]
  pull n hn op hop := TimedOp.Pull.sum_smul s fun k => (h k).pull n hn op hop
  stay n hn q hq := by
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    refine ⟨((h k₀).stay n hn q hq).1, ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, ((h _).stay n hn q hq).2]

omit [DecidableEq ι] in
theorem _root_.FlatCircuit.measHermitian_append {c c' : FlatCircuit ι} (h : MeasHermitian c)
    (h' : MeasHermitian c') : MeasHermitian (c ++ c') := by
  induction c with
  | nil => exact h'
  | cons i c ih =>
    cases i with
    | gate g => exact ih h
    | mpp P => exact ⟨h.1, ih h.2⟩

omit [DecidableEq ι] in
theorem _root_.FlatCircuit.measHermitian_flatMap {α : Type*} {f : α → FlatCircuit ι} (l : List α)
    (h : ∀ a, MeasHermitian (f a)) : MeasHermitian (l.flatMap f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact measHermitian_append (h a) ih

theorem measHermitian_flat (C : TimedCircuit ι) : MeasHermitian C.flat :=
  measHermitian_flatMap _ fun _ => measHermitian_flatMap _ fun op => by
    cases op with
    | meas b q => exact ⟨b.isHermitian_op q, trivial⟩
    | cnot c t => simp only [TimedOp.instrs]; split_ifs <;> trivial
    | _ => trivial

/-- **The noiseless law of a timed circuit.** Let the qubits start in the basis states given by `b`,
and let the regions at the start of all detectors and observables lie on qubits whose frame agrees
with `b`. Then all detectors and observables are `0` with certainty. -/
theorem cleanDetObsProb_eq {D O : Type} [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    [Nonempty O] (δ : DetectorData C.flat D O) {ud : D → ι → F2} {uo : O → ι → F2}
    (hd : ∀ d, δ.det d = parityMask (ud d) C.flat) (ho : ∀ o, δ.obs o = parityMask (uo o) C.flat)
    {Rd : D → ℕ → ι → F2} {Ro : O → ℕ → ι → F2} (hRd : ∀ d, C.IsRegion φ (ud d) (Rd d))
    (hRo : ∀ o, C.IsRegion φ (uo o) (Ro o)) {b : ι → CheckBasis}
    (hbd : ∀ d q, Rd d 0 q ≠ 0 → φ 0 q = b q) (hbo : ∀ o q, Ro o 0 q ≠ 0 → φ 0 q = b q)
    (x : (D → F2) × (O → F2)) :
    cleanDetObsProb C.flat δ (vecMulVec (productKet b) (star (productKet b))) x =
      if x = (0, 0) then 1 else 0 := by
  have hreg : ∀ s : D ⊕ O → F2, HasRegion (∑ i, s i • Sum.elim ud uo i) C.flat (φ 0)
      (∑ i, s i • Sum.elim Rd Ro i 0) := fun s =>
    (IsRegion.sum_smul s (u := Sum.elim ud uo) (R := Sum.elim Rd Ro)
      (by rintro (d | o); exacts [hRd d, hRo o])).hasRegion_tail (Nat.zero_le _)
  have hmask : ∀ s : D ⊕ O → F2, s ᵥ* Matrix.fromRows δ.det δ.obs =
      parityMask (∑ i, s i • Sum.elim ud uo i) C.flat := by
    intro s
    funext m
    have hrow : ∀ i, Matrix.fromRows δ.det δ.obs i m =
        parityMask (Sum.elim ud uo i) C.flat m := by
      rintro (d | o)
      · exact congrFun (hd d) m
      · exact congrFun (ho o) m
    simp only [vecMul, dotProduct, hrow]
    simp only [parityMask, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  refine cleanDetObsProb_eq_ite C.measHermitian_flat δ (fun s => ?_) (fun s => ?_) x
  · rw [hmask]
    exact (hreg s).comm
  · rw [hmask, (hreg s).backProp]
    refine trace_framed_mul_productKet fun q hq => ?_
    by_contra hne
    refine hq ?_
    rw [Finset.sum_apply]
    refine sum_eq_zero fun i _ => ?_
    rw [Pi.smul_apply]
    rcases i with d | o
    · rw [show (Sum.elim Rd Ro (.inl d) 0 : ι → F2) q = 0 from
        not_not.1 (mt (hbd d q) hne), smul_zero]
    · rw [show (Sum.elim Rd Ro (.inr o) 0 : ι → F2) q = 0 from
        not_not.1 (mt (hbo o q) hne), smul_zero]

end TimedCircuit

end Region
