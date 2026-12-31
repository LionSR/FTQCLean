/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BlockCSSProgram
import FTQCLean.FT.ExtractionCompat

/-!
# One slot of syndrome extraction as a CSS circuit program

Gottesman (`arXiv:1310.2984v3`, Section 5) extracts the syndrome of a CSS code by coupling one
ancilla per check to the data qubits of the check by `CNOT`s and measuring the ancillas. This
file writes one such extraction **slot** as a program fragment of the CSS circuits of
`FTQCLean.FT.Tower.PauliCircuit` and computes both pictures of its run, with arbitrary faults,
tape and incoming state.

## The program

The ancillas are indexed by `A`, the data qubits by `Q`; `H : Matrix A Q F2` gives the qubits of
each check and `τ : A → Q → Fin S₀` the time step of each `CNOT` in a slot of `S₀` steps. At step
`0` every ancilla is prepared, at step `S₀ - 1` every ancilla is measured, and at the step
`τ a q` the ancilla `a` and the data qubit `q` with `H a q = 1` undergo a `CNOT`, always written
with the ancilla as first qubit (`Op.cnot (aq a) (dq q)`); its direction is given by its basis
bit. An ancilla or a data qubit not in a `CNOT` at some step waits there. The labels are
`Lab.anc a j` (the operation of the ancilla `a` at step `j`, including its `CNOT`) and
`Lab.dat q j` (the wait of an idle data qubit), mapped into the labels of an enclosing circuit
by `lab`.

## The pictures

In one picture (`X` or `Z`) every ancilla is a **reader** (`rd a = true`: prepared with bit `0`,
its `CNOT` adds the data bit onto it, and its measurement records it) or a **writer** (prepared
with its fresh tape bit, its `CNOT` adds its bit onto the data, and its measurement records
nothing). This is the basis of its labels, `ancBasis rd a j`. A `Z`-type check (reading `X`
errors) is a reader in the `X` picture and a writer in the `Z` picture, and an `X`-type check the
other way round (`FTQCLean.FT.Tower.ExtractionProgramCSS`).

* `ExtProg.toF_run_slotProg_dat`: the bit of a data qubit after the slot is its incoming bit plus
  the flips of all steps, `dataFlip`: the fault of its wait, or the data part of the fault of its
  `CNOT` plus, for a writer, the bit of the writer before that step (its tape bit and its faults
  at the earlier steps: the hook errors).
* `ExtProg.bf_run_slotProg_rec`: the record of a reader is the parity of the data bits it read,
  each at the step of its `CNOT`, plus its own faults.
* `ExtProg.run_slotProg_r_of_ne`, `ExtProg.run_slotProg_v_of_notMem`: nothing else is recorded
  or changed.
* `ExtProg.slotProg_nodup`, `ExtProg.prepFirst_slotProg`: the labels are distinct, and every
  `CNOT` and measurement acts on prepared qubits once the data qubits are.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 5.
-/

open Finset

namespace CSSTower

/-! ### Locations on disjoint qubits -/

section Disjoint

variable {R L : Type} [DecidableEq R] [DecidableEq L]

/-- Two locations act on disjoint qubits. -/
def SuppDisj (x y : L × Op R) : Prop :=
  ∀ r ∈ x.2.supp, r ∉ y.2.supp

/-- The bits of a location on its own qubits depend only on the incoming bits of those qubits. -/
theorem step_v_congr_of_supp (b : Bool) (l : L) (op : Op R) (f : PF) (w : Bool)
    {s s' : PSt R L} (h : ∀ r ∈ op.supp, s.v r = s'.v r) {r : R} (hr : r ∈ op.supp) :
    (step b l op f w s).v r = (step b l op f w s').v r := by
  cases op with
  | prep q =>
    obtain rfl : r = q := by simpa [Op.supp] using hr
    simp [step]
  | cnot a c hac =>
    have ha := h a (by simp [Op.supp])
    have hc := h c (by simp [Op.supp])
    rcases List.mem_pair.1 hr with rfl | rfl
    · cases b <;> simp [step, Function.update_of_ne hac, ha, hc]
    · cases b <;> simp [step, ha, hc]
  | meas q =>
    obtain rfl : r = q := by simpa [Op.supp] using hr
    have hq := h r (by simp [Op.supp])
    cases b <;> simp [step, hq]
  | wait q =>
    obtain rfl : r = q := by simpa [Op.supp] using hr
    have hq := h r (by simp [Op.supp])
    simp [step, hq]

/-- The record a location writes depends only on the incoming bits of its qubits and record. -/
theorem step_r_congr_of_supp (b : Bool) (l : L) (op : Op R) (f : PF) (w : Bool)
    {s s' : PSt R L} (h : ∀ r ∈ op.supp, s.v r = s'.v r) (hr : s.r l = s'.r l) :
    (step b l op f w s).r l = (step b l op f w s').r l := by
  cases op with
  | prep q => exact hr
  | cnot a c hac => cases b <;> exact hr
  | meas q =>
    have hq := h q (by simp [Op.supp])
    cases b
    · simp [step, hq]
    · exact hr
  | wait q => exact hr

/-- A location that is not a measurement with basis `false` writes no record. -/
theorem step_r_of_not_meas (b : Bool) (l : L) (op : Op R) (f : PF) (w : Bool) (s : PSt R L)
    (h : (∀ q, op ≠ .meas q) ∨ b = true) (l' : L) : (step b l op f w s).r l' = s.r l' := by
  cases op with
  | prep q => rfl
  | cnot a c hac => cases b <;> rfl
  | meas q =>
    obtain rfl := h.resolve_left fun h' => h' q rfl
    rfl
  | wait q => rfl

/-- **The bits after locations on disjoint qubits**: each qubit of a location of the list ends
with the bit that location gives it from the incoming state. -/
theorem run_v_of_pairwise (β : L → Bool) {P : List (L × Op R)} (hP : P.Pairwise SuppDisj)
    (F : L → PF) (ω : L → Bool) (s : PSt R L) {x : L × Op R} (hx : x ∈ P) {r : R}
    (hr : r ∈ x.2.supp) :
    (run β P F ω s).v r = (step (β x.1) x.1 x.2 (F x.1) (ω x.1) s).v r := by
  revert hP hx
  induction P generalizing s with
  | nil => intro _ hx; simp at hx
  | cons y P ih =>
    intro hP hx
    rw [List.pairwise_cons] at hP
    rw [run_cons]
    by_cases hxP : x ∈ P
    · rw [ih _ hP.2 hxP]
      refine step_v_congr_of_supp _ _ _ _ _ (fun r' hr' => ?_) hr
      exact BlockProg.step_v_of_notMem _ _ _ _ _ _ fun hy => hP.1 x hxP r' hy hr'
    · obtain rfl : x = y := (List.mem_cons.1 hx).resolve_right hxP
      exact BlockProg.run_v_of_notMem _ _ _ _ _ fun z hz hz' => hP.1 z hz r hr hz'

/-- **The records after locations on disjoint qubits with distinct labels**: the record of a
location of the list is the one it writes from the incoming state. -/
theorem run_r_of_pairwise (β : L → Bool) {P : List (L × Op R)} (hP : P.Pairwise SuppDisj)
    (hn : (P.map Prod.fst).Nodup) (F : L → PF) (ω : L → Bool) (s : PSt R L) {x : L × Op R}
    (hx : x ∈ P) : (run β P F ω s).r x.1 = (step (β x.1) x.1 x.2 (F x.1) (ω x.1) s).r x.1 := by
  revert hP hn hx
  induction P generalizing s with
  | nil => intro _ _ hx; simp at hx
  | cons y P ih =>
    intro hP hn hx
    rw [List.pairwise_cons] at hP
    rw [List.map_cons, List.nodup_cons] at hn
    rw [run_cons]
    by_cases hxP : x ∈ P
    · rw [ih _ hP.2 hn.2 hxP]
      have hne : x.1 ≠ y.1 := fun he => hn.1 (he ▸ List.mem_map_of_mem hxP)
      refine step_r_congr_of_supp _ _ _ _ _ (fun r' hr' => ?_)
        (BlockProg.step_r_of_ne _ _ _ _ _ _ hne)
      exact BlockProg.step_v_of_notMem _ _ _ _ _ _ fun hy => hP.1 x hxP r' hy hr'
    · obtain rfl : x = y := (List.mem_cons.1 hx).resolve_right hxP
      exact BlockProg.run_r_of_notMem _ _ _ _ _ hn.1

/-- **A record cell written by no measurement of basis `false` is left alone.** -/
theorem run_r_of_forall (β : L → Bool) {P : List (L × Op R)} (F : L → PF) (ω : L → Bool)
    (s : PSt R L) {l : L} (h : ∀ x ∈ P, x.1 = l → (∀ q, x.2 ≠ .meas q) ∨ β x.1 = true) :
    (run β P F ω s).r l = s.r l := by
  induction P generalizing s with
  | nil => rfl
  | cons y P ih =>
    rw [run_cons, ih _ fun x hx => h x (List.mem_cons_of_mem _ hx)]
    by_cases hy : y.1 = l
    · exact step_r_of_not_meas _ _ _ _ _ _ (h y List.mem_cons_self hy) l
    · exact BlockProg.step_r_of_ne _ _ _ _ _ _ (Ne.symm hy)

/-- The bits of a `CNOT` in `F2`: the second qubit receives the first for basis `false`. -/
theorem bf_step_cnot_snd (b : Bool) (l : L) {a c : R} (h : a ≠ c) (f : PF) (w : Bool)
    (s : PSt R L) : F2.ofBool ((step b l (.cnot a c h) f w s).v c) =
      F2.ofBool (s.v c) + (if b then 0 else F2.ofBool (s.v a)) + F2.ofBool f.1.2 := by
  cases b <;> simp [step, bf_add]

/-- The bits of a `CNOT` in `F2`: the first qubit receives the second for basis `true`. -/
theorem bf_step_cnot_fst (b : Bool) (l : L) {a c : R} (h : a ≠ c) (f : PF) (w : Bool)
    (s : PSt R L) : F2.ofBool ((step b l (.cnot a c h) f w s).v a) =
      F2.ofBool (s.v a) + (if b then F2.ofBool (s.v c) else 0) + F2.ofBool f.1.1 := by
  cases b <;> simp [step, Function.update_of_ne h, bf_add]

theorem bf_step_prep (b : Bool) (l : L) (q : R) (f : PF) (w : Bool) (s : PSt R L) :
    F2.ofBool ((step b l (.prep q) f w s).v q) = (if b then F2.ofBool w else 0) + F2.ofBool f.1.1 :=
      by
  cases b <;> simp [step, bf_add]

theorem bf_step_wait (b : Bool) (l : L) (q : R) (f : PF) (w : Bool) (s : PSt R L) :
    F2.ofBool ((step b l (.wait q) f w s).v q) = F2.ofBool (s.v q) + F2.ofBool f.1.1 := by
  simp [step, bf_add]

theorem bf_step_meas_r (l : L) (q : R) (f : PF) (w : Bool) (s : PSt R L) :
    F2.ofBool ((step false l (.meas q) f w s).r l) = F2.ofBool (s.v q) + F2.ofBool f.2 := by
  simp [step, bf_add]

end Disjoint

namespace ExtProg

/-! ### The program of one slot -/

/-- **The labels of one slot**: the operation of the ancilla `a` at step `j` (its preparation,
`CNOT`, wait or measurement) and the wait of the idle data qubit `q` at step `j`. -/
inductive Lab (A Q : Type) (S₀ : ℕ) where
  /-- The operation of the ancilla `a` at step `j`. -/
  | anc (a : A) (j : Fin S₀)
  /-- The wait of the data qubit `q` at step `j`. -/
  | dat (q : Q) (j : Fin S₀)
  deriving DecidableEq

/-- **The qubits of one slot**: ancillas `aq a` and data qubits `dq q` of an enclosing register
`R`, pairwise distinct. -/
structure Qubits (A Q R : Type) where
  /-- The ancilla of the check `a`. -/
  aq : A → R
  /-- The data qubit `q`. -/
  dq : Q → R
  aq_injective : Function.Injective aq
  dq_injective : Function.Injective dq
  aq_ne_dq : ∀ a q, aq a ≠ dq q

/-- The step `S₀ - 1` of the measurement of the ancillas. -/
def lastStep {S₀ : ℕ} (h : 2 ≤ S₀) : Fin S₀ :=
  ⟨S₀ - 1, by omega⟩

/-- The step `0` of the preparation of the ancillas. -/
def firstStep {S₀ : ℕ} (h : 2 ≤ S₀) : Fin S₀ :=
  ⟨0, by omega⟩

@[simp] theorem lastStep_val {S₀ : ℕ} (h : 2 ≤ S₀) : (lastStep h : ℕ) = S₀ - 1 := rfl

@[simp] theorem firstStep_val {S₀ : ℕ} (h : 2 ≤ S₀) : (firstStep h : ℕ) = 0 := rfl

/-- **The basis of the operation of an ancilla in a picture**: a reader (`rd a`) is prepared
with bit `0` (basis `false`), its `CNOT` adds the data bit onto it (basis `true`, the ancilla
being the first qubit) and its measurement records (basis `false`); a writer has the opposite
bases. -/
def ancBasis {A : Type} {S₀ : ℕ} (rd : A → Bool) (a : A) (j : Fin S₀) : Bool :=
  if rd a then decide ((j : ℕ) ≠ 0 ∧ (j : ℕ) + 1 ≠ S₀) else decide ((j : ℕ) = 0 ∨ (j : ℕ) + 1 = S₀)

theorem not_ancBasis {A : Type} {S₀ : ℕ} (rd : A → Bool) (a : A) (j : Fin S₀) :
    (!ancBasis rd a j) = ancBasis (fun a => !rd a) a j := by
  by_cases h1 : (j : ℕ) = 0 <;> by_cases h2 : (j : ℕ) + 1 = S₀ <;> cases h : rd a <;>
    simp [ancBasis, h, h1, h2]

/-- **The schedule conditions of a slot**: a preparation step and a distinct measurement step,
every `CNOT` strictly between them, and a valid schedule (every ancilla and every data qubit in
at most one `CNOT` per step). -/
structure Sched {A Q : Type} {S₀ : ℕ} (H : Matrix A Q F2) (τ : A → Q → Fin S₀) : Prop where
  two_le : 2 ≤ S₀
  pos : ∀ a q, H a q ≠ 0 → 0 < (τ a q : ℕ)
  last : ∀ a q, H a q ≠ 0 → (τ a q : ℕ) + 1 < S₀
  valid : ExtractionSchedule.Valid H τ

section Prog

variable {A Q R L : Type} {S₀ : ℕ}
  (H : Matrix A Q F2) (τ : A → Q → Fin S₀) (lab : Lab A Q S₀ → L) (W : Qubits A Q R)

/-- The data qubit `q` is in a `CNOT` at step `j`. -/
def Busy (j : Fin S₀) (q : Q) : Prop :=
  ∃ a, H a q ≠ 0 ∧ τ a q = j

/-- The ancilla `a` is in a `CNOT` at step `j`. -/
def AncBusy (j : Fin S₀) (a : A) : Prop :=
  ∃ q, H a q ≠ 0 ∧ τ a q = j

instance instDecidableBusy [Fintype A] (j : Fin S₀) (q : Q) : Decidable (Busy H τ j q) :=
  inferInstanceAs (Decidable (∃ a, H a q ≠ 0 ∧ τ a q = j))

instance instDecidableAncBusy [Fintype Q] (j : Fin S₀) (a : A) :
    Decidable (AncBusy H τ j a) :=
  inferInstanceAs (Decidable (∃ q, H a q ≠ 0 ∧ τ a q = j))

/-- The operation of an ancilla at a step without `CNOT`: preparation at step `0`, measurement
at step `S₀ - 1`, wait otherwise. -/
def ancOp (j : Fin S₀) (a : A) : Op R :=
  if (j : ℕ) = 0 then .prep (W.aq a) else if (j : ℕ) + 1 = S₀ then .meas (W.aq a)
  else .wait (W.aq a)

theorem supp_ancOp (j : Fin S₀) (a : A) : (ancOp W j a).supp = [W.aq a] := by
  unfold ancOp
  split_ifs <;> rfl

variable [Fintype A] [Fintype Q]

/-- The `CNOT`s of step `j`. -/
noncomputable def cnotLayer (j : Fin S₀) : List (L × Op R) :=
  (univ.filter fun e : A × Q => H e.1 e.2 ≠ 0 ∧ τ e.1 e.2 = j).toList.map
    fun e => (lab (.anc e.1 j), .cnot (W.aq e.1) (W.dq e.2) (W.aq_ne_dq e.1 e.2))

/-- The operations of the ancillas without `CNOT` at step `j`. -/
noncomputable def ancLayer (j : Fin S₀) : List (L × Op R) :=
  (univ.filter fun a => ¬ AncBusy H τ j a).toList.map fun a => (lab (.anc a j), ancOp W j a)

/-- The waits of the data qubits without `CNOT` at step `j`. -/
noncomputable def datLayer (j : Fin S₀) : List (L × Op R) :=
  (univ.filter fun q => ¬ Busy H τ j q).toList.map fun q => (lab (.dat q j), .wait (W.dq q))

/-- **Step `j` of the slot.** -/
noncomputable def layer (j : Fin S₀) : List (L × Op R) :=
  cnotLayer H τ lab W j ++ ancLayer H τ lab W j ++ datLayer H τ lab W j

/-- The first `n` steps of the slot. -/
noncomputable def progUpTo (n : ℕ) : List (L × Op R) :=
  (List.range n).flatMap fun k => if h : k < S₀ then layer H τ lab W ⟨k, h⟩ else []

/-- **One slot of syndrome extraction** (Gottesman, `arXiv:1310.2984v3`, Section 5): the
`S₀` steps in order. -/
noncomputable def slotProg : List (L × Op R) :=
  progUpTo H τ lab W S₀

theorem progUpTo_succ (n : ℕ) :
    progUpTo H τ lab W (n + 1) =
      progUpTo H τ lab W n ++ if h : n < S₀ then layer H τ lab W ⟨n, h⟩ else [] := by
  simp [progUpTo, List.range_succ, List.flatMap_append]

theorem mem_layer_cnot {j : Fin S₀} {a : A} {q : Q} (ha : H a q ≠ 0) (hj : τ a q = j) :
    (lab (.anc a j), .cnot (W.aq a) (W.dq q) (W.aq_ne_dq a q)) ∈ layer H τ lab W j :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.2 ⟨(a, q), mem_toList.2 (mem_filter.2 ⟨mem_univ _, ha, hj⟩), rfl⟩))

theorem mem_layer_anc {j : Fin S₀} {a : A} (ha : ¬ AncBusy H τ j a) :
    (lab (.anc a j), ancOp W j a) ∈ layer H τ lab W j :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.2 ⟨a, mem_toList.2 (mem_filter.2 ⟨mem_univ _, ha⟩), rfl⟩))

theorem mem_layer_dat {j : Fin S₀} {q : Q} (hq : ¬ Busy H τ j q) :
    (lab (.dat q j), .wait (W.dq q)) ∈ layer H τ lab W j :=
  List.mem_append_right _
    (List.mem_map.2 ⟨q, mem_toList.2 (mem_filter.2 ⟨mem_univ _, hq⟩), rfl⟩)

/-- The locations of a step, by kind. -/
theorem mem_layer {j : Fin S₀} {x : L × Op R} (hx : x ∈ layer H τ lab W j) :
    (∃ a q, H a q ≠ 0 ∧ τ a q = j ∧
      x = (lab (.anc a j), .cnot (W.aq a) (W.dq q) (W.aq_ne_dq a q))) ∨
    (∃ a, ¬ AncBusy H τ j a ∧ x = (lab (.anc a j), ancOp W j a)) ∨
    (∃ q, ¬ Busy H τ j q ∧ x = (lab (.dat q j), .wait (W.dq q))) := by
  simp only [layer, cnotLayer, ancLayer, datLayer, List.mem_append, List.mem_map, mem_toList,
    mem_filter, mem_univ, true_and] at hx
  rcases hx with (⟨e, he, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨q, hq, rfl⟩
  · exact Or.inl ⟨e.1, e.2, he.1, he.2, rfl⟩
  · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
  · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)

theorem mem_progUpTo {n : ℕ} {x : L × Op R} (hx : x ∈ progUpTo H τ lab W n) :
    ∃ j : Fin S₀, (j : ℕ) < n ∧ x ∈ layer H τ lab W j := by
  simp only [progUpTo, List.mem_flatMap, List.mem_range] at hx
  obtain ⟨k, hk, hx⟩ := hx
  split_ifs at hx with h
  · exact ⟨⟨k, h⟩, hk, hx⟩
  · simp at hx

/-! ### Distinct labels and disjoint supports -/

theorem pairwise_toList_map {α β : Type} {s : Finset α} {f : α → β} {Rel : β → β → Prop}
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Rel (f x) (f y)) : (s.toList.map f).Pairwise Rel :=
  List.pairwise_map.2 ((nodup_toList s).imp_of_mem fun hx hy hne =>
    h _ (mem_toList.1 hx) _ (mem_toList.1 hy) hne)

variable {H τ lab W}

/-- **The locations of a step act on disjoint qubits and have distinct labels.** -/
theorem pairwise_layer (hv : ExtractionSchedule.Valid H τ) (hlab : Function.Injective lab)
    (j : Fin S₀) :
    (layer H τ lab W j).Pairwise fun x y => SuppDisj x y ∧ x.1 ≠ y.1 := by
  have haq := W.aq_injective
  have hdq := W.dq_injective
  have hne := W.aq_ne_dq
  rw [layer, cnotLayer, ancLayer, datLayer, List.pairwise_append, List.pairwise_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine pairwise_toList_map fun e he e' he' hee => ⟨fun r hr hr' => ?_, fun hl => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at he he'
      simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hr hr'
      rcases hr with rfl | rfl <;> rcases hr' with h' | h'
      · have h1 := haq h'
        exact hv.1 e.1 e.2 e'.2 he.1 (h1 ▸ he'.1) (fun h2 => hee (Prod.ext h1 h2))
          (he.2.trans (h1 ▸ he'.2).symm)
      · exact hne _ _ h'
      · exact hne _ _ h'.symm
      · have h1 := hdq h'
        exact hv.2 e.1 e'.1 e.2 he.1 (h1 ▸ he'.1) (fun h2 => hee (Prod.ext h2 h1))
          (he.2.trans (h1 ▸ he'.2).symm)
    · simp only [mem_filter, mem_univ, true_and] at he he'
      have h1 : e.1 = e'.1 := (Lab.anc.inj (hlab hl)).1
      refine hv.1 e.1 e.2 e'.2 he.1 (h1 ▸ he'.1) (fun h2 => hee (Prod.ext h1 h2)) ?_
      exact he.2.trans (h1 ▸ he'.2).symm
  · refine pairwise_toList_map fun a _ a' _ haa => ⟨fun r hr hr' => ?_, fun hl => ?_⟩
    · rw [supp_ancOp, List.mem_singleton] at hr hr'
      exact haa (haq (hr.symm.trans hr'))
    · exact haa (Lab.anc.inj (hlab hl)).1
  · intro x hx y hy
    simp only [List.mem_map, mem_toList, mem_filter, mem_univ, true_and] at hx hy
    obtain ⟨e, he, rfl⟩ := hx
    obtain ⟨a', ha', rfl⟩ := hy
    refine ⟨fun r hr hr' => ?_, fun hl => ?_⟩
    · rw [supp_ancOp, List.mem_singleton] at hr'
      simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr'
      rcases hr with h' | h'
      · exact ha' ⟨e.2, (haq h') ▸ he.1, (haq h') ▸ he.2⟩
      · exact hne _ _ h'
    · have h1 : e.1 = a' := (Lab.anc.inj (hlab hl)).1
      exact ha' ⟨e.2, h1 ▸ he.1, h1 ▸ he.2⟩
  · refine pairwise_toList_map fun q _ q' _ hqq => ⟨fun r hr hr' => ?_, fun hl => ?_⟩
    · simp only [Op.supp, List.mem_singleton] at hr hr'
      exact hqq (hdq (hr.symm.trans hr'))
    · exact hqq (Lab.dat.inj (hlab hl)).1
  · intro x hx y hy
    simp only [List.mem_append, List.mem_map, mem_toList, mem_filter, mem_univ,
      true_and] at hx hy
    obtain ⟨q', hq', rfl⟩ := hy
    rcases hx with ⟨e, he, rfl⟩ | ⟨a, ha, rfl⟩
    · refine ⟨fun r hr hr' => ?_, fun hl => ?_⟩
      · simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hr hr'
        subst hr'
        rcases hr with h' | h'
        · exact hne _ _ h'.symm
        · exact hq' ⟨e.1, (hdq h') ▸ he.1, (hdq h') ▸ he.2⟩
      · cases hlab hl
    · refine ⟨fun r hr hr' => ?_, fun hl => ?_⟩
      · rw [supp_ancOp, List.mem_singleton] at hr
        simp only [Op.supp, List.mem_singleton] at hr'
        subst hr
        exact hne _ _ hr'
      · cases hlab hl

/-- The step of a label. -/
def Lab.step {A Q : Type} {S₀ : ℕ} : Lab A Q S₀ → Fin S₀
  | .anc _ j => j
  | .dat _ j => j

theorem exists_step_of_mem_layer {j : Fin S₀} {x : L × Op R} (hx : x ∈ layer H τ lab W j) :
    ∃ y : Lab A Q S₀, y.step = j ∧ x.1 = lab y := by
  rcases mem_layer H τ lab W hx with ⟨a, q, -, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨q, -, rfl⟩
  · exact ⟨.anc a j, rfl, rfl⟩
  · exact ⟨.anc a j, rfl, rfl⟩
  · exact ⟨.dat q j, rfl, rfl⟩

/-- **The labels of the first `n` steps are distinct.** -/
theorem progUpTo_nodup (hv : ExtractionSchedule.Valid H τ) (hlab : Function.Injective lab)
    (n : ℕ) : ((progUpTo H τ lab W n).map Prod.fst).Nodup := by
  induction n with
  | zero => simp [progUpTo]
  | succ n ih =>
    rw [progUpTo_succ, List.map_append, List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · split_ifs with h
      · exact List.pairwise_map.2 ((pairwise_layer hv hlab _).imp And.right)
      · simp
    · intro l hl l' hl' he
      split_ifs at hl' with h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
        obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hl'
        obtain ⟨j, hj, hxj⟩ := mem_progUpTo H τ lab W hx
        obtain ⟨y, hy, hy'⟩ := exists_step_of_mem_layer hxj
        obtain ⟨y', hy₁, hy₁'⟩ := exists_step_of_mem_layer hx'
        have := congrArg Lab.step (hlab (hy'.symm.trans (he.trans hy₁')))
        rw [hy, hy₁] at this
        exact absurd (congrArg Fin.val this) (by simp; omega)
      · simp at hl'

/-- **The labels of the slot are distinct.** -/
theorem slotProg_nodup (hv : ExtractionSchedule.Valid H τ) (hlab : Function.Injective lab) :
    ((slotProg H τ lab W).map Prod.fst).Nodup :=
  progUpTo_nodup hv hlab S₀

omit [Fintype A] [Fintype Q] in
/-- A program whose `CNOT`s, measurements and waits act on qubits of `S` prepares before use. -/
theorem prepFirst_of_forall {S : Set R} {P : List (L × Op R)}
    (h : ∀ x ∈ P, ∀ r ∈ x.2.supp, (∀ q, x.2 ≠ .prep q) → r ∈ S) : PrepFirst S P := by
  induction P generalizing S with
  | nil => trivial
  | cons x P ih =>
    have h' : ∀ y ∈ P, ∀ r ∈ y.2.supp, (∀ q, y.2 ≠ .prep q) → r ∈ S :=
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h₀ := h x List.mem_cons_self
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q => exact BlockProg.prepFirst_mono (Set.subset_insert _ _) (ih h')
    | cnot a b hab =>
      exact ⟨h₀ a (by simp [Op.supp]) (fun q => by simp),
        h₀ b (by simp [Op.supp]) (fun q => by simp), ih h'⟩
    | meas q => exact ⟨h₀ q (by simp [Op.supp]) (fun q => by simp), ih h'⟩
    | wait q => exact ih h'

theorem mem_progUpTo_of_mem_layer {n : ℕ} {j : Fin S₀} (hj : (j : ℕ) < n) {x : L × Op R}
    (hx : x ∈ layer H τ lab W j) : x ∈ progUpTo H τ lab W n := by
  simp only [progUpTo, List.mem_flatMap, List.mem_range]
  exact ⟨j, hj, by simpa [j.isLt] using hx⟩

/-- **The slot prepares before use**: once its data qubits are prepared, every `CNOT` and every
measurement of the slot acts on prepared qubits (the ancillas being prepared at step `0`). -/
theorem prepFirst_slotProg (hs : Sched H τ) {S : Set R} (hS : ∀ q, W.dq q ∈ S) :
    PrepFirst S (slotProg H τ lab W) := by
  suffices ∀ n, PrepFirst S (progUpTo H τ lab W n) from this S₀
  intro n
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [progUpTo_succ]
    refine BlockProg.prepFirst_append ih (prepFirst_of_forall fun x hx r hr hp => ?_)
    split_ifs at hx with h
    · rcases mem_layer H τ lab W hx with ⟨a, q, ha, hτ, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨q, -, rfl⟩
      · have h0 : 0 < n := (hs.pos a q ha).trans_eq (congrArg Fin.val hτ)
        have hpa : W.aq a ∈ BlockProg.prepped (progUpTo H τ lab W n) := by
          have hna : ¬ AncBusy H τ (firstStep hs.two_le) a := fun ⟨q', hq', he⟩ =>
            absurd (congrArg Fin.val he) (by have := hs.pos a q' hq'; simp; omega)
          refine ⟨lab (.anc a (firstStep hs.two_le)), ?_⟩
          have hm := mem_progUpTo_of_mem_layer (n := n) (by simpa using h0)
            (mem_layer_anc H τ lab W hna)
          simpa [ancOp] using hm
        simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact Or.inr hpa
        · exact Or.inl (hS q)
      · rw [supp_ancOp, List.mem_singleton] at hr
        subst hr
        have hn0 : n ≠ 0 := fun h0 => hp (W.aq a) (by simp [ancOp, h0])
        refine Or.inr ⟨lab (.anc a (firstStep hs.two_le)), ?_⟩
        have hna : ¬ AncBusy H τ (firstStep hs.two_le) a := fun ⟨q', hq', he⟩ =>
          absurd (congrArg Fin.val he) (by have := hs.pos a q' hq'; simp; omega)
        have hm := mem_progUpTo_of_mem_layer (n := n) (by simp; omega)
          (mem_layer_anc H τ lab W hna)
        simpa [ancOp] using hm
      · simp only [Op.supp, List.mem_singleton] at hr
        subst hr
        exact Or.inl (hS q)
    · simp at hx

end Prog

end ExtProg

end CSSTower
