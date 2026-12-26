/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSLeadingEC
import FTQCLean.FT.Threshold.Fibonacci.Stage
import FTQCLean.FT.Tower.CSSLine

/-!
# The locations of an encoded circuit

A CSS circuit `D` is encoded in the blocks of the Fibonacci scheme. Every qubit of `D` is held by a
block. Every location of `D` has two fresh Bell pairs and is replaced by seven transversal
locations (`FibonacciScheme.cellProg`):

* a `CNOT` is a transversal `CNOT` followed by the teleportation of both blocks, and a wait is a
  teleportation;
* a preparation measures one half of a Bell pair in the basis of the preparation;
* a measurement measures the block, and prepares a new one in the same way.

After the location the qubits are held by the other halves of its Bell pairs. This file is the
bookkeeping on whole blocks: every block is used by one location of `D` only
(`FibonacciScheme.cells_pairwise`), so the records of a location depend only on the blocks that it
measures and on its own faults (`FibonacciScheme.record_encoded`).

## Main definitions

* `FibonacciScheme.Blk`: the blocks.
* `FibonacciScheme.cells`: the locations of `D`, each with the blocks holding the qubits before it.
* `FibonacciScheme.cellProg`, `FibonacciScheme.encoded`: the locations on blocks, and the circuit
  that they form.
* `FibonacciScheme.testBlk`, `FibonacciScheme.slotR`: the blocks whose sum a location records, and
  the label of the record.

## Main statements

* `FibonacciScheme.cells_pairwise`: different locations of `D` use different blocks.
* `FibonacciScheme.record_encoded`: the records.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section III; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 13.1.
-/

open Finset CSSTower

namespace FibonacciScheme

/-! ### Blocks -/

section Blocks

variable {Q L : Type}

/-- **The blocks**: one for the initial state of every qubit, and the halves of two Bell pairs for
every location. -/
abbrev Blk (Q L : Type) : Type := Q ⊕ ((L × Bool) × Bool)

/-- The half `h` of the Bell pair `p` of the location `l`: `false` is measured, `true` holds a qubit
after the location. -/
abbrev half (l : L) (p h : Bool) : Blk Q L := Sum.inr ((l, p), h)

variable [DecidableEq Q]

/-- The Bell pair for the qubit `q` of a location: the second one for the second qubit of a
`CNOT`. -/
def port : Op Q → Q → Bool
  | .cnot _ c _, q => decide (q = c)
  | _, _ => false

theorem port_inj {op : Op Q} {q q' : Q} (h : q ∈ op.supp) (h' : q' ∈ op.supp)
    (hp : port op q = port op q') : q = q' := by
  cases op with
  | cnot a c hac =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at h h'
    simp only [port, decide_eq_decide] at hp
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp_all
  | _ =>
    simp only [Op.supp, List.mem_singleton] at h h'
    exact h.trans h'.symm

/-- **The blocks holding the qubits after a location.** -/
def next (l : L) (op : Op Q) (H : Q → Blk Q L) (q : Q) : Blk Q L :=
  if q ∈ op.supp then half l (port op q) true else H q

/-- A location with the blocks holding the qubits before it. -/
abbrev Cell (Q L : Type) : Type := L × Op Q × (Q → Blk Q L)

/-- **The locations of a program with the blocks holding the qubits.** -/
def cells : (Q → Blk Q L) → List (L × Op Q) → List (Cell Q L)
  | _, [] => []
  | H, x :: P => (x.1, x.2, H) :: cells (next x.1 x.2 H) P

theorem map_cells (H : Q → Blk Q L) (P : List (L × Op Q)) :
    (cells H P).map (fun c => (c.1, c.2.1)) = P := by
  induction P generalizing H with
  | nil => rfl
  | cons x P ih => exact congrArg (x :: ·) (ih _)

theorem map_fst_cells (H : Q → Blk Q L) (P : List (L × Op Q)) :
    (cells H P).map Prod.fst = P.map Prod.fst := by
  conv_rhs => rw [← map_cells H P, List.map_map]
  rfl

/-- Different qubits are held by different blocks, which are fresh for the program `P`. -/
def Valid (H : Q → Blk Q L) (P : List (L × Op Q)) : Prop :=
  Function.Injective H ∧ ∀ q k p h, H q = half k p h → h = true ∧ k ∉ P.map Prod.fst

omit [DecidableEq Q] in
theorem valid_inl (P : List (L × Op Q)) : Valid Sum.inl P :=
  ⟨Sum.inl_injective, fun _ _ _ _ h => absurd h Sum.inl_ne_inr⟩

theorem Valid.next {H : Q → Blk Q L} {x : L × Op Q} {P : List (L × Op Q)} (h : Valid H (x :: P))
    (hP : ((x :: P).map Prod.fst).Nodup) : Valid (next x.1 x.2 H) P := by
  obtain ⟨h1, h2⟩ := h
  rw [List.map_cons, List.nodup_cons] at hP
  constructor
  · intro q q' hq
    rw [FibonacciScheme.next, FibonacciScheme.next] at hq
    split_ifs at hq with hs hs' hs'
    · exact port_inj hs hs' (congrArg (fun u : (L × Bool) × Bool => u.1.2) (Sum.inr.inj hq))
    · exact absurd List.mem_cons_self (h2 _ _ _ _ hq.symm).2
    · exact absurd List.mem_cons_self (h2 _ _ _ _ hq).2
    · exact h1 hq
  · intro q k p h hq
    rw [FibonacciScheme.next] at hq
    split_ifs at hq
    · obtain ⟨h3, h4⟩ := Prod.mk.inj (Sum.inr.inj hq)
      obtain ⟨rfl, -⟩ := Prod.mk.inj h3
      exact ⟨h4.symm, hP.1⟩
    · exact ⟨(h2 _ _ _ _ hq).1, fun hk => (h2 _ _ _ _ hq).2 (List.mem_cons_of_mem _ hk)⟩

/-- The blocks of a location are different, and fresh for it. -/
theorem cells_valid {H : Q → Blk Q L} {P : List (L × Op Q)} (h : Valid H P)
    (hP : (P.map Prod.fst).Nodup) : ∀ c ∈ cells H P, Valid c.2.2 [(c.1, c.2.1)] := by
  induction P generalizing H with
  | nil => exact fun c hc => absurd hc List.not_mem_nil
  | cons x P ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨h.1, fun q k p h' hq => ⟨(h.2 q k p h' hq).1, fun hk => (h.2 q k p h' hq).2 (by
        rw [List.map_cons, List.map_nil, List.mem_singleton] at hk
        rw [hk]
        exact List.mem_cons_self)⟩⟩
    · exact ih (h.next hP) (List.nodup_cons.mp hP).2 c hc

/-- A block that holds no qubit at the beginning and is no output of the program is never used to
hold a qubit. -/
theorem cells_avoid {H : Q → Blk Q L} {P : List (L × Op Q)} {u : Blk Q L} (h : ∀ q, H q ≠ u)
    (hu : ∀ k ∈ P.map Prod.fst, ∀ p, half k p true ≠ u) : ∀ c ∈ cells H P, ∀ q, c.2.2 q ≠ u := by
  induction P generalizing H with
  | nil => exact fun c hc => absurd hc List.not_mem_nil
  | cons x P ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h
    · refine ih (fun q => ?_) (fun k hk => hu k (List.mem_cons_of_mem _ hk)) c hc
      rw [next]
      split_ifs
      · exact hu _ List.mem_cons_self _
      · exact h q

/-- **Different locations use different blocks**: the blocks used by a location hold no qubit
later, and they are no outputs of later locations. -/
theorem cells_pairwise {H : Q → Blk Q L} {P : List (L × Op Q)} (h : Valid H P)
    (hP : (P.map Prod.fst).Nodup) : (cells H P).Pairwise fun c c' =>
      c.1 ≠ c'.1 ∧ (∀ q ∈ c.2.1.supp, ∀ q', c'.2.2 q' ≠ c.2.2 q) ∧
        ∀ q k p h, c.2.2 q = half k p h → k ≠ c'.1 := by
  induction P generalizing H with
  | nil => exact List.Pairwise.nil
  | cons x P ih =>
    refine List.Pairwise.cons (fun c hc => ?_) (ih (h.next hP) (List.nodup_cons.mp hP).2)
    have hc1 : c.1 ∈ P.map Prod.fst := by
      rw [← map_fst_cells (next x.1 x.2 H) P]
      exact List.mem_map_of_mem hc
    refine ⟨fun he => (List.nodup_cons.mp hP).1 (he ▸ hc1), fun q hq => ?_, fun q k p h' hq he =>
      (h.2 q k p h' hq).2 (he ▸ List.mem_cons_of_mem _ hc1)⟩
    refine cells_avoid (fun q' => ?_) (fun k hk p he => ?_) c hc
    · rw [next]
      split_ifs with hs
      · exact fun he => (h.2 _ _ _ _ he.symm).2 List.mem_cons_self
      · exact fun he => hs (h.1 he ▸ hq)
    · exact (h.2 _ _ _ _ he.symm).2 (List.mem_cons_of_mem _ hk)

end Blocks

/-! ### The locations on blocks -/

section Locations

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- An idle location, on a half that is not used. -/
abbrev idle (l : L) : Op (Blk Q L) := .prep (half l true false)

/-- **The locations on blocks of a location of `D`.** -/
def cellProg : Cell Q L → List ((L × Fin 7) × Op (Blk Q L))
  | (l, .cnot a c _, H) => [((l, 0), CSSLine.mainOp (H a) (H c)),
      ((l, 1), CSSLine.mainOp (H a) (half l false false)),
      ((l, 2), CSSLine.mainOp (H c) (half l true false)), ((l, 3), .meas (H a)),
      ((l, 4), .meas (half l false false)), ((l, 5), .meas (H c)),
      ((l, 6), .meas (half l true false))]
  | (l, .wait q, H) => [((l, 0), idle l), ((l, 1), CSSLine.mainOp (H q) (half l false false)),
      ((l, 2), idle l), ((l, 3), .meas (H q)), ((l, 4), .meas (half l false false)),
      ((l, 5), idle l), ((l, 6), idle l)]
  | (l, .prep _, _) => [((l, 0), idle l), ((l, 1), idle l), ((l, 2), idle l), ((l, 3), idle l),
      ((l, 4), .meas (half l false false)), ((l, 5), idle l), ((l, 6), idle l)]
  | (l, .meas q, H) => [((l, 0), idle l), ((l, 1), idle l), ((l, 2), idle l),
      ((l, 3), .meas (H q)), ((l, 4), .meas (half l false false)), ((l, 5), idle l),
      ((l, 6), idle l)]

/-- **The bases of the locations on blocks** of a location of basis `b`: a teleportation measures
the data in the basis `X` and the half of the pair in the basis `Z`. -/
def cellBasis (b : Bool) : Op Q → Fin 7 → Bool
  | .cnot _ _ _ | .wait _ => ![b, false, false, true, false, true, false]
  | .prep _ | .meas _ => fun _ => b

/-- The blocks used by a location. -/
def cellBlk (c : Cell Q L) : List (Blk Q L) :=
  c.2.1.supp.map c.2.2 ++ [half c.1 false false, half c.1 true false]

omit [DecidableEq Q] in
theorem map_fst_cellProg (c : Cell Q L) [DecidableEq Q] :
    (cellProg c).map Prod.fst = (List.finRange 7).map (Prod.mk c.1) := by
  obtain ⟨l, op, H⟩ := c
  cases op <;> rfl

theorem mem_supp_mainOp {a b u : Blk Q L} (h : u ∈ (CSSLine.mainOp a b).supp) : u = a ∨ u = b := by
  rw [CSSLine.mainOp] at h
  split_ifs at h with hab
  · exact Or.inl (List.mem_singleton.mp h)
  · simpa [Op.supp] using h

theorem supp_cellProg (c : Cell Q L) : ∀ x ∈ cellProg c, ∀ u ∈ x.2.supp, u ∈ cellBlk c := by
  obtain ⟨l, op, H⟩ := c
  cases op with
  | cnot a b h =>
    intro x hx u hu
    simp only [cellProg, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [cellBlk, Op.supp, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases mem_supp_mainOp hu with h | h <;> simp [h]
    · rcases mem_supp_mainOp hu with h | h <;> simp [h]
    · rcases mem_supp_mainOp hu with h | h <;> simp [h]
    all_goals simp [List.mem_singleton.mp hu]
  | wait q =>
    intro x hx u hu
    simp only [cellProg, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [cellBlk, Op.supp, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [List.mem_singleton.mp hu]
    · rcases mem_supp_mainOp hu with h | h <;> simp [h]
    all_goals simp [List.mem_singleton.mp hu]
  | _ q =>
    intro x hx u hu
    simp only [cellProg, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [cellBlk, Op.supp, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [List.mem_singleton.mp hu]

/-! ### The records of a location -/

/-- The tests `t` that a location records in the picture where its basis is `b`: both blocks of a
`CNOT`, the block of a wait, the measured half for a preparation, and the block and the measured
half for a measurement. -/
def active : Op Q → Bool → Bool → Bool
  | .cnot _ _ _, _, _ => true
  | .wait _, _, t => !t
  | .prep _, b, t => !b && !t
  | .meas _, b, _ => !b

/-- The label of the record of the test `t` in the picture `m`. -/
def slotR : Op Q → Bool → Bool → Fin 7
  | .cnot _ _ _, m, t | .wait _, m, t =>
    bif m then (bif t then 5 else 3) else (bif t then 6 else 4)
  | .prep _, _, _ => 4
  | .meas _, _, t => bif t then 4 else 3

/-- **The blocks whose sum the test `t` records**, in the picture where the basis is `b`. -/
def testBlk : Cell Q L → Bool → Bool → List (Blk Q L)
  | (l, .cnot a c _, H), b, t =>
    bif t then H c :: (bif b then [half l true false] else [H a, half l true false])
    else H a :: (bif b then [H c, half l false false] else [half l false false])
  | (l, .wait q, H), _, _ => [H q, half l false false]
  | (l, .prep _, _), _, _ => [half l false false]
  | (l, .meas q, H), _, t => bif t then [half l false false] else [H q]

/-- The labels of the three locations whose faults flip the record of a test: the `CNOT` of `D`, the
`CNOT` of the teleportation, and the measurement. -/
def leafLoc (op : Op Q) (m t : Bool) : Fin 3 → Fin 7 :=
  ![0, bif t then 2 else 1, slotR op m t]

/-- The flips of the record of a test by the faults of these locations. -/
def leafBit (op : Op Q) (m t : Bool) : Fin 3 → PF → Bool
  | 0, f => match op with
    | .cnot _ _ _ => bif t then f.1.2 else f.1.1
    | _ => 0
  | 1, f => match op with
    | .cnot _ _ _ | .wait _ => bif m then f.1.1 else f.1.2
    | _ => 0
  | 2, f => f.2

omit [DecidableEq Q] in
theorem leafBit_zero (op : Op Q) (m t : Bool) (k : Fin 3) : leafBit op m t k 0 = 0 := by
  fin_cases k
  · cases op <;> cases t <;> rfl
  · cases op <;> cases m <;> rfl
  · rfl

omit [DecidableEq Q] in
theorem three_le_slotR (op : Op Q) (m t : Bool) : 3 ≤ slotR op m t := by
  cases op <;> cases m <;> cases t <;>
    first
      | exact (by decide : (3 : Fin 7) ≤ 3)
      | exact (by decide : (3 : Fin 7) ≤ 4)
      | exact (by decide : (3 : Fin 7) ≤ 5)
      | exact (by decide : (3 : Fin 7) ≤ 6)

omit [DecidableEq Q] in
theorem leafLoc_injective (op : Op Q) (m t : Bool) : Function.Injective (leafLoc op m t) := by
  have h : ∀ (t : Bool) (s : Fin 7), 3 ≤ s →
      Function.Injective (![0, bif t then 2 else 1, s] : Fin 3 → Fin 7) := by decide
  exact h t _ (three_le_slotR op m t)

/-- **The records of the locations of a location of `D`**: every test records the sum of its blocks
and of the flips by its three locations. -/
theorem record_cell {β : L × Fin 7 → Bool} {b m t : Bool} (c : Cell Q L)
    (hc : Valid c.2.2 [(c.1, c.2.1)])
    (hβ : ∀ i, β (c.1, i) = bif m then !cellBasis b c.2.1 i else cellBasis b c.2.1 i)
    (ht : active c.2.1 (b ^^ m) t = true) (f : L × Fin 7 → PF) (ω : L × Fin 7 → Bool)
    (s : PSt (Blk Q L) (L × Fin 7)) :
    (CSSTower.run β (cellProg c) f ω s).r (c.1, slotR c.2.1 m t) =
      ((testBlk c (b ^^ m) t).map s.v).sum +
        ∑ k, leafBit c.2.1 m t k (f (c.1, leafLoc c.2.1 m t k)) := by
  obtain ⟨l, op, H⟩ := c
  obtain ⟨hinj, hfr⟩ := hc
  have h0 : ∀ q p, H q ≠ half l p false := fun q p h => Bool.false_ne_true (hfr _ _ _ _ h).1
  have h01 : (half l false false : Blk Q L) ≠ half l true false := by simp
  rw [Fin.sum_univ_three]
  cases op with
  | cnot a c hac =>
    have h1 : H a ≠ H c := fun h => hac (hinj h)
    have h2 := h0 a false
    have h3 := h0 a true
    have h4 := h0 c false
    have h5 := h0 c true
    have e0 : β (l, 0) = (b ^^ m) := by rw [hβ 0]; cases m <;> cases b <;> rfl
    have e1 : β (l, 1) = m := by rw [hβ 1]; cases m <;> rfl
    have e2 : β (l, 2) = m := by rw [hβ 2]; cases m <;> rfl
    have e3 : β (l, 3) = !m := by rw [hβ 3]; cases m <;> rfl
    have e4 : β (l, 4) = m := by rw [hβ 4]; cases m <;> rfl
    have e5 : β (l, 5) = !m := by rw [hβ 5]; cases m <;> rfl
    have e6 : β (l, 6) = m := by rw [hβ 6]; cases m <;> rfl
    simp only [cellProg, CSSLine.mainOp_of_ne h1, CSSLine.mainOp_of_ne h2,
      CSSLine.mainOp_of_ne h5, run_cons, run_nil, e0, e1, e2, e3, e4, e5, e6]
    clear ht hβ e0 e1 e2 e3 e4 e5 e6
    cases b <;> cases m <;> cases t <;>
      simp [step, slotR, testBlk, leafBit, leafLoc, h1, h1.symm, h2, h2.symm, h3, h3.symm,
        h4, h4.symm, h5, h5.symm] <;> grind
  | wait q =>
    have h2 := h0 q false
    have h3 := h0 q true
    have e1 : β (l, 1) = m := by rw [hβ 1]; cases m <;> rfl
    have e3 : β (l, 3) = !m := by rw [hβ 3]; cases m <;> rfl
    have e4 : β (l, 4) = m := by rw [hβ 4]; cases m <;> rfl
    simp only [cellProg, CSSLine.mainOp_of_ne h2, run_cons, run_nil, e1, e3, e4]
    clear hβ e1 e3 e4
    cases m <;> cases t <;>
      simp only [active, Bool.not_false, Bool.not_true, reduceCtorEq] at ht <;>
      simp [step, slotR, testBlk, leafBit, leafLoc, h2, h2.symm, h3] <;>
        grind
  | prep q =>
    have hb : (b ^^ m) = false := by
      cases h : b ^^ m
      · rfl
      · rw [h] at ht
        exact absurd ht Bool.false_ne_true
    have e4 : β (l, 4) = false := by rw [hβ 4, ← hb]; cases m <;> cases b <;> rfl
    simp only [cellProg, run_cons, run_nil, e4]
    simp [step, slotR, testBlk, leafBit, leafLoc]
  | meas q =>
    have h2 := h0 q false
    have h3 := h0 q true
    have hb : (b ^^ m) = false := by
      cases h : b ^^ m
      · rfl
      · rw [h] at ht
        exact absurd ht Bool.false_ne_true
    have e3 : β (l, 3) = false := by rw [hβ 3, ← hb]; cases m <;> cases b <;> rfl
    have e4 : β (l, 4) = false := by rw [hβ 4, ← hb]; cases m <;> cases b <;> rfl
    simp only [cellProg, run_cons, run_nil, e3, e4]
    cases t <;> simp [step, slotR, testBlk, leafBit, leafLoc, h2.symm, h3]

omit [DecidableEq Q] in
/-- A test that a location records is recorded in the picture where its label is measured. -/
theorem cellBasis_slotR (op : Op Q) {b m t : Bool} (h : active op (b ^^ m) t = true) :
    cellBasis b op (slotR op m t) = m := by
  cases op <;> revert h <;> cases b <;> cases m <;> cases t <;> intro h <;>
    first | rfl | exact absurd h Bool.false_ne_true

omit [DecidableEq Q] [DecidableEq L] in
theorem testBlk_subset (c : Cell Q L) (b t : Bool) : ∀ u ∈ testBlk c b t, u ∈ cellBlk c := by
  obtain ⟨l, op, H⟩ := c
  intro u hu
  cases op <;> cases b <;> cases t <;>
    simp only [testBlk, Bool.cond_true, Bool.cond_false, List.mem_cons, List.not_mem_nil,
      or_false] at hu <;>
    simp only [cellBlk, Op.supp, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] <;> tauto

omit [DecidableEq Q] [DecidableEq L] in
/-- The blocks of a test are different. -/
theorem nodup_testBlk (c : Cell Q L) (hc : Valid c.2.2 [(c.1, c.2.1)]) (b t : Bool) :
    (testBlk c b t).Nodup := by
  obtain ⟨l, op, H⟩ := c
  obtain ⟨hinj, hfr⟩ := hc
  have h0 : ∀ q p, H q ≠ half l p false := fun q p h => Bool.false_ne_true (hfr _ _ _ _ h).1
  cases op with
  | cnot a c hac =>
    have h1 : H a ≠ H c := fun h => hac (hinj h)
    cases b <;> cases t <;> simp [testBlk, h0, h1, h1.symm]
  | wait q => simp [testBlk, h0]
  | prep q => simp [testBlk]
  | meas q => cases t <;> simp [testBlk]

omit [DecidableEq Q] [DecidableEq L] in
/-- **Different locations use different blocks.** -/
theorem cellBlk_disjoint {c c' : Cell Q L} (hc' : Valid c'.2.2 [(c'.1, c'.2.1)]) (h : c.1 ≠ c'.1 ∧
      (∀ q ∈ c.2.1.supp, ∀ q', c'.2.2 q' ≠ c.2.2 q) ∧
        ∀ q k p h, c.2.2 q = half k p h → k ≠ c'.1) : ∀ u ∈ cellBlk c, u ∉ cellBlk c' := by
  obtain ⟨h1, h2, h3⟩ := h
  intro u hu hu'
  rw [cellBlk, List.mem_append, List.mem_map, List.mem_cons, List.mem_singleton] at hu hu'
  rcases hu with ⟨q, hq, rfl⟩ | hu
  · rcases hu' with ⟨q', -, he⟩ | he
    · exact h2 q hq q' he
    · rcases he with he | he <;> exact h3 _ _ _ _ he rfl
  · rcases hu' with ⟨q', -, he⟩ | he
    · rcases hu with rfl | rfl <;> exact Bool.false_ne_true (hc'.2 _ _ _ _ he).1
    · rcases hu with rfl | rfl <;> rcases he with he | he <;>
        exact h1 (congrArg (fun u : (L × Bool) × Bool => u.1.1) (Sum.inr.inj he))

end Locations

/-! ### The circuit on blocks -/

section Encoded

variable {Out : Type} (D : Circuit Out)

/-- The locations of `D` with the blocks holding the qubits. -/
abbrev circCells : List (Cell D.Q D.L) := cells Sum.inl D.prog

theorem circCells_valid : ∀ c ∈ circCells D, Valid c.2.2 [(c.1, c.2.1)] :=
  cells_valid (valid_inl _) D.nodup

theorem circCells_disjoint :
    (circCells D).Pairwise fun c c' => ∀ u ∈ cellBlk c, u ∉ cellBlk c' :=
  (cells_pairwise (valid_inl _) D.nodup).imp_of_mem fun _ hc' h =>
    cellBlk_disjoint (circCells_valid D _ hc') h

theorem circCells_nodup : ((circCells D).map Prod.fst).Nodup := by
  rw [map_fst_cells]
  exact D.nodup

theorem exists_cell (l : D.L) : ∃ c ∈ circCells D, c.1 = l := by
  have h := D.complete l
  rw [← map_fst_cells Sum.inl D.prog] at h
  exact List.mem_map.mp h

/-- **The location `l` of `D` with the blocks holding the qubits.** -/
noncomputable def cellAt (l : D.L) : Cell D.Q D.L := Classical.choose (exists_cell D l)

theorem cellAt_mem (l : D.L) : cellAt D l ∈ circCells D :=
  (Classical.choose_spec (exists_cell D l)).1

@[simp]
theorem cellAt_fst (l : D.L) : (cellAt D l).1 = l := (Classical.choose_spec (exists_cell D l)).2

theorem cellAt_eq {c : Cell D.Q D.L} (hc : c ∈ circCells D) : cellAt D c.1 = c :=
  List.inj_on_of_nodup_map (circCells_nodup D) (cellAt_mem D _) hc (cellAt_fst D _)

/-- **The circuit on blocks**: every location of `D` replaced by its seven locations. -/
noncomputable abbrev encoded : Circuit Unit where
  Q := Blk D.Q D.L
  L := D.L × Fin 7
  prog := (circCells D).flatMap cellProg
  nodup := by
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun c _ => ?_, ?_⟩
    · rw [map_fst_cellProg]
      exact (List.nodup_finRange 7).map (Prod.mk_right_injective _)
    · refine (List.pairwise_map.mp (circCells_nodup D)).imp fun {c c'} h x hx hx' => ?_
      change x ∈ (cellProg c).map Prod.fst at hx
      change x ∈ (cellProg c').map Prod.fst at hx'
      rw [map_fst_cellProg, List.mem_map] at hx hx'
      obtain ⟨i, -, rfl⟩ := hx
      obtain ⟨i', -, h'⟩ := hx'
      exact h (Prod.ext_iff.mp h').1.symm
  complete x := by
    rw [List.map_flatMap, List.mem_flatMap]
    refine ⟨cellAt D x.1, cellAt_mem D x.1, ?_⟩
    rw [map_fst_cellProg, cellAt_fst]
    exact List.mem_map_of_mem (List.mem_finRange x.2)
  basis x := cellBasis (D.basis x.1) (cellAt D x.1).2.1 x.2
  readout _ := ()

/-- **The records of the circuit on blocks**: every test records the sum of the initial bits of its
blocks and of the flips by its three locations. -/
theorem record_encoded (l : D.L) {m t : Bool}
    (ht : active (cellAt D l).2.1 (D.basis l ^^ m) t = true) (F : D.L × Fin 7 → Fault)
    (ω : D.L × Fin 7 → Bool) (x : Blk D.Q D.L → Bool) :
    (picRun (encoded D) m F ω x).r (l, slotR (cellAt D l).2.1 m t) =
      ((testBlk (cellAt D l) (D.basis l ^^ m) t).map x).sum +
        ∑ k, leafBit (cellAt D l).2.1 m t k (pic m (F (l, leafLoc (cellAt D l).2.1 m t k))) := by
  have hl := cellAt_fst D l
  have hv := circCells_valid D _ (cellAt_mem D l)
  obtain ⟨P, P', hP⟩ := List.append_of_mem (cellAt_mem D l)
  have hd := circCells_disjoint D
  have hn := circCells_nodup D
  rw [hP] at hd hn
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, hl] at hn
  have hprog : (encoded D).prog = P.flatMap cellProg ++ (cellProg (cellAt D l) ++
      P'.flatMap cellProg) := by
    change (circCells D).flatMap cellProg = _
    rw [hP, List.flatMap_append, List.flatMap_cons]
  rw [picRun, hprog, run_append, run_append, run_r_of_notMem]
  · have h1 := record_cell (β := picBasis (encoded D) m) (b := D.basis l) (cellAt D l) hv
      (fun i => by rw [hl]; rfl) ht (fun l => pic m (F l)) ω
      (CSSTower.run (picBasis (encoded D) m) (P.flatMap cellProg) (fun l => pic m (F l)) ω ⟨x, 0⟩)
    rw [hl] at h1
    rw [h1]
    refine congrArg (· + _) (congrArg List.sum (List.map_congr_left fun u hu => ?_))
    refine run_v_of_notMem (fun y hy hu' => ?_) _
    obtain ⟨c, hc, hy⟩ := List.mem_flatMap.mp hy
    exact (List.pairwise_append.mp hd).2.2 c hc _ List.mem_cons_self u (supp_cellProg c y hy u hu')
      (testBlk_subset _ _ _ u hu)
  · intro h
    obtain ⟨y, hy, he⟩ := List.mem_map.mp h
    obtain ⟨c, hc, hy⟩ := List.mem_flatMap.mp hy
    have h2 := List.mem_map_of_mem (f := Prod.fst) hy
    rw [map_fst_cellProg, he] at h2
    obtain ⟨i, -, hi⟩ := List.mem_map.mp h2
    exact hn.2.1.1 (List.mem_map.mpr ⟨c, hc, (Prod.ext_iff.mp hi).1⟩)

end Encoded

end FibonacciScheme
