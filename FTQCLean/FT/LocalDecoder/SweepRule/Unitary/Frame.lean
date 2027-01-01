/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.Dual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Toom's rule on the 4D toric code without measurement: the circuit on Pauli frames

A local circuit for Toom's rule that measures nothing. Data qubits are on the faces of `(ℤ/L)^4`. A
round has two halves. The first half corrects the `Z` errors with one ancilla for each edge; the
second half corrects the `X` errors with one ancilla for each 3-cell, and is the first half on the
dual lattice with `X` and `Z` exchanged. A half has eleven steps:

* step 0 prepares the ancillas in the state `|+⟩`;
* steps 1 to 6: CNOT gates from each ancilla to its six faces (`Step.cx`);
* step 7: a Hadamard gate on each ancilla;
* steps 8 to 10: for each face one gate `CCZ`, with the ancillas of its two forward edges.

The ancillas are discarded and prepared anew in the next round.

**What is defined here is the action on Pauli frames**, not on Hilbert space. A frame gives the
errors of type `Z` (`false`) and `X` (`true`) of all qubits, relative to the state without errors in
which all ancillas are `|0⟩` after step 7. For the Clifford gates this is the usual propagation of
Pauli operators. For `CCZ` the rule `act` uses that both ancillas are in a basis state, whose value
is the `X` part of their frame: then the gate is `Z` on the face, controlled by two classical bits.
`Circuit.lean` proves that these rules are the action of the gates on state vectors.

* `act`, `run`, `half`, `st`: the frames, with arbitrary Pauli errors `P` after every step.
* `supp`, `disjoint_supp`: the qubits of the gates; no qubit is in two gates of one step.
* `run_face`, `run_spread`, `run_record`, `run_correct`: one half without faults near a qubit.

Source of the idea: E. Dennis, A. Kitaev, A. Landahl and J. Preskill, arXiv:quant-ph/0110143,
Section X. The same kind of circuit is studied numerically by M. Park, N. Maskara, M. Kalinowski and
M. D. Lukin, arXiv:2408.09524.
-/

open Finset

namespace SweepRule.Unitary

export SweepRule.Dim (Cell Vertex Loc e boundary IsChain dualCell toomRule correction)

variable {L : ℕ}

/-! ### The steps -/

/-- The steps of a half round. -/
inductive Step
  /-- Preparation of the ancillas. -/
  | prep
  /-- A layer of CNOT gates. -/
  | cx (b : Fin 3) (s : Bool)
  /-- Hadamard gates on the ancillas. -/
  | had
  /-- A layer of `CCZ` gates. -/
  | ccz (m : Fin 3)

/-- The order of the steps. -/
def stepAt : ℕ → Step
  | 1 => .cx 0 false
  | 2 => .cx 0 true
  | 3 => .cx 1 false
  | 4 => .cx 1 true
  | 5 => .cx 2 false
  | 6 => .cx 2 true
  | 7 => .had
  | 8 => .ccz 0
  | 9 => .ccz 1
  | 10 => .ccz 2
  | _ => .prep

/-- In the layer `b` an edge of direction `i` meets a face with the directions `i` and `par i b`. -/
def par : Fin 4 → Fin 3 → Fin 4 := ![![1, 2, 3], ![3, 0, 2], ![1, 3, 0], ![0, 1, 2]]

/-- The displacement in a layer. -/
def sh (s : Bool) (j : Fin 4) : Vertex 4 L := if s then e j else 0

/-- The pairs of directions in the layer `m` of `CCZ` gates: a perfect matching. -/
def Mat (m : Fin 3) (S : Finset (Fin 4)) : Prop := S = {0, m.succ} ∨ S = {0, m.succ}ᶜ

instance (m : Fin 3) (S : Finset (Fin 4)) : Decidable (Mat m S) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- A Pauli frame: the `Z` errors (`false`) and the `X` errors (`true`) of all qubits. -/
abbrev Frame (L : ℕ) := Bool → Cell 4 L → F2

/-- The action of a step on the frame. Cells with one direction are ancillas, those with two
directions are data qubits. -/
def act : Step → Frame L → Frame L
  | .prep, S => fun k c => if #c.2 = 1 then 0 else S k c
  | .cx b s, S => fun k c =>
      if #c.2 = 1 ∧ k = false then
        S false c + ∑ i ∈ c.2, S false (c.1 - sh s (par i b), insert (par i b) {i})
      else if #c.2 = 2 ∧ k = true then
        S true c + ∑ i ∈ c.2, ∑ j ∈ c.2.erase i,
          if par i b = j then S true (c.1 + sh s j, {i}) else 0
      else S k c
  | .had, S => fun k c => if #c.2 = 1 then S (!k) c else S k c
  | .ccz m, S => fun k c =>
      if #c.2 = 2 ∧ k = false ∧ Mat m c.2 then S false c + ∏ i ∈ c.2, S true (c.1, {i}) else S k c

/-- The frame before the step `n`; `P n` is the Pauli error after the step `n`. -/
def run (P : ℕ → Frame L) (S : Frame L) : ℕ → Frame L
  | 0 => S
  | n + 1 => act (stepAt n) (run P S n) + P n

/-- The frame after a half round. -/
def half (P : ℕ → Frame L) (S : Frame L) : Frame L := run P S 11

/-- The dual lattice, with `X` and `Z` exchanged. -/
def conj (S : Frame L) : Frame L := fun k c => S (!k) (dualCell c)

/-- **The frame before the half round `h`**, in the coordinates in which this half round is `half`.
So for odd `h` it is on the dual lattice. -/
def st (P : ℕ → ℕ → Frame L) : ℕ → Frame L
  | 0 => 0
  | h + 1 => conj (half (P h) (st P h))

/-! ### The gates -/

/-- The qubits of the location `c` in a step: a CNOT gate is at its edge, a `CCZ` gate at its face.
All other locations are single qubits. -/
def supp : Step → Cell 4 L → Finset (Cell 4 L)
  | .cx b s, c => if #c.2 = 1 then
      insert c (c.2.image fun i => (c.1 - sh s (par i b), insert (par i b) {i})) else {c}
  | .ccz m, c => if #c.2 = 2 ∧ Mat m c.2 then insert c (c.2.image fun i => (c.1, {i})) else {c}
  | _, c => {c}

/-- The locations with a gate on more than one qubit. -/
def Gate : Step → Cell 4 L → Prop
  | .cx _ _, c => #c.2 = 1
  | .ccz m, c => #c.2 = 2 ∧ Mat m c.2
  | _, _ => False

theorem par_ne : ∀ i b, par i b ≠ i := by decide

theorem singleton_ne_par : ∀ (b : Fin 3) (i i' : Fin 4),
    ({i'} : Finset (Fin 4)) ≠ insert (par i b) {i} := by decide

theorem par_inj : ∀ (b : Fin 3) (i i' : Fin 4),
    (insert (par i b) {i} : Finset (Fin 4)) = insert (par i' b) {i'} → i = i' := by decide

theorem mat_inj : ∀ (m : Fin 3) (S S' : Finset (Fin 4)), Mat m S → Mat m S' →
    ∀ i ∈ S, i ∈ S' → S = S' := by decide

theorem compl_eq_par : ∀ i, ({i}ᶜ : Finset (Fin 4)) = univ.image (par i) := by decide

theorem par_injective : ∀ i, Function.Injective (par i) := by decide

/-- **No qubit is in two gates of the same step.** -/
theorem disjoint_supp (σ : Step) {c c' : Cell 4 L} (h : Gate σ c) (h' : Gate σ c') (hc : c ≠ c') :
    Disjoint (supp σ c) (supp σ c') := by
  obtain ⟨v, S⟩ := c
  obtain ⟨v', S'⟩ := c'
  cases σ with
  | prep => exact h.elim
  | had => exact h.elim
  | cx b s =>
    obtain ⟨i, rfl⟩ := card_eq_one.1 h
    obtain ⟨i', rfl⟩ := card_eq_one.1 h'
    simp only [supp, card_singleton, ite_true, image_singleton, disjoint_insert_left,
      disjoint_singleton_left, mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
    refine ⟨⟨fun h1 h2 => hc (by rw [h1, h2]), fun _ => singleton_ne_par b i' i⟩,
      fun _ => (singleton_ne_par b i i').symm,
      fun h1 h2 => ?_⟩
    obtain rfl := par_inj b i i' h2
    exact hc (by rw [sub_left_inj.1 h1])
  | ccz m =>
    have k1 : ∀ (S : Finset (Fin 4)) (i : Fin 4), #S = 2 → S ≠ {i} := fun S i hS hi => by
      rw [hi, card_singleton] at hS
      omega
    have h : #S = 2 ∧ Mat m S := h
    have h' : #S' = 2 ∧ Mat m S' := h'
    rw [supp, supp, ite_eq_left h, ite_eq_left h', disjoint_left]
    simp only [mem_insert, mem_image]
    rintro x (rfl | ⟨i, hi, rfl⟩) (h1 | ⟨i', hi', h1⟩)
    · exact hc h1
    · exact k1 _ _ h.1 (congrArg Prod.snd h1).symm
    · exact k1 _ _ h'.1 (congrArg Prod.snd h1).symm
    · have h2 := singleton_injective (congrArg Prod.snd h1)
      have h3 : v' = v := congrArg Prod.fst h1
      exact hc (by rw [h3, mat_inj m S S' h.2 h'.2 i hi (h2 ▸ hi')])

/-! ### A half round without faults near a qubit -/

variable {P : ℕ → Frame L} {S : Frame L}

/-- The `Z` errors of a data qubit do not change before the `CCZ` gates. -/
theorem run_face {f : Cell 4 L} (hf : #f.2 = 2) {n : ℕ} (hn : n ≤ 8)
    (h : ∀ m < n, P m false f = 0) : run P S n false f = S false f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (by omega) fun m hm => h m (by omega)
    have h2 := h n (Nat.lt_succ_self n)
    simp only [run, Pi.add_apply, h2, add_zero]
    have hn' : n ≤ 7 := by omega
    interval_cases n <;> simpa [act, stepAt, hf] using h1

/-- An ancilla has no `X` error during the CNOT gates. -/
theorem run_ancilla {l : Cell 4 L} (hl : #l.2 = 1) {n : ℕ} (hn : n ≤ 6)
    (h : ∀ m ≤ n, P m true l = 0) : run P S (n + 1) true l = 0 := by
  induction n with
  | zero => simp [run, act, stepAt, hl, h 0 le_rfl]
  | succ n ih =>
    have h1 := ih (by omega) fun m hm => h m (by omega)
    rw [run, Pi.add_apply, Pi.add_apply, h _ le_rfl, add_zero]
    have hn' : n ≤ 5 := by omega
    interval_cases n <;> simpa [act, stepAt, hl] using h1

/-- The `X` errors of a data qubit do not change if its ancillas have no `X` faults. -/
theorem run_spread {f : Cell 4 L} (hf : #f.2 = 2) (h : ∀ m < 11, P m true f = 0)
    (h' : ∀ i ∈ f.2, ∀ j ∈ f.2.erase i, ∀ s, ∀ m ≤ 6, P m true (f.1 + sh s j, {i}) = 0) :
    half P S true f = S true f := by
  have key : ∀ n ≤ 11, run P S n true f = S true f := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      rw [run, Pi.add_apply, Pi.add_apply, h n (by omega), add_zero]
      have h2 : ∀ b s, 1 ≤ n → n ≤ 6 → ∑ i ∈ f.2, ∑ j ∈ f.2.erase i,
          (if par i b = j then run P S n true (f.1 + sh s j, {i}) else 0) = 0 := by
        intro b s h3 h4
        refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [run_ancilla (card_singleton i) (by omega) fun m hm => h' i hi j hj s m (by omega),
          ite_self]
      by_cases h3 : 1 ≤ n ∧ n ≤ 6
      · obtain ⟨b, s, hb⟩ : ∃ b s, stepAt n = .cx b s := by
          obtain ⟨h3, h4⟩ := h3
          interval_cases n <;> exact ⟨_, _, rfl⟩
        have h4 : act (.cx b s) (run P S n) true f = run P S n true f + 0 := by
          rw [← h2 b s h3.1 h3.2]
          exact (ite_eq_right fun h => absurd h.2 (by decide)).trans (ite_eq_left ⟨hf, rfl⟩)
        rw [hb, h4, h1, add_zero]
      · have hn' : n ≤ 10 := by omega
        interval_cases n <;> first | (simpa [act, stepAt, hf] using h1) | omega
  exact key 11 le_rfl

/-- **The record**: after step 7 the ancilla of an edge has the value of the syndrome. -/
theorem run_record {v : Vertex 4 L} {i : Fin 4} (h : ∀ m ≤ 6, P m false (v, {i}) = 0)
    (h7 : P 7 true (v, {i}) = 0)
    (h' : ∀ j ≠ i, ∀ s, ∀ m ≤ 6, P m false (v - sh s j, {j, i}) = 0) :
    run P S 8 true (v, {i}) = boundary (S false) (v, {i}) := by
  have hz : ∀ b s, ∀ n ≤ 6, run P S n false (v - sh s (par i b), {par i b, i}) =
      S false (v - sh s (par i b), {par i b, i}) := fun b s n hn =>
    run_face (card_pair (par_ne i b)) (by omega) fun m hm => h' _ (par_ne i b) s m (by omega)
  have hs : ∀ n b s, stepAt n = .cx b s → 1 ≤ n → n ≤ 6 → run P S (n + 1) false (v, {i}) =
      run P S n false (v, {i}) + S false (v - sh s (par i b), {par i b, i}) := by
    intro n b s h1 _ h2
    rw [run, h1, Pi.add_apply, Pi.add_apply, h n h2, add_zero, ← hz b s n h2]
    simp [act]
  have h0 : run P S 1 false (v, {i}) = 0 := by simp [run, act, stepAt, h 0]
  have h8 : run P S 8 true (v, {i}) = run P S 7 false (v, {i}) := by
    rw [run, Pi.add_apply, Pi.add_apply, h7, add_zero]
    simp [act, stepAt]
  rw [h8, hs 6 2 true rfl (by omega) le_rfl, hs 5 2 false rfl (by omega) (by omega),
    hs 4 1 true rfl (by omega) (by omega), hs 3 1 false rfl (by omega) (by omega),
    hs 2 0 true rfl (by omega) (by omega), hs 1 0 false rfl le_rfl (by omega), h0]
  have hb : boundary (S false) (v, {i}) = ∑ b : Fin 3,
      (S false (v, {par i b, i}) + S false (v - e (par i b), {par i b, i})) := by
    rw [boundary]
    dsimp only
    rw [compl_eq_par, sum_image fun _ _ _ _ h => par_injective i h]
  rw [hb, Fin.sum_univ_three]
  simp only [sh, ite_true, Bool.false_eq_true, ite_false, sub_zero]
  ring

/-- **The correction**: a data qubit is corrected according to the values after step 7. -/
theorem run_correct {f : Cell 4 L} (hf : #f.2 = 2) (h : ∀ m < 11, P m false f = 0)
    (h' : ∀ i ∈ f.2, ∀ m, 8 ≤ m → m < 11 → P m true (f.1, {i}) = 0) :
    half P S false f = S false f + ∏ i ∈ f.2, run P S 8 true (f.1, {i}) := by
  have h1 : ∀ n, 8 ≤ n → n ≤ 11 → ∀ i ∈ f.2, run P S n true (f.1, {i}) =
      run P S 8 true (f.1, {i}) := by
    intro n hn hn' i hi
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih (by omega), run, Pi.add_apply, Pi.add_apply, h' i hi n hn (by omega), add_zero]
      have hn'' : n ≤ 10 := by omega
      interval_cases n <;> simp [act, stepAt]
  have h8 := run_face (P := P) (S := S) hf le_rfl fun m hm => h m (by omega)
  set π := ∏ i ∈ f.2, run P S 8 true (f.1, {i}) with hπ
  have h2 : ∀ m : Fin 3, run P S (8 + m + 1) false f = run P S (8 + m) false f +
      if Mat m f.2 then π else 0 := by
    intro m
    have h3 : ∏ i ∈ f.2, run P S (8 + m) true (f.1, {i}) = π :=
      prod_congr rfl fun i hi => h1 _ (by omega) (by omega) i hi
    have h4 : stepAt (8 + m) = .ccz m := by fin_cases m <;> rfl
    rw [run, h4, Pi.add_apply, Pi.add_apply, h _ (by omega), add_zero]
    simp only [act, hf, true_and, h3]
    split_ifs <;> simp
  have hM : ∀ S : Finset (Fin 4), #S = 2 → (Mat 0 S ∧ ¬ Mat 1 S ∧ ¬ Mat 2 S) ∨
      (¬ Mat 0 S ∧ Mat 1 S ∧ ¬ Mat 2 S) ∨ (¬ Mat 0 S ∧ ¬ Mat 1 S ∧ Mat 2 S) := by decide
  have e0 := h2 0
  have e1 := h2 1
  have e2 := h2 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
  rw [half, e2, e1, e0, h8]
  rcases hM f.2 hf with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [a, b, c]

end SweepRule.Unitary
