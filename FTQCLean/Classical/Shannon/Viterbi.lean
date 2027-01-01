/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Shannon.Convolutional
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The Viterbi algorithm

The Viterbi algorithm is dynamic programming over a trellis. A path is a sequence
`y 0, y 1, …` of symbols from a finite alphabet; at time `i` a local constraint looks at the
window `(y i, y (i - 1), …, y (i - m))` of the last `m + 1` symbols (symbols before time `0`
are a fixed padding symbol), and the path pays the cost `cost i (y i)`. The problem is to find
a path of length `n` satisfying all the constraints with least total cost. The algorithm keeps,
for each *state* — the last `m` symbols — the cheapest feasible path ending in that state; a
path of length `n + 1` ending in the state `s'` is a path of length `n` ending in a state `s`
compatible with `s'`, extended by one symbol, so the table for time `n + 1` is computed from
the table for time `n` by trying the `|A|` compatible predecessor states. The final answer is
the best entry of the last table.

This is Gottesman's Algorithm 9.2 (the quantum Viterbi algorithm) with the qubits grouped into
blocks of `r`: the symbols are the Pauli errors on one block, the memory `m` is the number of
earlier blocks a generator reaches into (the book's `w - r ≤ m r`), the constraints are the
measured syndrome bits of the generators completed at time `i`, and the cost is the weight (or
minus the log-likelihood) of the error. For a classical convolutional code the symbols are the
bit errors on a block and the constraints are the sliding parity checks; there the algorithm
is the classical Viterbi decoder. The instantiations are in this file (classical) and in
`FTQCLean.Stabilizer.Convolutional.Decoding` (quantum).

The tables are memoised (`Viterbi.memo`): each table is computed once, by `|A|^m · |A|` calls
of the previous one, so the algorithm runs in time linear in `n`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 9.2.2, Algorithm 9.2 (pp. 150–151) and the discussion before it.

## Main definitions

* `Viterbi.Trellis`: the data of a trellis problem (memory, padding, constraints, costs).
* `Trellis.win`, `Trellis.state`: the window read by the constraint at time `i`, and the state.
* `Trellis.Feasible`, `Trellis.total`: feasibility and total cost of a path.
* `Trellis.table`, `Trellis.decode`: the Viterbi tables and the Viterbi decoder.
* `Convolutional.syndromeTrellis`: the trellis of syndrome decoding of a terminated classical
  convolutional code; `Convolutional.viterbiDecode`: its decoder.
* `Convolutional.conv`, `Convolutional.IsCatastrophic`: encoding of arbitrary (infinite)
  input sequences, and catastrophic encoders (the classical form of Gottesman,
  Definition 9.4).

## Main statements

* `Viterbi.Trellis.table_spec`: each table entry is an optimal path ending in its state, or
  there is no feasible path ending in that state.
* `Viterbi.Trellis.decode_spec`, `Viterbi.Trellis.decode_eq_none_iff`: **correctness of the
  Viterbi algorithm**: the decoder returns a feasible path of least total cost, and returns
  nothing exactly when no path is feasible.
* `Viterbi.Trellis.decode_maximizes_likelihood`: for likelihoods of the form
  `∏ θ ^ cost(y i) κ i` with `0 ≤ θ ≤ 1` (e.g. i.i.d. noise with the weight as cost), the
  decoded path is a most likely feasible path.
* `Convolutional.viterbiDecode_spec`: the classical Viterbi decoder for the terminated code of a
  convolutional code with parity-check matrix `H(D)` returns a nearest codeword.
* `Convolutional.not_isCatastrophic_of_rightInverse`: an encoder `G(D)` with a right inverse
  over `F2[D, D⁻¹]` is not catastrophic; `Convolutional.isCatastrophic_example`: the encoder
  `(1 + D, 1 + D²)` is catastrophic.
-/

open Finset

namespace Viterbi

/-! ### Choosing the best of several candidates -/

section Best

variable {C α : Type*} [LinearOrder C]

/-- The better of two candidates `(cost, value)`; `none` is the infeasible candidate, worse than
every feasible one. Ties keep the first candidate. -/
def better : Option (C × α) → Option (C × α) → Option (C × α)
  | none, b => b
  | some p, none => some p
  | some p, some q => if q.1 < p.1 then some q else some p

/-- The best of a list of candidates. -/
def best (l : List (Option (C × α))) : Option (C × α) := l.foldr better none

theorem better_eq_none {a b : Option (C × α)} : better a b = none ↔ a = none ∧ b = none := by
  rcases a with _ | p <;> rcases b with _ | q <;> simp [better]
  split_ifs <;> simp

theorem better_mem {a b : Option (C × α)} {p : C × α} (h : better a b = some p) :
    a = some p ∨ b = some p := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp [better] at h
  · exact Or.inr h
  · exact Or.inl h
  · simp only [better] at h
    split_ifs at h
    · exact Or.inr h
    · exact Or.inl h

theorem better_le_left {a b : Option (C × α)} {p q : C × α} (h : better a b = some p)
    (ha : a = some q) : p.1 ≤ q.1 := by
  subst ha
  rcases b with _ | b
  · simp only [better, Option.some.injEq] at h; rw [h]
  · simp only [better] at h
    split_ifs at h with hlt <;> simp only [Option.some.injEq] at h <;> subst h
    · exact hlt.le
    · exact le_rfl

theorem better_le_right {a b : Option (C × α)} {p q : C × α} (h : better a b = some p)
    (hb : b = some q) : p.1 ≤ q.1 := by
  subst hb
  rcases a with _ | a
  · simp only [better, Option.some.injEq] at h; rw [h]
  · simp only [better] at h
    split_ifs at h with hlt <;> simp only [Option.some.injEq] at h <;> subst h
    · exact le_rfl
    · exact not_lt.1 hlt

theorem best_eq_none {l : List (Option (C × α))} : best l = none ↔ ∀ o ∈ l, o = none := by
  induction l with
  | nil => simp [best]
  | cons a l ih =>
    simp only [best, List.foldr_cons, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [better_eq_none, ih]

theorem best_mem {l : List (Option (C × α))} {p : C × α} (h : best l = some p) : some p ∈ l := by
  induction l with
  | nil => simp [best] at h
  | cons a l ih =>
    simp only [best, List.foldr_cons] at h
    rcases better_mem h with h' | h'
    · simp [h']
    · exact List.mem_cons_of_mem _ (ih h')

theorem best_le {l : List (Option (C × α))} {p q : C × α} (h : best l = some p)
    (hq : some q ∈ l) : p.1 ≤ q.1 := by
  induction l generalizing p with
  | nil => simp at hq
  | cons a l ih =>
    simp only [best, List.foldr_cons] at h
    rcases List.mem_cons.1 hq with hq | hq
    · exact better_le_left h hq.symm
    · cases hb : List.foldr better none l with
      | none => exact absurd (best_eq_none.1 hb _ hq) (by simp)
      | some r => exact (better_le_right h hb).trans (ih hb hq)

end Best

/-! ### Memoisation -/

section Memo

variable {S β : Type*} [DecidableEq S]

/-- The function `f` tabulated on the list `l`: its values on `l` are computed once, when
`memo l f` is formed, and looked up afterwards. -/
def memo (l : List S) (f : S → β) : S → β :=
  let tbl := l.map fun s => (s, f s)
  fun s => match tbl.find? (fun p => decide (p.1 = s)) with
    | some p => p.2
    | none => f s

theorem memo_eq (l : List S) (f : S → β) : memo l f = f := by
  funext s
  simp only [memo]
  split
  · next p hp =>
    have h1 := List.find?_some hp
    have h2 := List.mem_of_find?_eq_some hp
    simp only [decide_eq_true_eq] at h1
    obtain ⟨s', -, rfl⟩ := List.mem_map.1 h2
    simp only at h1
    rw [h1]
  · rfl

end Memo

/-! ### Trellis problems -/

/-- A trellis problem: paths are sequences of symbols from `A`; the constraint `ok i w` at time
`i` reads the window `w = (y i, y (i - 1), …, y (i - m))` (index `0` is the newest symbol), with
the padding symbol `pad` before time `0`; the symbol at time `i` costs `cost i (y i)`. -/
structure Trellis (A C : Type*) where
  /-- The memory: the number of earlier symbols a constraint can see. -/
  m : ℕ
  /-- The symbol assumed before time `0`. -/
  pad : A
  /-- The local constraint at time `i`. -/
  ok : ℕ → (Fin (m + 1) → A) → Bool
  /-- The cost of a symbol at time `i`. -/
  cost : ℕ → A → C

namespace Trellis

variable {A C : Type*} (P : Trellis A C)

/-- The window read at time `i`: `win y i j = y (i - j)`, padded before time `0`. -/
def win (y : ℕ → A) (i : ℕ) : Fin (P.m + 1) → A :=
  fun j => if (j : ℕ) ≤ i then y (i - j) else P.pad

/-- The state after `n` steps: the last `m` symbols `y (n - 1), …, y (n - m)`, padded. -/
def state (y : ℕ → A) (n : ℕ) : Fin P.m → A :=
  fun j => if (j : ℕ) < n then y (n - 1 - j) else P.pad

/-- A path is feasible up to time `n` when it satisfies the constraints at times `0, …, n-1`. -/
def Feasible (n : ℕ) (y : ℕ → A) : Prop := ∀ i < n, P.ok i (P.win y i) = true

/-- The total cost of the first `n` symbols of a path. -/
def total [AddCommMonoid C] (n : ℕ) (y : ℕ → A) : C := ∑ i ∈ range n, P.cost i (y i)

/-- Appending a symbol to a state of length `m`: the window with oldest symbol `b`. -/
def push (s : Fin P.m → A) (b : A) : Fin (P.m + 1) → A :=
  fun j => if h : (j : ℕ) < P.m then s ⟨j, h⟩ else b

/-- The state before the newest symbol of a window. -/
def older (w : Fin (P.m + 1) → A) : Fin P.m → A := fun j => w j.succ

/-- The state after the newest symbol of a window. -/
def newer (w : Fin (P.m + 1) → A) : Fin P.m → A := fun j => w j.castSucc

theorem win_zero (y : ℕ → A) (i : ℕ) : P.win y i 0 = y i := by simp [win]

theorem older_win (y : ℕ → A) (i : ℕ) : P.older (P.win y i) = P.state y i := by
  funext j
  simp only [older, win, state, Fin.val_succ]
  by_cases h : (j : ℕ) < i
  · rw [ite_eq_left (by omega), ite_eq_left h]; congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right h]

theorem newer_win (y : ℕ → A) (i : ℕ) : P.newer (P.win y i) = P.state y (i + 1) := by
  funext j
  simp only [newer, win, state, Fin.val_castSucc]
  by_cases h : (j : ℕ) ≤ i
  · rw [ite_eq_left h, ite_eq_left (by omega)]; congr 1
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem newer_push (s : Fin P.m → A) (b : A) : P.newer (P.push s b) = s := by
  funext j; simp [newer, push]

theorem push_newer (w : Fin (P.m + 1) → A) : P.push (P.newer w) (w (Fin.last P.m)) = w := by
  funext j
  simp only [push, newer]
  split_ifs with h
  · rfl
  · congr; ext; simp; omega

theorem state_zero (y : ℕ → A) : P.state y 0 = fun _ => P.pad := by
  funext j; simp [state]

/-- The window, state, feasibility and cost up to time `n` only see the symbols before `n`. -/
theorem win_congr {y y' : ℕ → A} {i : ℕ} (h : ∀ t ≤ i, y t = y' t) : P.win y i = P.win y' i := by
  funext j; simp only [win]; split_ifs <;> simp [h _ (Nat.sub_le _ _)]

theorem state_congr {y y' : ℕ → A} {n : ℕ} (h : ∀ t < n, y t = y' t) :
    P.state y n = P.state y' n := by
  funext j; simp only [state]; split_ifs with hj
  · exact h _ (by omega)
  · rfl

theorem feasible_congr {y y' : ℕ → A} {n : ℕ} (h : ∀ t < n, y t = y' t) :
    P.Feasible n y ↔ P.Feasible n y' := by
  refine forall₂_congr fun i hi => ?_
  rw [P.win_congr fun t ht => h t (by omega)]

theorem total_congr [AddCommMonoid C] {y y' : ℕ → A} {n : ℕ} (h : ∀ t < n, y t = y' t) :
    P.total n y = P.total n y' :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

theorem feasible_succ {n : ℕ} {y : ℕ → A} :
    P.Feasible (n + 1) y ↔ P.Feasible n y ∧ P.ok n (P.win y n) = true := by
  simp only [Feasible, Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and, forall_eq]

theorem total_succ [AddCommMonoid C] (n : ℕ) (y : ℕ → A) :
    P.total (n + 1) y = P.total n y + P.cost n (y n) := Finset.sum_range_succ _ _

/-! ### Constraints that are sums over the window -/

/-- A sum over times of terms that vanish outside the window `[τ - m, τ]` is read off the window
at time `τ`. This is how the syndrome bits of a code with memory `m` become local constraints. -/
theorem sum_range_eq_sum_win {M : Type*} [AddCommMonoid M] (φ : ℕ → A → M) {τ n : ℕ}
    (hτ : τ < n) (hφ : ∀ t a, φ t a ≠ 0 → τ ≤ t + P.m ∧ t ≤ τ) (y : ℕ → A) :
    ∑ t ∈ range n, φ t (y t) =
      ∑ j : Fin (P.m + 1), if (j : ℕ) ≤ τ then φ (τ - j) (P.win y τ j) else 0 := by
  have hz : ∀ t a, ¬(τ ≤ t + P.m ∧ t ≤ τ) → φ t a = 0 := fun t a h => by
    by_contra h'; exact h (hφ t a h')
  set g : ℕ → M := fun j => if j ≤ τ then φ (τ - j) (y (τ - j)) else 0 with hg
  have h1 : ∑ t ∈ range n, φ t (y t) = ∑ t ∈ range (τ + 1), φ t (y t) :=
    (Finset.sum_subset (Finset.range_subset_range.2 hτ) fun t ht hnot => hz _ _ (by
      simp only [Finset.mem_range] at ht hnot; omega)).symm
  have h2 : ∑ t ∈ range (τ + 1), φ t (y t) = ∑ j ∈ range (τ + P.m + 1), g j := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_subset_range.2 (by omega))
      (fun j hj => ?_) fun j hj => ?_
    · simp only [Finset.mem_sdiff, Finset.mem_range] at hj
      simp [hg, show ¬j ≤ τ by omega]
    · simp only [Finset.mem_range] at hj
      simp only [hg, ite_eq_left (show j ≤ τ by omega)]
      congr 2
  have h3 : ∑ j : Fin (P.m + 1), (if (j : ℕ) ≤ τ then φ (τ - j) (P.win y τ j) else 0) =
      ∑ j ∈ range (τ + P.m + 1), g j := by
    have : ∀ j : Fin (P.m + 1), (if (j : ℕ) ≤ τ then φ (τ - j) (P.win y τ j) else 0) =
        g j := fun j => by simp only [hg, win]; split_ifs <;> rfl
    rw [Finset.sum_congr rfl fun j _ => this j, Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_subset_range.2 (by omega))
      (fun j hj => ?_) fun j _ => rfl
    simp only [Finset.mem_sdiff, Finset.mem_range] at hj
    simp only [hg]
    split_ifs with h
    · exact hz _ _ (by omega)
    · rfl
  rw [h1, h2, h3]

/-! ### The Viterbi tables -/

section Algorithm

variable [AddCommMonoid C] [LinearOrder C]

/-- Extending a candidate path of length `n` by the newest symbol of the window `w`, when the
constraint at time `n` holds. -/
def extend (n : ℕ) (w : Fin (P.m + 1) → A) :
    Option (C × (ℕ → A)) → Option (C × (ℕ → A))
  | none => none
  | some (c, y) =>
    if P.ok n w then some (c + P.cost n (w 0), Function.update y n (w 0)) else none

/-- The initial table: only the padding state is reachable, by the empty path. -/
def init [DecidableEq A] (s : Fin P.m → A) : Option (C × (ℕ → A)) :=
  if s = fun _ => P.pad then some (0, fun _ => P.pad) else none

/-- One step of the algorithm (Gottesman, Algorithm 9.2, step 3(a)): the best path of length
`n + 1` ending in the state `s` extends the best path of length `n` ending in one of the
states compatible with `s`, which are indexed by the oldest symbol `b` of the window. -/
def step (alph : List A) (n : ℕ) (T : (Fin P.m → A) → Option (C × (ℕ → A)))
    (s : Fin P.m → A) : Option (C × (ℕ → A)) :=
  best (alph.map fun b => P.extend n (P.push s b) (T (P.older (P.push s b))))

/-- All states, listed from an enumeration of the alphabet. -/
def allStates (alph : List A) : (k : ℕ) → List (Fin k → A)
  | 0 => [fun j => j.elim0]
  | k + 1 => alph.flatMap fun a => (allStates alph k).map fun s => Fin.cons a s

theorem mem_allStates {alph : List A} (halph : ∀ a, a ∈ alph) :
    ∀ (k : ℕ) (s : Fin k → A), s ∈ allStates alph k
  | 0, s => by simp only [allStates, List.mem_singleton]; funext j; exact j.elim0
  | k + 1, s => by
    simp only [allStates, List.mem_flatMap, List.mem_map]
    exact ⟨s 0, halph _, Fin.tail s, mem_allStates halph k _, Fin.cons_self_tail s⟩

variable [DecidableEq A]

/-- The Viterbi table after `n` steps, memoised at each step. -/
def table (alph : List A) : ℕ → (Fin P.m → A) → Option (C × (ℕ → A))
  | 0 => P.init
  | n + 1 => memo (allStates alph P.m) (P.step alph n (table alph n))

/-- **The Viterbi decoder** (Gottesman, Algorithm 9.2, step 4): the best entry of the table
after `n` steps. -/
def decode (alph : List A) (n : ℕ) : Option (C × (ℕ → A)) :=
  best ((allStates alph P.m).map (P.table alph n))

/-- What a table entry for the state `s` after `n` steps should be: a cheapest feasible path
ending in `s`, or `none` when no feasible path ends in `s`. -/
def IsOpt (n : ℕ) (s : Fin P.m → A) : Option (C × (ℕ → A)) → Prop
  | none => ∀ y, P.Feasible n y → P.state y n ≠ s
  | some (c, y) => P.Feasible n y ∧ P.state y n = s ∧ P.total n y = c ∧
      ∀ y', P.Feasible n y' → P.state y' n = s → c ≤ P.total n y'

theorem isOpt_init (s : Fin P.m → A) : P.IsOpt 0 s (P.init s) := by
  unfold init
  split_ifs with h
  · subst h
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), P.state_zero _, by simp [total],
      fun y' _ _ => ?_⟩
    simp [total]
  · intro y _ hy
    exact h (by rw [← hy, state_zero])

variable [IsOrderedAddMonoid C]

omit [DecidableEq A] in
theorem isOpt_step {alph : List A} (halph : ∀ a, a ∈ alph) (n : ℕ)
    {T : (Fin P.m → A) → Option (C × (ℕ → A))} (hT : ∀ s, P.IsOpt n s (T s))
    (s : Fin P.m → A) : P.IsOpt (n + 1) s (P.step alph n T s) := by
  -- every feasible path ending in `s` gives a feasible candidate no cheaper than it
  have key : ∀ y', P.Feasible (n + 1) y' → P.state y' (n + 1) = s →
      ∃ c0 y0, P.extend n (P.win y' n) (T (P.older (P.win y' n))) = some (c0, y0) ∧
        c0 ≤ P.total (n + 1) y' := by
    intro y' hf hs
    rw [feasible_succ] at hf
    have hT' := hT (P.older (P.win y' n))
    rw [older_win] at hT'
    cases hTs : T (P.state y' n) with
    | none => rw [hTs] at hT'; exact absurd rfl (hT' y' hf.1)
    | some p =>
      obtain ⟨c1, y1⟩ := p
      rw [hTs] at hT'
      refine ⟨_, _, by rw [older_win, hTs, extend, ite_eq_left hf.2], ?_⟩
      rw [total_succ, win_zero]
      exact add_le_add (hT'.2.2.2 y' hf.1 rfl) le_rfl
  have hwin : ∀ y', P.state y' (n + 1) = s → P.win y' n = P.push s (P.win y' n (Fin.last _)) := by
    intro y' hs
    conv_lhs => rw [← P.push_newer (P.win y' n)]
    rw [newer_win, hs]
  cases hstep : P.step alph n T s with
  | none =>
    intro y' hf hs
    obtain ⟨c0, y0, he, -⟩ := key y' hf hs
    have := best_eq_none.1 hstep (some (c0, y0)) (List.mem_map.2 ⟨_, halph _, by
      rw [← hwin y' hs]; exact he⟩)
    exact absurd this (by simp)
  | some p =>
    obtain ⟨c, y⟩ := p
    obtain ⟨b, -, hb⟩ := List.mem_map.1 (best_mem hstep)
    set w := P.push s b with hw
    cases hTo : T (P.older w) with
    | none => rw [hTo] at hb; exact absurd hb (by simp [extend])
    | some q =>
      obtain ⟨c0, y0⟩ := q
      have hIH := hT (P.older w)
      rw [hTo] at hIH hb
      obtain ⟨hf0, hs0, hc0, -⟩ := hIH
      simp only [extend] at hb
      split_ifs at hb with hok
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hlow : ∀ t < n, Function.update y0 n (w 0) t = y0 t :=
        fun t ht => Function.update_of_ne (by omega) _ _
      have hwin' : P.win (Function.update y0 n (w 0)) n = w := by
        funext j
        by_cases hj : (j : ℕ) = 0
        · have : j = 0 := Fin.ext hj
          subst this; rw [win_zero]; simp
        · have h1 : P.win (Function.update y0 n (w 0)) n j = P.older
              (P.win (Function.update y0 n (w 0)) n) ⟨j - 1, by omega⟩ := by
            simp only [older]; congr; ext; simp; omega
          rw [h1, older_win, P.state_congr hlow, hs0]
          simp only [older]; congr; ext; simp; omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [feasible_succ, P.feasible_congr hlow, hwin']
        exact ⟨hf0, hok⟩
      · rw [← newer_win, hwin', hw, newer_push]
      · rw [total_succ, P.total_congr hlow, hc0]; simp
      · intro y' hf hs
        obtain ⟨c1, y1, he, hle⟩ := key y' hf hs
        refine le_trans (best_le (q := (c1, y1)) hstep (List.mem_map.2
          ⟨P.win y' n (Fin.last _), halph _, ?_⟩)) hle
        rw [← hwin y' hs]; exact he

/-- **Correctness of the Viterbi tables.** After `n` steps, the entry of the table for each
state `s` is a cheapest feasible path of length `n` ending in `s`, or `none` exactly when no
feasible path ends in `s`. -/
theorem table_spec {alph : List A} (halph : ∀ a, a ∈ alph) (n : ℕ) (s : Fin P.m → A) :
    P.IsOpt n s (P.table alph n s) := by
  induction n generalizing s with
  | zero => exact P.isOpt_init s
  | succ n ih =>
    simp only [table, memo_eq]
    exact P.isOpt_step halph n ih s

/-- **Correctness of the Viterbi algorithm** (Gottesman, Algorithm 9.2). If the decoder returns
`(c, y)`, then `y` is a feasible path of length `n` of total cost `c`, and no feasible path of
length `n` is cheaper. -/
theorem decode_spec {alph : List A} (halph : ∀ a, a ∈ alph) {n : ℕ} {c : C} {y : ℕ → A}
    (h : P.decode alph n = some (c, y)) :
    P.Feasible n y ∧ P.total n y = c ∧ ∀ y', P.Feasible n y' → c ≤ P.total n y' := by
  obtain ⟨s, -, hs⟩ := List.mem_map.1 (best_mem h)
  have hopt := P.table_spec halph n s
  rw [hs] at hopt
  refine ⟨hopt.1, hopt.2.2.1, fun y' hy' => ?_⟩
  have hopt' := P.table_spec halph n (P.state y' n)
  cases ht : P.table alph n (P.state y' n) with
  | none => rw [ht] at hopt'; exact absurd rfl (hopt' y' hy')
  | some q =>
    obtain ⟨c', y''⟩ := q
    rw [ht] at hopt'
    exact (best_le h (List.mem_map.2 ⟨_, mem_allStates halph _ _, ht⟩)).trans
      (hopt'.2.2.2 y' hy' rfl)

/-- The Viterbi decoder fails exactly when no path is feasible. -/
theorem decode_eq_none_iff {alph : List A} (halph : ∀ a, a ∈ alph) (n : ℕ) :
    P.decode alph n = none ↔ ∀ y, ¬P.Feasible n y := by
  constructor
  · intro h y hy
    have hopt := P.table_spec halph n (P.state y n)
    cases ht : P.table alph n (P.state y n) with
    | none => rw [ht] at hopt; exact hopt y hy rfl
    | some q =>
      exact absurd (best_eq_none.1 h _ (List.mem_map.2 ⟨_, mem_allStates halph _ _, ht⟩))
        (by simp)
  · intro h
    cases hd : P.decode alph n with
    | none => rfl
    | some p => exact absurd (P.decode_spec halph (c := p.1) (y := p.2) hd).1 (h _)

end Algorithm

/-! ### Maximum likelihood -/

/-- **The Viterbi decoder is a maximum-likelihood decoder** for every likelihood of the form
`ℓ(y) = ∏_{i < n} θ ^ cost i (y i) · κ i` with `0 ≤ θ ≤ 1` and `κ i ≥ 0`. For i.i.d.
depolarizing noise of rate `p ≤ 3/4` on blocks of `r` qubits, with the weight as cost, the
probability of the error `y` is of this form with `θ = p / (3 (1 - p))` and `κ i = (1 - p)^r`. -/
theorem decode_maximizes_likelihood [DecidableEq A] (P : Trellis A ℕ) {alph : List A}
    (halph : ∀ a, a ∈ alph) {n c : ℕ} {y : ℕ → A} (h : P.decode alph n = some (c, y))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) {y' : ℕ → A}
    (hy' : P.Feasible n y') :
    ∏ i ∈ range n, θ ^ P.cost i (y' i) * κ i ≤ ∏ i ∈ range n, θ ^ P.cost i (y i) * κ i := by
  obtain ⟨-, hc, hle⟩ := P.decode_spec halph h
  have hle' := hle y' hy'
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ0 hθ1 ?_)
    (Finset.prod_nonneg fun i _ => hκ i)
  rw [← total, hc]; exact hle'

end Trellis

end Viterbi

/-! ### The classical Viterbi decoder for convolutional codes -/

namespace Convolutional

open Viterbi
open Matrix
open scoped AddMonoidAlgebra

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The check `j` of the parity-check matrix `H(D)` (of memory `m`) read on a window of the
error sequence: `∑_{d ≤ m} ∑_s H_{js, d} w_{d, s}`, where `w_d` is the error `d` steps ago. -/
def localCheck (H : Matrix κ ι F2[ℤ]) (m : ℕ) (j : κ) (w : Fin (m + 1) → ι → F2) : F2 :=
  ∑ d : Fin (m + 1), ∑ s, (H j s).coeff d * w d s

/-- The contribution of the error `a` at time `t` to the sliding check `(j, i)`. -/
def checkTerm (H : Matrix κ ι F2[ℤ]) (j : κ) (i t : ℕ) (a : ι → F2) : F2 :=
  ∑ s, (H j s).coeff ((i : ℤ) - t) * a s

/-- The trellis of syndrome decoding for the code checked by `H(D)`, terminated to `W` blocks:
the symbols are the bit errors on a block, of cost their weight; at time `i` the error must
reproduce the syndrome bits `σ (j, i)` of the sliding checks, and after time `W` (the `m` steps
in which the checks run off the end of the code) the error must vanish. -/
abbrev syndromeTrellis (H : Matrix κ ι F2[ℤ]) (m W : ℕ) (σ : κ × ℤ → F2) :
    Trellis (ι → F2) ℕ where
  m := m
  pad := 0
  ok i w := decide ((W ≤ i → w 0 = 0) ∧ ∀ j, localCheck H m j w = σ (j, i))
  cost _ a := hammingNorm a

/-- A block error as a sequence of errors on blocks, vanishing after time `W`. -/
def errSeq {W : ℕ} (e : Fin W × ι → F2) : ℕ → ι → F2 :=
  fun t s => if h : t < W then e (⟨t, h⟩, s) else 0

/-- The first `W` blocks of a sequence, as a block word. -/
def ofSeq (W : ℕ) (y : ℕ → ι → F2) : Fin W × ι → F2 := fun p => y p.1 p.2

theorem syndromeTrellis_ok {H : Matrix κ ι F2[ℤ]} {m W : ℕ} {σ : κ × ℤ → F2} {i : ℕ}
    {w : Fin (m + 1) → ι → F2} : (syndromeTrellis H m W σ).ok i w = true ↔
      (W ≤ i → w 0 = 0) ∧ ∀ j, localCheck H m j w = σ (j, i) := by
  simp only [decide_eq_true_eq]

omit [Fintype ι] in
@[simp] theorem ofSeq_errSeq {W : ℕ} (e : Fin W × ι → F2) : ofSeq W (errSeq e) = e := by
  funext p; simp [ofSeq, errSeq]

variable {H : Matrix κ ι F2[ℤ]} {m W : ℕ}

omit [Fintype κ] in
/-- The sliding checks vanish on the rows outside `[0, W + m)`. -/
theorem slidingCheck_mulVec_eq_zero (hH : ∀ j s, PolySupportedIn (H j s) 0 (m + 1))
    (e : Fin W × ι → F2) {j : κ} {k : ℤ} (hk : k < 0 ∨ W + m ≤ k) :
    (slidingCheck H 0 W *ᵥ e) (j, k) = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [slidingCheck, zero_add]
  rw [(hH j p.2).coeff_eq_zero (by have := p.1.isLt; omega), zero_mul]

/-- **The sliding checks are local.** On the error sequence of a block error, the sliding
check `(j, i)` is the local check read on the window at time `i`. -/
theorem slidingCheck_mulVec_eq_localCheck (hH : ∀ j s, PolySupportedIn (H j s) 0 (m + 1))
    (σ : κ × ℤ → F2) (e : Fin W × ι → F2) (j : κ) (i : ℕ) :
    (slidingCheck H 0 W *ᵥ e) (j, i) =
      localCheck H m j ((syndromeTrellis H m W σ).win (errSeq e) i) := by
  have hloc : ∀ t a, checkTerm H j i t a ≠ 0 →
      i ≤ t + (syndromeTrellis H m W σ).m ∧ t ≤ i := by
    intro t a h
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have := (hH j s) _ (left_ne_zero_of_mul hs)
    change i ≤ t + m ∧ t ≤ i
    omega
  have h1 : (slidingCheck H 0 W *ᵥ e) (j, i) =
      ∑ t ∈ range (max W (i + 1)), checkTerm H j i t (errSeq e t) := by
    have hW : ∑ t ∈ range W, checkTerm H j i t (errSeq e t) =
        ∑ t ∈ range (max W (i + 1)), checkTerm H j i t (errSeq e t) :=
      Finset.sum_subset (Finset.range_subset_range.2 (le_max_left W (i + 1))) fun t _ ht => by
        simp only [Finset.mem_range] at ht
        have : errSeq e t = 0 := funext fun s => by simp [errSeq, ht]
        rw [this]; simp [checkTerm]
    rw [← hW, ← Fin.sum_univ_eq_sum_range (fun t => checkTerm H j i t (errSeq e t))]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, slidingCheck, zero_add,
      checkTerm, errSeq, Fin.is_lt, dite_true]
  rw [h1, (syndromeTrellis H m W σ).sum_range_eq_sum_win _ (by omega) hloc]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs with hd
  · simp only [checkTerm]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 2
    push_cast [hd]
    ring
  · have : (syndromeTrellis H m W σ).win (errSeq e) i d = 0 := by
      simp only [Trellis.win, ite_eq_right hd]
    rw [this]
    simp

/-- Feasible paths of the syndrome trellis are the error sequences of the block errors with
syndrome `σ` (for a syndrome `σ` of a block word). -/
theorem feasible_syndromeTrellis_iff (hH : ∀ j s, PolySupportedIn (H j s) 0 (m + 1))
    (r : Fin W × ι → F2) (y : ℕ → ι → F2) :
    (syndromeTrellis H m W (slidingCheck H 0 W *ᵥ r)).Feasible (W + m) y ↔
      (∀ t, W ≤ t → t < W + m → y t = 0) ∧
        slidingCheck H 0 W *ᵥ ofSeq W y = slidingCheck H 0 W *ᵥ r := by
  set T := syndromeTrellis H m W (slidingCheck H 0 W *ᵥ r)
  have hwin : (∀ t, W ≤ t → t < W + m → y t = 0) → ∀ i < W + m,
      T.win y i = T.win (errSeq (ofSeq W y)) i := fun hz i hi =>
    T.win_congr fun t ht => funext fun s => by
      by_cases h : t < W
      · simp [errSeq, ofSeq, h]
      · simp [errSeq, h, hz t (by omega) (by omega)]
  constructor
  · intro hf
    have hz : ∀ t, W ≤ t → t < W + m → y t = 0 := fun t h1 h2 => by
      rw [← T.win_zero y t]; exact (syndromeTrellis_ok.1 (hf t h2)).1 h1
    refine ⟨hz, funext fun ⟨j, k⟩ => ?_⟩
    by_cases hk : k < 0 ∨ (W + m : ℤ) ≤ k
    · rw [slidingCheck_mulVec_eq_zero hH _ hk, slidingCheck_mulVec_eq_zero hH _ hk]
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, (i : ℤ) = k := ⟨k.toNat, by omega⟩
      have hi : i < W + m := by omega
      rw [slidingCheck_mulVec_eq_localCheck hH (slidingCheck H 0 W *ᵥ r), ← hwin hz i hi]
      exact (syndromeTrellis_ok.1 (hf i hi)).2 j
  · rintro ⟨hz, hs⟩ i hi
    refine syndromeTrellis_ok.2 ⟨fun h => by rw [T.win_zero]; exact hz i h hi, fun j => ?_⟩
    rw [hwin hz i hi, ← slidingCheck_mulVec_eq_localCheck hH, hs]

/-- The total cost of a path vanishing after time `W` is the weight of its block error. -/
theorem total_syndromeTrellis (σ : κ × ℤ → F2) {y : ℕ → ι → F2}
    (hz : ∀ t, W ≤ t → t < W + m → y t = 0) :
    (syndromeTrellis H m W σ).total (W + m) y = hammingNorm (ofSeq W y) := by
  classical
  have hW : ∑ t ∈ range W, (syndromeTrellis H m W σ).cost t (y t) =
      ∑ t ∈ range (W + m), (syndromeTrellis H m W σ).cost t (y t) :=
    Finset.sum_subset (Finset.range_subset_range.2 (Nat.le_add_right W m)) fun t ht ht' => by
      simp only [Finset.mem_range] at ht ht'
      simp [hz t (by omega) ht]
  rw [Trellis.total, ← hW, hammingNorm_prod,
    ← Fin.sum_univ_eq_sum_range (fun t => (syndromeTrellis H m W σ).cost t (y t))]
  rfl

variable [DecidableEq ι]

/-- The classical Viterbi decoder: given the received word `r` on `W` blocks, it runs the
Viterbi algorithm on the syndrome trellis for `W + m` steps and returns the estimated error
together with its weight. -/
def viterbiDecode (H : Matrix κ ι F2[ℤ]) (m W : ℕ) (r : Fin W × ι → F2) :
    Option (ℕ × (Fin W × ι → F2)) :=
  ((syndromeTrellis H m W (slidingCheck H 0 W *ᵥ r)).decode
    (Finset.univ : Finset (ι → F2)).toList (W + m)).map fun p => (p.1, ofSeq W p.2)

/-- **Correctness of the classical Viterbi decoder.** For the code checked by `H(D)`, whose
entries are polynomials of degree at most `m`, terminated to `W` blocks, the decoder always
returns an error `e` of weight `c` such that `r - e` is a codeword of the terminated code, and
every codeword of the terminated code is at Hamming distance at least `c` from `r`: `r - e` is
a nearest codeword (a maximum-likelihood decision for the binary symmetric channel). -/
theorem viterbiDecode_spec (hH : ∀ j s, PolySupportedIn (H j s) 0 (m + 1))
    (r : Fin W × ι → F2) :
    ∃ c e, viterbiDecode H m W r = some (c, e) ∧ hammingNorm e = c ∧
      r - e ∈ terminated (ofCheck H) 0 W ∧
      ∀ x ∈ terminated (ofCheck H) 0 W, c ≤ hammingDist r x := by
  set T := syndromeTrellis H m W (slidingCheck H 0 W *ᵥ r)
  have halph : ∀ a : ι → F2, a ∈ (Finset.univ : Finset (ι → F2)).toList := by simp
  -- the error sequences of the block errors with the right syndrome are feasible
  have hfeas : ∀ e : Fin W × ι → F2, slidingCheck H 0 W *ᵥ e = slidingCheck H 0 W *ᵥ r →
      T.Feasible (W + m) (errSeq e) ∧ T.total (W + m) (errSeq e) = hammingNorm e := by
    intro e he
    have hz : ∀ t, W ≤ t → t < W + m → errSeq e t = 0 := fun t ht _ => by
      funext s; simp [errSeq, show ¬t < W by omega]
    refine ⟨(feasible_syndromeTrellis_iff hH r _).2 ⟨hz, by rw [ofSeq_errSeq, he]⟩, ?_⟩
    rw [total_syndromeTrellis _ hz, ofSeq_errSeq]
  cases hd : T.decode (Finset.univ : Finset (ι → F2)).toList (W + m) with
  | none =>
    exact absurd (hfeas r rfl).1 ((T.decode_eq_none_iff halph _).1 hd _)
  | some p =>
    obtain ⟨c, y⟩ := p
    obtain ⟨hf, hc, hopt⟩ := T.decode_spec halph hd
    obtain ⟨hz, hs⟩ := (feasible_syndromeTrellis_iff hH r y).1 hf
    refine ⟨c, ofSeq W y, by simp [viterbiDecode, T, hd], ?_, ?_, fun x hx => ?_⟩
    · rw [← hc, total_syndromeTrellis _ hz]
    · rw [terminated_ofCheck, LinearCode.mem_ofCheck, Matrix.mulVec_sub, hs, sub_self]
    · rw [terminated_ofCheck, LinearCode.mem_ofCheck] at hx
      have hx' : slidingCheck H 0 W *ᵥ (r - x) = slidingCheck H 0 W *ᵥ r := by
        rw [Matrix.mulVec_sub, hx, sub_zero]
      obtain ⟨hf', ht'⟩ := hfeas _ hx'
      have hd' : hammingDist r x = hammingNorm (r - x) := by
        rw [hammingDist_eq_hammingNorm]
        congr 1
        funext p
        simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, F2.neg_eq, CharTwo.sub_eq_add]
      rw [hd', ← ht']
      exact hopt _ hf'

end

/-! ### Catastrophic encoders -/

section Catastrophic

variable {ι κ : Type*}

/-- The product `f(D) u(D)` of a Laurent polynomial and an arbitrary, possibly infinite,
sequence of bits: `(f u)_k = ∑_g f_g u_{k - g}`. -/
def conv (f : F2[ℤ]) (u : ℤ → F2) : ℤ → F2 :=
  fun k => ∑ g ∈ f.coeff.support, f.coeff g * u (k - g)

theorem conv_eq_sum_of_subset {f : F2[ℤ]} {S : Finset ℤ} (hS : f.coeff.support ⊆ S)
    (u : ℤ → F2) (k : ℤ) : conv f u k = ∑ g ∈ S, f.coeff g * u (k - g) :=
  Finset.sum_subset hS fun g _ hg => by simp [Finsupp.notMem_support_iff.1 hg]

theorem conv_add_left (f f' : F2[ℤ]) (u : ℤ → F2) : conv (f + f') u = conv f u + conv f' u := by
  classical
  funext k
  have hS : (f + f').coeff.support ⊆ f.coeff.support ∪ f'.coeff.support := fun g hg => by
    rw [AddMonoidAlgebra.coeff_add] at hg
    exact Finsupp.support_add hg
  rw [Pi.add_apply, conv_eq_sum_of_subset hS,
    conv_eq_sum_of_subset (f := f) (Finset.subset_union_left (s₂ := f'.coeff.support)),
    conv_eq_sum_of_subset (f := f') (Finset.subset_union_right (s₁ := f.coeff.support)),
    ← Finset.sum_add_distrib]
  simp [AddMonoidAlgebra.coeff_add, add_mul]

@[simp] theorem conv_zero_left (u : ℤ → F2) : conv 0 u = 0 := by
  funext k; simp [conv]

theorem conv_delay (a : ℤ) (u : ℤ → F2) (k : ℤ) : conv (delay a) u k = u (k - a) := by
  classical
  rw [conv_eq_sum_of_subset (S := {a}) (fun g hg => by
    rw [Finset.mem_singleton]; by_contra h
    exact Finsupp.mem_support_iff.1 hg (by rw [coeff_delay, ite_eq_right (Ne.symm h)]))]
  simp

@[simp] theorem conv_one (u : ℤ → F2) : conv 1 u = u := by
  funext k; rw [← delay_zero, conv_delay, sub_zero]

theorem conv_add_right (f : F2[ℤ]) (u v : ℤ → F2) : conv f (u + v) = conv f u + conv f v := by
  funext k; simp [conv, mul_add, Finset.sum_add_distrib]

theorem conv_sum_right {β : Type*} (s : Finset β) (f : F2[ℤ]) (v : β → ℤ → F2) :
    conv f (∑ b ∈ s, v b) = ∑ b ∈ s, conv f (v b) := by
  funext k
  simp only [conv, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem conv_delay_mul (a : ℤ) (h : F2[ℤ]) (u : ℤ → F2) :
    conv (delay a * h) u = conv (delay a) (conv h u) := by
  classical
  funext k
  rw [conv_delay, conv_eq_sum_of_subset (S := h.coeff.support.image (a + ·)) (fun x hx => by
    rw [Finsupp.mem_support_iff, coeff_delay_mul] at hx
    exact Finset.mem_image.2 ⟨x - a, Finsupp.mem_support_iff.2 hx, by ring⟩),
    Finset.sum_image (fun x _ y _ h => by simpa using h)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [coeff_delay_mul]
  congr 2 <;> ring

/-- `(f g) u = f (g u)`. -/
theorem conv_mul (f h : F2[ℤ]) (u : ℤ → F2) : conv (f * h) u = conv f (conv h u) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f f' hf hf' => rw [add_mul, conv_add_left, conv_add_left, hf, hf']
  | single a b =>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · simp
    · exact conv_delay_mul a h u

theorem support_conv_finite (f : F2[ℤ]) {u : ℤ → F2} (hu : (Function.support u).Finite) :
    (Function.support (conv f u)).Finite := by
  refine ((Set.Finite.prod (f.coeff.support.finite_toSet) hu).image
    fun p => p.1 + p.2).subset fun k hk => ?_
  obtain ⟨g, hg, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  exact ⟨(g, k - g), ⟨hg, right_ne_zero_of_mul hne⟩, by simp⟩

variable [Fintype κ]

/-- Encoding the input sequences `u_j` (`j ∈ κ`) with the generator matrix `G(D)`:
the output sequence `s` is `∑_j G_{js}(D) u_j(D)`. -/
def encodeSeq (G : Matrix κ ι F2[ℤ]) (u : κ → ℤ → F2) : ι → ℤ → F2 :=
  fun s => ∑ j, conv (G j s) (u j)

/-- A family of sequences has finite weight when each has finitely many nonzero bits. -/
def FiniteWeight {β : Type*} (u : β → ℤ → F2) : Prop := ∀ j, (Function.support (u j)).Finite

theorem finiteWeight_encodeSeq (G : Matrix κ ι F2[ℤ]) {u : κ → ℤ → F2} (hu : FiniteWeight u) :
    FiniteWeight (encodeSeq G u) := fun s => by
  refine (Set.finite_iUnion fun j : κ => support_conv_finite (G j s) (hu j)).subset fun k hk => ?_
  have hk' : ∑ j, conv (G j s) (u j) k ≠ 0 := by
    simpa [encodeSeq, Finset.sum_apply] using hk
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk'
  exact Set.mem_iUnion.2 ⟨j, hj⟩

theorem encodeSeq_encodeSeq {ι' : Type*} [Fintype ι] (G : Matrix κ ι F2[ℤ])
    (R : Matrix ι ι' F2[ℤ]) (u : κ → ℤ → F2) :
    encodeSeq R (encodeSeq G u) = encodeSeq (G * R) u := by
  funext l
  simp only [encodeSeq, conv_sum_right, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ∀ (s : Finset ι), conv (∑ i ∈ s, G j i * R i l) (u j) =
      ∑ i ∈ s, conv (G j i * R i l) (u j) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, conv_add_left, ih]
  rw [this]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, conv_mul]

theorem encodeSeq_one [DecidableEq κ] (u : κ → ℤ → F2) :
    encodeSeq (1 : Matrix κ κ F2[ℤ]) u = u := by
  funext j
  simp only [encodeSeq, Matrix.one_apply]
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [ite_eq_right hij, conv_zero_left])
    (by simp)]
  simp

/-- A catastrophic encoder (the classical form of Gottesman, Definition 9.4, p. 152): some
input with infinitely many nonzero bits is encoded into an output with finitely many nonzero
bits. Then finitely many channel errors can turn the output into the encoding of the zero
input, so a decoder that inverts the encoder makes infinitely many bit errors. -/
def IsCatastrophic (G : Matrix κ ι F2[ℤ]) : Prop :=
  ∃ u : κ → ℤ → F2, ¬FiniteWeight u ∧ FiniteWeight (encodeSeq G u)

/-- **An encoder with a polynomial right inverse is not catastrophic.** If `G(D) R(D) = I` for
a matrix `R(D)` of Laurent polynomials (that is, a polynomial right inverse up to a delay), the
input is recovered from the output by `u = c R`, so a finite-weight output comes from a
finite-weight input; and a finite-weight error pattern on the output becomes a finite-weight
error on the input. -/
theorem not_isCatastrophic_of_rightInverse [Fintype ι] [DecidableEq κ]
    {G : Matrix κ ι F2[ℤ]} {R : Matrix ι κ F2[ℤ]} (hR : G * R = 1) : ¬IsCatastrophic G := by
  rintro ⟨u, hu, hc⟩
  apply hu
  have := finiteWeight_encodeSeq R hc
  rwa [encodeSeq_encodeSeq, hR, encodeSeq_one] at this

/-- The textbook catastrophic encoder `G(D) = (1 + D, 1 + D²)`: the all-ones input `1/(1 + D)`
starting at time `0` is encoded into `(1, 1 + D)`. -/
theorem isCatastrophic_example :
    IsCatastrophic (!![1 + delay 1, 1 + delay 2] : Matrix (Fin 1) (Fin 2) F2[ℤ]) := by
  refine ⟨fun _ k => if 0 ≤ k then 1 else 0, fun h => ?_, fun s => ?_⟩
  · refine Set.Ici_infinite (0 : ℤ) ((h 0).subset fun k hk => ?_)
    simp only [Set.mem_Ici] at hk
    simp [hk]
  · have hG : (!![1 + delay 1, 1 + delay 2] : Matrix (Fin 1) (Fin 2) F2[ℤ]) 0 s =
        1 + delay ((s : ℤ) + 1) := by
      fin_cases s <;> rfl
    refine (Set.finite_Icc (0 : ℤ) 1).subset fun k hk => ?_
    simp only [Function.mem_support, encodeSeq, Fin.sum_univ_one, hG, conv_add_left,
      Pi.add_apply, conv_one, conv_delay] at hk
    simp only [Set.mem_Icc]
    have := s.isLt
    by_contra hk'
    apply hk
    split_ifs <;> first | rfl | omega

end Catastrophic

end Convolutional
