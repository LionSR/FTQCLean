/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.Repeated.MinWeight

/-!
# The exact rate of a line in the middle of the patch

The lines from one side of the patch to the other in one time layer have the largest rates. This
file computes the exact rate of such a line in the middle of the patch, for the two circuits:

* `24 p / 5` for the circuit drawn in `1206.0800v2`, Fig. 2, with eight steps in a round
  (`rate_space_Z_eq`, `rate_space_Z_eq_standard`);
* `14 p / 5` for the circuit of `1009.3686`, Fig. 1, whose rounds have neither preparations nor
  Hadamard gates (`repeatedRate_space_Z_eq`).

Fowler (`1206.0800v2`, p. 4) uses the value `14 p / 5`. It belongs to the second circuit and is too
small for the first one (`fourteen_fifths_lt_rate`).

## Main statements

* `rate_space_Z_eq`: the exact rate for the eight-step circuit.
* `repeatedRate_space_Z_eq`: the exact rate for the circuit with repeated measurements.
-/

open Finset TimedCircuit

/-- **A lower bound for the rate of a label in two stages**: the sum of the rates of different
intermediate labels with this final label. -/
theorem sum_linkRate_le_linkRate_bind {Loc E F K : Type*} [Fintype Loc]
    [DecidableEq E] [DecidableEq F] [Fintype K] {f : Loc → Option F} {g : F → Option E}
    {p : Loc → ℝ} (hp : ∀ l, 0 ≤ p l) {e : E} {w : K → F} (hw : Function.Injective w)
    (hg : ∀ k, g (w k) = some e) :
    ∑ k, linkRate f p (w k) ≤ linkRate (fun l => (f l).bind g) p e := by
  classical
  unfold linkRate
  rw [← sum_biUnion]
  · refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => hp l
    obtain ⟨k, -, hk⟩ := mem_biUnion.1 hl
    simp [(mem_filter.1 hk).2, hg]
  · refine fun k _ k' _ hne => disjoint_left.2 fun l hl hl' => hne (hw ?_)
    exact Option.some_injective _ ((mem_filter.1 hl).2.symm.trans (mem_filter.1 hl').2)

namespace FowlerCircuit

variable {m T : ℕ}

/-! ### Tactics -/

/-- An operation takes place in a step. -/
local macro "has_op" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp [HasOp, HasCNOT, Waits, RepeatedOp, RepeatedWaits, Nat.add_mod, Fin.ext_iff, $hs,*]
    try omega))

/-- The rates of the errors after and before an operation. -/
local macro "op_rate" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp [TimedOp.rateAfter, TimedOp.rateBefore, OpRates.strength, $hs,*]
    try ring))

/-- Different wires. -/
local macro "wires_ne" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [$hs,*] at hij ⊢))

/-- The lines of the wires. -/
local macro "wires_link" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    intro k
    fin_cases k <;> simp only [Qubit.role, fresh, $hs,*] <;>
      simp [wireLink, fresh, link_h_eq_some, link_xa_Z_eq_some, lag] <;> omega))

/-! ### The eight-step circuit -/

/-- A lower bound for the rate of a wire, for two operations of successive steps. -/
theorem le_wireRate {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) {n : ℕ} (hn : n + 1 < 8 * T + 8)
    {q : Qubit m T} {op op' : TimedOp (Qubit m T)} (hop : HasOp .Z n op)
    (hop' : HasOp .Z (n + 1) op') {x : ℝ}
    (hx : x = strength p h n * op.rateAfter (fun _ => .Z) q +
      strength p h (n + 1) * op'.rateBefore (fun _ => .Z) (fun _ => .Z) q) :
    x ≤ linkRate ((circuit .Z m T).wire (frame .Z))
      ((circuit .Z m T).faultRate (strength p h)) (n + 1, q) :=
  hx.trans_le (le_linkRate_wire_op (circuit .Z m T) ∅ (frame .Z)
    (p := fun n _ => strength p h n) (fun n _ => strength_nonneg hp hh n) 0 hn q
    (mem_ops.2 hop) (mem_ops.2 hop'))

/-- **The exact rate of a line in the middle of the patch**, from one side to the other in one time
layer, for the circuit of `1206.0800v2`, Fig. 2: eight pairs of a gate and a type of error of the
gate, and three waiting steps, with strength `p`, and two steps with Hadamard gates, with strength
`h`. -/
theorem rate_space_Z_eq {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) {t X Y : ℕ} (hX0 : 0 < X) (hX : X < m)
    (hY0 : 0 < Y) (hY : Y < m) (ht0 : 0 < t) (ht : t ≤ T) :
    rate .Z m T p h s(((t : ℤ), (X : ℤ), (Y : ℤ)), ((t : ℤ), (X : ℤ) + 1, (Y : ℤ))) =
      (52 * p + 20 * h) / 15 := by
  refine le_antisymm ((rate_space_Z_le hp hh (by omega) t X Y).trans
    (by rw [ite_eq_right (by omega), one_mul])) ?_
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  let q : Qubit m T := .h ⟨X, by omega⟩ ⟨Y, by omega⟩
  let a : Qubit m T := .xa ⟨s + 1, by omega⟩ ⟨X, by omega⟩ ⟨Y, hY⟩
  let a' : Qubit m T := .xa ⟨s, by omega⟩ ⟨X, by omega⟩ ⟨Y - 1, by omega⟩
  have hsum := sum_linkRate_le_linkRate_bind (f := (circuit .Z m T).wire (frame .Z))
    (g := fun w => link .Z w.1 (w.2.role .Z))
    ((circuit .Z m T).faultRate_nonneg (strength_nonneg hp hh))
    (e := s((((s + 1 : ℕ) : ℤ), (X : ℤ), (Y : ℤ)), (((s + 1 : ℕ) : ℤ), (X : ℤ) + 1, (Y : ℤ))))
    (w := ![(8 * s + 4 + 1, q), (8 * s + 5 + 1, q), (8 * s + 6 + 1, q), (8 * s + 7 + 1, q),
      (8 * s + 8 + 1, q), (8 * s + 9 + 1, q), (8 * s + 10 + 1, q), (8 * s + 10 + 1, a),
      (8 * s + 4 + 1, a')]) ?_ ?_
  · refine le_trans ?_ hsum
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    have s1 : ∀ n, n % 8 = 1 ∨ n % 8 = 6 → strength p h n = h := fun n hn => ite_eq_left hn
    have s0 : ∀ n, ¬ (n % 8 = 1 ∨ n % 8 = 6) → strength p h n = p := fun n hn => ite_eq_right hn
    have w1 := le_wireRate (T := T) hp hh (n := 8 * s + 4) (by omega) (q := q)
      (op := .cnot q (.za ⟨s, by omega⟩ ⟨X - 1, by omega⟩ ⟨Y, by omega⟩)) (op' := .cnot a' q)
      (by has_op [q, a, a']) (by has_op [q, a, a']) (x := 4 / 15 * p)
      (by rw [s0 _ (by omega), s0 _ (by omega)]; op_rate [q, a, a'])
    have w2 := le_wireRate (T := T) hp hh (n := 8 * s + 5) (by omega) (q := q)
      (op := .cnot a' q) (op' := .idle q)
      (by has_op [q, a, a']) (by has_op [q, a, a']) (x := 4 / 15 * p)
      (by rw [s0 _ (by omega), s1 _ (by omega)]; op_rate [q, a, a'])
    have w3 := le_wireRate (T := T) hp hh (n := 8 * s + 6) (by omega) (q := q)
      (op := .idle q) (op' := .idle q)
      (by has_op [q, a, a']) (by has_op [q, a, a']) (x := 2 / 3 * h)
      (by rw [s1 _ (by omega), s0 _ (by omega)]; op_rate [q, a, a'])
    have w4 := le_wireRate (T := T) hp hh (n := 8 * s + 7) (by omega) (q := q)
      (op := .idle q) (op' := .idle q)
      (by has_op [q, a, a']) (by has_op [q, a, a']) (x := 2 / 3 * p)
      (by rw [s0 _ (by omega), s0 _ (by omega)]; op_rate [q, a, a'])
    have w5 := le_wireRate (T := T) hp hh (n := 8 * s + 8) (by omega) (q := q)
      (op := .idle q) (op' := .idle q)
      (by has_op [q, a, a']) (by has_op [q, a, a']) (x := 2 / 3 * p)
      (by rw [s0 _ (by omega), s1 _ (by omega)]; op_rate [q, a, a'])
    have w6 := le_wireRate (T := T) hp hh (n := 8 * s + 9) (by omega) (q := q)
      (op := .idle q) (op' := .cnot a q)
      (by has_op [q, a, a']) (by has_op [q, a, a']) (x := 2 / 3 * h)
      (by rw [s1 _ (by omega), s0 _ (by omega)]; op_rate [q, a, a'])
    have w7 := le_wireRate (T := T) hp hh (n := 8 * s + 10) (by omega) (q := q)
      (op := .cnot a q) (op' := .cnot q (.za ⟨s + 1, by omega⟩ ⟨X, by omega⟩ ⟨Y, by omega⟩))
      (by has_op [q, a, a']) (by has_op [q, a, a']) (x := 8 / 15 * p)
      (by rw [s0 _ (by omega), s0 _ (by omega)]; op_rate [q, a, a'])
    have w8 := le_wireRate (T := T) hp hh (n := 8 * s + 10) (by omega) (q := a)
      (op := .cnot a q) (op' := .cnot a (.v ⟨X - 1, by omega⟩ ⟨Y, by omega⟩))
      (by has_op [q, a, a']) (by has_op [q, a, a']) (x := 8 / 15 * p)
      (by rw [s0 _ (by omega), s0 _ (by omega)]; op_rate [q, a, a'])
    have w9 := le_wireRate (T := T) hp hh (n := 8 * s + 4) (by omega) (q := a')
      (op := .cnot a' (.v ⟨X, by omega⟩ ⟨Y - 1, by omega⟩)) (op' := .cnot a' q)
      (by has_op [q, a, a']) (by has_op [q, a, a']) (x := 8 / 15 * p)
      (by rw [s0 _ (by omega), s0 _ (by omega)]; op_rate [q, a, a'])
    linarith
  · wires_ne [q, a, a']
  · wires_link [q, a, a']

/-- With the same strength `p` for all operations the exact rate is `24 p / 5`. -/
theorem rate_space_Z_eq_standard {p : ℝ} (hp : 0 ≤ p) {t X Y : ℕ} (hX0 : 0 < X) (hX : X < m)
    (hY0 : 0 < Y) (hY : Y < m) (ht0 : 0 < t) (ht : t ≤ T) :
    rate .Z m T p p s(((t : ℤ), (X : ℤ), (Y : ℤ)), ((t : ℤ), (X : ℤ) + 1, (Y : ℤ))) =
      24 / 5 * p := by
  rw [rate_space_Z_eq hp hp hX0 hX hY0 hY ht0 ht]
  ring

/-- **The value `14 p / 5` of `1206.0800v2`, p. 4, is too small for the circuit drawn in Fig. 2**:
the rate of a line in the middle of the patch is larger. -/
theorem fourteen_fifths_lt_rate {p : ℝ} (hp : 0 < p) {t X Y : ℕ} (hX0 : 0 < X) (hX : X < m)
    (hY0 : 0 < Y) (hY : Y < m) (ht0 : 0 < t) (ht : t ≤ T) :
    14 / 5 * p <
      rate .Z m T p p s(((t : ℤ), (X : ℤ), (Y : ℤ)), ((t : ℤ), (X : ℤ) + 1, (Y : ℤ))) := by
  rw [rate_space_Z_eq_standard hp.le hX0 hX hY0 hY ht0 ht]
  linarith

/-! ### The circuit with repeated measurements -/

/-- **The exact rate of a line in the middle of the patch** for the circuit of `1009.3686`, Fig. 1,
is `14 p / 5`, the value of `1206.0800v2`, p. 4: eight pairs of a gate and a type of error of the
gate, and one waiting step. -/
theorem repeatedRate_space_Z_eq {S : Finset (RepeatedReport .Z m T)} {p : ℝ} (hp : 0 ≤ p)
    (hp1 : p ≤ 1) {t X Y : ℕ} (hX0 : 0 < X) (hX : X < m) (hY0 : 0 < Y) (hY : Y < m) (ht0 : 0 < t)
    (ht : t ≤ T) : repeatedRate (standardRates p) S
      s(((t : ℤ), (X : ℤ), (Y : ℤ)), ((t : ℤ), (X : ℤ) + 1, (Y : ℤ))) = 14 / 5 * p := by
  have he := isValid_standardRates hp hp1
  refine le_antisymm ((repeatedRate_space_Z_le he (by omega) (F := 26 / 15 * p) (F' := p)
    (by simp only [standardRates]; refine ⟨?_, ?_, ?_⟩ <;> linarith)
    (by simp only [standardRates]; refine ⟨?_, ?_, ?_⟩ <;> linarith) t X Y).trans ?_) ?_
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [standardRates]
    linarith
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  let q : Qubit m 0 := .h ⟨X, by omega⟩ ⟨Y, by omega⟩
  let a : Qubit m 0 := .xa 0 ⟨X, by omega⟩ ⟨Y, hY⟩
  let a' : Qubit m 0 := .xa 0 ⟨X, by omega⟩ ⟨Y - 1, by omega⟩
  have hsum := sum_linkRate_le_linkRate_bind
    (f := (repeatedCircuit .Z m T).wire fun _ _ => .Z)
    (g := fun w => wireLink .Z T w.1 (w.2.role .Z))
    (fun μ => (repeatedCircuit .Z m T).opRate_nonneg S he.strength_nonneg he.misread_nonneg
      (.inl μ))
    (e := s((((s + 1 : ℕ) : ℤ), (X : ℤ), (Y : ℤ)), (((s + 1 : ℕ) : ℤ), (X : ℤ) + 1, (Y : ℤ))))
    (w := ![(8 * s + 4 + 1, q), (8 * s + 5 + 1, q), (8 * s + 7 + 1, q), (8 * s + 10 + 1, q),
      (8 * s + 10 + 1, a), (8 * s + 4 + 1, a')]) ?_ ?_
  · refine le_trans ?_ (hsum.trans (linkRate_wire_le_repeatedRate he _))
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    have after {n : ℕ} (hn : n < 8 * T + 8) (q : Qubit m 0) {op : TimedOp (Qubit m 0)}
        (hop : RepeatedOp .Z T n op) := rateAfter_le_linkRate_wire_op (repeatedCircuit .Z m T) S
      (fun _ _ => .Z) he.strength_nonneg (standardRates p).misread hn q
      (mem_repeatedCircuit_ops.2 hop)
    have both {n : ℕ} (hn : n + 1 < 8 * T + 8) (q : Qubit m 0) {op op' : TimedOp (Qubit m 0)}
        (hop : RepeatedOp .Z T n op) (hop' : RepeatedOp .Z T (n + 1) op') :=
      le_linkRate_wire_op (repeatedCircuit .Z m T) S (fun _ _ => .Z) he.strength_nonneg
        (standardRates p).misread hn q (mem_repeatedCircuit_ops.2 hop)
        (mem_repeatedCircuit_ops.2 hop')
    have w1 := after (n := 8 * s + 4) (by omega) q
      (op := .cnot q (.za 0 ⟨X - 1, by omega⟩ ⟨Y, by omega⟩)) (by has_op [q])
    have w2 := after (n := 8 * s + 5) (by omega) q (op := .cnot a' q) (by has_op [q, a'])
    have w3 := after (n := 8 * s + 7) (by omega) q (op := .idle q) (by has_op [q])
    have w4 := both (n := 8 * s + 10) (by omega) q (op := .cnot a q)
      (op' := .cnot q (.za 0 ⟨X, by omega⟩ ⟨Y, by omega⟩)) (by has_op [q, a]) (by has_op [q])
    have w5 := both (n := 8 * s + 10) (by omega) a (op := .cnot a q)
      (op' := .cnot a (.v ⟨X - 1, by omega⟩ ⟨Y, by omega⟩)) (by has_op [q, a]) (by has_op [a])
    have w6 := both (n := 8 * s + 4) (by omega) a'
      (op := .cnot a' (.v ⟨X, by omega⟩ ⟨Y - 1, by omega⟩)) (op' := .cnot a' q) (by has_op [a'])
      (by has_op [q, a'])
    have hg : ∀ n (c t : Qubit m 0), (standardRates p).strength n (.cnot c t) = p :=
      fun _ _ _ => rfl
    have hi : ∀ n (q : Qubit m 0), (standardRates p).strength n (.idle q) = p := fun _ _ => rfl
    simp only [hg, hi, TimedOp.rateAfter, TimedOp.rateBefore, true_or, or_true, ite_true]
      at w1 w2 w3 w4 w5 w6
    linarith
  · wires_ne [q, a, a']
  · wires_link [q, a, a']

end FowlerCircuit
