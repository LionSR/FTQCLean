/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.Links

/-!
# The rates of the wires of Fowler's circuit

Bounds for the rate of an `X` error on every wire of the memory experiment
(`FT/FowlerCircuit/Circuit.lean`). The noise has strength `h` in the two steps of a round with
Hadamard gates and strength `p` in all other steps.

## Main statements

* `FowlerCircuit.wireRate_succ_le`: the rate of a wire is at most the sum of the rates `after` the
  operation before it and `before` the operation after it.
-/

open Finset

namespace FowlerCircuit

variable {m T : ℕ}

/-- The strength of the noise in step `n`: `h` in the steps with Hadamard gates,
    `p` in all others. -/
def strength (p h : ℝ) (n : ℕ) : ℝ := if n % 8 = 1 ∨ n % 8 = 6 then h else p

theorem strength_nonneg {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (n : ℕ) : 0 ≤ strength p h n := by
  unfold strength
  split_ifs <;> assumption

/-- The rate of `X` errors on the wire `(n, q)`. -/
noncomputable def wireRate (p h : ℝ) (n : ℕ) (q : Qubit m T) : ℝ :=
  linkRate (circuit m T).wire ((circuit m T).faultRate (strength p h)) (n, q)

/-- A bound, in units of `1/15`, for the rate of `X` right after step `n`. -/
def after (n : ℕ) : Qubit m T → ℕ
  | .h X Y => if n = 0 then 15 else if n % 8 = 2 then (if Y.val = m then 10 else 4)
      else if n % 8 = 3 then (if X.val = m then 10 else 4)
      else if n % 8 = 4 then (if X.val = 0 then 10 else 4)
      else if n % 8 = 5 then (if Y.val = 0 then 10 else 4) else 10
  | .v _ _ => if n = 0 then 15 else if 2 ≤ n % 8 ∧ n % 8 ≤ 5 then 4 else 10
  | .za r _ Y => if n = 8 * r then 15 else if n < 8 * r then 0
      else if n = 8 * r + 2 then (if Y.val = 0 then 10 else 4)
      else if n = 8 * r + 5 then (if Y.val = m then 10 else 4)
      else if n = 8 * r + 3 ∨ n = 8 * r + 4 then 4 else 10
  | .xa _ X _ => if n % 8 = 0 then 15 else if n % 8 = 3 then (if X.val = 0 then 10 else 4)
      else if n % 8 = 4 then (if X.val = m then 10 else 4)
      else if n % 8 = 2 ∨ n % 8 = 5 then 4 else 10

/-- A bound, in units of `1/15`, for the rate of `X` right before step `n`. -/
def before (n : ℕ) : Qubit m T → ℕ
  | .h _ _ => if n = 8 * T + 7 then 15 else if n % 8 = 3 ∨ n % 8 = 4 then 4 else 0
  | .v _ _ => if n = 8 * T + 7 then 15 else if n % 8 = 2 ∨ n % 8 = 5 then 4 else 0
  | .za r _ _ => if n = 8 * r + 7 then 15 else 0
  | .xa _ _ _ => if n % 8 = 7 then 15 else if 2 ≤ n % 8 ∧ n % 8 ≤ 5 then 4 else 0

theorem rateAfter_le {n : ℕ} {q : Qubit m T} {op : TimedOp (Qubit m T)} (hop : HasOp n op)
    (hq : q ∈ op.support) : op.rateAfter q ≤ (after n q : ℝ) / 15 := by
  have key : ∀ {x : ℝ} {k l : ℕ}, x = k / 15 → k ≤ l → x ≤ (l : ℝ) / 15 := by
    intro x k l hx hkl
    rw [hx]
    have : (k : ℝ) ≤ l := by exact_mod_cast hkl
    linarith
  cases op with
  | prep q' =>
    obtain rfl := mem_singleton.1 hq
    refine key (k := 15) (by simp [TimedOp.rateAfter]) ?_
    cases q <;> simp only [HasOp] at hop <;> simp [after, hop]
  | idle q' =>
    obtain rfl := mem_singleton.1 hq
    refine key (k := 10) (by simp [TimedOp.rateAfter]; norm_num) ?_
    cases q <;> simp only [HasOp, Waits] at hop <;> simp only [after] <;> split_ifs <;> omega
  | had q' =>
    obtain rfl := mem_singleton.1 hq
    refine key (k := 10) (by simp [TimedOp.rateAfter]; norm_num) ?_
    cases q <;> simp only [HasOp] at hop
    simp only [after]
    split_ifs <;> omega
  | meas q' => exact key (k := 0) (by simp [TimedOp.rateAfter]) (Nat.zero_le _)
  | cnot c t =>
    refine key (k := 4) ?_ ?_
    · simp only [TimedOp.rateAfter]
      rw [ite_eq_left (by simpa [TimedOp.support] using hq)]
      norm_num
    · simp only [HasOp] at hop
      rcases (by simpa [TimedOp.support] using hq : q = c ∨ q = t) with rfl | rfl
      · cases q <;> cases t <;> simp only [HasCNOT] at hop <;> simp only [after] <;>
          split_ifs <;> omega
      · cases q <;> cases c <;> simp only [HasCNOT] at hop <;> simp only [after] <;>
          split_ifs <;> omega

theorem rateBefore_le {n : ℕ} {q : Qubit m T} {op : TimedOp (Qubit m T)} (hop : HasOp n op)
    (hq : q ∈ op.support) : op.rateBefore q ≤ (before n q : ℝ) / 15 := by
  have h0 : (0 : ℝ) ≤ (before n q : ℝ) / 15 := by positivity
  cases op with
  | meas q' =>
    obtain rfl := mem_singleton.1 hq
    have : before n q = 15 := by
      cases q <;> simp only [HasOp, IsMeasured] at hop <;> simp only [before] <;>
        split_ifs <;> omega
    rw [this]
    simp [TimedOp.rateBefore]
  | cnot c t =>
    simp only [TimedOp.rateBefore]
    split_ifs with hc
    · subst hc
      have : 4 ≤ before n q := by
        simp only [HasOp] at hop
        cases q <;> cases t <;> simp only [HasCNOT] at hop <;> simp only [before] <;>
          split_ifs <;> omega
      have : (4 : ℝ) ≤ before n q := by exact_mod_cast this
      linarith
    · exact h0
  | _ => exact h0

/-- The rate of a wire at the start of a step `n + 1`. -/
theorem wireRate_succ_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (n : ℕ) (q : Qubit m T) :
    wireRate p h (n + 1) q ≤
      (strength p h n * after n q + strength p h (n + 1) * before (n + 1) q) / 15 := by
  refine (TimedCircuit.linkRate_wire_le _ (strength_nonneg hp hh) (a := (after n q : ℝ) / 15)
    (b := (before (n + 1) q : ℝ) / 15) (by positivity) (by positivity)
    (fun k hk op hop hq => ?_) fun op hop hq => rateBefore_le (mem_ops.1 hop) hq).trans_eq ?_
  · obtain rfl : n = k := by omega
    exact rateAfter_le (mem_ops.1 hop) hq
  · rw [Nat.add_sub_cancel]
    ring

/-- The wires at the start of the circuit have no errors. -/
theorem wireRate_zero_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (q : Qubit m T) :
    wireRate p h 0 q ≤ 0 := by
  refine (TimedCircuit.linkRate_wire_le _ (strength_nonneg hp hh) (a := 0)
    (b := (before 0 q : ℝ) / 15) le_rfl (by positivity)
    (fun k hk => by omega) fun op hop hq => rateBefore_le (mem_ops.1 hop) hq).trans_eq ?_
  have : before 0 q = 0 := by cases q <;> simp [before]
  simp [this]

end FowlerCircuit
