/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.Links

/-!
# The rates of the wires of Fowler's circuit

Bounds for the rate of the errors on every wire of the memory experiment in the basis `b`
(`FT/Surface/FowlerCircuit/Circuit.lean`). The wires are named by the roles of the qubits
(`FowlerCircuit.Qubit.role`). The noise has strength `h` in the two steps of a round with
Hadamard gates and strength `p` in all other steps.

## Main statements

* `FowlerCircuit.wireRate_succ_le`: the rate of a wire is at most the sum of the rates `after` the
  operation before it and `before` the operation after it.
-/

open Finset

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-- The strength of the noise in step `n`: `h` in the steps with Hadamard gates,
    `p` in all others. -/
def strength (p h : ℝ) (n : ℕ) : ℝ := if n % 8 = 1 ∨ n % 8 = 6 then h else p

theorem strength_nonneg {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (n : ℕ) : 0 ≤ strength p h n := by
  unfold strength
  split_ifs <;> assumption

/-- The rate of the errors on the wire of the qubit with the role `q` at the start of step `n`, in
the memory experiment in the basis `b`. -/
noncomputable def wireRate (b : CheckBasis) (p h : ℝ) (n : ℕ) (q : Qubit m T) : ℝ :=
  linkRate ((circuit b m T).wire (frame b)) ((circuit b m T).faultRate (strength p h)) (n, q.role b)

/-- A bound, in units of `1/15`, for the rate of the errors right after step `n`. -/
def after (b : CheckBasis) (n : ℕ) : Qubit m T → ℕ
  | .h X Y => if n = 0 then 15 else if n % 8 = 5 - lag b then (if Y.val = m then 10 else 4)
      else if n % 8 = lag b then (if X.val = m then 10 else 4)
      else if n % 8 = 7 - lag b then (if X.val = 0 then 10 else 4)
      else if n % 8 = 2 + lag b then (if Y.val = 0 then 10 else 4) else 10
  | .v _ _ => if n = 0 then 15 else if 2 ≤ n % 8 ∧ n % 8 ≤ 5 then 4 else 10
  | .za r _ Y => if n = 8 * r then 15 else if n < 8 * r then 0
      else if n = 8 * r + (5 - lag b) then (if Y.val = 0 then 10 else 4)
      else if n = 8 * r + (2 + lag b) then (if Y.val = m then 10 else 4)
      else if n = 8 * r + lag b ∨ n = 8 * r + (7 - lag b) then 4 else 10
  | .xa _ X _ => if n % 8 = 0 then 15 else if n % 8 = lag b then (if X.val = 0 then 10 else 4)
      else if n % 8 = 7 - lag b then (if X.val = m then 10 else 4)
      else if n % 8 = 5 - lag b ∨ n % 8 = 2 + lag b then 4 else 10

/-- A bound, in units of `1/15`, for the rate of the errors right before step `n`. -/
def before (b : CheckBasis) (n : ℕ) : Qubit m T → ℕ
  | .h _ _ => if n = 8 * T + 7 then 15 else if n % 8 = lag b ∨ n % 8 = 7 - lag b then 4 else 0
  | .v _ _ => if n = 8 * T + 7 then 15
      else if n % 8 = 5 - lag b ∨ n % 8 = 2 + lag b then 4 else 0
  | .za r _ _ => if n = 8 * r + 7 then 15 else 0
  | .xa _ _ _ => if n % 8 = 7 then 15 else if 2 ≤ n % 8 ∧ n % 8 ≤ 5 then 4 else 0

theorem rateAfter_le {n : ℕ} {q : Qubit m T} {op : TimedOp (Qubit m T)} (hop : HasOp b n op)
    (hq : q ∈ op.support) :
    op.rateAfter (frame b (n + 1)) q ≤ (after b n (q.role b) : ℝ) / 15 := by
  have hX : lag .X = 2 := rfl
  have hZ : lag .Z = 3 := rfl
  have key : ∀ {x : ℝ} {k l : ℕ}, x ≤ k / 15 → k ≤ l → x ≤ (l : ℝ) / 15 := by
    intro x k l hx hkl
    have : (k : ℝ) ≤ l := by exact_mod_cast hkl
    linarith
  cases op with
  | prep b' q' =>
    obtain rfl := mem_singleton.1 hq
    refine key (k := 15) (by simp only [TimedOp.rateAfter]; split_ifs <;> norm_num) ?_
    cases b <;> cases q <;> simp only [HasOp] at hop <;>
      simp only [after, Qubit.role, Qubit.transpose, hop.2, ite_true, Nat.mul_mod_right, le_refl]
  | idle q' =>
    obtain rfl := mem_singleton.1 hq
    refine key (k := 10) (by simp [TimedOp.rateAfter]; norm_num) ?_
    cases b <;> cases q <;> simp only [HasOp, Waits] at hop <;>
      simp only [after, Qubit.role, Qubit.transpose] <;> split_ifs <;> omega
  | had q' =>
    obtain rfl := mem_singleton.1 hq
    refine key (k := 10) (by simp [TimedOp.rateAfter]; norm_num) ?_
    cases b <;> cases q <;> simp only [HasOp] at hop <;>
      simp only [after, Qubit.role, Qubit.transpose] <;> split_ifs <;> omega
  | meas b' q' => exact key (k := 0) (by simp [TimedOp.rateAfter]) (Nat.zero_le _)
  | cnot c t =>
    refine key (k := 4) ?_ ?_
    · simp only [TimedOp.rateAfter]
      split_ifs <;> norm_num
    · simp only [HasOp] at hop
      rcases (by simpa [TimedOp.support] using hq : q = c ∨ q = t) with rfl | rfl
      · cases b <;> cases q <;> cases t <;> simp only [HasCNOT] at hop <;>
          simp only [after, Qubit.role, Qubit.transpose] <;> split_ifs <;> omega
      · cases b <;> cases q <;> cases c <;> simp only [HasCNOT] at hop <;>
          simp only [after, Qubit.role, Qubit.transpose] <;> split_ifs <;> omega

theorem rateBefore_le {n : ℕ} {q : Qubit m T} {op : TimedOp (Qubit m T)} (hop : HasOp b n op)
    (hq : q ∈ op.support) :
    op.rateBefore (frame b n) (frame b (n + 1)) q ≤ (before b n (q.role b) : ℝ) / 15 := by
  have hX : lag .X = 2 := rfl
  have hZ : lag .Z = 3 := rfl
  have h0 : (0 : ℝ) ≤ (before b n (q.role b) : ℝ) / 15 := by positivity
  cases op with
  | meas b' q' =>
    obtain rfl := mem_singleton.1 hq
    have : before b n (q.role b) = 15 := by
      have hn := hop.meas_eq.2
      cases b <;> cases q <;> simp only [measStep] at hn <;>
        simp only [before, Qubit.role, Qubit.transpose] <;> exact ite_eq_left (by omega)
    rw [this]
    simp only [TimedOp.rateBefore]
    split_ifs <;> norm_num
  | cnot c t =>
    simp only [TimedOp.rateBefore, (HasCNOT.frame_eq (b := b) hop).1]
    have h4 : 4 ≤ before b n (Qubit.role b (if b = .Z then c else t)) := by
      simp only [HasOp] at hop
      cases b <;> cases c <;> cases t <;> simp only [HasCNOT] at hop <;>
        simp only [before, Qubit.role, Qubit.transpose, ite_true, reduceCtorEq, ite_false] <;>
        split_ifs <;> omega
    by_cases hc : q = if b = .Z then c else t
    · rw [ite_eq_left hc, hc]
      have : (4 : ℝ) ≤ before b n (Qubit.role b (if b = .Z then c else t)) := by
        exact_mod_cast h4
      linarith
    · rw [ite_eq_right hc]
      exact h0
  | _ => exact h0

/-- The rate of a wire at the start of a step `n + 1`. -/
theorem wireRate_succ_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (n : ℕ) (q : Qubit m T) :
    wireRate b p h (n + 1) q ≤
      (strength p h n * after b n q + strength p h (n + 1) * before b (n + 1) q) / 15 := by
  refine (TimedCircuit.linkRate_wire_le _ _ (strength_nonneg hp hh) (a := (after b n q : ℝ) / 15)
    (b := (before b (n + 1) q : ℝ) / 15) (by positivity) (by positivity)
    (fun k hk op hop hq => ?_) fun op hop hq => ?_).trans_eq ?_
  · obtain rfl : n = k := by omega
    simpa only [Qubit.role_role] using rateAfter_le (mem_ops.1 hop) hq
  · simpa only [Qubit.role_role] using rateBefore_le (mem_ops.1 hop) hq
  · rw [Nat.add_sub_cancel]
    ring

/-- The wires at the start of the circuit have no errors. -/
theorem wireRate_zero_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (q : Qubit m T) :
    wireRate b p h 0 q ≤ 0 := by
  refine (TimedCircuit.linkRate_wire_le _ _ (strength_nonneg hp hh) (a := 0)
    (b := (before b 0 q : ℝ) / 15) le_rfl (by positivity) (fun k hk => by omega)
    fun op hop hq => ?_).trans_eq ?_
  · simpa only [Qubit.role_role] using rateBefore_le (mem_ops.1 hop) hq
  · have : before b 0 q = 0 := by cases b <;> cases q <;> simp [before, lag]
    simp [this]

end FowlerCircuit
