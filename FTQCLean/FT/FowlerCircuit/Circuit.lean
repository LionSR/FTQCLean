/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Timed
import Mathlib.Tactic.DeriveFintype

/-!
# Fowler's syndrome-extraction circuit for the planar surface code

The memory experiment of Fowler (`1206.0800v2`, Fig. 2): the unrotated planar surface code of
distance `d = m + 1`, with all checks measured in parallel in `T + 1` rounds of eight steps:

| step of a round | `X`-check ancillas | `Z`-check ancillas |
|---|---|---|
| 0 | prepare `|0⟩` | prepare `|0⟩` |
| 1 | Hadamard | wait |
| 2, 3, 4, 5 | `CNOT` to the data qubits N, W, E, S | `CNOT` from the data qubits N, W, E, S |
| 6 | Hadamard | wait |
| 7 | measure `Z` | measure `Z` |

A qubit that takes part in no operation of a step waits. The experiment has a basis `b`: in step 0
of the first round the data qubits are prepared in `|0⟩` (`b = Z`) or `|+⟩` (`b = X`), and in step 7
of the last round they are measured in the basis `b`. The experiment in the basis `Z` tests the
logical `Z` operator and the `Z`-checks, which detect `X` errors; the experiment in the basis `X`
tests the logical `X` operator and the `X`-checks, which detect `Z` errors.

**Layout.** The data qubits form a `(2m+1) × (2m+1)` checkerboard. We use half of its coordinates:

* the data qubit `h X Y` lies between the `Z`-checks `(X, Y)` and `(X + 1, Y)`;
* the data qubit `v i Y` lies between the `Z`-checks `(i + 1, Y)` and `(i + 1, Y + 1)`;
* the `Z`-checks have positions `(X, Y)` with `1 ≤ X ≤ m` and `0 ≤ Y ≤ m`, and `za r i Y` is the
  ancilla of the `Z`-check `(i + 1, Y)` in round `r`;
* `xa r X Y` is the ancilla of the `X`-check with the data qubits N `h X Y`, W `v (X - 1) Y`,
  E `v X Y` and S `h X (Y + 1)` in round `r`; checks at the left and right side lack W or E.

The positions with `X = 0` and `X = m + 1` are the two open boundaries: an `X` error on `h 0 Y`
flips only the check `(1, Y)`. For `Z` errors and the `X`-checks the open boundaries are the other
two sides. Each round uses fresh ancillas, which is the same as resetting them.

## Main definitions

* `FowlerCircuit.Qubit`: the qubits; `FowlerCircuit.HasOp`: the operations of a step.
* `FowlerCircuit.circuit b m T`: the timed circuit of the experiment in the basis `b`.

## Main statements

* `FowlerCircuit.existsUnique_op`: in every step, every data qubit and every ancilla of the present
  round takes part in exactly one operation.
-/

open Finset

namespace FowlerCircuit

/-- The qubits of the memory experiment: data qubits of the two sublattices and the ancillas of the
`X`- and `Z`-checks in every round. -/
inductive Qubit (m T : ℕ) where
  /-- The data qubit between the `Z`-checks `(X, Y)` and `(X + 1, Y)`. -/
  | h (X Y : Fin (m + 1))
  /-- The data qubit between the `Z`-checks `(i + 1, Y)` and `(i + 1, Y + 1)`. -/
  | v (i Y : Fin m)
  /-- The ancilla of an `X`-check in round `r`. -/
  | xa (r : Fin (T + 1)) (X : Fin (m + 1)) (Y : Fin m)
  /-- The ancilla of the `Z`-check `(i + 1, Y)` in round `r`. -/
  | za (r : Fin (T + 1)) (i : Fin m) (Y : Fin (m + 1))
  deriving DecidableEq, Fintype

/-- Two data sublattices, and two ancilla arrays in every round. -/
def qubitSlots (m T : ℕ) : Qubit m T ≃
    (Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m) ⊕
    (Fin (T + 1) × Fin (m + 1) × Fin m) ⊕ (Fin (T + 1) × Fin m × Fin (m + 1)) where
  toFun
    | .h x y => .inl (x,y)
    | .v x y => .inr (.inl (x,y))
    | .xa r x y => .inr (.inr (.inl (r,x,y)))
    | .za r x y => .inr (.inr (.inr (r,x,y)))
  invFun
    | .inl (x,y) => .h x y
    | .inr (.inl (x,y)) => .v x y
    | .inr (.inr (.inl (r,x,y))) => .xa r x y
    | .inr (.inr (.inr (r,x,y))) => .za r x y
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl
/-- All distinct qubit names in the reset experiment. -/
theorem card_qubit (m T : ℕ) : Fintype.card (Qubit m T) =
    (m + 1) ^ 2 + m ^ 2 + 2 * (T + 1) * m * (m + 1) := by
  rw [Fintype.card_congr (qubitSlots m T)]
  simp
  ring
/-- Positions in a single round, including all data and both types of
check ancilla. No premise about reset timing or physical reuse. -/
theorem card_qubit_round (m : ℕ) : Fintype.card (Qubit m 0) = (2 * m + 1) ^ 2 := by
  rw [card_qubit]
  ring

variable {m T : ℕ}

/-- The gate from `c` to `t` acts in step `n`. In step `2 + k` of a round, the ancillas interact
with their data qubit N, W, E, S for `k = 0, 1, 2, 3`. -/
def HasCNOT (n : ℕ) : Qubit m T → Qubit m T → Prop
  | .xa r X Y, .h X' Y' =>
      (n = 8 * r + 2 ∧ X'.val = X ∧ Y'.val = Y) ∨ (n = 8 * r + 5 ∧ X'.val = X ∧ Y'.val = Y + 1)
  | .xa r X Y, .v i Y' =>
      (n = 8 * r + 3 ∧ i.val + 1 = X ∧ Y'.val = Y) ∨ (n = 8 * r + 4 ∧ i.val = X ∧ Y'.val = Y)
  | .v i Y, .za r i' Y' =>
      (n = 8 * r + 2 ∧ i.val = i' ∧ Y.val + 1 = Y') ∨ (n = 8 * r + 5 ∧ i.val = i' ∧ Y.val = Y')
  | .h X Y, .za r i Y' =>
      (n = 8 * r + 3 ∧ X.val = i ∧ Y.val = Y') ∨ (n = 8 * r + 4 ∧ X.val = i + 1 ∧ Y.val = Y')
  | _, _ => False

/-- The qubit waits in step `n`. In the `CNOT` steps only qubits at the sides of the patch wait. -/
def Waits (n : ℕ) : Qubit m T → Prop
  | .h X Y => 0 < n ∧ n < 8 * T + 7 ∧ (n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 6 ∨ n % 8 = 7 ∨
      (n % 8 = 2 ∧ Y.val = m) ∨ (n % 8 = 3 ∧ X.val = m) ∨ (n % 8 = 4 ∧ X.val = 0) ∨
      (n % 8 = 5 ∧ Y.val = 0))
  | .v _ _ => 0 < n ∧ n < 8 * T + 7 ∧ (n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 6 ∨ n % 8 = 7)
  | .xa r X _ => (n = 8 * r + 3 ∧ X.val = 0) ∨ (n = 8 * r + 4 ∧ X.val = m)
  | .za r _ Y => n = 8 * r + 1 ∨ n = 8 * r + 6 ∨ (n = 8 * r + 2 ∧ Y.val = 0) ∨
      (n = 8 * r + 5 ∧ Y.val = m)

/-- The qubit is measured in step `n`. -/
def IsMeasured (n : ℕ) : Qubit m T → Prop
  | .h _ _ | .v _ _ => n = 8 * T + 7
  | .xa r _ _ | .za r _ _ => n = 8 * r + 7

/-- The operations of step `n`, for the memory experiment in the basis `b`: the data qubits are
prepared and measured in the basis `b`, the ancillas in the basis `Z`. -/
def HasOp (b : CheckBasis) (n : ℕ) : TimedOp (Qubit m T) → Prop
  | .prep b' (.h _ _) | .prep b' (.v _ _) => b' = b ∧ n = 0
  | .prep b' (.xa r _ _) | .prep b' (.za r _ _) => b' = .Z ∧ n = 8 * r
  | .had (.xa r _ _) => n = 8 * r + 1 ∨ n = 8 * r + 6
  | .had _ => False
  | .cnot c t => HasCNOT n c t
  | .idle q => Waits n q
  | .meas b' (.h X Y) => b' = b ∧ IsMeasured n (.h X Y : Qubit m T)
  | .meas b' (.v i Y) => b' = b ∧ IsMeasured n (.v i Y : Qubit m T)
  | .meas b' q => b' = .Z ∧ IsMeasured n q

/-- The qubit is present in step `n`: a data qubit, or an ancilla of the present round. -/
def Present (n : ℕ) : Qubit m T → Prop
  | .h _ _ | .v _ _ => True
  | .xa r _ _ | .za r _ _ => n / 8 = r

/-- **Two operations of a step that share a qubit are equal.** -/
theorem HasOp.eq_of_mem_support {b : CheckBasis} {n : ℕ} {op op' : TimedOp (Qubit m T)}
    (h : HasOp b n op) (h' : HasOp b n op') {q : Qubit m T} (hq : q ∈ op.support)
    (hq' : q ∈ op'.support) :
    op = op' := by
  cases op <;> cases op' <;>
    simp only [TimedOp.support, mem_singleton, mem_insert] at hq hq' <;>
    (rcases hq with rfl | rfl) <;>
    (rcases hq' with rfl | rfl) <;>
    (casesm* Qubit _ _ <;> simp only [HasOp, HasCNOT, Waits, IsMeasured] at h h' <;>
      first
      | (exfalso; omega)
      | (simp only [TimedOp.cnot.injEq, Qubit.h.injEq, Qubit.v.injEq, Qubit.xa.injEq,
          Qubit.za.injEq, Fin.ext_iff, true_and, and_true] at *; omega)
      | rfl
      | (obtain ⟨rfl, -⟩ := h; obtain ⟨rfl, -⟩ := h'; rfl))

theorem HasCNOT.ne {n : ℕ} {c t : Qubit m T} (h : HasCNOT n c t) : c ≠ t := by
  rintro rfl
  cases c <;> exact h

open Classical in
/-- **The timed circuit** of the memory experiment: `T + 1` rounds of eight steps. -/
noncomputable def circuit (b : CheckBasis) (m T : ℕ) : TimedCircuit (Qubit m T) where
  N := 8 * T + 8
  ops n := univ.filter (HasOp b n)
  disjoint _ _ h _ h' hne := disjoint_left.2 fun _ hq hq' =>
    hne ((mem_filter.1 h).2.eq_of_mem_support (mem_filter.1 h').2 hq hq')
  cnot_ne n _ _ h := HasCNOT.ne (n := n) (mem_filter.1 h).2

@[simp] theorem mem_ops {b : CheckBasis} {n : ℕ} {op : TimedOp (Qubit m T)} :
    op ∈ (circuit b m T).ops n ↔ HasOp b n op := by
  simp [circuit]

@[simp] theorem circuit_N (b : CheckBasis) : (circuit b m T).N = 8 * T + 8 := rfl

/-- **The schedule is complete**: in every step, every data qubit and every ancilla of the present
round takes part in exactly one operation. -/
theorem existsUnique_op (b : CheckBasis) {n : ℕ} (hn : n < 8 * T + 8) {q : Qubit m T}
    (hq : Present n q) :
    ∃! op, HasOp b n op ∧ q ∈ op.support := by
  refine existsUnique_of_exists_of_unique ?_
    fun op op' h h' => h.1.eq_of_mem_support h'.1 h.2 h'.2
  have hr : n / 8 < T + 1 := by omega
  have hj : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
  cases q with
  | h X Y =>
    have hX := X.isLt
    have hY := Y.isLt
    by_cases h0 : n = 0
    · exact ⟨.prep b (.h X Y), ⟨rfl, h0⟩, by simp [TimedOp.support]⟩
    by_cases hw : Waits n (Qubit.h X Y : Qubit m T)
    · exact ⟨.idle (.h X Y), hw, by simp [TimedOp.support]⟩
    by_cases hme : n = 8 * T + 7
    · exact ⟨.meas b (.h X Y), ⟨rfl, hme⟩, by simp [TimedOp.support]⟩
    simp only [Waits] at hw
    by_cases h2 : n % 8 = 2
    · exact ⟨.cnot (.xa ⟨n / 8, hr⟩ X ⟨Y, by omega⟩) (.h X Y),
        by simp only [HasOp, HasCNOT, and_true, true_and]; omega, by simp [TimedOp.support]⟩
    by_cases h3 : n % 8 = 3
    · exact ⟨.cnot (.h X Y) (.za ⟨n / 8, hr⟩ ⟨X, by omega⟩ Y),
        by simp only [HasOp, HasCNOT, and_true]; omega, by simp [TimedOp.support]⟩
    by_cases h4 : n % 8 = 4
    · exact ⟨.cnot (.h X Y) (.za ⟨n / 8, hr⟩ ⟨X - 1, by omega⟩ Y),
        by simp only [HasOp, HasCNOT, and_true]; omega, by simp [TimedOp.support]⟩
    · exact ⟨.cnot (.xa ⟨n / 8, hr⟩ X ⟨Y - 1, by omega⟩) (.h X Y),
        by simp only [HasOp, HasCNOT, true_and]; omega, by simp [TimedOp.support]⟩
  | v i Y =>
    have hi := i.isLt
    have hY := Y.isLt
    by_cases h0 : n = 0
    · exact ⟨.prep b (.v i Y), ⟨rfl, h0⟩, by simp [TimedOp.support]⟩
    by_cases hw : Waits n (Qubit.v i Y : Qubit m T)
    · exact ⟨.idle (.v i Y), hw, by simp [TimedOp.support]⟩
    by_cases hme : n = 8 * T + 7
    · exact ⟨.meas b (.v i Y), ⟨rfl, hme⟩, by simp [TimedOp.support]⟩
    simp only [Waits] at hw
    by_cases h2 : n % 8 = 2
    · exact ⟨.cnot (.v i Y) (.za ⟨n / 8, hr⟩ i ⟨Y + 1, by omega⟩),
        by simp only [HasOp, HasCNOT, and_true, true_and]; omega, by simp [TimedOp.support]⟩
    by_cases h3 : n % 8 = 3
    · exact ⟨.cnot (.xa ⟨n / 8, hr⟩ ⟨i + 1, by omega⟩ Y) (.v i Y),
        by simp only [HasOp, HasCNOT, and_true]; omega, by simp [TimedOp.support]⟩
    by_cases h4 : n % 8 = 4
    · exact ⟨.cnot (.xa ⟨n / 8, hr⟩ ⟨i, by omega⟩ Y) (.v i Y),
        by simp only [HasOp, HasCNOT, and_true]; omega, by simp [TimedOp.support]⟩
    · exact ⟨.cnot (.v i Y) (.za ⟨n / 8, hr⟩ i ⟨Y, by omega⟩),
        by simp only [HasOp, HasCNOT, and_true, true_and]; omega, by simp [TimedOp.support]⟩
  | xa r X Y =>
    have hX := X.isLt
    have hY := Y.isLt
    simp only [Present] at hq
    by_cases h0 : n % 8 = 0
    · exact ⟨.prep .Z (.xa r X Y), ⟨rfl, by omega⟩, by simp [TimedOp.support]⟩
    by_cases h1 : n % 8 = 1 ∨ n % 8 = 6
    · exact ⟨.had (.xa r X Y), by simp only [HasOp]; omega, by simp [TimedOp.support]⟩
    by_cases h7 : n % 8 = 7
    · exact ⟨.meas .Z (.xa r X Y), ⟨rfl, by simp only [IsMeasured]; omega⟩,
        by simp [TimedOp.support]⟩
    by_cases hw : Waits n (Qubit.xa r X Y : Qubit m T)
    · exact ⟨.idle (.xa r X Y), hw, by simp [TimedOp.support]⟩
    simp only [Waits] at hw
    by_cases h2 : n % 8 = 2
    · exact ⟨.cnot (.xa r X Y) (.h X ⟨Y, by omega⟩),
        by simp only [HasOp, HasCNOT, and_true, true_and]; omega, by simp [TimedOp.support]⟩
    by_cases h3 : n % 8 = 3
    · exact ⟨.cnot (.xa r X Y) (.v ⟨X - 1, by omega⟩ Y),
        by simp only [HasOp, HasCNOT, and_true]; omega, by simp [TimedOp.support]⟩
    by_cases h4 : n % 8 = 4
    · exact ⟨.cnot (.xa r X Y) (.v ⟨X, by omega⟩ Y),
        by simp only [HasOp, HasCNOT, and_true]; omega, by simp [TimedOp.support]⟩
    · exact ⟨.cnot (.xa r X Y) (.h X ⟨Y + 1, by omega⟩),
        by simp only [HasOp, HasCNOT, and_true, true_and]; omega, by simp [TimedOp.support]⟩
  | za r i Y =>
    have hi := i.isLt
    have hY := Y.isLt
    simp only [Present] at hq
    by_cases h0 : n % 8 = 0
    · exact ⟨.prep .Z (.za r i Y), ⟨rfl, by omega⟩, by simp [TimedOp.support]⟩
    by_cases h7 : n % 8 = 7
    · exact ⟨.meas .Z (.za r i Y), ⟨rfl, by simp only [IsMeasured]; omega⟩,
        by simp [TimedOp.support]⟩
    by_cases hw : Waits n (Qubit.za r i Y : Qubit m T)
    · exact ⟨.idle (.za r i Y), hw, by simp [TimedOp.support]⟩
    simp only [Waits] at hw
    by_cases h2 : n % 8 = 2
    · exact ⟨.cnot (.v i ⟨Y - 1, by omega⟩) (.za r i Y),
        by simp only [HasOp, HasCNOT, true_and]; omega, by simp [TimedOp.support]⟩
    by_cases h3 : n % 8 = 3
    · exact ⟨.cnot (.h ⟨i, by omega⟩ Y) (.za r i Y),
        by simp only [HasOp, HasCNOT, and_true]; omega, by simp [TimedOp.support]⟩
    by_cases h4 : n % 8 = 4
    · exact ⟨.cnot (.h ⟨i + 1, by omega⟩ Y) (.za r i Y),
        by simp only [HasOp, HasCNOT, and_true]; omega, by simp [TimedOp.support]⟩
    · exact ⟨.cnot (.v i ⟨Y, by omega⟩) (.za r i Y),
        by simp only [HasOp, HasCNOT, and_true, true_and]; omega, by simp [TimedOp.support]⟩

end FowlerCircuit
