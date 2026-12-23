/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.Circuit
import FTQCLean.FT.Counting.WeightedMatching
import FTQCLean.FT.Noise.TimedDepolarizing

/-!
# The matching graph of Fowler's circuit

The detectors of the memory experiment (`FT/FowlerCircuit/Circuit.lean`) are the parities of
consecutive outcomes of a `Z`-check. In the last time layer the outcome of the check is replaced by
the parity of the final outcomes of its data qubits. The observable is the parity of the final
outcomes of the data qubits `h 0 Y`, a logical `Z` operator.

The vertices of the matching graph are the points `(t, X, Y)` of `ℤ³`; the detector `(t, i, Y)` sits
at `(t, i + 1, Y)`, and the points with `X = 0` and `X = m + 1` are the two boundaries. An `X` error
on the wire `(n, q)` (the qubit `q` at the start of step `n`) flips the detectors at the ends of
`link n q`. This is Fowler's statement that every error of the circuit is a line of the matching
graph (`1206.0800v2`, Figs. 2 and 3), here with the exact list of lines.

The proof is one computation for all parities: a function `f` on the vertices that is constant on
each of the two boundaries gives the region `f u + f v` for the wire with the link `s(u, v)`
(`isRegion_potential`).

## Main definitions

* `detParity`, `obsParity`: the detectors and the observable as sets of measured qubits.
* `link`: the line of a wire.
* `detectors`: the detector data; `matchingGraph`: the matching graph.
-/

open Finset Matrix TimedCircuit

namespace FowlerCircuit

variable {m T n : ℕ}

/-- The detectors: `(t, i, Y)` compares the `Z`-check `(i + 1, Y)` in the rounds `t - 1` and `t`. -/
abbrev Det (m T : ℕ) : Type := Fin (T + 2) × Fin m × Fin (m + 1)

/-- The measured qubits of a detector: the outcomes of the check in the rounds `t - 1` and `t`; for
`t = T + 1` the data qubits of the check replace the outcome of round `T + 1`. -/
def detParity (d : Det m T) : Qubit m T → F2
  | .za r i Y => if i = d.2.1 ∧ Y = d.2.2 ∧ (d.1.val = r ∨ d.1.val = r + 1) then 1 else 0
  | .h X Y => if d.1.val = T + 1 ∧ (X.val = d.2.1 ∨ X.val = d.2.1 + 1) ∧ Y = d.2.2 then 1 else 0
  | .v i Y => if d.1.val = T + 1 ∧ i = d.2.1 ∧ (d.2.2.val = Y ∨ d.2.2.val = Y + 1) then 1 else 0
  | .xa _ _ _ => 0

/-- The measured qubits of the observable: the data qubits `h 0 Y`. -/
def obsParity : Qubit m T → F2
  | .h X _ => if X.val = 0 then 1 else 0
  | _ => 0

/-- **The link of a wire**: the ends of the line of the matching graph on which an `X` error on the
qubit at the start of step `n` acts. -/
def link (n : ℕ) : Qubit m T → Option (Sym2 (ℤ × ℤ × ℤ))
  | .h X Y => if n ≤ 8 * T + 7 then
      some s((((n + 3) / 8 : ℕ), (X : ℕ), (Y : ℕ)), (((n + 4) / 8 : ℕ), (X : ℕ) + 1, (Y : ℕ)))
      else none
  | .v i Y => if n ≤ 8 * T + 7 then
      some s((((n + 2) / 8 : ℕ), (i : ℕ) + 1, (Y : ℕ)),
        (((n + 5) / 8 : ℕ), (i : ℕ) + 1, (Y : ℕ) + 1))
      else none
  | .za r i Y => if n ≤ 8 * r + 7 then
      some s(((r : ℕ), (i : ℕ) + 1, (Y : ℕ)), ((r : ℕ) + 1, (i : ℕ) + 1, (Y : ℕ)))
      else none
  | .xa r X Y =>
      if n = 8 * r + 3 then some s(((r : ℕ), (X : ℕ), (Y : ℕ)), ((r : ℕ), (X : ℕ) + 1, (Y : ℕ)))
      else if n = 8 * r + 4 then
        some s(((r : ℕ), (X : ℕ) + 1, (Y : ℕ)), ((r : ℕ) + 1, (X : ℕ), (Y : ℕ) + 1))
      else if n = 8 * r + 5 then
        some s(((r : ℕ) + 1, (X : ℕ), (Y : ℕ) + 1), ((r : ℕ) + 1, (X : ℕ) + 1, (Y : ℕ) + 1))
      else none

/-- The sum of a function over the two ends of a link. -/
def endSum (f : ℤ × ℤ × ℤ → F2) (e : Sym2 (ℤ × ℤ × ℤ)) : F2 :=
  Sym2.lift ⟨fun u v => f u + f v, fun _ _ => add_comm _ _⟩ e

@[simp] theorem endSum_mk (f : ℤ × ℤ × ℤ → F2) (u v : ℤ × ℤ × ℤ) :
    endSum f s(u, v) = f u + f v := rfl

/-- The region of the wires for a function on the vertices. -/
def potential (f : ℤ × ℤ × ℤ → F2) (n : ℕ) (q : Qubit m T) : F2 :=
  (link n q).elim 0 (endSum f)

theorem potential_h (f : ℤ × ℤ × ℤ → F2) {n s s' : ℕ} (hn : n ≤ 8 * T + 7) (hs : (n + 3) / 8 = s)
    (hs' : (n + 4) / 8 = s') (X Y : Fin (m + 1)) :
    potential f n (.h X Y : Qubit m T) =
      f (s, (X : ℕ), (Y : ℕ)) + f (s', (X : ℕ) + 1, (Y : ℕ)) := by
  simp [potential, link, hn, hs, hs']

theorem potential_v (f : ℤ × ℤ × ℤ → F2) {n s s' : ℕ} (hn : n ≤ 8 * T + 7) (hs : (n + 2) / 8 = s)
    (hs' : (n + 5) / 8 = s') (i Y : Fin m) :
    potential f n (.v i Y : Qubit m T) =
      f (s, (i : ℕ) + 1, (Y : ℕ)) + f (s', (i : ℕ) + 1, (Y : ℕ) + 1) := by
  simp [potential, link, hn, hs, hs']

theorem potential_za (f : ℤ × ℤ × ℤ → F2) {n : ℕ} {r : Fin (T + 1)} (hn : n ≤ 8 * r + 7)
    (i : Fin m) (Y : Fin (m + 1)) :
    potential f n (.za r i Y) =
      f ((r : ℕ), (i : ℕ) + 1, (Y : ℕ)) + f ((r : ℕ) + 1, (i : ℕ) + 1, (Y : ℕ)) := by
  simp [potential, link, hn]

theorem potential_xa_eq_zero (f : ℤ × ℤ × ℤ → F2) {r : Fin (T + 1)} (h3 : n ≠ 8 * r + 3)
    (h4 : n ≠ 8 * r + 4) (h5 : n ≠ 8 * r + 5) (X : Fin (m + 1)) (Y : Fin m) :
    potential f n (.xa r X Y) = 0 := by
  simp [potential, link, h3, h4, h5]

theorem potential_xa_three (f : ℤ × ℤ × ℤ → F2) (r : Fin (T + 1)) (X : Fin (m + 1)) (Y : Fin m) :
    potential f (8 * r + 3) (.xa r X Y) =
      f ((r : ℕ), (X : ℕ), (Y : ℕ)) + f ((r : ℕ), (X : ℕ) + 1, (Y : ℕ)) := by
  simp [potential, link]

theorem potential_xa_four (f : ℤ × ℤ × ℤ → F2) (r : Fin (T + 1)) (X : Fin (m + 1)) (Y : Fin m) :
    potential f (8 * r + 4) (.xa r X Y) =
      f ((r : ℕ), (X : ℕ) + 1, (Y : ℕ)) + f ((r : ℕ) + 1, (X : ℕ), (Y : ℕ) + 1) := by
  simp [potential, link]

theorem potential_xa_five (f : ℤ × ℤ × ℤ → F2) (r : Fin (T + 1)) (X : Fin (m + 1)) (Y : Fin m) :
    potential f (8 * r + 5) (.xa r X Y) =
      f ((r : ℕ) + 1, (X : ℕ), (Y : ℕ) + 1) + f ((r : ℕ) + 1, (X : ℕ) + 1, (Y : ℕ) + 1) := by
  simp [potential, link]

theorem potential_data_last (f : ℤ × ℤ × ℤ → F2) {q : Qubit m T} (h : 8 * T + 7 < n)
    (hq : ∀ r i Y, q ≠ .za r i Y) : potential f n q = 0 := by
  cases q with
  | za r i Y => exact (hq _ _ _ rfl).elim
  | xa r X Y =>
    have := r.isLt
    simp only [potential, link]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  | _ => simp [potential, link, Nat.not_le.2 h]

/-- The step in which a qubit is measured. -/
def measStep : Qubit m T → ℕ
  | .h _ _ | .v _ _ => 8 * T + 7
  | .xa r _ _ | .za r _ _ => 8 * r + 7

/-- The pull-back rule on the data qubits `h X Y`. -/
theorem potential_step_h {f : ℤ × ℤ × ℤ → F2} {a b : F2} (ha : ∀ t Y, f (t, 0, Y) = a)
    (hb : ∀ t Y, f (t, (m : ℤ) + 1, Y) = b)
    (hn : n < 8 * T + 8) (X Y : Fin (m + 1)) :
    potential f n (.h X Y : Qubit m T) = potential f (n + 1) (.h X Y : Qubit m T) +
      ∑ op ∈ (circuit m T).ops n, op.pull (fun q => potential f (measStep q) q)
        (potential f (n + 1)) (.h X Y) := by
  have key : ∀ x y z : F2, x + y = x + z + (y + z) := by decide
  have key' : ∀ x y z : F2, x + y = z + y + (x + z) := by decide
  obtain ⟨r, j, hj, rfl⟩ : ∃ r j, j < 8 ∧ n = 8 * r + j :=
    ⟨n / 8, n % 8, Nat.mod_lt _ (by norm_num), by omega⟩
  have hr : r < T + 1 := by omega
  have hX := X.isLt
  by_cases hme : 8 * r + j = 8 * T + 7
  · rw [sum_pull_meas (mem_ops.2 (show HasOp _ (.meas (.h X Y))
        from hme)), potential_data_last (n := 8 * r + j + 1) f (by omega)
      (by simp), zero_add, hme]
    rfl
  by_cases h3 : j = 3 ∧ X.val < m
  · obtain ⟨rfl, h3⟩ := h3
    have hop : HasOp (8 * r + 3) (.cnot (.h X Y) (.za ⟨r, hr⟩ ⟨X, h3⟩ Y) : TimedOp (Qubit m T)) :=
      Or.inl ⟨rfl, rfl, rfl⟩
    rw [sum_pull_cnot (mem_ops.2 hop),
      potential_h f (s := r) (s' := r) (by omega) (by omega) (by omega),
      potential_h f (s := r) (s' := r + 1) (by omega) (by omega) (by omega),
      potential_za f (by simp)]
    push_cast
    exact key _ _ _
  by_cases h4 : j = 4 ∧ 0 < X.val
  · obtain ⟨rfl, h4⟩ := h4
    have hop : HasOp (8 * r + 4) (.cnot (.h X Y) (.za ⟨r, hr⟩ ⟨X - 1, by omega⟩ Y)
        : TimedOp (Qubit m T)) :=
      Or.inr ⟨rfl, by simp only; omega, rfl⟩
    rw [sum_pull_cnot (mem_ops.2 hop),
      potential_h f (s := r) (s' := r + 1) (by omega) (by omega) (by omega),
      potential_h f (s := r + 1) (s' := r + 1) (by omega) (by omega) (by omega),
      potential_za f (by simp)]
    have : ((X.val - 1 : ℕ) : ℤ) + 1 = X.val := by omega
    simp only [this]
    push_cast
    exact key' _ _ _
  rw [sum_pull_eq_zero, add_zero,
    potential_h f (s := (8 * r + j + 3) / 8) (s' := (8 * r + j + 4) / 8) (by omega) rfl rfl,
    potential_h f (s := (8 * r + j + 1 + 3) / 8) (s' := (8 * r + j + 1 + 4) / 8) (by omega)
      rfl rfl]
  · congr 1
    · by_cases h : j = 4
      · rw [show X.val = 0 by omega, Nat.cast_zero, ha, ha]
      · rw [show (8 * r + j + 3) / 8 = (8 * r + j + 1 + 3) / 8 by omega]
    · by_cases h : j = 3
      · rw [show X.val = m by omega, hb, hb]
      · rw [show (8 * r + j + 4) / 8 = (8 * r + j + 1 + 4) / 8 by omega]
  · intro t ht
    rw [mem_ops] at ht
    cases t with
    | za r' i Y' =>
      simp only [HasOp, HasCNOT] at ht
      have := i.isLt
      omega
    | _ => exact ht
  · intro h
    exact hme (mem_ops.1 h)

/-- The pull-back rule on the data qubits `v i Y`. -/
theorem potential_step_v (f : ℤ × ℤ × ℤ → F2)
    (hn : n < 8 * T + 8) (i Y : Fin m) :
    potential f n (.v i Y : Qubit m T) = potential f (n + 1) (.v i Y : Qubit m T) +
      ∑ op ∈ (circuit m T).ops n, op.pull (fun q => potential f (measStep q) q)
        (potential f (n + 1)) (.v i Y) := by
  have key : ∀ x y z : F2, x + y = x + z + (y + z) := by decide
  have key' : ∀ x y z : F2, x + y = z + y + (x + z) := by decide
  obtain ⟨r, j, hj, rfl⟩ : ∃ r j, j < 8 ∧ n = 8 * r + j :=
    ⟨n / 8, n % 8, Nat.mod_lt _ (by norm_num), by omega⟩
  have hr : r < T + 1 := by omega
  by_cases hme : 8 * r + j = 8 * T + 7
  · rw [sum_pull_meas (mem_ops.2 (show HasOp _ (.meas (.v i Y))
        from hme)), potential_data_last (n := 8 * r + j + 1) f (by omega)
      (by simp), zero_add, hme]
    rfl
  by_cases h2 : j = 2
  · subst h2
    have hop : HasOp (8 * r + 2) (.cnot (.v i Y) (.za ⟨r, hr⟩ i ⟨Y + 1, by omega⟩)
        : TimedOp (Qubit m T)) :=
      Or.inl ⟨rfl, rfl, rfl⟩
    rw [sum_pull_cnot (mem_ops.2 hop),
      potential_v f (s := r) (s' := r) (by omega) (by omega) (by omega),
      potential_v f (s := r) (s' := r + 1) (by omega) (by omega) (by omega),
      potential_za f (by simp)]
    push_cast
    exact key _ _ _
  by_cases h5 : j = 5
  · subst h5
    have hop : HasOp (8 * r + 5) (.cnot (.v i Y) (.za ⟨r, hr⟩ i ⟨Y, by omega⟩)
        : TimedOp (Qubit m T)) :=
      Or.inr ⟨rfl, rfl, rfl⟩
    rw [sum_pull_cnot (mem_ops.2 hop),
      potential_v f (s := r) (s' := r + 1) (by omega) (by omega) (by omega),
      potential_v f (s := r + 1) (s' := r + 1) (by omega) (by omega) (by omega),
      potential_za f (by simp)]
    push_cast
    exact key' _ _ _
  rw [sum_pull_eq_zero, add_zero,
    potential_v f (s := (8 * r + j + 2) / 8) (s' := (8 * r + j + 5) / 8) (by omega) rfl rfl,
    potential_v f (s := (8 * r + j + 1 + 2) / 8) (s' := (8 * r + j + 1 + 5) / 8) (by omega)
      rfl rfl,
    show (8 * r + j + 2) / 8 = (8 * r + j + 1 + 2) / 8 by omega,
    show (8 * r + j + 5) / 8 = (8 * r + j + 1 + 5) / 8 by omega]
  · intro t ht
    rw [mem_ops] at ht
    cases t with
    | za r' i Y' =>
      simp only [HasOp, HasCNOT] at ht
      omega
    | _ => exact ht
  · intro h
    exact hme (mem_ops.1 h)

/-- The pull-back rule on the ancillas of the `Z`-checks. -/
theorem potential_step_za (f : ℤ × ℤ × ℤ → F2)
    (hn : n < 8 * T + 8) (r' : Fin (T + 1)) (i : Fin m) (Y : Fin (m + 1)) :
    potential f n (.za r' i Y : Qubit m T) = potential f (n + 1) (.za r' i Y : Qubit m T) +
      ∑ op ∈ (circuit m T).ops n, op.pull (fun q => potential f (measStep q) q)
        (potential f (n + 1)) (.za r' i Y) := by
  obtain ⟨r, j, hj, rfl⟩ : ∃ r j, j < 8 ∧ n = 8 * r + j :=
    ⟨n / 8, n % 8, Nat.mod_lt _ (by norm_num), by omega⟩
  by_cases hme : 8 * r + j = 8 * r' + 7
  · have h0 : potential f (8 * r + j + 1) (.za r' i Y : Qubit m T) = 0 := by
      simp only [potential, link]
      rw [ite_eq_right (by omega)]
      rfl
    rw [sum_pull_meas (mem_ops.2 (show HasOp _ (.meas (.za r' i Y)) from hme)), h0, zero_add, hme]
    rfl
  rw [sum_pull_eq_zero, add_zero]
  · by_cases hle : 8 * r + j ≤ 8 * r' + 7
    · rw [potential_za f hle, potential_za f (by omega)]
    · simp only [potential, link]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · intro t ht
    rw [mem_ops] at ht
    cases t <;> exact ht
  · intro h
    exact hme (mem_ops.1 h)

/-- The pull-back rule on the ancillas of the `X`-checks. -/
theorem potential_step_xa {f : ℤ × ℤ × ℤ → F2} {a b : F2} (ha : ∀ t Y, f (t, 0, Y) = a)
    (hb : ∀ t Y, f (t, (m : ℤ) + 1, Y) = b)
    (hn : n < 8 * T + 8) (r' : Fin (T + 1)) (X : Fin (m + 1)) (Y : Fin m) :
    potential f n (.xa r' X Y : Qubit m T) = potential f (n + 1) (.xa r' X Y : Qubit m T) +
      ∑ op ∈ (circuit m T).ops n, op.pull (fun q => potential f (measStep q) q)
        (potential f (n + 1)) (.xa r' X Y) := by
  obtain ⟨r, j, hj, rfl⟩ : ∃ r j, j < 8 ∧ n = 8 * r + j :=
    ⟨n / 8, n % 8, Nat.mod_lt _ (by norm_num), by omega⟩
  have hX := X.isLt
  have hY := Y.isLt
  by_cases hrr : r = r'
  swap
  · rw [sum_pull_eq_zero, potential_xa_eq_zero, potential_xa_eq_zero, add_zero]
    any_goals omega
    · intro t ht
      rw [mem_ops] at ht
      cases t with
      | h X' Y' | v i Y' => simp only [HasOp, HasCNOT] at ht; omega
      | _ => exact ht
    · intro ht
      rw [mem_ops] at ht
      simp only [HasOp, IsMeasured] at ht
      omega
  subst hrr
  have key'' : ∀ x y z : F2, x + y = y + z + (x + z) := by decide
  by_cases h2 : j = 2
  · subst h2
    have hop : HasOp (8 * r' + 2) (.cnot (.xa r' X Y) (.h X ⟨Y, by omega⟩) : TimedOp (Qubit m T)) :=
      Or.inl ⟨rfl, rfl, rfl⟩
    rw [sum_pull_cnot (mem_ops.2 hop),
      potential_xa_eq_zero, potential_xa_three,
      potential_h f (s := r') (s' := r') (by omega) (by omega) (by omega)]
    any_goals omega
    exact (CharTwo.add_self_eq_zero _).symm
  by_cases h3 : j = 3
  · subst h3
    rw [potential_xa_three, potential_xa_four]
    by_cases hX0 : X.val = 0
    · rw [sum_pull_eq_zero, add_zero, hX0, Nat.cast_zero, ha, ha, add_comm]
      · intro t ht
        rw [mem_ops] at ht
        cases t with
        | h X' Y' | v i Y' => simp only [HasOp, HasCNOT] at ht; omega
        | _ => exact ht
      · intro ht
        rw [mem_ops] at ht
        simp only [HasOp, IsMeasured] at ht
        omega
    · have hop : HasOp (8 * r' + 3) (.cnot (.xa r' X Y) (.v ⟨X - 1, by omega⟩ Y)
          : TimedOp (Qubit m T)) :=
        Or.inl ⟨rfl, by simp only; omega, rfl⟩
      rw [sum_pull_cnot (mem_ops.2 hop),
        potential_v f (s := r') (s' := r' + 1) (by omega) (by omega) (by omega)]
      have : ((X.val - 1 : ℕ) : ℤ) + 1 = X.val := by omega
      simp only [this]
      push_cast
      exact key'' _ _ _
  by_cases h4 : j = 4
  · subst h4
    rw [potential_xa_four, potential_xa_five]
    by_cases hXm : X.val = m
    · rw [sum_pull_eq_zero, add_zero, hXm, hb, hb, add_comm]
      · intro t ht
        rw [mem_ops] at ht
        cases t with
        | h X' Y' | v i Y' => simp only [HasOp, HasCNOT] at ht; omega
        | _ => exact ht
      · intro ht
        rw [mem_ops] at ht
        simp only [HasOp, IsMeasured] at ht
        omega
    · have hop : HasOp (8 * r' + 4) (.cnot (.xa r' X Y) (.v ⟨X, by omega⟩ Y)
          : TimedOp (Qubit m T)) :=
        Or.inr ⟨rfl, rfl, rfl⟩
      rw [sum_pull_cnot (mem_ops.2 hop),
        potential_v f (s := r') (s' := r' + 1) (by omega) (by omega) (by omega)]
      push_cast
      exact key'' _ _ _
  by_cases h5 : j = 5
  · subst h5
    have hop : HasOp (8 * r' + 5) (.cnot (.xa r' X Y) (.h X ⟨Y + 1, by omega⟩)
        : TimedOp (Qubit m T)) :=
      Or.inr ⟨rfl, rfl, rfl⟩
    rw [sum_pull_cnot (mem_ops.2 hop),
      potential_xa_eq_zero (n := 8 * r' + 5 + 1), potential_xa_five,
      potential_h f (s := r' + 1) (s' := r' + 1) (by omega) (by omega) (by omega), zero_add]
    any_goals omega
    push_cast
    rfl
  rw [potential_xa_eq_zero, potential_xa_eq_zero, zero_add]
  any_goals omega
  by_cases hme : j = 7
  · subst hme
    rw [sum_pull_meas (mem_ops.2 (show HasOp _ (.meas (.xa r' X Y))
        from rfl)), potential_xa_eq_zero] <;> simp only [measStep] <;> omega
  · rw [sum_pull_eq_zero]
    · intro t ht
      rw [mem_ops] at ht
      cases t with
      | h X' Y' | v i Y' => simp only [HasOp, HasCNOT] at ht; omega
      | _ => exact ht
    · intro ht
      rw [mem_ops] at ht
      simp only [HasOp, IsMeasured] at ht
      omega

/-- **The region of every parity at once.** Let `f` be a function on the vertices that is constant
    on
each boundary. Then `potential f` is the detecting region of the parity whose value on a qubit is
`potential f` just before the measurement of the qubit. -/
theorem isRegion_potential {f : ℤ × ℤ × ℤ → F2} {a b : F2} (ha : ∀ t Y, f (t, 0, Y) = a)
    (hb : ∀ t Y, f (t, (m : ℤ) + 1, Y) = b) :
    (circuit m T).IsRegion (fun q => potential f (measStep q) q) (potential f) where
  last := by
    funext q
    cases q with
    | za r i Y =>
      have := r.isLt
      change (if 8 * T + 8 ≤ 8 * r.val + 7 then _ else _ : Option _).elim 0 _ = 0
      rw [ite_eq_right (by omega)]
      rfl
    | _ => exact potential_data_last f (Nat.lt_succ_self _) (by simp)
  had n hn q hq := by
    rw [mem_ops] at hq
    cases q with
    | xa r X Y =>
      simp only [HasOp] at hq
      simp only [potential, link]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl
    | _ => exact hq.elim
  step n hn q := by
    cases q with
    | h X Y => exact potential_step_h ha hb hn X Y
    | v i Y => exact potential_step_v f hn i Y
    | za r i Y => exact potential_step_za f hn r i Y
    | xa r X Y => exact potential_step_xa ha hb hn r X Y

/-! ### Detectors and observable -/

/-- The position of a detector. -/
def detPos (d : Det m T) : ℤ × ℤ × ℤ := ((d.1 : ℕ), (d.2.1 : ℕ) + 1, (d.2.2 : ℕ))

theorem detPos_injective : Function.Injective (detPos : Det m T → ℤ × ℤ × ℤ) := by
  rintro ⟨t, i, Y⟩ ⟨t', i', Y'⟩ h
  simp only [detPos, Prod.mk.injEq] at h
  simp only [Prod.mk.injEq, Fin.ext_iff]
  omega

theorem endSum_ite (S : Set (ℤ × ℤ × ℤ)) [DecidablePred (· ∈ S)] :
    endSum (fun v => if v ∈ S then 1 else 0) = Sym2.incidence S := by
  funext e
  induction e with
  | _ u v =>
    rw [Sym2.incidence_mk, endSum_mk]
    congr

open Classical in
theorem detParity_eq (d : Det m T) (q : Qubit m T) :
    detParity d q = potential (fun v => if v ∈ ({detPos d} : Set _) then 1 else 0)
      (measStep q) q := by
  obtain ⟨t, i, Y⟩ := d
  have h2 : ∀ {p p' r : Prop} [Decidable p] [Decidable p'] [Decidable r], ¬ (p ∧ p') →
      (r ↔ p ∨ p') → (if r then (1 : F2) else 0) = (if p then 1 else 0) + if p' then 1 else 0 := by
    intro p p' r _ _ _ h h'
    by_cases hp : p <;> by_cases hp' : p' <;> simp_all
  cases q with
  | h X Y' =>
    rw [measStep, potential_h _ (s := T + 1) (s' := T + 1) le_rfl (by omega) (by omega)]
    refine h2 ?_ ?_ <;>
      simp only [detPos, Set.mem_singleton_iff, Prod.mk.injEq, Fin.ext_iff] <;> omega
  | v i' Y' =>
    rw [measStep, potential_v _ (s := T + 1) (s' := T + 1) le_rfl (by omega) (by omega)]
    refine h2 ?_ ?_ <;>
      simp only [detPos, Set.mem_singleton_iff, Prod.mk.injEq, Fin.ext_iff] <;> omega
  | za r i' Y' =>
    rw [measStep, potential_za _ le_rfl]
    refine h2 ?_ ?_ <;>
      simp only [detPos, Set.mem_singleton_iff, Prod.mk.injEq, Fin.ext_iff] <;> omega
  | xa r X Y' =>
    simp only [measStep]
    rw [potential_xa_eq_zero _ (by omega) (by omega) (by omega)]
    rfl

/-- The boundary on which the observable is read. -/
def boundaryA : Set (ℤ × ℤ × ℤ) := {v | v.2.1 = 0}

/-- The other boundary. -/
def boundaryB (m : ℕ) : Set (ℤ × ℤ × ℤ) := {v | v.2.1 = m + 1}

open Classical in
theorem obsParity_eq (q : Qubit m T) :
    obsParity q = potential (fun v => if v ∈ boundaryA then 1 else 0) (measStep q) q := by
  cases q with
  | h X Y =>
    rw [measStep, potential_h _ (s := T + 1) (s' := T + 1) le_rfl (by omega) (by omega)]
    have : ¬ ((X.val : ℤ) + 1 = 0) := by omega
    simp [boundaryA, obsParity, this]
  | v i Y =>
    rw [measStep, potential_v _ (s := T + 1) (s' := T + 1) le_rfl (by omega) (by omega)]
    have : ¬ ((i.val : ℤ) + 1 = 0) := by omega
    simp [boundaryA, obsParity, this]
  | za r i Y =>
    rw [measStep, potential_za _ le_rfl]
    have : ¬ ((i.val : ℤ) + 1 = 0) := by omega
    simp [boundaryA, obsParity, this]
  | xa r X Y =>
    simp only [measStep]
    rw [potential_xa_eq_zero _ (by omega) (by omega) (by omega)]
    rfl

open Classical in
theorem isRegion_detParity (d : Det m T) : (circuit m T).IsRegion (detParity d)
    (potential fun v => if v ∈ ({detPos d} : Set _) then 1 else 0) := by
  rw [funext (detParity_eq d)]
  have := d.2.1.isLt
  refine isRegion_potential (a := 0) (b := 0) (fun t Y => ?_) fun t Y => ?_ <;>
    refine ite_eq_right ?_ <;> simp only [detPos, Set.mem_singleton_iff, Prod.mk.injEq] <;> omega

open Classical in
theorem isRegion_obsParity : (circuit m T).IsRegion obsParity
    (potential fun v => if v ∈ boundaryA then 1 else 0) := by
  rw [funext obsParity_eq]
  refine isRegion_potential (a := 1) (b := 0) (fun t Y => ?_) fun t Y => ?_
  · simp [boundaryA]
  · refine ite_eq_right ?_
    simp only [boundaryA, Set.mem_ofPred_eq]
    omega

/-- **The detectors and the observable** of the memory experiment. -/
noncomputable def detectors (m T : ℕ) : DetectorData (circuit m T).flat (Det m T) (Fin 1) where
  det := fun d => FlatCircuit.parityMask (detParity d) (circuit m T).flat
  obs := fun _ => FlatCircuit.parityMask obsParity (circuit m T).flat

/-- **The detector error model** of the memory experiment. -/
noncomputable abbrev problem (m T : ℕ) : DistProblem (Det m T) (Fin 1) (circuit m T).Mech :=
  dem (circuit m T).flat (detectors m T) (circuit m T).faultModel

/-- The ends of the links lie in the box `[0, T + 1] × [0, m + 1] × [0, m]`. -/
theorem mem_box_of_link {q : Qubit m T} {e : Sym2 (ℤ × ℤ × ℤ)} (he : link n q = some e)
    {x : ℤ × ℤ × ℤ} (hx : x ∈ e) :
    (0 ≤ x.1 ∧ x.1 ≤ T + 1) ∧ (0 ≤ x.2.1 ∧ x.2.1 ≤ m + 1) ∧ 0 ≤ x.2.2 ∧ x.2.2 ≤ m := by
  cases q with
  | h X Y =>
    simp only [link, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨hn, rfl⟩ := he
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp only <;> omega
  | v i Y =>
    simp only [link, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨hn, rfl⟩ := he
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp only <;> omega
  | za r i Y =>
    simp only [link, Option.ite_none_right_eq_some, Option.some.injEq] at he
    obtain ⟨hn, rfl⟩ := he
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp only <;> omega
  | xa r X Y =>
    simp only [link] at he
    split_ifs at he <;> simp only [Option.some.injEq] at he <;> subst he <;>
      rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp only <;> omega

/-- A point of the box off the two boundaries is the position of a detector. -/
theorem exists_detPos {x : ℤ × ℤ × ℤ} (ht : 0 ≤ x.1 ∧ x.1 ≤ T + 1)
    (hX : 0 ≤ x.2.1 ∧ x.2.1 ≤ m + 1) (hY : 0 ≤ x.2.2 ∧ x.2.2 ≤ m) (hA : x ∉ boundaryA)
    (hB : x ∉ boundaryB m) : ∃ d : Det m T, detPos d = x := by
  obtain ⟨t, X, Y⟩ := x
  simp only [boundaryA, boundaryB, Set.mem_ofPred_eq] at *
  refine ⟨⟨⟨t.toNat, by omega⟩, ⟨(X - 1).toNat, by omega⟩, ⟨Y.toNat, by omega⟩⟩, ?_⟩
  simp only [detPos, Prod.mk.injEq]
  omega

/-- **The matching graph of the circuit**: every fault flips the detectors at the ends of one link,
and it flips the observable iff exactly one end of the link lies on the boundary `X = 0`. -/
noncomputable def matchingGraph (m T : ℕ) : MatchingGraph (problem m T) (ℤ × ℤ × ℤ) where
  pos := detPos
  A := boundaryA
  B := boundaryB m
  lab μ := ((circuit m T).wire μ).bind fun w => link w.1 w.2
  H_eq d μ := by
    refine ((isRegion_detParity d).parityMask_dotProduct_flipVec μ).trans ?_
    cases (circuit m T).wire μ with
    | none => rfl
    | some w => simp only [Option.elim_some, Option.bind_some, potential, endSum_ite]
  L_eq o μ := by
    refine (isRegion_obsParity.parityMask_dotProduct_flipVec μ).trans ?_
    cases (circuit m T).wire μ with
    | none => rfl
    | some w => simp only [Option.elim_some, Option.bind_some, potential, endSum_ite]
  interior μ e he x hx hA hB := by
    obtain ⟨w, -, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨ht, hX, hY⟩ := mem_box_of_link he hx
    exact exists_detPos ht hX hY hA hB
  pos_notMem d := by
    have := d.2.1.isLt
    simp only [detPos, boundaryA, boundaryB, Set.mem_union, Set.mem_ofPred_eq]
    omega

end FowlerCircuit
