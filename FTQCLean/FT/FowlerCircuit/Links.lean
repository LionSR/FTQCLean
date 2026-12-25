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

The memory experiment in the basis `b` (`FT/FowlerCircuit/Circuit.lean`) tests the logical operator
of type `b` with the checks of type `b`. The detectors are the parities of consecutive outcomes of
such a check. In the last time layer the outcome of the check is replaced by the parity of the final
outcomes of its data qubits. The observable is the parity of the final outcomes of the data qubits
of a logical operator.

**One proof for both bases.** The transposition of the patch exchanges the `X`-checks with the
`Z`-checks. It maps the circuit to a circuit of the same form, in which the data qubits W, N, S, E
interact in this order in place of N, W, E, S. Every qubit therefore has a *role*: in the basis `Z`
a qubit has its own role, and in the basis `X` it has the role of the transposed qubit. All
statements about regions, links and rates are made for roles. The step of the interaction with W is
the only parameter, `lag b`, which is `3` in the basis `Z` and `2` in the basis `X`.

The vertices of the matching graph are the points `(t, X, Y)` of `ℤ³`; the detector `(t, i, Y)` sits
at `(t, i + 1, Y)`, and the points with `X = 0` and `X = m + 1` are the two boundaries. An error on
the wire `(n, q)` (the qubit with the role `q` at the start of step `n`) flips the detectors at the
ends of `link b n q`. This is Fowler's statement that every error of the circuit is a line of the
matching graph (`1206.0800v2`, Figs. 2 and 3), here with the exact list of lines.

The regions of all parities are computed at once: a function `f` on the vertices that is constant on
each of the two boundaries gives the region `f u + f v` for the wire with the link `s(u, v)`
(`isRegion_potential`).

## Main definitions

* `Qubit.role b`: the role of a qubit; `Interacts b`: the `CNOT` gates between roles.
* `frame b`: the frames of the regions.
* `detParity`, `obsParity`: the detectors and the observable as sets of measured qubits.
* `link`: the line of a wire.
* `detectors`: the detector data; `matchingGraph`: the matching graph.
-/

open Finset Matrix TimedCircuit

namespace FowlerCircuit

variable {m T n : ℕ} {b : CheckBasis}

/-! ### Roles -/

/-- The transposition of the patch. It exchanges the `X`-checks with the `Z`-checks. -/
def Qubit.transpose : Qubit m T → Qubit m T
  | .h X Y => .h Y X
  | .v i Y => .v Y i
  | .xa r X Y => .za r Y X
  | .za r i Y => .xa r Y i

@[simp] theorem Qubit.transpose_transpose (q : Qubit m T) : q.transpose.transpose = q := by
  cases q <;> rfl

/-- **The role of a qubit** in the memory experiment in the basis `b`: the ancillas with the role
`za` measure the checks of type `b`. -/
def Qubit.role : CheckBasis → Qubit m T → Qubit m T
  | .Z, q => q
  | .X, q => q.transpose

@[simp] theorem Qubit.role_role (b : CheckBasis) (q : Qubit m T) : (q.role b).role b = q := by
  cases b
  · exact q.transpose_transpose
  · rfl

/-- The step of a round in which the ancillas interact with the data qubit W, for the patch as seen
by the roles. -/
def lag : CheckBasis → ℕ
  | .Z => 3
  | .X => 2

theorem lag_mem (b : CheckBasis) : 2 ≤ lag b ∧ lag b ≤ 3 := by cases b <;> simp [lag]

/-- The `CNOT` gates between roles, from the control `c` to the target `t`, in step `n`. -/
def Interacts (b : CheckBasis) (n : ℕ) : Qubit m T → Qubit m T → Prop
  | .xa r X Y, .h X' Y' =>
      (n = 8 * r + (5 - lag b) ∧ X'.val = X ∧ Y'.val = Y) ∨
        (n = 8 * r + (2 + lag b) ∧ X'.val = X ∧ Y'.val = Y + 1)
  | .xa r X Y, .v i Y' =>
      (n = 8 * r + lag b ∧ i.val + 1 = X ∧ Y'.val = Y) ∨
        (n = 8 * r + (7 - lag b) ∧ i.val = X ∧ Y'.val = Y)
  | .v i Y, .za r i' Y' =>
      (n = 8 * r + (5 - lag b) ∧ i.val = i' ∧ Y.val + 1 = Y') ∨
        (n = 8 * r + (2 + lag b) ∧ i.val = i' ∧ Y.val = Y')
  | .h X Y, .za r i Y' =>
      (n = 8 * r + lag b ∧ X.val = i ∧ Y.val = Y') ∨
        (n = 8 * r + (7 - lag b) ∧ X.val = i + 1 ∧ Y.val = Y')
  | _, _ => False

theorem interacts_Z {c t : Qubit m T} : Interacts .Z n (c.role .Z) (t.role .Z) ↔ HasCNOT n c t := by
  cases c <;> cases t <;> rfl

/-- In the basis `X` the control and the target exchange their roles. -/
theorem interacts_X {c t : Qubit m T} : Interacts .X n (t.role .X) (c.role .X) ↔ HasCNOT n c t := by
  cases c <;> cases t <;>
    simp only [Qubit.role, Qubit.transpose, Interacts, HasCNOT, lag] <;> omega

/-! ### Links -/

/-- **The link of a wire**: the ends of the line of the matching graph on which an error on the
qubit with the role `q` at the start of step `n` acts. -/
def link (b : CheckBasis) (n : ℕ) : Qubit m T → Option (Sym2 (ℤ × ℤ × ℤ))
  | .h X Y => if n ≤ 8 * T + 7 then
      some s((((n + lag b) / 8 : ℕ), (X : ℕ), (Y : ℕ)),
        (((n + (7 - lag b)) / 8 : ℕ), (X : ℕ) + 1, (Y : ℕ)))
      else none
  | .v i Y => if n ≤ 8 * T + 7 then
      some s((((n + (5 - lag b)) / 8 : ℕ), (i : ℕ) + 1, (Y : ℕ)),
        (((n + (2 + lag b)) / 8 : ℕ), (i : ℕ) + 1, (Y : ℕ) + 1))
      else none
  | .za r i Y => if n ≤ 8 * r + 7 then
      some s(((r : ℕ), (i : ℕ) + 1, (Y : ℕ)), ((r : ℕ) + 1, (i : ℕ) + 1, (Y : ℕ)))
      else none
  | .xa r X Y =>
      if n = 8 * r + 3 then match b with
        | .Z => some s(((r : ℕ), (X : ℕ), (Y : ℕ)), ((r : ℕ), (X : ℕ) + 1, (Y : ℕ)))
        | .X => some s(((r : ℕ), (X : ℕ), (Y : ℕ)), ((r : ℕ), (X : ℕ), (Y : ℕ) + 1))
      else if n = 8 * r + 4 then match b with
        | .Z => some s(((r : ℕ), (X : ℕ) + 1, (Y : ℕ)), ((r : ℕ) + 1, (X : ℕ), (Y : ℕ) + 1))
        | .X => some s(((r : ℕ), (X : ℕ), (Y : ℕ) + 1), ((r : ℕ) + 1, (X : ℕ) + 1, (Y : ℕ)))
      else if n = 8 * r + 5 then match b with
        | .Z => some s(((r : ℕ) + 1, (X : ℕ), (Y : ℕ) + 1),
            ((r : ℕ) + 1, (X : ℕ) + 1, (Y : ℕ) + 1))
        | .X => some s(((r : ℕ) + 1, (X : ℕ) + 1, (Y : ℕ)),
            ((r : ℕ) + 1, (X : ℕ) + 1, (Y : ℕ) + 1))
      else none

/-- The sum of a function over the two ends of a link. -/
def endSum (f : ℤ × ℤ × ℤ → F2) (e : Sym2 (ℤ × ℤ × ℤ)) : F2 :=
  Sym2.lift ⟨fun u v => f u + f v, fun _ _ => add_comm _ _⟩ e

@[simp] theorem endSum_mk (f : ℤ × ℤ × ℤ → F2) (u v : ℤ × ℤ × ℤ) :
    endSum f s(u, v) = f u + f v := rfl

/-- The region of the wires for a function on the vertices. -/
def potential (b : CheckBasis) (f : ℤ × ℤ × ℤ → F2) (n : ℕ) (q : Qubit m T) : F2 :=
  (link b n q).elim 0 (endSum f)

section Potential

variable (f : ℤ × ℤ × ℤ → F2)

theorem potential_h {s s' : ℕ} (hn : n ≤ 8 * T + 7) (hs : (n + lag b) / 8 = s)
    (hs' : (n + (7 - lag b)) / 8 = s') (X Y : Fin (m + 1)) :
    potential b f n (.h X Y : Qubit m T) =
      f (s, (X : ℕ), (Y : ℕ)) + f (s', (X : ℕ) + 1, (Y : ℕ)) := by
  simp [potential, link, hn, hs, hs']

theorem potential_v {s s' : ℕ} (hn : n ≤ 8 * T + 7) (hs : (n + (5 - lag b)) / 8 = s)
    (hs' : (n + (2 + lag b)) / 8 = s') (i Y : Fin m) :
    potential b f n (.v i Y : Qubit m T) =
      f (s, (i : ℕ) + 1, (Y : ℕ)) + f (s', (i : ℕ) + 1, (Y : ℕ) + 1) := by
  simp [potential, link, hn, hs, hs']

theorem potential_za {r : Fin (T + 1)} (hn : n ≤ 8 * r + 7) (i : Fin m) (Y : Fin (m + 1)) :
    potential b f n (.za r i Y) =
      f ((r : ℕ), (i : ℕ) + 1, (Y : ℕ)) + f ((r : ℕ) + 1, (i : ℕ) + 1, (Y : ℕ)) := by
  simp [potential, link, hn]

theorem potential_za_eq_zero {r : Fin (T + 1)} (hn : 8 * r + 7 < n) (i : Fin m)
    (Y : Fin (m + 1)) : potential b f n (.za r i Y) = 0 := by
  simp [potential, link, Nat.not_le.2 hn]

theorem potential_xa_eq_zero {r : Fin (T + 1)} (h3 : n ≠ 8 * r + 3)
    (h4 : n ≠ 8 * r + 4) (h5 : n ≠ 8 * r + 5) (X : Fin (m + 1)) (Y : Fin m) :
    potential b f n (.xa r X Y) = 0 := by
  simp [potential, link, h3, h4, h5]

theorem potential_data_last {q : Qubit m T} (h : 8 * T + 7 < n) : potential b f n q = 0 := by
  cases q with
  | za r i Y => exact potential_za_eq_zero f (by omega) i Y
  | xa r X Y => exact potential_xa_eq_zero f (by omega) (by omega) (by omega) X Y
  | _ => simp [potential, link, Nat.not_le.2 h]

/-- The regions of an ancilla with the role `xa` during its interactions. -/
theorem potential_xa (r : Fin (T + 1)) (X : Fin (m + 1)) (Y : Fin m) :
    potential b f (8 * r + 3) (.xa r X Y) = (match b with
      | .Z => f ((r : ℕ), (X : ℕ), (Y : ℕ)) + f ((r : ℕ), (X : ℕ) + 1, (Y : ℕ))
      | .X => f ((r : ℕ), (X : ℕ), (Y : ℕ)) + f ((r : ℕ), (X : ℕ), (Y : ℕ) + 1)) ∧
    potential b f (8 * r + 4) (.xa r X Y) = (match b with
      | .Z => f ((r : ℕ), (X : ℕ) + 1, (Y : ℕ)) + f ((r : ℕ) + 1, (X : ℕ), (Y : ℕ) + 1)
      | .X => f ((r : ℕ), (X : ℕ), (Y : ℕ) + 1) + f ((r : ℕ) + 1, (X : ℕ) + 1, (Y : ℕ))) ∧
    potential b f (8 * r + 5) (.xa r X Y) = (match b with
      | .Z => f ((r : ℕ) + 1, (X : ℕ), (Y : ℕ) + 1) + f ((r : ℕ) + 1, (X : ℕ) + 1, (Y : ℕ) + 1)
      | .X => f ((r : ℕ) + 1, (X : ℕ) + 1, (Y : ℕ)) +
          f ((r : ℕ) + 1, (X : ℕ) + 1, (Y : ℕ) + 1)) := by
  cases b <;> simp [potential, link]

end Potential

/-! ### The pull-back rule for roles -/

/-- The step in which a qubit is measured. -/
def measStep : Qubit m T → ℕ
  | .h _ _ | .v _ _ => 8 * T + 7
  | .xa r _ _ | .za r _ _ => 8 * r + 7

theorem measStep_role (b : CheckBasis) (q : Qubit m T) : measStep (q.role b) = measStep q := by
  cases b <;> cases q <;> rfl

section Pull

variable {f : ℤ × ℤ × ℤ → F2}

theorem potential_succ_measStep (q : Qubit m T) : potential b f (measStep q + 1) q = 0 := by
  cases q with
  | za r i Y => exact potential_za_eq_zero f (by simp only [measStep]; omega) i Y
  | xa r X Y =>
    refine potential_xa_eq_zero f ?_ ?_ ?_ X Y <;> simp only [measStep] <;> omega
  | _ => exact potential_data_last f (by simp only [measStep]; omega)

/-- **The control of a `CNOT` gate picks up the region of the target**, and the region of the target
does not change. -/
theorem potential_interacts (hn : n < 8 * T + 8) {c t : Qubit m T} (h : Interacts b n c t) :
    potential b f n c = potential b f (n + 1) c + potential b f (n + 1) t ∧
      potential b f n t = potential b f (n + 1) t := by
  have key : ∀ x y z : F2, x + y = x + z + (y + z) := by decide
  have key' : ∀ x y z : F2, x + y = z + y + (x + z) := by decide
  have key'' : ∀ x y z : F2, x + y = y + z + (x + z) := by decide
  have hl := lag_mem b
  cases c with
  | za r i Y => exact h.elim
  | h X Y =>
    cases t with
    | za r i Y' =>
      have hr := r.isLt
      rcases h with ⟨rfl, hX, hY⟩ | ⟨rfl, hX, hY⟩ <;>
        rw [potential_za f (by omega), potential_za f (by omega)] <;> refine ⟨?_, rfl⟩
      · rw [potential_h f (s := r) (s' := r) (by omega) (by omega) (by omega),
          potential_h f (s := r) (s' := r + 1) (by omega) (by omega) (by omega), hX, hY]
        push_cast
        exact key _ _ _
      · rw [potential_h f (s := r) (s' := r + 1) (by omega) (by omega) (by omega),
          potential_h f (s := r + 1) (s' := r + 1) (by omega) (by omega) (by omega), hX, hY]
        push_cast
        exact key' _ _ _
    | _ => exact h.elim
  | v i Y =>
    cases t with
    | za r i' Y' =>
      have hr := r.isLt
      rcases h with ⟨rfl, hX, hY⟩ | ⟨rfl, hX, hY⟩ <;>
        rw [potential_za f (by omega), potential_za f (by omega)] <;> refine ⟨?_, rfl⟩
      · rw [potential_v f (s := r) (s' := r) (by omega) (by omega) (by omega),
          potential_v f (s := r) (s' := r + 1) (by omega) (by omega) (by omega), hX, ← hY]
        push_cast
        exact key _ _ _
      · rw [potential_v f (s := r) (s' := r + 1) (by omega) (by omega) (by omega),
          potential_v f (s := r + 1) (s' := r + 1) (by omega) (by omega) (by omega), hX, hY]
        push_cast
        exact key' _ _ _
    | _ => exact h.elim
  | xa r X Y =>
    have hr := r.isLt
    obtain ⟨h3, h4, h5⟩ := potential_xa (b := b) f r X Y
    have h2 : potential b f (8 * r + 2) (.xa r X Y) = 0 :=
      potential_xa_eq_zero f (by omega) (by omega) (by omega) X Y
    have h6 : potential b f (8 * r + 6) (.xa r X Y) = 0 :=
      potential_xa_eq_zero f (by omega) (by omega) (by omega) X Y
    have hh : ∀ {k s s' : ℕ}, k < 8 → (8 * r + k + lag b) / 8 = s →
        (8 * r + k + (7 - lag b)) / 8 = s' → ∀ X Y, potential b f (8 * r + k) (.h X Y : Qubit m T) =
          f (s, (X : ℕ), (Y : ℕ)) + f (s', (X : ℕ) + 1, (Y : ℕ)) :=
      fun hk hs hs' X Y => potential_h f (by omega) hs hs' X Y
    have hv : ∀ {k s s' : ℕ}, k < 8 → (8 * r + k + (5 - lag b)) / 8 = s →
        (8 * r + k + (2 + lag b)) / 8 = s' → ∀ i Y, potential b f (8 * r + k) (.v i Y : Qubit m T) =
          f (s, (i : ℕ) + 1, (Y : ℕ)) + f (s', (i : ℕ) + 1, (Y : ℕ) + 1) :=
      fun hk hs hs' X Y => potential_v f (by omega) hs hs' X Y
    cases b <;> simp only [lag, Nat.reduceSub, Nat.reduceAdd] at hh hv h3 h4 h5
    case Z =>
      cases t with
      | v i Y' =>
        have hv4 := hv (k := 4) (s := r) (s' := r + 1) (by omega) (by omega) (by omega) i Y'
        have hv3 := hv (k := 3) (s := r) (s' := r + 1) (by omega) (by omega) (by omega) i Y'
        have hv5 := hv (k := 5) (s := r) (s' := r + 1) (by omega) (by omega) (by omega) i Y'
        rcases h with ⟨rfl, hX, hY⟩ | ⟨rfl, hX, hY⟩ <;>
          simp only [lag, Nat.reduceSub, Nat.reduceAdd, Nat.add_assoc,
            h3, h4, h5, hv3, hv4, hv5, hY, ← hX] <;> push_cast
        · exact ⟨key'' _ _ _, trivial⟩
        · exact ⟨key'' _ _ _, trivial⟩
      | h X' Y' =>
        have hh2 := hh (k := 2) (s := r) (s' := r) (by omega) (by omega) (by omega) X' Y'
        have hh3 := hh (k := 3) (s := r) (s' := r) (by omega) (by omega) (by omega) X' Y'
        have hh5 := hh (k := 5) (s := r + 1) (s' := r + 1) (by omega) (by omega) (by omega) X' Y'
        have hh6 := hh (k := 6) (s := r + 1) (s' := r + 1) (by omega) (by omega) (by omega) X' Y'
        rcases h with ⟨rfl, hX, hY⟩ | ⟨rfl, hX, hY⟩ <;>
          simp only [lag, Nat.reduceSub, Nat.reduceAdd, Nat.add_assoc,
            h2, h3, h5, h6, hh2, hh3, hh5, hh6, hY, hX] <;> push_cast
        · exact ⟨(CharTwo.add_self_eq_zero _).symm, trivial⟩
        · exact ⟨(zero_add _).symm, trivial⟩
      | _ => exact h.elim
    case X =>
      cases t with
      | v i Y' =>
        have hv2 := hv (k := 2) (s := r) (s' := r) (by omega) (by omega) (by omega) i Y'
        have hv3 := hv (k := 3) (s := r) (s' := r) (by omega) (by omega) (by omega) i Y'
        have hv5 := hv (k := 5) (s := r + 1) (s' := r + 1) (by omega) (by omega) (by omega) i Y'
        have hv6 := hv (k := 6) (s := r + 1) (s' := r + 1) (by omega) (by omega) (by omega) i Y'
        rcases h with ⟨rfl, hX, hY⟩ | ⟨rfl, hX, hY⟩ <;>
          simp only [lag, Nat.reduceSub, Nat.reduceAdd, Nat.add_assoc,
            h2, h3, h5, h6, hv2, hv3, hv5, hv6, hY, ← hX] <;> push_cast
        · exact ⟨(CharTwo.add_self_eq_zero _).symm, trivial⟩
        · exact ⟨(zero_add _).symm, trivial⟩
      | h X' Y' =>
        have hh3 := hh (k := 3) (s := r) (s' := r + 1) (by omega) (by omega) (by omega) X' Y'
        have hh4 := hh (k := 4) (s := r) (s' := r + 1) (by omega) (by omega) (by omega) X' Y'
        have hh5 := hh (k := 5) (s := r) (s' := r + 1) (by omega) (by omega) (by omega) X' Y'
        rcases h with ⟨rfl, hX, hY⟩ | ⟨rfl, hX, hY⟩ <;>
          simp only [lag, Nat.reduceSub, Nat.reduceAdd, Nat.add_assoc,
            h3, h4, h5, hh3, hh4, hh5, hY, hX] <;> push_cast
        · exact ⟨key'' _ _ _, trivial⟩
        · exact ⟨key'' _ _ _, trivial⟩
      | _ => exact h.elim

/-- **Without a gate the region does not change**, except at a measurement. For the qubits at the
sides `X = 0` and `X = m` that lack a gate this uses that `f` is constant on the boundaries. -/
theorem potential_stay {a a' : F2} (ha : ∀ t Y, f (t, 0, Y) = a)
    (hb : ∀ t Y, f (t, (m : ℤ) + 1, Y) = a') (hn : n < 8 * T + 8) {q : Qubit m T}
    (hq : ∀ t, ¬ Interacts b n q t) (hme : n ≠ measStep q) :
    potential b f n q = potential b f (n + 1) q := by
  have hl := lag_mem b
  have hr : n / 8 < T + 1 := by omega
  cases q with
  | za r i Y =>
    simp only [measStep] at hme
    by_cases h : n ≤ 8 * r + 7
    · rw [potential_za f h, potential_za f (by omega)]
    · rw [potential_za_eq_zero f (by omega), potential_za_eq_zero f (by omega)]
  | h X Y =>
    simp only [measStep] at hme
    have hX := X.isLt
    rw [potential_h f (by omega) rfl rfl, potential_h f (by omega) rfl rfl]
    congr 1
    · by_cases h : n % 8 = 7 - lag b
      · have h0 : X.val = 0 := by
          by_contra h0
          exact hq (.za ⟨n / 8, hr⟩ ⟨X - 1, by omega⟩ Y)
            (Or.inr ⟨by simp only; omega, by simp only; omega, rfl⟩)
        rw [h0, Nat.cast_zero, ha, ha]
      · rw [show (n + lag b) / 8 = (n + 1 + lag b) / 8 by omega]
    · by_cases h : n % 8 = lag b
      · have h0 : X.val = m := by
          by_contra h0
          exact hq (.za ⟨n / 8, hr⟩ ⟨X, by omega⟩ Y) (Or.inl ⟨by simp only; omega, rfl, rfl⟩)
        rw [h0, hb, hb]
      · rw [show (n + (7 - lag b)) / 8 = (n + 1 + (7 - lag b)) / 8 by omega]
  | v i Y =>
    simp only [measStep] at hme
    have h1 : n % 8 ≠ 5 - lag b := fun h => hq (.za ⟨n / 8, hr⟩ i ⟨Y + 1, by omega⟩)
      (Or.inl ⟨by simp only; omega, rfl, rfl⟩)
    have h2 : n % 8 ≠ 2 + lag b := fun h => hq (.za ⟨n / 8, hr⟩ i ⟨Y, by omega⟩)
      (Or.inr ⟨by simp only; omega, rfl, rfl⟩)
    rw [potential_v f (by omega) rfl rfl, potential_v f (by omega) rfl rfl,
      show (n + (5 - lag b)) / 8 = (n + 1 + (5 - lag b)) / 8 by omega,
      show (n + (2 + lag b)) / 8 = (n + 1 + (2 + lag b)) / 8 by omega]
  | xa r X Y =>
    have hX := X.isLt
    have h1 : n ≠ 8 * r + (5 - lag b) := fun h => hq (.h X ⟨Y, by omega⟩) (Or.inl ⟨h, rfl, rfl⟩)
    have h2 : n ≠ 8 * r + (2 + lag b) :=
      fun h => hq (.h X ⟨Y + 1, by omega⟩) (Or.inr ⟨h, rfl, rfl⟩)
    have h3 : n = 8 * r + lag b → X.val = 0 := fun h => by
      by_contra h0
      exact hq (.v ⟨X - 1, by omega⟩ Y) (Or.inl ⟨h, by simp only; omega, rfl⟩)
    have h4 : n = 8 * r + (7 - lag b) → X.val = m := fun h => by
      by_contra h0
      exact hq (.v ⟨X, by omega⟩ Y) (Or.inr ⟨h, rfl, rfl⟩)
    obtain ⟨p3, p4, p5⟩ := potential_xa (b := b) f r X Y
    have p2 : potential b f (8 * r + 2) (.xa r X Y) = 0 :=
      potential_xa_eq_zero f (by omega) (by omega) (by omega) X Y
    have p6 : potential b f (8 * r + 6) (.xa r X Y) = 0 :=
      potential_xa_eq_zero f (by omega) (by omega) (by omega) X Y
    by_cases h : 8 * r + 2 ≤ n ∧ n ≤ 8 * r + 5
    · cases b <;> simp only [lag, Nat.reduceSub, Nat.reduceAdd] at h1 h2 h3 h4 p3 p4 p5
      case Z =>
        rcases (by omega : n = 8 * r + 3 ∨ n = 8 * r + 4) with rfl | rfl
        · rw [p3, add_assoc, p4, h3 rfl]
          simp only [Nat.cast_zero, ha, zero_add]
          exact add_comm _ _
        · rw [p4, add_assoc, p5, h4 rfl]
          simp only [hb]
          exact add_comm _ _
      case X =>
        rcases (by omega : n = 8 * r + 2 ∨ n = 8 * r + 5) with rfl | rfl
        · rw [p2, add_assoc, p3, h3 rfl]
          simp only [Nat.cast_zero, ha, CharTwo.add_self_eq_zero]
        · rw [p5, add_assoc, p6, h4 rfl]
          simp only [hb, CharTwo.add_self_eq_zero]
    · rw [potential_xa_eq_zero f (by omega) (by omega) (by omega),
        potential_xa_eq_zero f (by omega) (by omega) (by omega)]

end Pull

/-! ### Regions -/

/-- **The frames of the regions.** In the basis `X` the regions consist of `X` operators, except on
the ancillas of the `X`-checks outside their two Hadamard gates. -/
def frame (b : CheckBasis) (n : ℕ) (q : Qubit m T) : CheckBasis :=
  match b, q with
  | .Z, _ => .Z
  | .X, .xa r _ _ => if 8 * r.val + 2 ≤ n ∧ n ≤ 8 * r.val + 6 then .X else .Z
  | .X, _ => .X

/-- The basis in which a qubit is measured. -/
def measBasis (b : CheckBasis) : Qubit m T → CheckBasis
  | .h _ _ | .v _ _ => b
  | _ => .Z

theorem hasOp_meas {q : Qubit m T} :
    HasOp b n (.meas (measBasis b q) q) ↔ n = measStep q := by
  cases q <;> exact and_iff_right rfl

theorem HasOp.meas_eq {b' : CheckBasis} {q : Qubit m T} (h : HasOp b n (.meas b' q)) :
    b' = measBasis b q ∧ n = measStep q := by
  cases q <;> exact h

/-- Only Hadamard gates change the frame. -/
theorem frame_succ {q : Qubit m T} (h : ¬ HasOp b n (.had q)) :
    frame b n q = frame b (n + 1) q := by
  cases b
  · cases q with
    | xa r X Y =>
      simp only [HasOp, not_or] at h
      simp only [frame]
      split_ifs <;> first | rfl | (exfalso; omega)
    | _ => rfl
  · rfl

theorem HasCNOT.frame_eq {c t : Qubit m T} (h : HasCNOT n c t) :
    frame b (n + 1) c = b ∧ frame b (n + 1) t = b := by
  cases b
  · cases c <;> cases t <;> simp only [HasCNOT] at h <;> simp only [frame, and_self, and_true] <;>
      exact ite_eq_left (by omega)
  · exact ⟨rfl, rfl⟩

theorem potential_role_stay {f : ℤ × ℤ × ℤ → F2} {a a' : F2} (ha : ∀ t Y, f (t, 0, Y) = a)
    (hb : ∀ t Y, f (t, (m : ℤ) + 1, Y) = a') (hn : n < 8 * T + 8) {q : Qubit m T}
    (hcnot : ∀ c t, HasOp b n (.cnot c t) → q ∉ (TimedOp.cnot c t).support)
    (hme : ¬ HasOp b n (.meas (measBasis b q) q)) :
    potential b f n (q.role b) = potential b f (n + 1) (q.role b) := by
  refine potential_stay ha hb hn (fun t ht => ?_)
    (by rw [measStep_role]; exact mt hasOp_meas.2 hme)
  rw [← Qubit.role_role b t] at ht
  cases b
  · exact hcnot _ _ (interacts_X.1 ht) (by simp [TimedOp.support])
  · exact hcnot _ _ (interacts_Z.1 ht) (by simp [TimedOp.support])

/-- **The region of every parity at once.** Let `f` be a function on the vertices that is constant
on each boundary. Then `potential b f` is the detecting region of the parity whose value on a qubit
is `potential b f` just before the measurement of the qubit. -/
theorem isRegion_potential {f : ℤ × ℤ × ℤ → F2} {a a' : F2} (ha : ∀ t Y, f (t, 0, Y) = a)
    (hb : ∀ t Y, f (t, (m : ℤ) + 1, Y) = a') :
    (circuit b m T).IsRegion (frame b) (fun q => potential b f (measStep q) (q.role b))
      (fun n q => potential b f n (q.role b)) := by
  refine ⟨funext fun q => potential_data_last f (Nat.lt_succ_self _), fun n hn op hop => ?_,
    fun n hn q hq => ?_⟩
  swap
  · simp only [mem_ops] at hq
    exact ⟨frame_succ fun h => hq _ h (mem_singleton_self _),
      potential_role_stay ha hb hn (fun c t h => hq _ h) fun h => hq _ h (mem_singleton_self _)⟩
  rw [mem_ops] at hop
  have hφ : ∀ q ∈ op.support, (∀ q', op ≠ .had q') → frame b n q = frame b (n + 1) q :=
    fun q hq h => frame_succ fun h' => h q (hop.eq_of_mem_support h' hq (mem_singleton_self _))
  have hR : ∀ q ∈ op.support, (∀ c t, op ≠ .cnot c t) → (∀ b' q', op ≠ .meas b' q') →
      potential b f n (q.role b) = potential b f (n + 1) (q.role b) :=
    fun q hq h1 h2 => potential_role_stay ha hb hn
      (fun c t h hq' => h1 c t (hop.eq_of_mem_support h hq hq'))
      fun h => h2 _ _ (hop.eq_of_mem_support h hq (mem_singleton_self _))
  cases op with
  | prep b' q | idle q =>
    exact ⟨hφ q (mem_singleton_self _) (by simp),
      hR q (mem_singleton_self _) (by simp) (by simp)⟩
  | had q =>
    refine ⟨fun h => ?_, hR q (mem_singleton_self _) (by simp) (by simp)⟩
    cases q with
    | xa r X Y =>
      simp only [HasOp] at hop
      cases b
      · simp only [frame] at h
        split_ifs at h <;> omega
      · exact potential_xa_eq_zero f (by omega) (by omega) (by omega) X Y
    | _ => exact hop.elim
  | cnot c t =>
    obtain ⟨h1, h2⟩ := HasCNOT.frame_eq (b := b) hop
    refine ⟨hφ c (by simp [TimedOp.support]) (by simp), hφ t (by simp [TimedOp.support]) (by simp),
      h1.trans h2.symm, ?_⟩
    rw [h1]
    cases b
    · obtain ⟨h3, h4⟩ := potential_interacts (f := f) hn (interacts_X.2 hop)
      exact ⟨h4.trans (add_zero _).symm, h3⟩
    · obtain ⟨h3, h4⟩ := potential_interacts (f := f) hn (interacts_Z.2 hop)
      exact ⟨h3, h4.trans (add_zero _).symm⟩
  | meas b' q =>
    obtain ⟨rfl, rfl⟩ := hop.meas_eq
    have h0 : potential b f (measStep q + 1) (q.role b) = 0 := by
      rw [← measStep_role b]
      exact potential_succ_measStep _
    refine ⟨hφ q (mem_singleton_self _) (by simp), ?_, fun h => ⟨?_, h0⟩⟩
    · simp only [h0, zero_add]
    · cases b
      · cases q with
        | za r i Y =>
          exact potential_xa_eq_zero f (by simp only [measStep]; omega)
            (by simp only [measStep]; omega) (by simp only [measStep]; omega) _ _
        | xa r X Y =>
          refine (h ?_).elim
          simp only [frame, measStep, measBasis]
          exact ite_eq_right (by omega)
        | _ => exact (h rfl).elim
      · cases q <;> exact (h rfl).elim

/-! ### Detectors and observable -/

/-- The detectors: `(t, i, Y)` compares the check with the role `(i + 1, Y)` in the rounds `t - 1`
and `t`. -/
abbrev Det (m T : ℕ) : Type := Fin (T + 2) × Fin m × Fin (m + 1)

/-- The measured qubits of a detector, by their roles: the outcomes of the check in the rounds
`t - 1` and `t`; for `t = T + 1` the data qubits of the check replace the outcome of round
`T + 1`. -/
def detParity (d : Det m T) : Qubit m T → F2
  | .za r i Y => if i = d.2.1 ∧ Y = d.2.2 ∧ (d.1.val = r ∨ d.1.val = r + 1) then 1 else 0
  | .h X Y => if d.1.val = T + 1 ∧ (X.val = d.2.1 ∨ X.val = d.2.1 + 1) ∧ Y = d.2.2 then 1 else 0
  | .v i Y => if d.1.val = T + 1 ∧ i = d.2.1 ∧ (d.2.2.val = Y ∨ d.2.2.val = Y + 1) then 1 else 0
  | .xa _ _ _ => 0

/-- The measured qubits of the observable, by their roles: the data qubits `h 0 Y`. In the basis `X`
these are the qubits `h X 0`. -/
def obsParity : Qubit m T → F2
  | .h X _ => if X.val = 0 then 1 else 0
  | _ => 0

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
    detParity d q = potential b (fun v => if v ∈ ({detPos d} : Set _) then 1 else 0)
      (measStep q) q := by
  obtain ⟨t, i, Y⟩ := d
  have hl := lag_mem b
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
    obsParity q = potential b (fun v => if v ∈ boundaryA then 1 else 0) (measStep q) q := by
  have hl := lag_mem b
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
theorem isRegion_detParity (d : Det m T) :
    (circuit b m T).IsRegion (frame b) (fun q => detParity d (q.role b))
      (fun n q => potential b (fun v => if v ∈ ({detPos d} : Set _) then 1 else 0) n
        (q.role b)) := by
  have := d.2.1.isLt
  simp only [detParity_eq (b := b) d, measStep_role]
  refine isRegion_potential (a := 0) (a' := 0) (fun t Y => ?_) fun t Y => ?_ <;>
    refine ite_eq_right ?_ <;> simp only [detPos, Set.mem_singleton_iff, Prod.mk.injEq] <;> omega

open Classical in
theorem isRegion_obsParity :
    (circuit b m T).IsRegion (frame b) (fun q => obsParity (q.role b))
      (fun n q => potential b (fun v => if v ∈ boundaryA then 1 else 0) n (q.role b)) := by
  simp only [obsParity_eq (b := b), measStep_role]
  refine isRegion_potential (a := 1) (a' := 0) (fun t Y => ?_) fun t Y => ?_
  · simp [boundaryA]
  · refine ite_eq_right ?_
    simp only [boundaryA, Set.mem_ofPred_eq]
    omega

/-- **The detectors and the observable** of the memory experiment in the basis `b`. -/
noncomputable def detectors (b : CheckBasis) (m T : ℕ) :
    DetectorData (circuit b m T).flat (Det m T) (Fin 1) where
  det := fun d => FlatCircuit.parityMask (fun q => detParity d (q.role b)) (circuit b m T).flat
  obs := fun _ => FlatCircuit.parityMask (fun q => obsParity (q.role b)) (circuit b m T).flat

/-- **The detector error model** of the memory experiment in the basis `b`. -/
noncomputable abbrev problem (b : CheckBasis) (m T : ℕ) :
    DistProblem (Det m T) (Fin 1) (circuit b m T).Mech :=
  dem (circuit b m T).flat (detectors b m T) (circuit b m T).faultModel

theorem link_h_eq_some {X Y : Fin (m + 1)} {e : Sym2 (ℤ × ℤ × ℤ)} :
    link b n (.h X Y : Qubit m T) = some e ↔ n ≤ 8 * T + 7 ∧
      (s((((n + lag b) / 8 : ℕ), (X : ℕ), (Y : ℕ)), (((n + (7 - lag b)) / 8 : ℕ), (X : ℕ) + 1,
        (Y : ℕ))) : Sym2 (ℤ × ℤ × ℤ)) = e := by
  simp only [link, Option.ite_none_right_eq_some, Option.some.injEq]

theorem link_v_eq_some {i Y : Fin m} {e : Sym2 (ℤ × ℤ × ℤ)} :
    link b n (.v i Y : Qubit m T) = some e ↔ n ≤ 8 * T + 7 ∧
      (s((((n + (5 - lag b)) / 8 : ℕ), (i : ℕ) + 1, (Y : ℕ)), (((n + (2 + lag b)) / 8 : ℕ),
        (i : ℕ) + 1, (Y : ℕ) + 1)) : Sym2 (ℤ × ℤ × ℤ)) = e := by
  simp only [link, Option.ite_none_right_eq_some, Option.some.injEq]

theorem link_za_eq_some {r : Fin (T + 1)} {i : Fin m} {Y : Fin (m + 1)}
    {e : Sym2 (ℤ × ℤ × ℤ)} : link b n (.za r i Y) = some e ↔ n ≤ 8 * r + 7 ∧
      (s(((r : ℕ), (i : ℕ) + 1, (Y : ℕ)), ((r : ℕ) + 1, (i : ℕ) + 1,
          (Y : ℕ))) : Sym2 (ℤ × ℤ × ℤ)) = e := by
  simp only [link, Option.ite_none_right_eq_some, Option.some.injEq]

theorem link_xa_Z_eq_some {r : Fin (T + 1)} {X : Fin (m + 1)} {Y : Fin m}
    {e : Sym2 (ℤ × ℤ × ℤ)} : link .Z n (.xa r X Y) = some e ↔
      n = 8 * r + 3 ∧ (s(((r : ℕ), (X : ℕ), (Y : ℕ)), ((r : ℕ), (X : ℕ) + 1,
          (Y : ℕ))) : Sym2 (ℤ × ℤ × ℤ)) = e ∨
      n = 8 * r + 4 ∧ (s(((r : ℕ), (X : ℕ) + 1, (Y : ℕ)), ((r : ℕ) + 1, (X : ℕ),
          (Y : ℕ) + 1)) : Sym2 (ℤ × ℤ × ℤ)) = e ∨
      n = 8 * r + 5 ∧ (s(((r : ℕ) + 1, (X : ℕ), (Y : ℕ) + 1), ((r : ℕ) + 1, (X : ℕ) + 1,
          (Y : ℕ) + 1)) : Sym2 (ℤ × ℤ × ℤ)) = e := by
  simp only [link]
  split_ifs with h3 h4 h5
  · simp [h3]
  · simp [h4]
  · simp [h5]
  · simp [h3, h4, h5]

theorem link_xa_X_eq_some {r : Fin (T + 1)} {X : Fin (m + 1)} {Y : Fin m}
    {e : Sym2 (ℤ × ℤ × ℤ)} : link .X n (.xa r X Y) = some e ↔
      n = 8 * r + 3 ∧ (s(((r : ℕ), (X : ℕ), (Y : ℕ)), ((r : ℕ), (X : ℕ),
          (Y : ℕ) + 1)) : Sym2 (ℤ × ℤ × ℤ)) = e ∨
      n = 8 * r + 4 ∧ (s(((r : ℕ), (X : ℕ), (Y : ℕ) + 1), ((r : ℕ) + 1, (X : ℕ) + 1,
          (Y : ℕ))) : Sym2 (ℤ × ℤ × ℤ)) = e ∨
      n = 8 * r + 5 ∧ (s(((r : ℕ) + 1, (X : ℕ) + 1, (Y : ℕ)), ((r : ℕ) + 1, (X : ℕ) + 1,
          (Y : ℕ) + 1)) : Sym2 (ℤ × ℤ × ℤ)) = e := by
  simp only [link]
  split_ifs with h3 h4 h5
  · simp [h3]
  · simp [h4]
  · simp [h5]
  · simp [h3, h4, h5]

/-- The ends of the links lie in the box `[0, T + 1] × [0, m + 1] × [0, m]`. -/
theorem mem_box_of_link {q : Qubit m T} {e : Sym2 (ℤ × ℤ × ℤ)} (he : link b n q = some e)
    {x : ℤ × ℤ × ℤ} (hx : x ∈ e) :
    (0 ≤ x.1 ∧ x.1 ≤ T + 1) ∧ (0 ≤ x.2.1 ∧ x.2.1 ≤ m + 1) ∧ 0 ≤ x.2.2 ∧ x.2.2 ≤ m := by
  have hl := lag_mem b
  cases q with
  | h X Y =>
    obtain ⟨hn, rfl⟩ := link_h_eq_some.1 he
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp only <;> omega
  | v i Y =>
    obtain ⟨hn, rfl⟩ := link_v_eq_some.1 he
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp only <;> omega
  | za r i Y =>
    obtain ⟨hn, rfl⟩ := link_za_eq_some.1 he
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp only <;> omega
  | xa r X Y =>
    cases b
    · rcases link_xa_X_eq_some.1 he with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp only <;> omega
    · rcases link_xa_Z_eq_some.1 he with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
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
noncomputable def matchingGraph (b : CheckBasis) (m T : ℕ) :
    MatchingGraph (problem b m T) (ℤ × ℤ × ℤ) where
  pos := detPos
  A := boundaryA
  B := boundaryB m
  lab μ := ((circuit b m T).wire (frame b) μ).bind fun w => link b w.1 (w.2.role b)
  H_eq d μ := by
    refine ((isRegion_detParity d).parityMask_dotProduct_flipVec μ).trans ?_
    cases (circuit b m T).wire (frame b) μ with
    | none => rfl
    | some w => simp only [Option.elim_some, Option.bind_some, potential, endSum_ite]
  L_eq o μ := by
    refine (isRegion_obsParity.parityMask_dotProduct_flipVec μ).trans ?_
    cases (circuit b m T).wire (frame b) μ with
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
