/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import FTQCLean.Binary.F2

/-!
# Diagonal circuits, and phase faults as flips of `X` measurements

The gates of Aliferis and Preskill's protocol for biased noise (arXiv:0710.1301, eq. (1)) are
`CPHASE`, preparation of `|+⟩` and measurement of `X`. Gottesman's Section 15.7.2 builds the
phase-code gadgets from the same gates (the variant without a bias-preserving `CNOT`, Figure
15.9). This file gives such circuits a Hilbert-space semantics and proves the fact on which the
combinatorial analysis of `FTQCLean.FT.Assumptions.PhaseCodeThreshold` rests: **phase faults act
only by flipping the outcomes of the later `X` measurements of their qubits.**

## The model

* **State.** A vector `ψ : (Q → Bool) → ℂ` in the computational basis of the qubits `Q`. The
  preparations of `|+⟩` are in the initial state; the results below hold for every initial
  vector.
* **Steps** (`Step`): a `CZ` on two qubits, or a non-destructive measurement of `X` on a qubit,
  whose outcome `b` selects the projector `P_b = (1 + (-1)^b X_q) / 2` (`projX`). A wait is the
  identity and is omitted.
* **Faults.** Before step `k` the `Z`-string `f k` acts (`zpat`).
* **Outcome law.** For a record `m` (the outcome of the step `k` is `m k`; it is read only at
  measurement steps), the unnormalized final vector is `evolve` and its squared norm is the Born
  probability `prob` of the record.

## Main statements

* `DiagCirc.evolve_zpat`: the `Z` faults commute through the circuit, the `CZ`s unchanged and
  every `X` measurement on a faulty qubit flipped.
* `DiagCirc.prob_faulty`: **the Born probability of the record `m` with the `Z` faults `f` is the
  ideal Born probability of `m + flips f`**, where `flips f k` is the parity of the faults on the
  measured qubit before the measurement `k`.
-/

open Finset

namespace DiagCirc

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The vectors of the qubits `Q` in the computational basis. -/
abbrev Vec (Q : Type*) : Type _ := (Q → Bool) → ℂ

theorem sgn_xor (a b : Bool) : F2.boolSign ℂ (xor a b) = F2.boolSign ℂ a * F2.boolSign ℂ b := by
  cases a <;> cases b <;> simp [F2.boolSign]

theorem sgn_mul_self (a : Bool) : F2.boolSign ℂ a * F2.boolSign ℂ a = 1 := by cases a <;>
  simp [F2.boolSign]

theorem normSq_sgn_mul (a : Bool) (z : ℂ) : Complex.normSq (F2.boolSign ℂ a * z) =
  Complex.normSq z := by
  cases a <;> simp [F2.boolSign]

/-- The `Z`-string with support `z`. -/
def zpat (z : Q → Bool) (ψ : Vec Q) : Vec Q := fun x => (∏ q, F2.boolSign ℂ (z q && x q)) * ψ x

/-- The steps of a diagonal circuit. -/
inductive Step (Q : Type*) where
  /-- Controlled-`Z` on two qubits. -/
  | cz (a b : Q)
  /-- Non-destructive measurement of `X` on a qubit. -/
  | measX (q : Q)

/-- Flip the bit of qubit `q`. -/
def flipAt (q : Q) (x : Q → Bool) : Q → Bool := Function.update x q (!x q)

/-- The projector `(1 + (-1)^b X_q) / 2`. -/
noncomputable def projX (q : Q) (b : Bool) (ψ : Vec Q) : Vec Q :=
  fun x => (ψ x + F2.boolSign ℂ b * ψ (flipAt q x)) / 2

/-- The operator of a step with outcome `b` (read only by measurements). -/
noncomputable def stepOp : Step Q → Bool → Vec Q → Vec Q
  | .cz a c, _, ψ => fun x => F2.boolSign ℂ (x a && x c) * ψ x
  | .measX q, b, ψ => projX q b ψ

/-- The run of the steps, with the faults `f k` before the step `k` and the record `m`. -/
noncomputable def evolve : List (Step Q) → (ℕ → Q → Bool) → (ℕ → Bool) → Vec Q → Vec Q
  | [], _, _, ψ => ψ
  | s :: ss, f, m, ψ => evolve ss (fun k => f (k + 1)) (fun k => m (k + 1))
      (stepOp s (m 0) (zpat (f 0) ψ))

/-- The Born probability of the record `m` (unnormalized initial vector allowed). -/
noncomputable def prob (ss : List (Step Q)) (f : ℕ → Q → Bool) (m : ℕ → Bool) (ψ : Vec Q) : ℝ :=
  ∑ x, Complex.normSq (evolve ss f m ψ x)

/-- The flips of the records: with the accumulated faults `acc`, the flip of the step `k` is the
parity of the faults on its qubit before it (`false` at a `CZ`). -/
def flips : List (Step Q) → (Q → Bool) → (ℕ → Q → Bool) → ℕ → Bool
  | [], _, _, _ => false
  | s :: ss, acc, f, k =>
    let acc' := fun q => xor (acc q) (f 0 q)
    match k with
    | 0 => match s with
      | .cz _ _ => false
      | .measX q => acc' q
    | k + 1 => flips ss acc' (fun j => f (j + 1)) k

/-- The accumulated faults at the end. -/
def accEnd : List (Step Q) → (Q → Bool) → (ℕ → Q → Bool) → Q → Bool
  | [], acc, _ => acc
  | _ :: ss, acc, f => accEnd ss (fun q => xor (acc q) (f 0 q)) fun j => f (j + 1)

omit [DecidableEq Q] in
theorem zpat_zpat (z z' : Q → Bool) (ψ : Vec Q) :
    zpat z (zpat z' ψ) = zpat (fun q => xor (z' q) (z q)) ψ := by
  funext x
  simp only [zpat, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun q _ => ?_
  rw [mul_comm, ← sgn_xor]
  cases z q <;> cases z' q <;> cases x q <;> rfl

theorem prod_sgn_flipAt (z : Q → Bool) (q : Q) (x : Q → Bool) :
    ∏ q', F2.boolSign ℂ (z q' && flipAt q x q') = (∏ q',
      F2.boolSign ℂ (z q' && x q')) * F2.boolSign ℂ (z q) := by
  rw [← prod_erase_mul _ _ (mem_univ q), ← prod_erase_mul _ _ (mem_univ q), mul_assoc]
  congr 1
  · refine prod_congr rfl fun q' hq' => ?_
    rw [flipAt, Function.update_of_ne (ne_of_mem_erase hq')]
  · rw [flipAt, Function.update_self, ← sgn_xor]
    cases z q <;> cases x q <;> rfl

/-- **A `Z`-string passes a step**: unchanged through a `CZ`, flipping the outcome of an `X`
measurement of a qubit in its support. -/
theorem stepOp_zpat (s : Step Q) (b : Bool) (z : Q → Bool) (ψ : Vec Q) :
    stepOp s b (zpat z ψ) =
      zpat z (stepOp s (match s with | .cz _ _ => b | .measX q => xor b (z q)) ψ) := by
  funext x
  cases s with
  | cz a c => simp only [stepOp, zpat]; ring
  | measX q =>
    simp only [stepOp, projX, zpat, prod_sgn_flipAt, sgn_xor]
    ring

/-- **The `Z` faults commute through the circuit**: the run with the faults `f`, started from
`Z^{acc} ψ`, is `Z^{accEnd}` applied to the fault-free run with the records flipped. -/
theorem evolve_zpat : ∀ (ss : List (Step Q)) (acc : Q → Bool) (f : ℕ → Q → Bool) (m : ℕ → Bool)
    (ψ : Vec Q), evolve ss f m (zpat acc ψ) =
      zpat (accEnd ss acc f) (evolve ss (fun _ _ => false) (fun k => xor (m k) (flips ss acc f k))
        ψ)
  | [], acc, f, m, ψ => rfl
  | s :: ss, acc, f, m, ψ => by
    have hz : zpat (fun _ => false) ψ = ψ := by funext x; simp [zpat, F2.boolSign]
    change evolve ss (fun k => f (k + 1)) (fun k => m (k + 1))
        (stepOp s (m 0) (zpat (f 0) (zpat acc ψ))) =
      zpat (accEnd ss (fun q => xor (acc q) (f 0 q)) fun j => f (j + 1))
        (evolve ss (fun _ _ => false) (fun k => xor (m (k + 1)) (flips (s :: ss) acc f (k + 1)))
          (stepOp s (xor (m 0) (flips (s :: ss) acc f 0)) (zpat (fun _ => false) ψ)))
    rw [zpat_zpat, stepOp_zpat, evolve_zpat ss, hz]
    cases s <;> rfl

theorem sum_normSq_zpat (z : Q → Bool) (ψ : Vec Q) :
    ∑ x, Complex.normSq (zpat z ψ x) = ∑ x, Complex.normSq (ψ x) := by
  refine sum_congr rfl fun x _ => ?_
  simp only [zpat, map_mul, map_prod]
  rw [prod_eq_one fun q _ => by cases z q && x q <;> simp [F2.boolSign], one_mul]

/-- **Phase faults only flip `X` measurements**: the Born probability of the record `m` in the
diagonal circuit with the `Z` faults `f` is the ideal Born probability of the record `m`
flipped by `flips ss 0 f` (the parity of the faults on the measured qubit before each `X`
measurement). -/
theorem prob_faulty (ss : List (Step Q)) (f : ℕ → Q → Bool) (m : ℕ → Bool) (ψ : Vec Q) :
    prob ss f m ψ =
      prob ss (fun _ _ => false) (fun k => xor (m k) (flips ss (fun _ => false) f k)) ψ := by
  have hz : zpat (fun _ => false) ψ = ψ := by funext x; simp [zpat, F2.boolSign]
  unfold prob
  conv_lhs => rw [← hz, evolve_zpat]
  exact sum_normSq_zpat _ _

end DiagCirc
