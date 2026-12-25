/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DiagonalCircuitRounds
import FTQCLean.FT.Assumptions.PhaseCodeThreshold

/-!
# One round of Figure 15.8 as a diagonal circuit

`PhaseCodeThreshold.roundFlip ρ` is the flip of the outcome of one round of the `X̄`
measurement (Gottesman, Figure 15.8) caused by the phase faults `ρ` at its locations: the
preparation of the ancilla, the `CZ`s (a phase on the data qubit and one on the ancilla) and the
measurement. This file writes the round as a diagonal circuit (`roundSteps`), places the faults
of `ρ` as `Z` faults between its steps (`roundZ`), and proves that the flip that the circuit
gives to the measurement of the ancilla (`DiagCirc.flips`, from the Born rule by
`DiagCirc.prob_faulty`) is `roundFlip ρ` (`toF2_flips_round`).

## Main statements

* `DiagCirc.toF2_flips_measX`: the flip of a measurement of `X` on `q` is the parity of the `Z`
  faults on `q` before it.
* `DiagCirc.toF2_flips_round`: the flip of the round is `roundFlip ρ`.
-/

open Finset PhaseCodeThreshold

namespace DiagCirc

/-- A bit as an element of `F2`. -/
def toF2 (b : Bool) : F2 := if b then 1 else 0

theorem toF2_xor (a b : Bool) : toF2 (xor a b) = toF2 a + toF2 b := by
  cases a <;> cases b <;> decide

theorem toF2_decide_eq_one (x : F2) : toF2 (decide (x = 1)) = x := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rfl

variable {Q : Type*}

/-- **The flip of an `X` measurement is the parity of the earlier `Z` faults on its qubit.** -/
theorem toF2_flips_measX : ∀ (ss : List (Step Q)) (acc : Q → Bool) (f : ℕ → Q → Bool) (k : ℕ)
    (q : Q), ss[k]? = some (.measX q) →
      toF2 (flips ss acc f k) = toF2 (acc q) + ∑ j ∈ range (k + 1), toF2 (f j q)
  | [], _, _, _, _, h => by simp at h
  | s :: ss, acc, f, 0, q, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [flips, toF2_xor]
  | s :: ss, acc, f, k + 1, q, h => by
    simp only [List.getElem?_cons_succ] at h
    change toF2 (flips ss (fun q => xor (acc q) (f 0 q)) (fun j => f (j + 1)) k) = _
    rw [toF2_flips_measX ss _ _ k q h, toF2_xor, sum_range_succ' _ (k + 1), add_assoc,
      add_comm (toF2 (f 0 q))]

theorem sum_range_elim {α M : Type*} [AddCommMonoid M] (g : α → M) :
    ∀ l : List α, ∑ k ∈ range l.length, (l[k]?).elim 0 g = (l.map g).sum
  | [] => by simp
  | x :: xs => by
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.elim_some]
    rw [sum_range_elim g xs]

/-! ### The round -/

variable [DecidableEq Q] {β : Type} [Fintype β] {n : ℕ}

/-- The steps of a round: the `CZ`s from the data qubits `dq p`, `p` in the order `ps`, to the
ancilla `a`, and the measurement of `X` on `a`. The preparation of the ancilla is in the initial
state. -/
def roundSteps (dq : β × Fin n → Q) (a : Q) (ps : List (β × Fin n)) : List (Step Q) :=
  czList (ps.map dq) a ++ [.measX a]

/-- The phase faults of a round as `Z` faults between its steps: the fault of the preparation
before the first step, the fault of the `CZ` number `k` after it (a phase on its data qubit, a
phase on the ancilla), and the fault of the measurement just before it. -/
def roundZ (dq : β × Fin n → Q) (a : Q) (ps : List (β × Fin n)) (ρ : RoundLoc β n → Pat) :
    ℕ → Q → Bool := fun k q =>
  xor (match k with
    | 0 => decide (q = a ∧ (ρ (.inl ())).1 = 1)
    | k + 1 => (ps[k]?).elim false fun p => decide ((q = dq p ∧ (ρ (.inr (.inl p))).1 = 1) ∨
          (q = a ∧ (ρ (.inr (.inl p))).2 = 1)))
    (decide (k = ps.length ∧ q = a ∧ (ρ (.inr (.inr ()))).1 = 1))

/-- **The flip of the round is `roundFlip`.** With the data qubits distinct from the ancilla and
the `CZ`s in the order of `Finset.univ.toList`, the flip that the diagonal circuit gives to the
measurement of the ancilla (the Born rule, `DiagCirc.prob_faulty`) is the flip `roundFlip ρ` of
the combinatorial analysis of Gottesman's Figure 15.8. -/
theorem toF2_flips_round (dq : β × Fin n → Q) (a : Q) (hdq : ∀ p, dq p ≠ a)
    (ρ : RoundLoc β n → Pat) :
    toF2 (flips (roundSteps dq a (univ : Finset (β × Fin n)).toList) (fun _ => false)
        (roundZ dq a (univ : Finset (β × Fin n)).toList ρ)
        (univ : Finset (β × Fin n)).toList.length) = roundFlip ρ := by
  set ps : List (β × Fin n) := univ.toList with hps
  have hget : (roundSteps dq a ps)[ps.length]? = some (.measX a) := by
    simp [roundSteps, czList]
  rw [toF2_flips_measX _ _ _ _ _ hget]
  simp only [roundZ, toF2_xor, sum_add_distrib, true_and]
  have hmeas : ∑ j ∈ range (ps.length + 1),
      toF2 (decide (j = ps.length ∧ (ρ (.inr (.inr ()))).1 = 1)) = (ρ (.inr (.inr ()))).1 := by
    rw [sum_eq_single ps.length (fun j _ hj => by simp [hj, toF2])
      (fun h => absurd (self_mem_range_succ _) h)]
    simp [toF2_decide_eq_one]
  rw [hmeas, sum_range_succ']
  have hcz : ∀ k ∈ range ps.length, toF2 ((ps[k]?).elim false fun p =>
      decide ((a = dq p ∧ (ρ (.inr (.inl p))).1 = 1) ∨ (ρ (.inr (.inl p))).2 = 1)) =
      (ps[k]?).elim 0 fun p => (ρ (.inr (.inl p))).2 := by
    intro k hk
    rw [List.getElem?_eq_getElem (mem_range.mp hk)]
    simp [(hdq _).symm, toF2_decide_eq_one]
  rw [sum_congr rfl hcz]
  have hsum : ∑ k ∈ range ps.length, ((ps[k]?).elim 0 fun p => (ρ (.inr (.inl p))).2) =
      ∑ p : β × Fin n, (ρ (.inr (.inl p))).2 := by
    rw [sum_range_elim, hps, sum_map_toList]
  rw [hsum]
  rw [show toF2 false = 0 from rfl, zero_add, toF2_decide_eq_one, roundFlip]
  ring

end DiagCirc
