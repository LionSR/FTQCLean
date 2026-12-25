/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DiagonalCircuitTransversal

/-!
# Phase faults on the data qubits of the rounds

The phase errors that the rounds of a repeated measurement leave on a data qubit are the data
components of the `CZ` faults on it (`PhaseCodeThreshold.measData`). This file proves it for the
diagonal circuits of the rounds: the parity of the `Z` faults that the rounds place on the data
qubit `dq p` is the sum of the data components `(ρ k (inr (inl p))).1` over the rounds
(`sum_repZ_data`). It is the input of the flips of the transversal measurements that follow the
rounds in the error-correction gadget, and of the output errors of the gadgets.
-/

open Finset PhaseCodeThreshold

namespace DiagCirc

variable {Q : Type*} [DecidableEq Q] {β : Type} [Fintype β] {n : ℕ}

theorem toF2_decide_and (P : Prop) [Decidable P] (x : F2) :
    toF2 (decide (P ∧ x = 1)) = if P then x else 0 := by
  by_cases hP : P
  · simp [hP, toF2_decide_eq_one]
  · simp [hP, toF2]

/-- **The `Z` faults of a round on one of its data qubits** add up to the data component of the
`CZ` fault on it. -/
theorem sum_roundZ_data (dq : β × Fin n → Q) (hdq : Function.Injective dq) {a : Q}
    (ha : ∀ p, dq p ≠ a) (ρ : RoundLoc β n → Pat) (p : β × Fin n) :
    ∑ j ∈ range (rlen β n), toF2 (roundZ dq a (ords β n) ρ j (dq p)) =
      (ρ (.inr (.inl p))).1 := by
  classical
  rw [sum_range_succ']
  have h0 : roundZ dq a (ords β n) ρ 0 (dq p) = false := by simp [roundZ, ha p]
  have hs : ∀ i ∈ range (ords β n).length, toF2 (roundZ dq a (ords β n) ρ (i + 1) (dq p)) =
      ((ords β n)[i]?).elim 0 fun p' => if p = p' then (ρ (.inr (.inl p'))).1 else 0 := by
    intro i hi
    rw [List.getElem?_eq_getElem (mem_range.mp hi)]
    simp only [roundZ, ha p, false_and, and_false, decide_false, Bool.xor_false,
      List.getElem?_eq_getElem (mem_range.mp hi), Option.elim_some, or_false, hdq.eq_iff]
    exact toF2_decide_and _ _
  rw [sum_congr rfl hs, sum_range_elim, sum_map_toList, h0]
  simp [toF2]

/-- **The `Z` faults of the rounds on a data qubit** add up to the sum over the rounds of the
data components of the `CZ` faults on it. -/
theorem sum_repZ_data (dq : β × Fin n → Q) (hdq : Function.Injective dq) (anc : ℕ → Q)
    (hanc : ∀ k p, dq p ≠ anc k) (ρ : ℕ → RoundLoc β n → Pat) (p : β × Fin n) :
    ∀ N, ∑ j ∈ range (N * rlen β n), toF2 (repZ dq anc ρ j (dq p)) =
      ∑ k ∈ range N, (ρ k (.inr (.inl p))).1
  | 0 => by simp
  | N + 1 => by
    rw [Nat.succ_mul, sum_range_add, sum_range_succ (fun k => (ρ k (.inr (.inl p))).1) N,
      sum_repZ_data dq hdq anc hanc ρ p N]
    congr 1
    rw [← sum_roundZ_data dq hdq (hanc N) (ρ N) p]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j < rlen β n := mem_range.mp hj
    have hpos : 0 < rlen β n := Nat.succ_pos _
    rw [repZ, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt hj', Nat.mod_eq_of_lt hj', zero_add]

omit [DecidableEq Q] in
theorem getElem?_reps_meas (dq : β × Fin n → Q) (anc : ℕ → Q) {k N : ℕ} (hk : k < N) :
    (reps dq anc N)[k * rlen β n + (ords β n).length]? = some (.measX (anc k)) := by
  obtain ⟨rest, hr⟩ := reps_append dq anc (show k + 1 ≤ N by omega)
  rw [hr]
  simp only [reps, List.append_assoc]
  rw [List.getElem?_append_right (by rw [length_reps]; omega), length_reps,
    Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [roundSteps, czList])]
  simp [roundSteps, czList]

omit [DecidableEq Q] in
/-- Two fault patterns that agree on the measured qubit before a measurement give it the same
flip. -/
theorem toF2_flips_congr {ss : List (Step Q)} {k : ℕ} {q : Q} (hk : ss[k]? = some (.measX q))
    (acc : Q → Bool) {f g : ℕ → Q → Bool} (hfg : ∀ j ≤ k, f j q = g j q) :
    toF2 (flips ss acc f k) = toF2 (flips ss acc g k) := by
  rw [toF2_flips_measX _ _ _ _ _ hk, toF2_flips_measX _ _ _ _ _ hk]
  congr 1
  exact sum_congr rfl fun j hj => by rw [hfg j (Nat.lt_succ_iff.mp (mem_range.mp hj))]

/-! ### The error-correction gadget -/

/-- The qubits of the error-correction gadget of the phase code of length `2 t + 1`: the data
block `D`, the ancilla block `A` (prepared in `|+⟩^{⊗n}`, the logical `|0̄⟩`, which receives the
data), and the ancillas `anc k` of the rounds of `X̄ ⊗ X̄`. -/
structure ECQ (Q : Type*) (t : ℕ) where
  /-- The data block. -/
  D : Fin (2 * t + 1) → Q
  /-- The ancilla block. -/
  A : Fin (2 * t + 1) → Q
  /-- The ancillas of the rounds. -/
  anc : ℕ → Q
  hD : Function.Injective D
  hA : Function.Injective A
  hanc : Function.Injective anc
  hDA : ∀ i j, D i ≠ A j
  hDanc : ∀ i k, D i ≠ anc k
  hAanc : ∀ i k, A i ≠ anc k

namespace ECQ

variable {t : ℕ} (E : ECQ Q t)

/-- The data qubits of the rounds: block `0` is the data block, block `1` the ancilla block. -/
def dq : Fin 2 × Fin (2 * t + 1) → Q := fun p => if p.1 = 0 then E.D p.2 else E.A p.2

omit [DecidableEq Q] in
theorem dq_injective : Function.Injective E.dq := by
  have h1 : ∀ b : Fin 2, b ≠ 0 → b = 1 := by decide
  intro p p' h
  obtain ⟨b, i⟩ := p
  obtain ⟨b', i'⟩ := p'
  by_cases hb : b = 0 <;> by_cases hb' : b' = 0 <;>
    simp only [dq, hb, hb', ↓reduceIte] at h
  · rw [hb, hb', E.hD h]
  · exact absurd h (E.hDA _ _)
  · exact absurd h.symm (E.hDA _ _)
  · rw [h1 b hb, h1 b' hb', E.hA h]

omit [DecidableEq Q] in
theorem dq_ne_anc (k : ℕ) (p : Fin 2 × Fin (2 * t + 1)) : E.dq p ≠ E.anc k := by
  obtain ⟨b, i⟩ := p
  fin_cases b
  · exact E.hDanc i k
  · exact E.hAanc i k

/-- The steps of the gadget: `2 t + 1` rounds of `X̄ ⊗ X̄`, and the transversal `X` measurement
of the data block. -/
noncomputable def steps : List (Step Q) :=
  reps E.dq E.anc (2 * t + 1) ++ transSteps ((List.finRange (2 * t + 1)).map E.D)

/-- The phase faults of the rounds. -/
def rnd (ρ : ECLoc t → Pat) : ℕ → RoundLoc (Fin 2) (2 * t + 1) → Pat := fun k l =>
  if h : k < 2 * t + 1 then ρ (.inr (.inl (⟨k, h⟩, l))) else 0

/-- The number of steps of the rounds. -/
noncomputable abbrev nR (t : ℕ) : ℕ := (2 * t + 1) * rlen (Fin 2) (2 * t + 1)

/-- The phase faults of the gadget, and the input errors `e` on the data block, as `Z` faults:
the input errors and the faults of the preparation of the ancilla block before the first step,
the faults of the rounds as in `repZ`, and the faults of the transversal measurement just before
it. -/
noncomputable def Z (ρ : ECLoc t → Pat) (e : Fin (2 * t + 1) → F2) : ℕ → Q → Bool := fun j q =>
  xor (xor (repZ E.dq E.anc (rnd ρ) j q)
    (decide (j = 0 ∧ ∃ i, (q = E.D i ∧ e i = 1) ∨ (q = E.A i ∧ (ρ (.inl i)).1 = 1))))
    (decide (∃ i : Fin (2 * t + 1), j = nR t + i ∧ q = E.D i ∧ (ρ (.inr (.inr i))).1 = 1))

omit [DecidableEq Q] in
theorem length_reps_ec : (reps E.dq E.anc (2 * t + 1)).length = nR t := length_reps _ _ _

/-- **The flips of the rounds** are those of `roundFlip`. -/
theorem toF2_flips_round (ρ : ECLoc t → Pat) (e : Fin (2 * t + 1) → F2) {k : ℕ}
    (hk : k < 2 * t + 1) :
    toF2 (flips E.steps (fun _ => false) (E.Z ρ e)
      (k * rlen (Fin 2) (2 * t + 1) + (ords (Fin 2) (2 * t + 1)).length)) =
        roundFlip (rnd ρ k) := by
  have hidx : k * rlen (Fin 2) (2 * t + 1) + (ords (Fin 2) (2 * t + 1)).length <
      (reps E.dq E.anc (2 * t + 1)).length := by
    rw [length_reps]
    calc k * rlen (Fin 2) (2 * t + 1) + (ords (Fin 2) (2 * t + 1)).length
        < k * rlen (Fin 2) (2 * t + 1) + rlen (Fin 2) (2 * t + 1) := by simp [rlen]
      _ = (k + 1) * rlen (Fin 2) (2 * t + 1) := by ring
      _ ≤ (2 * t + 1) * rlen (Fin 2) (2 * t + 1) := Nat.mul_le_mul_right _ hk
  rw [steps, flips_append_left _ _ _ _ _ hidx,
    toF2_flips_congr (getElem?_reps_meas E.dq E.anc hk) _ (g := repZ E.dq E.anc (rnd ρ)),
    toF2_flips_reps E.dq E.anc E.dq_ne_anc E.hanc _ hk]
  intro j _
  simp only [Z]
  have h1 : ¬ ∃ i, (E.anc k = E.D i ∧ e i = 1) ∨ (E.anc k = E.A i ∧ (ρ (.inl i)).1 = 1) := by
    rintro ⟨i, ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact E.hDanc i k h.symm
    · exact E.hAanc i k h.symm
  have h2 : ¬ ∃ i : Fin (2 * t + 1), j = nR t + i ∧ E.anc k = E.D i ∧ (ρ (.inr (.inr i))).1 = 1 :=
    by rintro ⟨i, -, h, -⟩; exact E.hDanc i k h.symm
  simp [h1, h2]

end ECQ

end DiagCirc
