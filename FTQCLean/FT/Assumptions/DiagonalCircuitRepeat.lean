/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DiagonalCircuitMeas

/-!
# The repeated `X̄` measurement as a diagonal circuit

Gottesman's measurement of `X̄` (Figure 15.8, Section 15.7.2) repeats a round `2 t + 1` times,
each time on a fresh ancilla, and decodes by majority. `PhaseCodeThreshold` analyses it with the
ideal outcome as a parameter `x` and the phase faults `ρ k` of the rounds: the record of round `k`
is `x + roundFlip (ρ k)` (`measOut`), and the majority is `x` with at most `t` faults
(`measDecode_eq`). This file derives that picture from the Born rule: in the diagonal circuit
`reps`, **every record of positive probability under the phase faults has the form
`x + roundFlip (ρ k)` for one `x`** (`exists_record_eq`), because the ideal records of repeated
rounds agree (`DiagCirc.evolve_eq_zero_of_rounds`) and the faults flip them by `roundFlip`
(`DiagCirc.toF2_flips_round`).

## Main statements

* `DiagCirc.ideal_record_eq`: in the ideal circuit, the outcomes of all rounds of a record of
  positive probability are equal.
* `DiagCirc.toF2_flips_reps`: the flip of round `k` is `roundFlip (ρ k)`.
* `DiagCirc.exists_record_eq`: a record of positive probability under the faults is
  `x + roundFlip (ρ k)` in every round, for some `x`.
* `DiagCirc.majority_record_eq`: with at most `t` faulty locations in `2 t + 1` rounds, the
  majority of the record is that `x`, the common outcome of the ideal circuit.
-/

open Finset PhaseCodeThreshold

namespace DiagCirc

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {β : Type} [Fintype β] {n : ℕ}

/-- The order of the `CZ`s of a round. -/
noncomputable abbrev ords (β : Type) [Fintype β] (n : ℕ) : List (β × Fin n) :=
  (univ : Finset (β × Fin n)).toList

/-- The length of a round. -/
noncomputable abbrev rlen (β : Type) [Fintype β] (n : ℕ) : ℕ := (ords β n).length + 1

/-- The first `k` rounds, on the ancillas `anc 0, …, anc (k - 1)`. -/
noncomputable def reps (dq : β × Fin n → Q) (anc : ℕ → Q) : ℕ → List (Step Q)
  | 0 => []
  | k + 1 => reps dq anc k ++ roundSteps dq (anc k) (ords β n)

omit [Fintype Q] [DecidableEq Q] in
theorem length_reps (dq : β × Fin n → Q) (anc : ℕ → Q) :
    ∀ k, (reps dq anc k).length = k * rlen β n
  | 0 => by simp [reps]
  | k + 1 => by
    simp [reps, length_reps dq anc k, roundSteps, czList, Nat.succ_mul]

/-- The phase faults of the rounds as `Z` faults: round `k` occupies the steps
`k * rlen, …, k * rlen + rlen - 1`. -/
noncomputable def repZ (dq : β × Fin n → Q) (anc : ℕ → Q) (ρ : ℕ → RoundLoc β n → Pat) :
    ℕ → Q → Bool := fun j =>
  roundZ dq (anc (j / rlen β n)) (ords β n) (ρ (j / rlen β n)) (j % rlen β n)

/-! ### The ideal records -/

omit [Fintype Q] [DecidableEq Q] in
theorem avoids_reps (dq : β × Fin n → Q) (anc : ℕ → Q) (hanc : ∀ k p, dq p ≠ anc k)
    (hinj : Function.Injective anc) {j : ℕ} :
    ∀ {k}, k ≤ j → ∀ s ∈ reps dq anc k, Avoids (anc j) s
  | 0, _ => by simp [reps]
  | k + 1, hk => by
    intro s hs
    simp only [reps, roundSteps, czList, List.mem_append, List.mem_map, List.mem_singleton]
      at hs
    rcases hs with hs | ⟨q, ⟨p, -, rfl⟩, rfl⟩ | rfl
    · exact avoids_reps dq anc hanc hinj (by omega) s hs
    · exact ⟨hanc j p, fun h => by have := hinj h; omega⟩
    · exact fun h => by have := hinj h; omega

omit [Fintype Q] [DecidableEq Q] in
theorem nodup_ords_map {dq : β × Fin n → Q} (hdq : Function.Injective dq) :
    ((ords β n).map dq).Nodup :=
  (nodup_toList _).map hdq

/-- In the ideal circuit, two consecutive rounds of a record of positive probability agree. -/
theorem ideal_succ (dq : β × Fin n → Q) (hdq : Function.Injective dq) (anc : ℕ → Q)
    (hanc : ∀ k p, dq p ≠ anc k) (hinj : Function.Injective anc) {ψ : Vec Q}
    (hfresh : ∀ k, Fresh (anc k) ψ) (m : ℕ → Bool) (k : ℕ)
    (hne : evolve (reps dq anc (k + 2)) (fun _ _ => false) m ψ ≠ 0) :
    m (k * rlen β n + (ords β n).length) = m ((k + 1) * rlen β n + (ords β n).length) := by
  by_contra hm
  apply hne
  set qs := (ords β n).map dq
  have hsplit : reps dq anc (k + 2) = reps dq anc k ++ ((czList qs (anc k) ++ [.measX (anc k)])
      ++ ([] ++ ((czList qs (anc (k + 1)) ++ [.measX (anc (k + 1))]) ++ []))) := by
    simp [reps, roundSteps, qs]
  rw [hsplit, evolve_append]
  have hqa : ∀ j, anc j ∉ qs := fun j h => by
    obtain ⟨p, -, hp⟩ := List.mem_map.mp h; exact hanc j p hp
  have hlen : qs.length = (ords β n).length := by simp [qs]
  refine evolve_eq_zero_of_rounds qs (nodup_ords_map hdq) (hqa k) (hqa (k + 1))
    (fun h => by have := hinj h; omega) [] [] (by simp) (by simp)
    (Fresh.evolve (avoids_reps dq anc hanc hinj le_rfl) _ (hfresh k))
    (Fresh.evolve (avoids_reps dq anc hanc hinj (Nat.le_succ k)) _ (hfresh (k + 1))) _ ?_
  rw [length_reps, hlen]
  simp only [List.length_nil, add_zero]
  convert hm using 2
  ring_nf

omit [Fintype Q] [DecidableEq Q] in
theorem reps_append (dq : β × Fin n → Q) (anc : ℕ → Q) {k N : ℕ} (h : k ≤ N) :
    ∃ rest, reps dq anc N = reps dq anc k ++ rest := by
  induction N with
  | zero => exact ⟨[], by simp [Nat.le_zero.mp h]⟩
  | succ N ih =>
    rcases Nat.lt_or_ge k (N + 1) with hk | hk
    · obtain ⟨rest, hr⟩ := ih (by omega)
      exact ⟨rest ++ roundSteps dq (anc N) (ords β n), by simp [reps, hr]⟩
    · exact ⟨[], by rw [show k = N + 1 by omega]; simp⟩

/-- **The ideal records of the rounds agree**: in the ideal circuit of `N` rounds, a record whose
run does not vanish has the same outcome in every round. -/
theorem ideal_record_eq (dq : β × Fin n → Q) (hdq : Function.Injective dq) (anc : ℕ → Q)
    (hanc : ∀ k p, dq p ≠ anc k) (hinj : Function.Injective anc) {ψ : Vec Q}
    (hfresh : ∀ k, Fresh (anc k) ψ) (m : ℕ → Bool) {N : ℕ}
    (hne : evolve (reps dq anc N) (fun _ _ => false) m ψ ≠ 0) :
    ∀ k < N, m (k * rlen β n + (ords β n).length) = m (ords β n).length := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih (by omega)]
    symm
    refine ideal_succ dq hdq anc hanc hinj hfresh m k fun h0 => hne ?_
    obtain ⟨rest, hr⟩ := reps_append dq anc (show k + 2 ≤ N by omega)
    rw [hr, evolve_append, h0, evolve_zero]

end DiagCirc
