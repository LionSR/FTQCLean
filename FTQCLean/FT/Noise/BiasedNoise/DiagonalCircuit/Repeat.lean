/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.Meas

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

open Finset PhaseCodeThreshold PhaseRepetition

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

/-! ### The flips of the rounds -/

omit [Fintype Q] [DecidableEq Q] in
theorem flips_append_left : ∀ (ss₁ ss₂ : List (Step Q)) (acc : Q → Bool) (f : ℕ → Q → Bool)
    (j : ℕ), j < ss₁.length → flips (ss₁ ++ ss₂) acc f j = flips ss₁ acc f j
  | [], _, _, _, _, h => by simp at h
  | s :: ss₁, ss₂, acc, f, 0, _ => rfl
  | s :: ss₁, ss₂, acc, f, j + 1, h => by
    change flips (ss₁ ++ ss₂) _ _ j = flips ss₁ _ _ j
    exact flips_append_left ss₁ ss₂ _ _ j (by simpa using h)

omit [Fintype Q] [Fintype β] in
theorem roundZ_eq_false (dq : β × Fin n → Q) {a q : Q} (hqa : q ≠ a) (hdq : ∀ p, q ≠ dq p)
    (ps : List (β × Fin n)) (ρ : RoundLoc β n → Pat) (j : ℕ) : roundZ dq a ps ρ j q = false := by
  unfold roundZ
  cases j with
  | zero => simp [hqa]
  | succ j =>
    cases hps : ps[j]? <;> simp [hqa, hdq, hps]

omit [Fintype Q] in
/-- **The flip of round `k` is `roundFlip (ρ k)`.** -/
theorem toF2_flips_reps (dq : β × Fin n → Q) (anc : ℕ → Q) (hanc : ∀ k p, dq p ≠ anc k)
    (hinj : Function.Injective anc) (ρ : ℕ → RoundLoc β n → Pat) {k N : ℕ} (hk : k < N) :
    F2.ofBool (flips (reps dq anc N) (fun _ => false) (repZ dq anc ρ)
      (k * rlen β n + (ords β n).length)) = roundFlip (ρ k) := by
  obtain ⟨rest, hr⟩ := reps_append dq anc (show k + 1 ≤ N by omega)
  have hR : reps dq anc N = reps dq anc k ++ (roundSteps dq (anc k) (ords β n) ++ rest) := by
    rw [hr]; simp [reps]
  have hlenR : (roundSteps dq (anc k) (ords β n)).length = rlen β n := by
    simp [roundSteps, czList]
  rw [hR, ← length_reps dq anc k, flips_append,
    flips_append_left _ _ _ _ _ (by simp [roundSteps, czList])]
  have hget :
      (roundSteps dq (anc k) (ords β n))[(ords β n).length]? = some (.measX (anc k)) := by
    simp [roundSteps, czList]
  rw [toF2_flips_measX _ _ _ _ _ hget, toF2_accEnd]
  -- the earlier rounds leave no fault on the ancilla `anc k`
  have hprev : ∑ j ∈ range (reps dq anc k).length, F2.ofBool (repZ dq anc ρ j (anc k)) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [length_reps] at hj
    have hjk : j / rlen β n < k := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using mem_range.mp hj)
    rw [repZ, roundZ_eq_false dq (fun h => by have := hinj h; omega) (fun p h => hanc k p h.symm)]
    rfl
  have hround : ∀ j ∈ range ((ords β n).length + 1),
      repZ dq anc ρ ((reps dq anc k).length + j) (anc k) =
        roundZ dq (anc k) (ords β n) (ρ k) j (anc k) := by
    intro j hj
    have hj' : j < rlen β n := mem_range.mp hj
    have hpos : 0 < rlen β n := Nat.succ_pos _
    rw [repZ, length_reps, Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
      Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hj', Nat.mod_eq_of_lt hj', zero_add]
  rw [hprev, sum_congr rfl fun j hj => by rw [hround j hj]]
  have := toF2_flips_round dq (anc k) (hanc k) (ρ k)
  rw [toF2_flips_measX _ _ _ _ (anc k) hget] at this
  simpa [F2.ofBool] using this

/-- **A record of positive probability under the phase faults is `x + roundFlip (ρ k)` in every
round**, for one `x`: the common outcome of the rounds in the ideal circuit (the ideal value
`(-1)^x` of the measured operator, a parameter in `PhaseCodeThreshold.measOut`). The initial
state is any vector with fresh ancillas (`|+⟩` on each `anc k`). -/
theorem exists_record_eq (dq : β × Fin n → Q) (hdq : Function.Injective dq) (anc : ℕ → Q)
    (hanc : ∀ k p, dq p ≠ anc k) (hinj : Function.Injective anc) {ψ : Vec Q}
    (hfresh : ∀ k, Fresh (anc k) ψ) (ρ : ℕ → RoundLoc β n → Pat) {N : ℕ} (m : ℕ → Bool)
    (hm : prob (reps dq anc N) (repZ dq anc ρ) m ψ ≠ 0) :
    ∃ x : F2, ∀ k < N, F2.ofBool (m (k * rlen β n + (ords β n).length)) = x + roundFlip (ρ k) := by
  rw [prob_faulty] at hm
  set fl := flips (reps dq anc N) (fun _ => false) (repZ dq anc ρ)
  set m' : ℕ → Bool := fun k => xor (m k) (fl k)
  have hne : evolve (reps dq anc N) (fun _ _ => false) m' ψ ≠ 0 := by
    intro h0
    apply hm
    simp [prob, h0]
  have hid := ideal_record_eq dq hdq anc hanc hinj hfresh m' hne
  refine ⟨F2.ofBool (m' (ords β n).length), fun k hk => ?_⟩
  have hmk : m (k * rlen β n + (ords β n).length) =
      xor (m' (k * rlen β n + (ords β n).length)) (fl (k * rlen β n + (ords β n).length)) := by
    simp [m']
  rw [hmk, F2.ofBool_xor, hid k hk, toF2_flips_reps dq anc hanc hinj ρ hk]

/-- **The repeated measurement decodes to the ideal outcome** (the Born-rule form of
`PhaseCodeThreshold.measDecode_eq`, Gottesman, Section 15.7.2, p. 302). In the diagonal circuit of
`2 t + 1` rounds, with phase faults `ρ` at at most `t` locations, every record of positive
probability has majority `x`, the common outcome of the rounds in the ideal circuit. -/
theorem majority_record_eq {t : ℕ} (dq : β × Fin n → Q) (hdq : Function.Injective dq)
    (anc : ℕ → Q) (hanc : ∀ k p, dq p ≠ anc k) (hinj : Function.Injective anc) {ψ : Vec Q}
    (hfresh : ∀ k, Fresh (anc k) ψ) (ρ : MeasLoc β n t → Pat) (hρ : count ρ ≤ t)
    (m : ℕ → Bool)
    (hm : prob (reps dq anc (2 * t + 1)) (repZ dq anc fun k l =>
      if h : k < 2 * t + 1 then ρ (⟨k, h⟩, l) else 0) m ψ ≠ 0) :
    ∃ x : F2, (∀ k : Fin (2 * t + 1),
        F2.ofBool (m (k * rlen β n + (ords β n).length)) = measOut ρ x k) ∧
      majority t (fun k : Fin (2 * t + 1) => F2.ofBool (m (k * rlen β n + (ords β n).length))) =
        x := by
  obtain ⟨x, hx⟩ := exists_record_eq dq hdq anc hanc hinj hfresh _ m hm
  have hrec : ∀ k : Fin (2 * t + 1),
      F2.ofBool (m (k * rlen β n + (ords β n).length)) = measOut ρ x k := by
    intro k
    rw [hx k k.isLt, measOut]
    congr 2
    funext l
    simp [k.isLt]
  refine ⟨x, hrec, ?_⟩
  rw [show (fun k : Fin (2 * t + 1) => F2.ofBool (m (k * rlen β n + (ords β n).length))) =
    measOut ρ x from funext hrec]
  exact measDecode_eq hρ x

end DiagCirc
