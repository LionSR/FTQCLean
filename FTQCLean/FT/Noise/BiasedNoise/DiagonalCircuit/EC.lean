/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.Transversal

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
    F2.ofBool (decide (P ∧ x = 1)) = if P then x else 0 := by
  by_cases hP : P
  · simp [hP, F2.ofBool_decide]
  · simp [hP, F2.ofBool]

/-- **The `Z` faults of a round on one of its data qubits** add up to the data component of the
`CZ` fault on it. -/
theorem sum_roundZ_data (dq : β × Fin n → Q) (hdq : Function.Injective dq) {a : Q}
    (ha : ∀ p, dq p ≠ a) (ρ : RoundLoc β n → Pat) (p : β × Fin n) :
    ∑ j ∈ range (rlen β n), F2.ofBool (roundZ dq a (ords β n) ρ j (dq p)) =
      (ρ (.inr (.inl p))).1 := by
  classical
  rw [sum_range_succ']
  have h0 : roundZ dq a (ords β n) ρ 0 (dq p) = false := by simp [roundZ, ha p]
  have hs : ∀ i ∈ range (ords β n).length, F2.ofBool (roundZ dq a (ords β n) ρ (i + 1) (dq p)) =
      ((ords β n)[i]?).elim 0 fun p' => if p = p' then (ρ (.inr (.inl p'))).1 else 0 := by
    intro i hi
    rw [List.getElem?_eq_getElem (mem_range.mp hi)]
    simp only [roundZ, ha p, false_and, and_false, decide_false, Bool.xor_false,
      List.getElem?_eq_getElem (mem_range.mp hi), Option.elim_some, or_false, hdq.eq_iff]
    exact toF2_decide_and _ _
  rw [sum_congr rfl hs, sum_range_elim, sum_map_toList, h0]
  simp [F2.ofBool]

/-- **The `Z` faults of the rounds on a data qubit** add up to the sum over the rounds of the
data components of the `CZ` faults on it. -/
theorem sum_repZ_data (dq : β × Fin n → Q) (hdq : Function.Injective dq) (anc : ℕ → Q)
    (hanc : ∀ k p, dq p ≠ anc k) (ρ : ℕ → RoundLoc β n → Pat) (p : β × Fin n) :
    ∀ N, ∑ j ∈ range (N * rlen β n), F2.ofBool (repZ dq anc ρ j (dq p)) =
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
    F2.ofBool (flips ss acc f k) = F2.ofBool (flips ss acc g k) := by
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
    F2.ofBool (flips E.steps (fun _ => false) (E.Z ρ e)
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

omit [Fintype β] in
theorem roundZ_zero_pat (dq : β × Fin n → Q) (a : Q) (ps : List (β × Fin n)) (j : ℕ) (q : Q) :
    roundZ dq a ps (fun _ => 0) j q = false := by
  unfold roundZ
  cases j with
  | zero => simp
  | succ j => cases hps : ps[j]? <;> simp [hps]

/-- **The flip of the transversal measurement of data qubit `i`** is its input error plus
`ecDataFlip`: the data components of the `CZ` faults of the rounds on it and the fault of its
measurement. -/
theorem toF2_flips_data (ρ : ECLoc t → Pat) (e : Fin (2 * t + 1) → F2) (i : Fin (2 * t + 1)) :
    F2.ofBool (flips E.steps (fun _ => false) (E.Z ρ e) (nR t + i)) = e i + ecDataFlip ρ i := by
  have hget : E.steps[nR t + i]? = some (.measX (E.D i)) := by
    rw [steps, List.getElem?_append_right (by rw [length_reps_ec]; omega), length_reps_ec,
      Nat.add_sub_cancel_left]
    have hl : (i : ℕ) < (List.finRange (2 * t + 1)).length := by
      rw [List.length_finRange]; exact i.isLt
    rw [transSteps, List.map_map, List.getElem?_map, List.getElem?_eq_getElem hl]
    simp
  rw [toF2_flips_measX _ _ _ _ _ hget]
  simp only [Z, F2.ofBool_xor, sum_add_distrib]
  -- the input error
  have he : ∑ j ∈ range (nR t + i + 1), F2.ofBool (decide (j = 0 ∧ ∃ i',
    (E.D i = E.D i' ∧ e i' = 1) ∨
      (E.D i = E.A i' ∧ (ρ (.inl i')).1 = 1))) = e i := by
    rw [sum_eq_single 0 (fun j _ hj => by simp [hj, F2.ofBool]) (fun h => absurd (by simp) h)]
    have : (∃ i', (E.D i = E.D i' ∧ e i' = 1) ∨ (E.D i = E.A i' ∧ (ρ (.inl i')).1 = 1)) ↔
        e i = 1 := by
      constructor
      · rintro ⟨i', ⟨h, h'⟩ | ⟨h, -⟩⟩
        · rwa [E.hD h]
        · exact absurd h (E.hDA _ _)
      · exact fun h => ⟨i, Or.inl ⟨rfl, h⟩⟩
    simp only [true_and, this, F2.ofBool_decide]
  -- the fault of the measurement
  have hm : ∑ j ∈ range (nR t + i + 1), F2.ofBool (decide (∃ i' : Fin (2 * t + 1),
      j = nR t + i' ∧ E.D i = E.D i' ∧ (ρ (.inr (.inr i'))).1 = 1)) = (ρ (.inr (.inr i))).1 := by
    rw [sum_eq_single (nR t + i) (fun j _ hj => ?_) (fun h => absurd (self_mem_range_succ _) h)]
    · have : (∃ i' : Fin (2 * t + 1), nR t + (i : ℕ) = nR t + i' ∧ E.D i = E.D i' ∧
          (ρ (.inr (.inr i'))).1 = 1) ↔ (ρ (.inr (.inr i))).1 = 1 :=
        ⟨fun ⟨i', _, h, h'⟩ => by rwa [E.hD h], fun h => ⟨i, rfl, rfl, h⟩⟩
      simp only [this, F2.ofBool_decide]
    · have : ¬ ∃ i' : Fin (2 * t + 1), j = nR t + i' ∧ E.D i = E.D i' ∧
          (ρ (.inr (.inr i'))).1 = 1 := by
        rintro ⟨i', hj', h, -⟩
        exact hj (by rw [hj', E.hD h])
      simp [this, F2.ofBool]
  -- the rounds
  have hr : ∑ j ∈ range (nR t + i + 1), F2.ofBool (repZ E.dq E.anc (rnd ρ) j (E.D i)) =
      measData (ecRounds ρ) 0 i := by
    rw [add_assoc, sum_range_add]
    have hz : ∑ x ∈ range (i + 1), F2.ofBool (repZ E.dq E.anc (rnd ρ) (nR t + x) (E.D i)) = 0 := by
      refine sum_eq_zero fun x _ => ?_
      have hk : 2 * t + 1 ≤ (nR t + x) / rlen (Fin 2) (2 * t + 1) :=
        (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (Nat.le_add_right _ _)
      have h0 : rnd ρ ((nR t + x) / rlen (Fin 2) (2 * t + 1)) = fun _ => 0 := by
        funext l; simp [rnd, show ¬ ((nR t + x) / rlen (Fin 2) (2 * t + 1) < 2 * t + 1) by omega]
      rw [repZ, h0, roundZ_zero_pat]
      rfl
    rw [hz, add_zero]
    have hdi : E.D i = E.dq (0, i) := by simp [dq]
    rw [hdi, sum_repZ_data E.dq E.dq_injective E.anc E.dq_ne_anc (rnd ρ) (0, i)]
    rw [← Fin.sum_univ_eq_sum_range (fun k => (rnd ρ k (.inr (.inl (0, i)))).1)]
    simp only [rnd, measData, roundData, ecRounds, Finset.sum_apply]
    refine sum_congr rfl fun x _ => ?_
    simp [x.isLt]
  rw [hr, he, hm]
  simp only [ecDataFlip, F2.ofBool, Bool.false_eq_true, ↓reduceIte, zero_add]
  ring

/-- The data block as a set of qubits. -/
def dset : Finset Q := univ.image E.D

variable [Fintype Q]

/-- **The ideal records of the gadget**: with the data block in the code space and fresh
ancillas, a record whose ideal run does not vanish has equal outcomes in all rounds and equal
outcomes on all data qubits. -/
theorem ideal_ec {ψ : Vec Q} (hpd : ParDep E.dset ψ) (hfr : ∀ k, Fresh (E.anc k) ψ)
    (m : ℕ → Bool) (hne : evolve E.steps (fun _ _ => false) m ψ ≠ 0) :
    (∀ k < 2 * t + 1, m (k * rlen (Fin 2) (2 * t + 1) + (ords (Fin 2) (2 * t + 1)).length) =
        m (ords (Fin 2) (2 * t + 1)).length) ∧
      ∀ i : Fin (2 * t + 1), m (nR t + i) = m (nR t) := by
  rw [steps, evolve_append] at hne
  set φ := evolve (reps E.dq E.anc (2 * t + 1)) (fun _ _ => false) m ψ
  have hφ : φ ≠ 0 := fun h => hne (by rw [h, evolve_zero])
  refine ⟨ideal_record_eq E.dq E.dq_injective E.anc E.dq_ne_anc E.hanc hfr m hφ, fun i => ?_⟩
  have hsub : E.dset ⊆ ((ords (Fin 2) (2 * t + 1)).map E.dq).toFinset := by
    intro q hq
    obtain ⟨j, -, rfl⟩ := mem_image.mp hq
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨(0, j), by simp [ords], by simp [dq]⟩
  have hancB : ∀ k, E.anc k ∉ E.dset := fun k h => by
    obtain ⟨j, -, hj⟩ := mem_image.mp h
    exact E.hDanc j k hj
  have hpdφ : ParDep E.dset φ :=
    parDep_reps E.dq E.dq_injective E.anc E.dq_ne_anc E.hanc (Or.inl hsub) hancB hfr hpd m _
  rw [length_reps_ec] at hne
  have hlist : (List.finRange (2 * t + 1)).map E.D =
      E.D 0 :: ((List.finRange (2 * t)).map fun j => E.D j.succ) := by
    rw [List.finRange_succ]; simp
  rw [hlist] at hne
  simp only [transSteps, List.map_cons, evolve, zpat_false, stepOp] at hne
  have hD0 : E.D 0 ∈ E.dset := mem_image_of_mem _ (mem_univ _)
  have heq := ideal_trans_eq (E.D 0) hD0 (((List.finRange (2 * t)).map fun j => E.D j.succ))
    (fun q hq => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
      exact mem_image_of_mem _ (mem_univ _))
    (m (nR t + 0)) (fun k => m (nR t + (k + 1))) (hpdφ.projX hD0 _) (eig_projX _ _ _)
    (by simpa [transSteps] using hne)
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rfl
  · have := heq j (by simp)
    simpa [add_assoc] using this

/-- **The records of the error-correction gadget under phase faults.** With the data block in
the code space (`ParDep`) and fresh ancillas, every record of positive probability under the
faults `ρ` and the input errors `e` is, for some `x` and `m'` (the common outcomes of the rounds
and of the data qubits in the ideal circuit): `measOut (ecRounds ρ) x` on the rounds, and
`m' + (e i + ecDataFlip ρ i)` on the data qubits. With `ECGood ρ e` the two majorities are `x`
and `m'` (`PhaseCodeThreshold.ecM`, `PhaseCodeThreshold.ecM'`). -/
theorem ec_record (ρ : ECLoc t → Pat) (e : Fin (2 * t + 1) → F2) {ψ : Vec Q}
    (hpd : ParDep E.dset ψ) (hfr : ∀ k, Fresh (E.anc k) ψ) (m : ℕ → Bool)
    (hm : prob E.steps (E.Z ρ e) m ψ ≠ 0) :
    ∃ x m' : F2, (∀ k : Fin (2 * t + 1),
        F2.ofBool (m (k * rlen (Fin 2) (2 * t + 1) + (ords (Fin 2) (2 * t + 1)).length)) =
          measOut (ecRounds ρ) x k) ∧
      ∀ i : Fin (2 * t + 1), F2.ofBool (m (nR t + i)) = m' + (e i + ecDataFlip ρ i) := by
  rw [prob_faulty] at hm
  set fl := flips E.steps (fun _ => false) (E.Z ρ e)
  set m₀ : ℕ → Bool := fun k => xor (m k) (fl k)
  have hne : evolve E.steps (fun _ _ => false) m₀ ψ ≠ 0 := fun h0 => hm (by simp [prob, h0])
  obtain ⟨hr, hd⟩ := E.ideal_ec hpd hfr m₀ hne
  have hm' : ∀ k, m k = xor (m₀ k) (fl k) := fun k => by simp [m₀]
  refine ⟨F2.ofBool (m₀ (ords (Fin 2) (2 * t + 1)).length), F2.ofBool (m₀ (nR t)), fun k => ?_,
    fun i => ?_⟩
  · rw [hm', F2.ofBool_xor, hr k k.isLt, E.toF2_flips_round ρ e k.isLt, measOut]
    congr 2
    funext l
    simp [rnd, ecRounds, k.isLt]
  · rw [hm', F2.ofBool_xor, hd i, E.toF2_flips_data ρ e i]

end ECQ

end DiagCirc
