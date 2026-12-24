/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadCSS

/-!
# The Pauli frame of the extraction circuit

`ConstantOverheadCSS` describes the errors of a syndrome extraction with one ancilla per check by
virtual flips (`secVec`): an error on a location flips the data locations and the outcomes that its
propagation table `coef` lists. This file derives that table from the gates. It pushes the errors
of one sector through the circuit step by step (`idleStep`, `gateStep`), a gate of a measured check
adding the error of its data qubit to the ancilla and a gate of an other check adding the error of
its ancilla to the data qubit, and proves that the result is the model:

* `dataFrame_eq`: the errors of the data at the beginning of a round are those of the virtual flips
  (`dataBefore`), hook errors included;
* `roundFrame_a_eq_measured`: the error on a measured ancilla before its measurement is the flip
  `measured` of its outcome;
* `dataFrame_readout`: the errors of the final readout are `readout`.

These statements hold for every assignment of steps to the gates. That the gates of a step can run
in parallel, and that the noiseless circuit measures the checks, needs the conditions on the
schedule in `FTQCLean.FT.ConstantOverheadExtractionCircuit`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Section 3 (syndrome extraction with one ancilla per generator).
-/

open Finset Matrix ConstantOverheadCircuit

namespace ConstantOverheadCSS

section Frame

variable {Q A B : Type*} [Fintype Q] [Fintype A] [Fintype B] {S T : ℕ}

/-- The errors of one sector on the data qubits, on the ancillas of the measured checks and on
those of the other checks. -/
@[ext] structure SecFrame (Q A B : Type*) where
  /-- The errors on the data. -/
  d : Q → F2
  /-- The errors on the ancillas of the measured checks. -/
  a : A → F2
  /-- The errors on the ancillas of the other checks. -/
  b : B → F2

variable (HA : Matrix A Q F2) (τA : A → Q → Fin S) (HB : Matrix B Q F2) (τB : B → Q → Fin S)
  (e : SecLoc Q A B S T → F2 × F2) (t : Fin T)

/-- The faults before step `k` of round `t` on all qubits. -/
def idleStep (k : Fin (S + 1)) (f : SecFrame Q A B) : SecFrame Q A B where
  d q := f.d q + (e (.inl (q, k, t))).1
  a j := f.a j + (e (.inr (.inl (j, k, t)))).1
  b i := f.b i + (e (.inr (.inr (.inl (i, k, t))))).1

/-- **The gates of step `k`** in the Pauli frame of the sector, each followed by its fault. A gate
of a measured check adds the error of its data qubit to the ancilla; a gate of an other check adds
the error of its ancilla to the data qubit. -/
def gateStep (k : ℕ) (f : SecFrame Q A B) : SecFrame Q A B where
  d q := f.d q + ∑ j, (if HA j q ≠ 0 ∧ (τA j q).val = k then
      (e (.inr (.inr (.inr (.inl (j, q, t)))))).1 else 0) +
    ∑ i, if HB i q ≠ 0 ∧ (τB i q).val = k then
      f.b i + (e (.inr (.inr (.inr (.inr (.inl (i, q, t))))))).1 else 0
  a j := f.a j + ∑ q, if HA j q ≠ 0 ∧ (τA j q).val = k then
      f.d q + (e (.inr (.inr (.inr (.inl (j, q, t)))))).2 else 0
  b i := f.b i + ∑ q, if HB i q ≠ 0 ∧ (τB i q).val = k then
      (e (.inr (.inr (.inr (.inr (.inl (i, q, t))))))).2 else 0

/-- **The frame of round `t` just before the gates of step `n`** (for `n = S`, just before the
measurement of the ancillas), from the data error `d₀` at the beginning of the round. -/
def roundFrame (d₀ : Q → F2) : (n : ℕ) → n < S + 1 → SecFrame Q A B
  | 0, h => idleStep e t ⟨0, h⟩ ⟨d₀, 0, 0⟩
  | n + 1, h => idleStep e t ⟨n + 1, h⟩
      (gateStep HA τA HB τB e t n (roundFrame d₀ n (Nat.lt_of_succ_lt h)))

variable {HA τA HB τB e t}

variable [DecidableEq Q] [DecidableEq A]

omit [Fintype A] [Fintype B] in
theorem mem_hookSet_iff {i : B} {k : ℕ} {t' : Fin T} {q : Q} {l : Fin (S + 1)} :
    (.inl (q, l, t) : ExtLoc Q A S T) ∈ hookSet HB τB i k t' ↔
      t' = t ∧ HB i q ≠ 0 ∧ k ≤ (τB i q).val ∧ (τB i q).succ = l := by
  rw [mem_hookSet]
  constructor
  · rintro ⟨q', ⟨h1, h2⟩, h⟩
    obtain ⟨rfl, h3, rfl⟩ : q' = q ∧ (τB i q').succ = l ∧ t' = t := by simpa using h
    exact ⟨rfl, h1, h2, h3⟩
  · rintro ⟨rfl, h1, h2, rfl⟩
    exact ⟨q, ⟨h1, h2⟩, rfl⟩

omit [Fintype A] [Fintype B] in
theorem not_mem_hookSet_inr {i : B} {k : ℕ} {t' : Fin T} {y : (A × Fin T) ⊕ Q} :
    (.inr y : ExtLoc Q A S T) ∉ hookSet HB τB i k t' := by
  simp [mem_hookSet]

/-- The virtual flip of the outcome of a measured check: all errors on its ancilla. -/
theorem secVec_outcome (j : A) : secVec HA τA HB τB e (.inr (.inl (j, t))) =
    ∑ k, (e (.inr (.inl (j, k, t)))).1 +
      ∑ q, if HA j q ≠ 0 then (e (.inr (.inr (.inr (.inl (j, q, t)))))).2 else 0 := by
  simp only [secVec, Fintype.sum_sum_type, Fintype.sum_prod_type, coef, not_mem_hookSet_inr,
    reduceCtorEq, ite_false, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, zero_add, add_zero,
    sum_const_zero, ite_self]
  congr 1
  · rw [sum_eq_single j (fun j' _ h => by simp [h.symm]) (by simp)]
    simp
  · rw [sum_eq_single j (fun j' _ h => by simp [h.symm]) (by simp)]
    refine sum_congr rfl fun q _ => ?_
    split_ifs <;> simp

/-- The error on the ancilla of the other check `i` before the gates of step `n`. -/
def ancErr (HB : Matrix B Q F2) (τB : B → Q → Fin S) (e : SecLoc Q A B S T → F2 × F2) (t : Fin T)
    (i : B) (n : ℕ) : F2 :=
  ∑ k : Fin (S + 1) with k.val ≤ n, (e (.inr (.inr (.inl (i, k, t))))).1 +
    ∑ q with HB i q ≠ 0 ∧ (τB i q).val < n, (e (.inr (.inr (.inr (.inr (.inl (i, q, t))))))).2

theorem secVec_data_zero (q : Q) :
    secVec HA τA HB τB e (.inl (q, 0, t)) = (e (.inl (q, 0, t))).1 := by
  have h0 : ∀ a : Fin S, (0 : Fin (S + 1)) ≠ a.succ := fun a => (Fin.succ_ne_zero a).symm
  simp only [secVec, Fintype.sum_sum_type, Fintype.sum_prod_type, coef, mem_hookSet_iff,
    reduceCtorEq, ite_false, Sum.inl.injEq, Prod.mk.injEq, add_zero, h0,
    Fin.succ_ne_zero, false_and, and_false, sum_const_zero, ite_self]
  rw [sum_eq_single q (fun q' _ h => by simp [h.symm]) (by simp),
    sum_eq_single 0 (fun k _ h => by simp [h.symm]) (by simp),
    sum_eq_single t (fun t' _ h => by simp [h.symm]) (by simp)]
  simp

theorem secVec_readout (q : Q) : secVec HA τA HB τB e (.inr (.inr q)) =
    (e (.inr (.inr (.inr (.inr (.inr q)))))).1 := by
  simp [secVec, Fintype.sum_sum_type, coef, not_mem_hookSet_inr]

/-- The virtual flip of a data location after the gates of step `n`: its own fault, the faults of
the gates, and the errors copied from the ancillas of the other checks. -/
theorem secVec_data_succ (q : Q) {n : ℕ} (h : n + 1 < S + 1) :
    secVec HA τA HB τB e (.inl (q, ⟨n + 1, h⟩, t)) = (e (.inl (q, ⟨n + 1, h⟩, t))).1 +
      ∑ j, (if HA j q ≠ 0 ∧ (τA j q).val = n then
        (e (.inr (.inr (.inr (.inl (j, q, t)))))).1 else 0) +
      ∑ i, if HB i q ≠ 0 ∧ (τB i q).val = n then
        ancErr HB τB e t i n + (e (.inr (.inr (.inr (.inr (.inl (i, q, t))))))).1 else 0 := by
  have hs : ∀ a : Fin S, a.succ = ⟨n + 1, h⟩ ↔ a.val = n := fun a => by simp [Fin.ext_iff]
  have hs' : ∀ a : Fin S, ⟨n + 1, h⟩ = a.succ ↔ a.val = n := fun a => by rw [eq_comm, hs]
  have h1 : (∑ x : Q × Fin (S + 1) × Fin T,
      coef HA τA HB τB (.inl x) (.inl (q, ⟨n + 1, h⟩, t)) (e (.inl x))) =
      (e (.inl (q, ⟨n + 1, h⟩, t))).1 := by
    simp [coef]
  have h2 : (∑ x : A × Fin (S + 1) × Fin T, coef HA τA HB τB (.inr (.inl x))
      (.inl (q, ⟨n + 1, h⟩, t)) (e (.inr (.inl x)))) = 0 := by
    simp [coef]
  have h3 : (∑ x : B × Fin (S + 1) × Fin T, coef HA τA HB τB (.inr (.inr (.inl x)))
      (.inl (q, ⟨n + 1, h⟩, t)) (e (.inr (.inr (.inl x))))) =
      ∑ i, if HB i q ≠ 0 ∧ (τB i q).val = n then
        ∑ k : Fin (S + 1) with k.val ≤ n, (e (.inr (.inr (.inl (i, k, t))))).1 else 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [coef, mem_hookSet_iff, hs]
    split_ifs with hc
    · rw [sum_filter]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_eq_single t (fun t' _ ht => by simp [ht]) (by simp)]
      simp [hc.1, hc.2]
    · refine sum_eq_zero fun k _ => sum_eq_zero fun t' _ => ite_eq_right ?_
      rintro ⟨-, a, -, b⟩
      exact hc ⟨a, b⟩
  have h4 : (∑ x : A × Q × Fin T, coef HA τA HB τB (.inr (.inr (.inr (.inl x))))
      (.inl (q, ⟨n + 1, h⟩, t)) (e (.inr (.inr (.inr (.inl x)))))) =
      ∑ j, if HA j q ≠ 0 ∧ (τA j q).val = n then
        (e (.inr (.inr (.inr (.inl (j, q, t)))))).1 else 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [coef, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, ite_false, add_zero, hs']
    rw [sum_eq_single q (fun q' _ hq => by simp [hq.symm]) (by simp),
      sum_eq_single t (fun t' _ ht => by simp [ht.symm]) (by simp)]
    by_cases a : HA j q = 0 <;> simp [a]
  have h5 : (∑ x : B × Q × Fin T, coef HA τA HB τB (.inr (.inr (.inr (.inr (.inl x)))))
      (.inl (q, ⟨n + 1, h⟩, t)) (e (.inr (.inr (.inr (.inr (.inl x))))))) =
      ∑ i, if HB i q ≠ 0 ∧ (τB i q).val = n then
        (e (.inr (.inr (.inr (.inr (.inl (i, q, t))))))).1 +
          ∑ q' with HB i q' ≠ 0 ∧ (τB i q').val < n,
            (e (.inr (.inr (.inr (.inr (.inl (i, q', t))))))).2 else 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (q' : Q) (t' : Fin T), coef HA τA HB τB (.inr (.inr (.inr (.inr (.inl
        (i, q', t')))))) (.inl (q, ⟨n + 1, h⟩, t)) (e (.inr (.inr (.inr (.inr (.inl
        (i, q', t'))))))) =
        (if q = q' ∧ t = t' ∧ HB i q ≠ 0 ∧ (τB i q).val = n then
          (e (.inr (.inr (.inr (.inr (.inl (i, q', t'))))))).1 else 0) +
        if t = t' ∧ (HB i q ≠ 0 ∧ (τB i q).val = n) ∧ HB i q' ≠ 0 ∧ (τB i q').val < n then
          (e (.inr (.inr (.inr (.inr (.inl (i, q', t'))))))).2 else 0 := by
      intro q' t'
      simp only [coef, Sum.inl.injEq, Prod.mk.injEq, mem_hookSet_iff, hs, hs', Nat.succ_le_iff]
      by_cases a : HB i q' = 0
      · rw [ite_eq_right (not_not.2 a), ite_eq_right (by rintro ⟨rfl, -, b, -⟩; exact b a),
          ite_eq_right (by rintro ⟨-, -, b, -⟩; exact b a), add_zero]
      · rw [ite_eq_left a]
        congr 1
        · refine if_congr ⟨?_, ?_⟩ rfl rfl
          · rintro ⟨rfl, b, c⟩
            exact ⟨rfl, c, a, b⟩
          · rintro ⟨rfl, c, -, b⟩
            exact ⟨rfl, b, c⟩
        · refine if_congr ⟨?_, ?_⟩ rfl rfl
          · rintro ⟨b, c, d, f⟩
            exact ⟨b.symm, ⟨c, f⟩, a, f ▸ d⟩
          · rintro ⟨b, ⟨c, f⟩, -, d⟩
            exact ⟨b.symm, c, f ▸ d, f⟩
    simp only [hsplit, sum_add_distrib]
    have e1 : (∑ q', ∑ t', if q = q' ∧ t = t' ∧ HB i q ≠ 0 ∧ (τB i q).val = n then
        (e (.inr (.inr (.inr (.inr (.inl (i, q', t'))))))).1 else 0) =
        if HB i q ≠ 0 ∧ (τB i q).val = n then
          (e (.inr (.inr (.inr (.inr (.inl (i, q, t))))))).1 else 0 := by
      rw [sum_eq_single q (fun q' _ hq => by simp [hq.symm]) (by simp),
        sum_eq_single t (fun t' _ ht => by simp [ht.symm]) (by simp)]
      simp
    have e2 : (∑ q', ∑ t', if t = t' ∧ (HB i q ≠ 0 ∧ (τB i q).val = n) ∧ HB i q' ≠ 0 ∧
        (τB i q').val < n then (e (.inr (.inr (.inr (.inr (.inl (i, q', t'))))))).2 else 0) =
        if HB i q ≠ 0 ∧ (τB i q).val = n then ∑ q' with HB i q' ≠ 0 ∧ (τB i q').val < n,
          (e (.inr (.inr (.inr (.inr (.inl (i, q', t))))))).2 else 0 := by
      split_ifs with hc
      · rw [sum_filter]
        refine sum_congr rfl fun q' _ => ?_
        rw [sum_eq_single t (fun t' _ ht => by simp [ht.symm]) (by simp)]
        exact if_congr ⟨fun h => h.2.2, fun h => ⟨rfl, hc, h⟩⟩ rfl rfl
      · exact sum_eq_zero fun q' _ => sum_eq_zero fun t' _ => ite_eq_right fun h => hc h.2.1
    rw [e1, e2]
    split_ifs <;> simp
  have h6 : (∑ x : Q, coef HA τA HB τB (.inr (.inr (.inr (.inr (.inr x)))))
      (.inl (q, ⟨n + 1, h⟩, t)) (e (.inr (.inr (.inr (.inr (.inr x))))))) = 0 := by
    simp [coef]
  simp only [secVec, Fintype.sum_sum_type]
  have h7 : (∑ i, if HB i q ≠ 0 ∧ (τB i q).val = n then
      ancErr HB τB e t i n + (e (.inr (.inr (.inr (.inr (.inl (i, q, t))))))).1 else 0) =
      (∑ i, if HB i q ≠ 0 ∧ (τB i q).val = n then
        ∑ k : Fin (S + 1) with k.val ≤ n, (e (.inr (.inr (.inl (i, k, t))))).1 else 0) +
      ∑ i, if HB i q ≠ 0 ∧ (τB i q).val = n then
        (e (.inr (.inr (.inr (.inr (.inl (i, q, t))))))).1 +
          ∑ q' with HB i q' ≠ 0 ∧ (τB i q').val < n,
            (e (.inr (.inr (.inr (.inr (.inl (i, q', t))))))).2 else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold ancErr
    split_ifs
    · ring
    · simp
  rw [h1, h2, h3, h4, h5, h6, h7]
  ring

theorem filter_le_succ {n : ℕ} (h : n + 1 < S + 1) :
    (univ.filter fun k : Fin (S + 1) => k.val ≤ n + 1) =
      insert ⟨n + 1, h⟩ (univ.filter fun k : Fin (S + 1) => k.val ≤ n) := by
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

theorem sum_le_succ {n : ℕ} (h : n + 1 < S + 1) (f : Fin (S + 1) → F2) :
    ∑ k with k.val ≤ n + 1, f k = ∑ k with k.val ≤ n, f k + f ⟨n + 1, h⟩ := by
  rw [filter_le_succ h, sum_insert (by simp), add_comm]

theorem sum_le_zero (h : 0 < S + 1) (f : Fin (S + 1) → F2) :
    ∑ k with k.val ≤ 0, f k = f ⟨0, h⟩ := by
  have : (univ.filter fun k : Fin (S + 1) => k.val ≤ 0) = {⟨0, h⟩} := by
    ext k
    rw [mem_filter, mem_singleton, Fin.ext_iff]
    exact ⟨fun hk => Nat.le_zero.1 hk.2, fun hk => ⟨mem_univ _, hk.le⟩⟩
  rw [this, sum_singleton]

omit [DecidableEq Q] in
/-- A sum over the gates before step `n + 1`. -/
theorem sum_lt_succ {P : Q → Prop} [DecidablePred P] (τ : Q → Fin S) (n : ℕ) (f : Q → F2) :
    ∑ q with P q ∧ (τ q).val < n + 1, f q =
      ∑ q with P q ∧ (τ q).val < n, f q + ∑ q, if P q ∧ (τ q).val = n then f q else 0 := by
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : P q
  · rcases lt_trichotomy (τ q).val n with h' | h' | h'
    · simp [h, h', h'.ne, Nat.lt_succ_of_lt h']
    · simp [h, h']
    · simp [h, h'.ne', h'.not_gt, show ¬ (τ q).val < n + 1 by omega]
  · simp [h]

omit [DecidableEq Q] [DecidableEq A] in
/-- The frame of the other ancillas. -/
theorem roundFrame_b (d₀ : Q → F2) (n : ℕ) (h : n < S + 1) (i : B) :
    (roundFrame HA τA HB τB e t d₀ n h).b i = ancErr HB τB e t i n := by
  induction n with
  | zero =>
    rw [ancErr, sum_le_zero h]
    simp [roundFrame, idleStep]
  | succ n ih =>
    rw [roundFrame, idleStep, gateStep]
    simp only
    rw [ih, ancErr, ancErr, sum_le_succ h, sum_lt_succ (P := fun q => HB i q ≠ 0) (τB i)]
    ring

/-- **The error of the data during a round** is the one at its beginning and the virtual flips of
the model up to the current step. -/
theorem roundFrame_d (d₀ : Q → F2) (n : ℕ) (h : n < S + 1) (q : Q) :
    (roundFrame HA τA HB τB e t d₀ n h).d q =
      d₀ q + ∑ k : Fin (S + 1) with k.val ≤ n, secVec HA τA HB τB e (.inl (q, k, t)) := by
  induction n with
  | zero =>
    rw [sum_le_zero h]
    exact congrArg (d₀ q + ·) (secVec_data_zero q).symm
  | succ n ih =>
    rw [roundFrame, idleStep, gateStep]
    simp only [roundFrame_b]
    rw [ih, sum_le_succ h, secVec_data_succ q h]
    ring

/-- The frame of the measured ancillas. -/
theorem roundFrame_a (d₀ : Q → F2) (n : ℕ) (h : n < S + 1) (j : A) :
    (roundFrame HA τA HB τB e t d₀ n h).a j =
      ∑ k : Fin (S + 1) with k.val ≤ n, (e (.inr (.inl (j, k, t)))).1 +
        ∑ q with HA j q ≠ 0 ∧ (τA j q).val < n,
          ((d₀ q + ∑ k : Fin (S + 1) with k.val ≤ (τA j q).val,
            secVec HA τA HB τB e (.inl (q, k, t))) +
              (e (.inr (.inr (.inr (.inl (j, q, t)))))).2) := by
  induction n with
  | zero =>
    rw [sum_le_zero h]
    simp [roundFrame, idleStep]
  | succ n ih =>
    rw [roundFrame, idleStep, gateStep]
    simp only
    rw [ih, sum_le_succ h, sum_lt_succ (P := fun q => HA j q ≠ 0) (τA j)]
    have hc : (∑ q, if HA j q ≠ 0 ∧ (τA j q).val = n then
        (roundFrame HA τA HB τB e t d₀ n (Nat.lt_of_succ_lt h)).d q +
          (e (.inr (.inr (.inr (.inl (j, q, t)))))).2 else 0) =
        ∑ q, if HA j q ≠ 0 ∧ (τA j q).val = n then
          ((d₀ q + ∑ k : Fin (S + 1) with k.val ≤ (τA j q).val,
            secVec HA τA HB τB e (.inl (q, k, t))) +
              (e (.inr (.inr (.inr (.inl (j, q, t)))))).2) else 0 := by
      refine sum_congr rfl fun q _ => ?_
      split_ifs with hq
      · rw [roundFrame_d, hq.2]
      · rfl
    rw [hc]
    ring

/-- **The errors on the measured ancillas before their measurement**, from the data error `d₀` at
the beginning of the round: the data errors at the times of the gates and the virtual flip of the
outcome. -/
theorem roundFrame_a_last (d₀ : Q → F2) (j : A) :
    (roundFrame HA τA HB τB e t d₀ S (Nat.lt_succ_self S)).a j =
      (∑ q, HA j q * (d₀ q + ∑ k : Fin (S + 1) with k.val ≤ (τA j q).val,
        secVec HA τA HB τB e (.inl (q, k, t)))) + secVec HA τA HB τB e (.inr (.inl (j, t))) := by
  rw [roundFrame_a, secVec_outcome, filter_true_of_mem fun k _ => Nat.le_of_lt_succ k.isLt,
    sum_filter, add_left_comm, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  have h2 : HA j q = 0 ∨ HA j q = 1 := by
    generalize HA j q = a
    revert a
    decide
  rcases h2 with h | h
  · simp [h]
  · simp [h]

variable (HA τA HB τB e) in
/-- **The error of the data at the beginning of round `n`** when the rounds run one after the
other, from an error-free state. -/
def dataFrame : ℕ → Q → F2
  | 0 => 0
  | n + 1 => if h : n < T then
      (roundFrame HA τA HB τB e ⟨n, h⟩ (dataFrame n) S (Nat.lt_succ_self S)).d else dataFrame n

/-- **The data errors of the circuit are those of the model**, hook errors included. -/
theorem dataFrame_eq (n : ℕ) (hn : n ≤ T) :
    dataFrame HA τA HB τB e n = dataBefore (secVec HA τA HB τB e) n := by
  induction n with
  | zero => exact funext fun q => (dataBefore_zero _ q).symm
  | succ n ih =>
    funext q
    rw [dataFrame, dite_eq_left (Nat.lt_of_succ_le hn), roundFrame_d, ih (Nat.le_of_succ_le hn),
      dataBefore_succ _ ⟨n, hn⟩ q, roundFlip,
      filter_true_of_mem fun k _ => Nat.le_of_lt_succ k.isLt]

/-- **The outcomes of the circuit are those of the model**: the error on the ancilla of a measured
check just before its measurement in round `t` is the flip `measured` of its outcome. -/
theorem roundFrame_a_eq_measured (t : Fin T) (j : A) :
    (roundFrame HA τA HB τB e t (dataFrame HA τA HB τB e t.val) S (Nat.lt_succ_self S)).a j =
      measured HA τA (secVec HA τA HB τB e) t j := by
  rw [roundFrame_a_last, measured, dataFrame_eq _ t.isLt.le]

/-- **The outcomes of the final readout of the data** are those of the model. -/
theorem dataFrame_readout (q : Q) :
    dataFrame HA τA HB τB e T q + (e (.inr (.inr (.inr (.inr (.inr q)))))).1 =
      readout (secVec HA τA HB τB e) q := by
  rw [readout, dataFrame_eq T le_rfl, secVec_readout]

end Frame

end ConstantOverheadCSS
