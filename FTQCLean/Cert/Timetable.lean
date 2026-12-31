/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Cert.SyndromeColumns
import FTQCLean.FT.Readout.Assigned
import FTQCLean.FT.Readout.Crossings

/-!
# Checking a parallel extraction timetable in the kernel

One base-`d` numeral per data qubit records the tick for each row.
Unused digits are immaterial. Three local checks suffice for a
phase-free clock with dedicated controls. They test the data ports,
control multiplicities, and relative orders of anticommuting gates.
-/

open Finset PauliReadout FTQCLean.Cert.SyndromeColumns

namespace FTQCLean.Cert.Clock

/-- Row zero is the least significant digit. -/
def slot (d v j : ℕ) := v / d ^ j % d

def busy (p : Pair) (j : ℕ) := (p.1 ||| p.2).testBit j

/-- No two active gates share a data qubit at any tick. -/
def safe (d r : ℕ) (L : List Pair) (T : List ℕ) : Bool :=
  (L.zip T).all fun u =>
    (List.range r).all fun j => (List.range j).all fun k =>
      !(busy u.1 j && busy u.1 k && slot d u.2 j == slot d u.2 k)

/-- Simultaneous gates from check `j` at tick `t`. -/
def load (d j t : ℕ) : List Pair → List ℕ → ℕ
  | p :: L, v :: T =>
    (if busy p j && slot d v j == t then 1 else 0) + load d j t L T
  | _, _ => 0

/-- Bit `k` accumulates the crossings of rows `j,k`, modulo two. -/
def flips (d j k : ℕ) : List Pair → List ℕ → ℕ
  | p :: L, v :: T =>
    (if slot d v j < slot d v k then
      (if p.2.testBit j then p.1 else 0) ^^^ (if p.1.testBit j then p.2 else 0)
     else 0) ^^^ flips d j k L T
  | _, _ => 0

variable {d r n : ℕ} {L : List Pair} {T : List ℕ}

/-- Unpack a timetable. -/
def time (hd : 0 < d) (T : List ℕ) (j : Fin r) (i : Fin n) : Fin d :=
  ⟨slot d (T[i.val]?.getD 0) j, Nat.mod_lt _ hd⟩

private theorem safe_ne (hd : 0 < d) (hl : T.length = L.length)
    (h : safe d r L T = true) (i : Fin L.length) (j k : Fin r) (hlt : k < j)
    (hj : busy (L.get i) j = true) (hk : busy (L.get i) k = true) :
    time hd T j i ≠ time hd T k i := by
  have hi : i.val < T.length := hl.symm ▸ i.isLt
  have hu : i.val < (L.zip T).length := by
    rw [List.length_zip, hl, min_self]
    exact i.isLt
  have he := List.all_eq_true.mp h _ (List.getElem_mem hu)
  have hb := List.all_eq_true.mp (List.all_eq_true.mp he _ (List.mem_range.mpr j.isLt))
    _ (List.mem_range.mpr (show k.val < j.val from hlt))
  rw [List.getElem_zip] at hb
  simp only [List.get_eq_getElem] at hj hk
  intro ht
  have h' := congrArg Fin.val ht
  simp only [time, List.getElem?_eq_getElem hi, Option.getD_some] at h'
  simp [hj, hk, h'] at hb

private theorem load_eq (hd : 0 < d) (hl : T.length = L.length) (j : Fin r) (t : Fin d) :
    load d j t L T = ∑ i : Fin L.length,
      if busy (L.get i) j ∧ time hd T j i = t then 1 else 0 := by
  induction L generalizing T with
  | nil => simp [load]
  | cons p L ih =>
    cases T with
    | nil => simp at hl
    | cons v T =>
      rw [load, ih (by simpa using hl)]
      erw [Fin.sum_univ_succ]
      simp [time, ← Fin.val_inj]

private theorem gate (a b i j : ℕ) :
    F2.ofNatBit (if a.testBit i then b else 0) j = F2.ofNatBit a i * F2.ofNatBit b j := by
  by_cases h : a.testBit i = true <;> simp [F2.ofNatBit, h]

private theorem flips_eq (hd : 0 < d) (hl : T.length = L.length) (j k : Fin r) :
    F2.ofNatBit (flips d j k L T) k = ∑ i : Fin L.length,
      if time hd T j i < time hd T k i then
        F2.ofNatBit (L.get i).2 j * F2.ofNatBit (L.get i).1 k + F2.ofNatBit (L.get i).2 k *
          F2.ofNatBit (L.get i).1 j
      else 0 := by
  induction L generalizing T with
  | nil => simp [flips]
  | cons p L ih =>
    cases T with
    | nil => simp at hl
    | cons v T =>
      rw [flips, bitAt_xor, ih (by simpa using hl)]
      erw [Fin.sum_univ_succ]
      simp only [time, Fin.mk_lt_mk, Fin.val_zero, List.getElem?_cons_zero,
        Option.getD_some, List.get_eq_getElem, List.getElem_cons_zero,
        Fin.val_succ, List.getElem?_cons_succ, List.getElem_cons_succ]
      split <;> simp [bitAt_xor, gate, mul_comm, Fin.lt_def]

variable {M : Fin r → Pauli (Fin L.length)} {a : Fin r → ℕ}

private theorem active (hm : ∀ j, (M j).toSymp = matrix r L j)
    (j : Fin r) (i : Fin L.length) : i ∈ (M j).support ↔ busy (L.get i) j = true := by
  simp only [GenPauli.support_def, hm, Symp.mem_support, matrix, Symp.Checks.rows,
    Symp.mk_inl, Symp.mk_inr, vecOfMask, bitAt_ne_zero_iff, busy,
    Nat.testBit_or, Bool.or_eq_true]

/-- Check a timetable with time-dependent availability of control wires. -/
theorem realize_ports (hm : ∀ j, (M j).toSymp = matrix r L j)
    (ha : ∀ j, 0 < a j) (hd : 0 < d) (hl : T.length = L.length)
    (hs : safe d r L T = true)
    (F : ∀ j, Fin d → Finset (Fin (a j)))
    (hc : ∀ (j : Fin r) (t : Fin d), load d j t L T ≤ #(F j t))
    (he : ∀ (j k : Fin r), j < k → (flips d j k L T).testBit k = false) :
    ∃ s : Schedule M a d, s.Even ∧ (∀ j i, s.tick (j, i) = time hd T j i) ∧
      ∀ j i, i ∈ (M j).support → (s.link j i).1 ∈ F j (s.tick (j, i)) := by
  have hh (j : Fin r) (t : Fin d) :
      #((M j).support.filter fun i => time hd T j i = t) ≤ #(F j t) := by
    have hh' : (M j).support = univ.filter (fun i => busy (L.get i) j) := by
      ext i
      simp [active hm]
    rw [hh', filter_filter, card_filter, ← load_eq hd hl]
    exact hc _ _
  have ht : Timetable M a (time hd T) := by
    constructor
    · intro j t
      exact (hh j t).trans (by simpa using card_le_univ (F j t))
    intro i j hj k hk ht
    have h₁ := (active hm j i).mp (mem_filter.mp hj).2
    have h₂ := (active hm k i).mp (mem_filter.mp hk).2
    rcases lt_trichotomy j k with h | h | h
    · exact (safe_ne hd hl hs i k j h h₂ h₁ ht.symm).elim
    · exact h
    exact (safe_ne hd hl hs i j k h h₁ h₂ ht).elim
  obtain ⟨s, h, hf⟩ := ht.realize_ports ha F hh
  refine ⟨s, ?_, h, hf⟩
  intro j k hjk
  refine Eq.trans ?_ (bitAt_eq_zero_iff.mpr (he j k hjk))
  rw [Schedule.crossing, flips_eq hd hl]
  refine sum_congr rfl fun i _ => ?_
  simp only [Schedule.tick, h]
  change (if time hd T j i < time hd T k i then (M j).toSymp.z i * (M k).toSymp.x i +
    (M k).toSymp.z i * (M j).toSymp.x i else 0) = _
  rw [hm, hm]
  rfl

/-- **Soundness of the clock certificate.** All pairs have even crossing
parity on a genuine collision-free schedule realizing the specified ticks. -/
theorem realize (hm : ∀ j, (M j).toSymp = matrix r L j)
    (ha : ∀ j, 0 < a j) (hd : 0 < d) (hl : T.length = L.length)
    (hs : safe d r L T = true)
    (hc : ∀ (j : Fin r) (t : Fin d), load d j t L T ≤ a j)
    (he : ∀ (j k : Fin r), j < k → (flips d j k L T).testBit k = false) :
    ∃ s : Schedule M a d, s.Even ∧ ∀ j i, s.tick (j, i) = time hd T j i := by
  obtain ⟨s, h, ht, _⟩ := realize_ports hm ha hd hl hs (fun _ _ => univ)
    (fun j t => by simpa using hc j t) he
  exact ⟨s, h, ht⟩

end FTQCLean.Cert.Clock
