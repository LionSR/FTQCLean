/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.EnergyBarrier.Comb

/-!
# Zhao's conjecture fails for LDPC codes

For the comb code `A = Comb.checks ℓ m S` (a path of `ℓ` vertices joined to an `(m+1) × (m+1)`
grid, `S = (m+1)²`, `N = ℓ + S` bits; checks of weight at most 2, every bit in at most 4 checks)
the tensor square has energy barrier at most `2N + (m+1)(S+3)` (`Comb.barrier_tensor_le`), while
`d = N` and `E ≥ m + 1`. With `ℓ = (m+1)³`, for every `m ≥ 3`,

  `Δ(A ⊗ A) ≤ 4N < (m + 1) N ≤ min(d_a E_b, E_a d_b)`  (`Comb.barrier_tensor_lt`),

so Zhao's Conjecture 12 (arXiv:2506.19219) fails for LDPC codes by the factor `(m+1)/4`, which is
`Ω(N^{1/3})`.

## The walk

The cells `(i, j)` of the `N × N` array are added in the order of `rank`: first the rows `i < ℓ`
one after the other, then the columns `j < ℓ` below row `ℓ`, then the rows `i ≥ ℓ` of the
remaining `S × S` block. Rows and columns stay initial segments (`col_sweep`, `row_sweep`). A
line of length `h` has energy at most `1`, plus `m + 1` if `ℓ < h < N` (`Comb.energy_seg_le`);
at any time at most two rows (`card_rowLong_le`) and at most `S + 1` columns (`card_colLong_le`)
have such a length.
-/

open Finset

namespace EnergyBarrier

namespace Comb

variable {ℓ m S : ℕ}

variable (ℓ S) in
/-- The position of a cell in the walk. -/
def rank (x : Fin (ℓ + S) × Fin (ℓ + S)) : ℕ :=
  if (x.1 : ℕ) < ℓ then (ℓ + S) * x.1 + x.2
  else if (x.2 : ℕ) < ℓ then (ℓ + S) * ℓ + (S * x.2 + (x.1 - ℓ))
  else (ℓ + S) * ℓ + (S * ℓ + (S * (x.1 - ℓ) + (x.2 - ℓ)))

variable (ℓ S) in
/-- The state of the walk at time `t`. -/
def sweep (t : ℕ) : Finset (Fin (ℓ + S) × Fin (ℓ + S)) := univ.filter fun x => rank ℓ S x < t

theorem rank_of_lt {i j : Fin (ℓ + S)} (h : (i : ℕ) < ℓ) :
    rank ℓ S (i, j) = (ℓ + S) * i + j := by
  simp [rank, h]

theorem rank_of_ge_lt {i j : Fin (ℓ + S)} (h : ℓ ≤ (i : ℕ)) (h' : (j : ℕ) < ℓ) :
    rank ℓ S (i, j) = (ℓ + S) * ℓ + (S * j + (i - ℓ)) := by
  simp [rank, not_lt.2 h, h']

theorem rank_of_ge_ge {i j : Fin (ℓ + S)} (h : ℓ ≤ (i : ℕ)) (h' : ℓ ≤ (j : ℕ)) :
    rank ℓ S (i, j) = (ℓ + S) * ℓ + (S * ℓ + (S * (i - ℓ) + (j - ℓ))) := by
  simp [rank, not_lt.2 h, not_lt.2 h']

theorem rank_block (x1 x2 : Fin (ℓ + S)) :
    ((x1 : ℕ) < ℓ → rank ℓ S (x1, x2) < (ℓ + S) * ℓ) ∧
    (ℓ ≤ (x1 : ℕ) → (x2 : ℕ) < ℓ →
      (ℓ + S) * ℓ ≤ rank ℓ S (x1, x2) ∧ rank ℓ S (x1, x2) < (ℓ + S) * ℓ + S * ℓ) ∧
    (ℓ ≤ (x1 : ℕ) → ℓ ≤ (x2 : ℕ) → (ℓ + S) * ℓ + S * ℓ ≤ rank ℓ S (x1, x2) ∧
      rank ℓ S (x1, x2) < (ℓ + S) * (ℓ + S)) := by
  have h1 := x1.isLt
  have h2 := x2.isLt
  have hsq : (ℓ + S) * (ℓ + S) = (ℓ + S) * ℓ + (S * ℓ + S * S) := by ring
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_⟩
  · have := Nat.mul_add_lt_of_lt (y := 0) h2 h
    rw [rank_of_lt h]
    omega
  · have := Nat.mul_add_lt_of_lt (y := 0) (show (x1 : ℕ) - ℓ < S by omega) h'
    rw [rank_of_ge_lt h h']
    omega
  · have := Nat.mul_add_lt_of_lt (y := 0) (show (x2 : ℕ) - ℓ < S by omega)
      (show (x1 : ℕ) - ℓ < S by omega)
    rw [rank_of_ge_ge h h']
    omega

theorem rank_lt (x : Fin (ℓ + S) × Fin (ℓ + S)) : rank ℓ S x < (ℓ + S) * (ℓ + S) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨b1, b2, b3⟩ := rank_block x1 x2
  have : (ℓ + S) * ℓ ≤ (ℓ + S) * (ℓ + S) := Nat.mul_le_mul_left _ (by omega)
  have hsq : (ℓ + S) * (ℓ + S) = (ℓ + S) * ℓ + (S * ℓ + S * S) := by ring
  by_cases h : (x1 : ℕ) < ℓ
  · have := b1 h; omega
  · by_cases h' : (x2 : ℕ) < ℓ
    · have := b2 (by omega) h'; omega
    · exact (b3 (by omega) (by omega)).2

theorem rank_injective : Function.Injective (rank ℓ S) := by
  intro x y hxy
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  have hx := rank_block x1 x2
  have hy := rank_block y1 y2
  have hx1 := x1.isLt
  have hx2 := x2.isLt
  have hy1 := y1.isLt
  have hy2 := y2.isLt
  by_cases a1 : (x1 : ℕ) < ℓ <;> by_cases b1 : (y1 : ℕ) < ℓ
  · rw [rank_of_lt a1, rank_of_lt b1] at hxy
    obtain ⟨h1, h2⟩ := Nat.eq_of_mul_add_eq hx2 hy2 hxy
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · have := hx.1 a1
    by_cases b2 : (y2 : ℕ) < ℓ
    · have := (hy.2.1 (by omega) b2).1; omega
    · have := (hy.2.2 (by omega) (by omega)).1; omega
  · have := hy.1 b1
    by_cases a2 : (x2 : ℕ) < ℓ
    · have := (hx.2.1 (by omega) a2).1; omega
    · have := (hx.2.2 (by omega) (by omega)).1; omega
  · by_cases a2 : (x2 : ℕ) < ℓ <;> by_cases b2 : (y2 : ℕ) < ℓ
    · rw [rank_of_ge_lt (not_lt.1 a1) a2, rank_of_ge_lt (not_lt.1 b1) b2] at hxy
      obtain ⟨h1, h2⟩ := Nat.eq_of_mul_add_eq (K := S) (u := (x2 : ℕ)) (a := (y2 : ℕ))
        (show (x1 : ℕ) - ℓ < S by omega) (show (y1 : ℕ) - ℓ < S by omega) (by omega)
      exact Prod.ext (Fin.ext (show (x1 : ℕ) = y1 by omega)) (Fin.ext h1)
    · have := (hx.2.1 (by omega) a2).2
      have := (hy.2.2 (by omega) (by omega)).1
      omega
    · have := (hy.2.1 (by omega) b2).2
      have := (hx.2.2 (by omega) (by omega)).1
      omega
    · rw [rank_of_ge_ge (not_lt.1 a1) (not_lt.1 a2), rank_of_ge_ge (not_lt.1 b1) (not_lt.1 b2)]
        at hxy
      obtain ⟨h1, h2⟩ := Nat.eq_of_mul_add_eq (K := S) (u := (x1 : ℕ) - ℓ) (a := (y1 : ℕ) - ℓ)
        (show (x2 : ℕ) - ℓ < S by omega) (show (y2 : ℕ) - ℓ < S by omega) (by omega)
      exact Prod.ext (Fin.ext (show (x1 : ℕ) = y1 by omega)) (Fin.ext (show (x2 : ℕ) = y2 by omega))

/-- The rank grows down every column. -/
theorem rank_mono_fst {i i' j : Fin (ℓ + S)} (h : i ≤ i') : rank ℓ S (i, j) ≤ rank ℓ S (i', j) := by
  have hj := j.isLt
  have hi' := i'.isLt
  have hle : (i : ℕ) ≤ i' := h
  simp only [rank]
  by_cases a : (i : ℕ) < ℓ <;> by_cases b : (i' : ℕ) < ℓ
  · rw [ite_eq_left a, ite_eq_left b]
    have := Nat.mul_le_mul_left (ℓ + S) hle
    omega
  · have := Nat.mul_add_lt_of_lt (y := 0) hj a
    rw [ite_eq_left a, ite_eq_right b]
    split_ifs <;> omega
  · omega
  · rw [ite_eq_right a, ite_eq_right b]
    split_ifs
    · omega
    · have := Nat.mul_le_mul_left S (show (i : ℕ) - ℓ ≤ i' - ℓ by omega)
      omega

/-- The rank grows along every row. -/
theorem rank_mono_snd {i j j' : Fin (ℓ + S)} (h : j ≤ j') : rank ℓ S (i, j) ≤ rank ℓ S (i, j') := by
  have hi := i.isLt
  have hle : (j : ℕ) ≤ j' := h
  simp only [rank]
  by_cases a : (i : ℕ) < ℓ
  · rw [ite_eq_left a, ite_eq_left a]
    omega
  · rw [ite_eq_right a, ite_eq_right a]
    by_cases b : (j : ℕ) < ℓ <;> by_cases b' : (j' : ℕ) < ℓ
    · rw [ite_eq_left b, ite_eq_left b']
      have := Nat.mul_le_mul_left S hle
      omega
    · have := Nat.mul_add_lt_of_lt (y := 0) (show (i : ℕ) - ℓ < S by omega) b
      rw [ite_eq_left b, ite_eq_right b']
      omega
    · omega
    · rw [ite_eq_right b, ite_eq_right b']
      omega

theorem col_sweep (t : ℕ) (j : Fin (ℓ + S)) :
    col (sweep ℓ S t) j = seg (ℓ + S) (col (sweep ℓ S t) j).card := by
  refine eq_seg_of_downClosed fun x hx y hy => ?_
  simp only [mem_col, sweep, mem_filter, mem_univ, true_and] at hx ⊢
  exact (rank_mono_fst hy).trans_lt hx

theorem row_sweep (t : ℕ) (i : Fin (ℓ + S)) :
    row (sweep ℓ S t) i = seg (ℓ + S) (row (sweep ℓ S t) i).card := by
  refine eq_seg_of_downClosed fun x hx y hy => ?_
  simp only [mem_row, sweep, mem_filter, mem_univ, true_and] at hx ⊢
  exact (rank_mono_snd hy).trans_lt hx

theorem sum_one_add_ite_le {γ : Type*} [Fintype γ] (f : γ → ℕ) (P : γ → Prop) [DecidablePred P]
    (K : ℕ) (h : ∀ x, f x ≤ 1 + if P x then K else 0) :
    ∑ x, f x ≤ Fintype.card γ + (univ.filter P).card * K := by
  calc ∑ x, f x ≤ ∑ x, (1 + if P x then K else 0) := sum_le_sum fun x _ => h x
    _ = _ := by rw [sum_add_distrib, sum_ite, sum_const, sum_const_zero, smul_eq_mul]; simp

variable (ℓ S) in
/-- The bit `ℓ`, the first vertex of the grid. -/
def first (hS : 0 < S) : Fin (ℓ + S) := ⟨ℓ, by omega⟩

variable (ℓ S) in
/-- The last bit `N - 1`. -/
def last (hS : 0 < S) : Fin (ℓ + S) := ⟨ℓ + S - 1, by omega⟩

/-- A line of the walk is an initial segment; its energy is at most `1`, plus `m + 1` if it
contains the bit `ℓ` but not the bit `N - 1`. -/
theorem energy_line_le {T : Finset (Fin (ℓ + S))} (hS : 0 < S)
    (hT : T = seg (ℓ + S) T.card) :
    energy (checks ℓ m S) T ≤
      1 + if first ℓ S hS ∈ T ∧ last ℓ S hS ∉ T then m + 1 else 0 := by
  have hc : T.card ≤ ℓ + S := card_le_univ T |>.trans (by simp)
  have h1 : first ℓ S hS ∈ T ↔ ℓ < T.card := by
    conv_lhs => rw [hT]
    simp [first]
  have h2 : last ℓ S hS ∈ T ↔ ℓ + S - 1 < T.card := by
    conv_lhs => rw [hT]
    simp [last]
  have e := energy_seg_le (ℓ := ℓ) (m := m) (S := S) T.card
  rw [← hT] at e
  refine e.trans ?_
  simp only [h1, h2]
  split_ifs <;> omega

theorem energy_col_le (hS : 0 < S) (t : ℕ) (j : Fin (ℓ + S)) :
    energy (checks ℓ m S) (col (sweep ℓ S t) j) ≤
      1 + if rank ℓ S (first ℓ S hS, j) < t ∧ ¬ rank ℓ S (last ℓ S hS, j) < t then m + 1
        else 0 := by
  have := energy_line_le (m := m) hS (col_sweep t j)
  simpa [sweep] using this

theorem energy_row_le (hS : 0 < S) (t : ℕ) (i : Fin (ℓ + S)) :
    energy (checks ℓ m S) (row (sweep ℓ S t) i) ≤
      1 + if rank ℓ S (i, first ℓ S hS) < t ∧ ¬ rank ℓ S (i, last ℓ S hS) < t then m + 1
        else 0 := by
  have := energy_line_le (m := m) hS (row_sweep t i)
  simpa [sweep] using this

/-- At any time at most `S + 1` columns are long. -/
theorem card_colLong_le (hS : 0 < S) (t : ℕ) :
    (univ.filter fun j : Fin (ℓ + S) =>
      rank ℓ S (first ℓ S hS, j) < t ∧ ¬ rank ℓ S (last ℓ S hS, j) < t).card ≤ S + 1 := by
  set P := fun j : Fin (ℓ + S) =>
    rank ℓ S (first ℓ S hS, j) < t ∧ ¬ rank ℓ S (last ℓ S hS, j) < t
  have hsub : univ.filter P ⊆
      (univ.filter fun j : Fin (ℓ + S) => (j : ℕ) < ℓ ∧ P j) ∪
        univ.filter fun j : Fin (ℓ + S) => ℓ ≤ (j : ℕ) := by
    intro j hj
    by_cases h : (j : ℕ) < ℓ
    · exact mem_union_left _ (by simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact ⟨h, hj⟩)
    · exact mem_union_right _ (by simp only [mem_filter, mem_univ, true_and]; omega)
  have hA : (univ.filter fun j : Fin (ℓ + S) => (j : ℕ) < ℓ ∧ P j).card ≤ 1 := by
    have key : ∀ j j' : Fin (ℓ + S), (j : ℕ) < ℓ → P j → (j' : ℕ) < ℓ → P j' →
        (j' : ℕ) ≤ j := by
      intro j j' hj hPj hj' hPj'
      simp only [P, first, last] at hPj hPj'
      rw [rank_of_ge_lt (le_refl ℓ) hj', rank_of_ge_lt (show ℓ ≤ ℓ + S - 1 by omega) hj'] at hPj'
      rw [rank_of_ge_lt (le_refl ℓ) hj, rank_of_ge_lt (show ℓ ≤ ℓ + S - 1 by omega) hj] at hPj
      simp only [tsub_self] at hPj hPj'
      exact le_of_mul_add_lt (K := S) (x := 0) (y := ℓ + S - 1 - ℓ) (by omega) (by omega)
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact Fin.ext (le_antisymm (key b a hb.1 hb.2 ha.1 ha.2) (key a b ha.1 ha.2 hb.1 hb.2))
  have hB : (univ.filter fun j : Fin (ℓ + S) => ℓ ≤ (j : ℕ)).card ≤ S := by
    have := card_le_card_of_injOn (fun j : Fin (ℓ + S) => (j : ℕ) - ℓ) (t := range S)
      (fun j hj => by
        have hj' : j ∈ univ.filter fun j : Fin (ℓ + S) => ℓ ≤ (j : ℕ) := hj
        simp only [mem_filter, mem_univ, true_and] at hj'
        rw [mem_coe, mem_range]
        have := j.isLt
        dsimp only
        omega)
      (fun a ha b hb hab => by
        have ha' : a ∈ univ.filter fun j : Fin (ℓ + S) => ℓ ≤ (j : ℕ) := ha
        have hb' : b ∈ univ.filter fun j : Fin (ℓ + S) => ℓ ≤ (j : ℕ) := hb
        simp only [mem_filter, mem_univ, true_and] at ha' hb'
        exact Fin.ext (by simp only at hab; omega))
    simpa using this
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

/-- At any time at most two rows are long. -/
theorem card_rowLong_le (hS : 0 < S) (t : ℕ) :
    (univ.filter fun i : Fin (ℓ + S) =>
      rank ℓ S (i, first ℓ S hS) < t ∧ ¬ rank ℓ S (i, last ℓ S hS) < t).card ≤ 2 := by
  set P := fun i : Fin (ℓ + S) =>
    rank ℓ S (i, first ℓ S hS) < t ∧ ¬ rank ℓ S (i, last ℓ S hS) < t
  have hsub : univ.filter P ⊆
      (univ.filter fun i : Fin (ℓ + S) => (i : ℕ) < ℓ ∧ P i) ∪
        univ.filter fun i : Fin (ℓ + S) => ℓ ≤ (i : ℕ) ∧ P i := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    by_cases h : (i : ℕ) < ℓ
    · exact mem_union_left _ (by simp only [mem_filter, mem_univ, true_and]; exact ⟨h, hi⟩)
    · exact mem_union_right _ (by simp only [mem_filter, mem_univ, true_and]; exact ⟨by omega, hi⟩)
  have hA : (univ.filter fun i : Fin (ℓ + S) => (i : ℕ) < ℓ ∧ P i).card ≤ 1 := by
    have key : ∀ i i' : Fin (ℓ + S), (i : ℕ) < ℓ → P i → (i' : ℕ) < ℓ → P i' →
        (i' : ℕ) ≤ i := by
      intro i i' hi hPi hi' hPi'
      simp only [P, first, last] at hPi hPi'
      rw [rank_of_lt hi', rank_of_lt hi'] at hPi'
      rw [rank_of_lt hi, rank_of_lt hi] at hPi
      simp only at hPi hPi'
      exact le_of_mul_add_lt (K := ℓ + S) (x := ℓ) (y := ℓ + S - 1) (by omega) (by omega)
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact Fin.ext (le_antisymm (key b a hb.1 hb.2 ha.1 ha.2) (key a b ha.1 ha.2 hb.1 hb.2))
  have hB : (univ.filter fun i : Fin (ℓ + S) => ℓ ≤ (i : ℕ) ∧ P i).card ≤ 1 := by
    have key : ∀ i i' : Fin (ℓ + S), ℓ ≤ (i : ℕ) → P i → ℓ ≤ (i' : ℕ) → P i' →
        (i' : ℕ) ≤ i := by
      intro i i' hi hPi hi' hPi'
      simp only [P, first, last] at hPi hPi'
      rw [rank_of_ge_ge hi' (le_refl ℓ), rank_of_ge_ge hi' (show ℓ ≤ ℓ + S - 1 by omega)] at hPi'
      rw [rank_of_ge_ge hi (le_refl ℓ), rank_of_ge_ge hi (show ℓ ≤ ℓ + S - 1 by omega)] at hPi
      simp only [tsub_self] at hPi hPi'
      have := le_of_mul_add_lt (K := S) (u := (i' : ℕ) - ℓ) (a := (i : ℕ) - ℓ) (x := 0)
        (y := ℓ + S - 1 - ℓ) (by omega) (by omega)
      omega
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact Fin.ext (le_antisymm (key b a hb.1 hb.2 ha.1 ha.2) (key a b ha.1 ha.2 hb.1 hb.2))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

/-- Every state of the walk has energy at most `2N + (m + 1)(S + 3)`. -/
theorem energy_sweep_le (hS : 0 < S) (t : ℕ) :
    energy (tensor (checks ℓ m S) (checks ℓ m S)) (sweep ℓ S t) ≤
      2 * (ℓ + S) + (m + 1) * (S + 3) := by
  rw [energy_tensor]
  have hC := sum_one_add_ite_le _ _ (m + 1) (energy_col_le (ℓ := ℓ) (m := m) hS t)
  have hR := sum_one_add_ite_le _ _ (m + 1) (energy_row_le (ℓ := ℓ) (m := m) hS t)
  have hc := card_colLong_le (ℓ := ℓ) hS t
  have hr := card_rowLong_le (ℓ := ℓ) hS t
  simp only [Fintype.card_fin] at hC hR
  have h1 := Nat.mul_le_mul_right (m + 1) hc
  have h2 := Nat.mul_le_mul_right (m + 1) hr
  have : (S + 1) * (m + 1) + 2 * (m + 1) = (m + 1) * (S + 3) := by ring
  omega

theorem isWalk_sweep (N : ℕ) : IsWalk (sweep ℓ S) N := by
  intro t _
  refine card_le_one.2 fun x hx y hy => rank_injective ?_
  simp only [mem_symmDiff, sweep, mem_filter, mem_univ, true_and] at hx hy
  omega

/-- The tensor square of the comb code has energy barrier at most `2N + (m + 1)(S + 3)`. -/
theorem barrier_tensor_le (hS : 0 < S) :
    barrier (tensor (checks ℓ m S) (checks ℓ m S)) ≤ 2 * (ℓ + S) + (m + 1) * (S + 3) := by
  have hfull : sweep ℓ S ((ℓ + S) * (ℓ + S)) = univ := by
    ext x
    simp [sweep, rank_lt x]
  refine barrier_le ⟨sweep ℓ S, (ℓ + S) * (ℓ + S), ?_, isWalk_sweep _, ?_, ?_,
    fun t _ => energy_sweep_le hS t⟩
  · ext x; simp [sweep]
  · rw [hfull, ne_empty_iff_nonempty]
    exact ⟨(first ℓ S hS, first ℓ S hS), mem_univ _⟩
  · rw [hfull, isCodeword_tensor_iff]
    have hcu : ∀ x : Finset (Fin (ℓ + S)), x = univ → IsCodeword (checks ℓ m S) x := by
      rintro _ rfl; exact isCodeword_univ
    exact ⟨fun b => hcu _ (by ext; simp), fun a => hcu _ (by ext; simp)⟩

/-- **Zhao's conjecture fails for LDPC codes.** For `m ≥ 3`, the comb code with a path of
`ℓ = (m+1)³` vertices and an `(m+1) × (m+1)` grid (checks of weight at most 2, every bit in at most
4 checks, `N = ℓ + (m+1)²` bits) has `d E ≥ (m + 1) N`, while its tensor square has energy
barrier at most `4 N`. -/
theorem barrier_tensor_lt (hm : 3 ≤ m) :
    let A := checks ((m + 1) * (m + 1) * (m + 1)) m ((m + 1) * (m + 1))
    let N := (m + 1) * (m + 1) * (m + 1) + (m + 1) * (m + 1)
    barrier (tensor A A) ≤ 4 * N ∧ (m + 1) * N ≤ min (distance A * barrier A)
      (barrier A * distance A) ∧ barrier (tensor A A) < min (distance A * barrier A)
      (barrier A * distance A) := by
  intro A N
  have hS : 0 < (m + 1) * (m + 1) := by positivity
  have hd : distance A = N := distance_checks (by positivity)
  have hE : m + 1 ≤ barrier A := le_barrier_checks rfl (by omega)
  have hup := barrier_tensor_le (ℓ := (m + 1) * (m + 1) * (m + 1)) (m := m) hS
  have hlow : (m + 1) * N ≤ min (distance A * barrier A) (barrier A * distance A) := by
    rw [hd]
    refine le_min ?_ ?_
    · rw [mul_comm]; exact Nat.mul_le_mul_left _ hE
    · exact Nat.mul_le_mul_right _ hE
  have h4 : 2 * N + (m + 1) * ((m + 1) * (m + 1) + 3) ≤ 4 * N := by
    simp only [N]; nlinarith
  have hlt : 2 * N + (m + 1) * ((m + 1) * (m + 1) + 3) < (m + 1) * N := by
    simp only [N]; nlinarith
  exact ⟨hup.trans h4, hlow, hup.trans_lt (hlt.trans_le hlow)⟩

end Comb

end EnergyBarrier
