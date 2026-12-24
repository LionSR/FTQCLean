/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.EnergyBarrier.ParityChain

/-!
# Zhao's conjecture on the energy barrier of tensor product codes is false

G. Zhao (arXiv:2506.19219, Conjecture 12) conjectures that for any two classical codes with
distances `d_a, d_b` and energy barriers `E_a, E_b`, the tensor product code has energy barrier

  `Δ(δ_a ⊗ δ_b) ≥ min(d_a E_b, E_a d_b)`,

and proves only `Δ ≥ min(d_a, d_b)` (Lemma 11; `EnergyBarrier.min_distance_le_barrier_tensor`).
Conditional on the conjecture, Zhao derives energy barriers `min_{ℓ≠m} d_ℓ E_m` for the logical
operators of 3D and 4D hypergraph product codes (Sec. IV–V).

We show that the conjecture fails by an unbounded factor, and that Lemma 11 is tight up to a
factor 4. For odd `n` let `A` be the code `ParityChain.checks n` on `L = n + 1` bits: the
repetition code with its chain checks, the all-bits check and the complements of the chain checks.
Its distance and its energy barrier are both `L`, so the conjecture asserts `Δ(A ⊗ A) ≥ L²`. But

  `L ≤ Δ(A ⊗ A) ≤ 4L + 4`  (`barrier_tensor_le`, `le_barrier_tensor`).

## The walk

Order the cells `(i, j)` of the `L × L` array by pairs of rows, and inside a pair of rows by
`2 × 2` blocks, cells `(0,0), (0,1), (1,0), (1,1)` of a block in this order (`rank`), and add
them one at a time (`sweep`). Every row and every column of every state is an initial segment,
so its energy is `L` if its length is odd and at most `2` otherwise. At most two lines have odd
length at any time (one row and one column, or two columns of the current block), and at most
two rows are neither empty nor full. Hence the energy stays at most `2L + 2L + 4`.

The rectangular walk of Zhao's upper bound fills the array row by row; at odd times all `L`
columns have odd length and the energy is about `L²`. A staircase walk keeps the columns at
different heights, so that only a few columns pay the peak energy of `A` at once.

Exhaustive search over random parity-check matrices also gives small counterexamples; the
smallest found has `A = B` the repetition code of length 4 with checks `{0,1}, {1,3}, {0,1,2,3}`,
`d = 4`, `E = 2`, and `Δ(A ⊗ A) = 6 < 8` (not formalized; the family above covers `L ≥ 6`).
-/

open Finset

namespace EnergyBarrier

/-- **Zhao's conjecture** (arXiv:2506.19219, Conjecture 12): for any two classical codes with a
nonzero codeword, `Δ(δ_a ⊗ δ_b) ≥ min(d_a E_b, E_a d_b)`. It is false: `not_zhaoConjecture`. -/
def ZhaoConjecture : Prop :=
  ∀ (α ι β κ : Type) [Fintype α] [DecidableEq α] [Fintype ι] [Fintype β] [DecidableEq β]
    [Fintype κ] (Ha : ι → Finset α) (Hb : κ → Finset β), HasCodeword Ha → HasCodeword Hb →
    min (distance Ha * barrier Hb) (barrier Ha * distance Hb) ≤ barrier (tensor Ha Hb)

namespace ParityChain

variable {n : ℕ}

/-- `2L u + x < 2L a + y` for remainders `x, y < 2L`. -/
theorem mul_add_lt_mul_add_iff {K u a x y : ℕ} (hx : x < K) (hy : y < K) :
    K * u + x < K * a + y ↔ u < a ∨ (u = a ∧ x < y) := by
  rcases lt_trichotomy u a with h | rfl | h
  · have : K * (u + 1) ≤ K * a := Nat.mul_le_mul_left _ h
    rw [mul_add, mul_one] at this
    constructor
    · intro _; exact Or.inl h
    · intro _; omega
  · omega
  · have : K * (a + 1) ≤ K * u := Nat.mul_le_mul_left _ h
    rw [mul_add, mul_one] at this
    constructor
    · intro _; omega
    · rintro (h' | ⟨h', _⟩) <;> omega

/-- The position of a cell in the sweep: pairs of rows, then `2 × 2` blocks, then the order
`(0,0), (0,1), (1,0), (1,1)` inside a block. -/
def rank (n : ℕ) (x : Fin (n + 1) × Fin (n + 1)) : ℕ :=
  2 * (n + 1) * ((x.1 : ℕ) / 2) + (4 * ((x.2 : ℕ) / 2) + 2 * ((x.1 : ℕ) % 2) + (x.2 : ℕ) % 2)

/-- The state of the sweep at time `t`: the cells of rank less than `t`. -/
def sweep (n t : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) := univ.filter fun x => rank n x < t

theorem mem_sweep (hn : Odd n) (t : ℕ) (x : Fin (n + 1) × Fin (n + 1)) :
    x ∈ sweep n t ↔ (x.1 : ℕ) / 2 < t / (2 * (n + 1)) ∨ ((x.1 : ℕ) / 2 = t / (2 * (n + 1)) ∧
      4 * ((x.2 : ℕ) / 2) + 2 * ((x.1 : ℕ) % 2) + (x.2 : ℕ) % 2 < t % (2 * (n + 1))) := by
  obtain ⟨k, rfl⟩ := hn
  have h2 := x.2.isLt
  rw [sweep, mem_filter]
  simp only [mem_univ, true_and, rank]
  conv_lhs => rw [← Nat.div_add_mod t (2 * (2 * k + 1 + 1))]
  exact mul_add_lt_mul_add_iff (K := 2 * (2 * k + 1 + 1)) (by omega) (Nat.mod_lt _ (by omega))

/-- The time `t ≤ L²` splits as `t = 2L a + s` with `a < L / 2`, or `a = L / 2` and `s = 0`. -/
theorem div_lt_or (hn : Odd n) {t : ℕ} (ht : t ≤ (n + 1) * (n + 1)) :
    2 * (t / (2 * (n + 1))) < n + 1 ∨
      (2 * (t / (2 * (n + 1))) = n + 1 ∧ t % (2 * (n + 1)) = 0) := by
  obtain ⟨k, rfl⟩ := hn
  have hdm := Nat.div_add_mod t (2 * (2 * k + 1 + 1))
  set a := t / (2 * (2 * k + 1 + 1))
  set s := t % (2 * (2 * k + 1 + 1))
  have hsq : (2 * k + 1 + 1) * (2 * k + 1 + 1) = 2 * (2 * k + 1 + 1) * (k + 1) := by ring
  rcases Nat.lt_or_ge a (k + 1) with h | h
  · left; omega
  · have : 2 * (2 * k + 1 + 1) * (k + 1) ≤ 2 * (2 * k + 1 + 1) * a := Nat.mul_le_mul_left _ h
    right
    have : a ≤ k + 1 := by
      by_contra h'
      have : 2 * (2 * k + 1 + 1) * (k + 2) ≤ 2 * (2 * k + 1 + 1) * a :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    constructor
    · omega
    · have ha : a = k + 1 := by omega
      rw [ha] at hdm
      omega

/-- The height of column `j` at time `2L a + s`. -/
def colLen (a s : ℕ) (j : ℕ) : ℕ :=
  if j / 2 < s / 4 then 2 * a + 2
  else if j / 2 = s / 4 then
    2 * a + (if j % 2 = 0 then (if 1 ≤ s % 4 then 1 else 0) + (if 3 ≤ s % 4 then 1 else 0)
      else if 2 ≤ s % 4 then 1 else 0)
  else 2 * a

/-- The length of row `i` at time `2L a + s`. -/
def rowLen (n a s : ℕ) (i : ℕ) : ℕ :=
  if i / 2 < a then n + 1
  else if i / 2 = a then
    2 * (s / 4) + (if i % 2 = 0 then (if 1 ≤ s % 4 then 1 else 0) + (if 2 ≤ s % 4 then 1 else 0)
      else if s % 4 = 3 then 1 else 0)
  else 0

theorem col_sweep (hn : Odd n) (t : ℕ) (j : Fin (n + 1)) :
    col (sweep n t) j = pre n (colLen (t / (2 * (n + 1))) (t % (2 * (n + 1))) j) := by
  ext i
  rw [mem_col, mem_sweep hn]
  rw [pre, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, colLen]
  generalize t / (2 * (n + 1)) = a
  generalize t % (2 * (n + 1)) = s
  split_ifs <;> omega

theorem row_sweep (hn : Odd n) (t : ℕ) (i : Fin (n + 1)) :
    row (sweep n t) i = pre n (rowLen n (t / (2 * (n + 1))) (t % (2 * (n + 1))) i) := by
  ext j
  have := j.isLt
  rw [mem_row, mem_sweep hn]
  rw [pre, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, rowLen]
  generalize t / (2 * (n + 1)) = a
  generalize t % (2 * (n + 1)) = s
  split_ifs <;> omega

/-- The energy of an initial segment as a function of its length. -/
def segEnergy (n h : ℕ) : ℕ := if Odd h then n + 1 else if h = 0 ∨ h = n + 1 then 0 else 2

/-- At most one index `j` has given `j / 2` and `j % 2`. -/
theorem card_filter_div_mod_le_one (b r : ℕ) (P : Prop) [Decidable P] :
    (univ.filter fun j : Fin (n + 1) => (j : ℕ) / 2 = b ∧ (j : ℕ) % 2 = r ∧ P).card ≤
      if P then 1 else 0 := by
  split_ifs with hP
  · refine card_le_one.2 fun i hi j hj => ?_
    simp only [mem_filter, mem_univ, true_and] at hi hj
    exact Fin.ext (by omega)
  · simp [hP]

theorem sum_ite_le (P : Fin (n + 1) → Prop) [DecidablePred P] (K : ℕ) :
    ∑ j, (if P j then K else 0) = (univ.filter P).card * K := by
  rw [sum_ite, sum_const, sum_const_zero, smul_eq_mul, add_zero]

theorem colLen_le (hn : Odd n) {a s : ℕ} (hbd : 2 * a < n + 1 ∨ (2 * a = n + 1 ∧ s = 0))
    (hs : s < 2 * (n + 1)) (j : ℕ) :
    colLen a s j ≤ n + 1 ∧ segEnergy n (colLen a s j) ≤
      2 + (if j / 2 = s / 4 ∧ j % 2 = 0 ∧ (s % 4 = 1 ∨ s % 4 = 2) then n + 1 else 0) +
        (if j / 2 = s / 4 ∧ j % 2 = 1 ∧ (s % 4 = 2 ∨ s % 4 = 3) then n + 1 else 0) := by
  obtain ⟨k, rfl⟩ := hn
  simp only [colLen, segEnergy, Nat.odd_iff]
  split_ifs <;> omega

theorem rowLen_le (hn : Odd n) {a s : ℕ} (hs : s < 2 * (n + 1)) (i : ℕ) :
    rowLen n a s i ≤ n + 1 ∧ segEnergy n (rowLen n a s i) ≤
      (if i / 2 = a ∧ i % 2 = 0 ∧ True then 2 else 0) +
        (if i / 2 = a ∧ i % 2 = 1 ∧ True then 2 else 0) +
        (if i / 2 = a ∧ i % 2 = 0 ∧ s % 4 = 1 then n + 1 else 0) +
        (if i / 2 = a ∧ i % 2 = 1 ∧ s % 4 = 3 then n + 1 else 0) := by
  obtain ⟨k, rfl⟩ := hn
  simp only [rowLen, segEnergy, Nat.odd_iff, and_true]
  split_ifs <;> first | omega | contradiction

/-- The energy of every state of the sweep is at most `4L + 4`. -/
theorem energy_sweep_le (hn : Odd n) {t : ℕ} (ht : t ≤ (n + 1) * (n + 1)) :
    energy (tensor (checks n) (checks n)) (sweep n t) ≤ 4 * (n + 1) + 4 := by
  have hbd := div_lt_or hn ht
  have hsl : t % (2 * (n + 1)) < 2 * (n + 1) := Nat.mod_lt _ (by omega)
  rw [energy_tensor]
  set a := t / (2 * (n + 1)) with ha
  set s := t % (2 * (n + 1)) with hs
  have hC : ∑ j : Fin (n + 1), energy (checks n) (col (sweep n t) j) ≤ ∑ j : Fin (n + 1),
      (2 + (if (j : ℕ) / 2 = s / 4 ∧ (j : ℕ) % 2 = 0 ∧ (s % 4 = 1 ∨ s % 4 = 2) then n + 1
        else 0) +
        (if (j : ℕ) / 2 = s / 4 ∧ (j : ℕ) % 2 = 1 ∧ (s % 4 = 2 ∨ s % 4 = 3) then n + 1
          else 0)) := by
    refine sum_le_sum fun j _ => ?_
    rw [col_sweep hn]
    obtain ⟨h1, h2⟩ := colLen_le hn hbd hsl (j : ℕ)
    exact (energy_pre_le h1).trans h2
  have hR : ∑ i : Fin (n + 1), energy (checks n) (row (sweep n t) i) ≤ ∑ i : Fin (n + 1),
      ((if (i : ℕ) / 2 = a ∧ (i : ℕ) % 2 = 0 ∧ True then 2 else 0) +
        (if (i : ℕ) / 2 = a ∧ (i : ℕ) % 2 = 1 ∧ True then 2 else 0) +
        (if (i : ℕ) / 2 = a ∧ (i : ℕ) % 2 = 0 ∧ s % 4 = 1 then n + 1 else 0) +
        (if (i : ℕ) / 2 = a ∧ (i : ℕ) % 2 = 1 ∧ s % 4 = 3 then n + 1 else 0)) := by
    refine sum_le_sum fun i _ => ?_
    rw [row_sweep hn]
    obtain ⟨h1, h2⟩ := rowLen_le hn (a := a) hsl (i : ℕ)
    exact (energy_pre_le h1).trans h2
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    sum_ite_le] at hC hR
  clear_value a s
  have q1 := card_filter_div_mod_le_one (n := n) (s / 4) 0 (s % 4 = 1 ∨ s % 4 = 2)
  have q2 := card_filter_div_mod_le_one (n := n) (s / 4) 1 (s % 4 = 2 ∨ s % 4 = 3)
  have r1 := card_filter_div_mod_le_one (n := n) a 0 True
  have r2 := card_filter_div_mod_le_one (n := n) a 1 True
  have r3 := card_filter_div_mod_le_one (n := n) a 0 (s % 4 = 1)
  have r4 := card_filter_div_mod_le_one (n := n) a 1 (s % 4 = 3)
  generalize (univ.filter fun j : Fin (n + 1) => (j : ℕ) / 2 = s / 4 ∧ (j : ℕ) % 2 = 0 ∧
    (s % 4 = 1 ∨ s % 4 = 2)).card = x1 at hC q1
  generalize (univ.filter fun j : Fin (n + 1) => (j : ℕ) / 2 = s / 4 ∧ (j : ℕ) % 2 = 1 ∧
    (s % 4 = 2 ∨ s % 4 = 3)).card = x2 at hC q2
  generalize (univ.filter fun i : Fin (n + 1) => (i : ℕ) / 2 = a ∧ (i : ℕ) % 2 = 0 ∧
    True).card = y1 at hR r1
  generalize (univ.filter fun i : Fin (n + 1) => (i : ℕ) / 2 = a ∧ (i : ℕ) % 2 = 1 ∧
    True).card = y2 at hR r2
  generalize (univ.filter fun i : Fin (n + 1) => (i : ℕ) / 2 = a ∧ (i : ℕ) % 2 = 0 ∧
    s % 4 = 1).card = y3 at hR r3
  generalize (univ.filter fun i : Fin (n + 1) => (i : ℕ) / 2 = a ∧ (i : ℕ) % 2 = 1 ∧
    s % 4 = 3).card = y4 at hR r4
  have hsum : x1 + x2 + y3 + y4 ≤ 2 := by
    have : s % 4 < 4 := Nat.mod_lt _ (by omega)
    split_ifs at q1 q2 r3 r4 <;> omega
  have hmul : x1 * (n + 1) + x2 * (n + 1) + y3 * (n + 1) + y4 * (n + 1) ≤ 2 * (n + 1) := by
    rw [← add_mul, ← add_mul, ← add_mul]
    exact Nat.mul_le_mul_right _ hsum
  simp only [ite_true] at r1 r2
  omega

theorem sweep_zero : sweep n 0 = ∅ := by
  ext x; simp [sweep]

theorem sweep_full (hn : Odd n) : sweep n ((n + 1) * (n + 1)) = univ := by
  ext x
  simp only [mem_univ, iff_true, mem_sweep hn]
  have h1 := x.1.isLt
  obtain ⟨k, rfl⟩ := hn
  have : (2 * k + 1 + 1) * (2 * k + 1 + 1) = 2 * (2 * k + 1 + 1) * (k + 1) := by ring
  rw [this, Nat.mul_div_cancel_left _ (by omega)]
  left
  omega

theorem rank_injective (hn : Odd n) : Function.Injective (rank n) := by
  intro x y hxy
  obtain ⟨k, rfl⟩ := hn
  have hx2 := x.2.isLt
  have hy2 := y.2.isLt
  have hx1 := x.1.isLt
  have hy1 := y.1.isLt
  simp only [rank] at hxy
  have hK : 0 < 2 * (2 * k + 1 + 1) := by omega
  have hrx : 4 * ((x.2 : ℕ) / 2) + 2 * ((x.1 : ℕ) % 2) + (x.2 : ℕ) % 2 < 2 * (2 * k + 1 + 1) := by
    omega
  have hry : 4 * ((y.2 : ℕ) / 2) + 2 * ((y.1 : ℕ) % 2) + (y.2 : ℕ) % 2 < 2 * (2 * k + 1 + 1) := by
    omega
  have hd := congrArg (· / (2 * (2 * k + 1 + 1))) hxy
  have hm := congrArg (· % (2 * (2 * k + 1 + 1))) hxy
  simp only [Nat.mul_add_div hK, Nat.div_eq_of_lt hrx, Nat.div_eq_of_lt hry,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hrx, Nat.mod_eq_of_lt hry, add_zero] at hd hm
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem isWalk_sweep (hn : Odd n) (N : ℕ) : IsWalk (sweep n) N := by
  intro t _
  refine card_le_one.2 fun x hx y hy => rank_injective hn ?_
  simp only [mem_symmDiff, sweep, mem_filter, mem_univ, true_and] at hx hy
  omega

/-- The tensor product of the code with itself has energy barrier at most `4L + 4`. -/
theorem barrier_tensor_le (hn : Odd n) :
    barrier (tensor (checks n) (checks n)) ≤ 4 * (n + 1) + 4 := by
  refine barrier_le ⟨sweep n, (n + 1) * (n + 1), sweep_zero, isWalk_sweep hn _, ?_, ?_,
    fun t ht => energy_sweep_le hn ht⟩
  · rw [sweep_full hn]
    exact univ_nonempty.ne_empty
  · rw [sweep_full hn, isCodeword_tensor_iff]
    have hcu : ∀ x : Finset (Fin (n + 1)), x = univ → IsCodeword (checks n) x := by
      rintro _ rfl; exact isCodeword_univ hn
    exact ⟨fun b => hcu _ (by ext; simp), fun a => hcu _ (by ext; simp)⟩

/-- Zhao's Lemma 11 for this code: the energy barrier of the tensor product is at least `L`. -/
theorem le_barrier_tensor (hn : Odd n) : n + 1 ≤ barrier (tensor (checks n) (checks n)) := by
  have h := min_distance_le_barrier_tensor (hasCodeword hn) (hasCodeword hn)
    (by rw [distance_checks hn]; have := hn.pos; omega)
  rwa [distance_checks hn, min_self] at h

/-- The conjectured lower bound `min(d_a E_b, E_a d_b)` is `L²` for this code. -/
theorem conjectured_bound (hn : Odd n) :
    min (distance (checks n) * barrier (checks n)) (barrier (checks n) * distance (checks n)) =
      (n + 1) * (n + 1) := by
  rw [distance_checks hn, barrier_checks hn, min_self]

/-- For every even `L = n + 1 ≥ 6` the conjecture fails: `Δ(A ⊗ A) ≤ 4L + 4 < L² = d E`. -/
theorem barrier_tensor_lt (hn : Odd n) (h5 : 5 ≤ n) :
    barrier (tensor (checks n) (checks n)) <
      min (distance (checks n) * barrier (checks n))
        (barrier (checks n) * distance (checks n)) := by
  rw [conjectured_bound hn]
  refine (barrier_tensor_le hn).trans_lt ?_
  nlinarith

end ParityChain

/-- **Zhao's conjecture is false** (arXiv:2506.19219, Conjecture 12). The code
`ParityChain.checks 5` (length 6) has `d = E = 6`, while its tensor square has energy barrier at
most `28 < 36`. -/
theorem not_zhaoConjecture : ¬ ZhaoConjecture := by
  intro h
  have hn : Odd 5 := by decide
  exact absurd (h _ _ _ _ (ParityChain.checks 5) (ParityChain.checks 5)
    (ParityChain.hasCodeword hn) (ParityChain.hasCodeword hn))
    (not_le.2 (ParityChain.barrier_tensor_lt hn le_rfl))

end EnergyBarrier
