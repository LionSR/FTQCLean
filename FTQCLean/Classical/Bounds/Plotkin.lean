/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Code
import Mathlib.Algebra.Order.Chebyshev
/-!
# The Plotkin bound

The Plotkin bound for codes over an arbitrary finite alphabet of `q` letters, without any
linearity: a code with `K` words of length `n` and distance at least `d` satisfies

`q d (K - 1) ≤ (q - 1) n K`,

and therefore `K (q d - (q - 1) n) ≤ q d`, which bounds `K` by `q d / (q d - (q - 1) n)` when
`d > (1 - 1 / q) n`. The proof averages the distance over the ordered pairs of distinct
codewords: in one coordinate at most a fraction `1 - 1 / q` of the `K²` ordered pairs differ
(Cauchy-Schwarz on the letter counts).

Source: F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
Chapter 2, Section 2 (Theorem 1 and its `q`-ary form, Problem 2); M. Plotkin, *Binary codes
with specified minimum distance*, IRE Trans. Inform. Theory 6 (1960), 445-450.

## Main statements

* `ClassicalCode.card_mul_sum_card_ne_le`: the per-coordinate count.
* `ClassicalCode.plotkin_bound_finset`, `ClassicalCode.plotkin_bound`: the Plotkin bound
  `q d (K - 1) ≤ (q - 1) n K`.
* `ClassicalCode.ncard_mul_le_of_plotkin`: `K (q d - (q - 1) n) ≤ q d`.
-/

open Finset

namespace ClassicalCode

variable {α ι : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

omit [Fintype ι] in
/-- In one coordinate `i`, the ordered pairs of words of `s` that agree at `i` number
`∑ a, (#{x ∈ s | x i = a})²`. -/
theorem sum_card_eq_eq_sum_sq (s : Finset (ι → α)) (i : ι) :
    ∑ x ∈ s, #{y ∈ s | x i = y i} = ∑ a : α, #{x ∈ s | x i = a} ^ 2 := by
  rw [← Finset.sum_fiberwise s (fun x => x i)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sq, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.1 hx).2]
  congr 1
  ext y
  simp [eq_comm]

omit [Fintype ι] in
/-- In one coordinate, at most a fraction `1 - 1 / q` of the ordered pairs of words of `s`
differ: `q * #{(x, y) | x i ≠ y i} ≤ (q - 1) * #s²` (MacWilliams-Sloane, Ch. 2, proof of
Theorem 1). -/
theorem card_mul_sum_card_ne_le (s : Finset (ι → α)) (i : ι) :
    Fintype.card α * ∑ x ∈ s, #{y ∈ s | x i ≠ y i} ≤ (Fintype.card α - 1) * #s ^ 2 := by
  set q := Fintype.card α
  set E := ∑ x ∈ s, #{y ∈ s | x i = y i}
  have hsplit : ∑ x ∈ s, #{y ∈ s | x i ≠ y i} + E = #s ^ 2 := by
    rw [← Finset.sum_add_distrib, sq, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_comm]
    rw [← Finset.card_filter_add_card_filter_not (s := s) (p := fun y => x i = y i)]
  have hsum : ∑ a : α, #{x ∈ s | x i = a} = #s :=
    (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (x i))).symm
  have hCS : #s ^ 2 ≤ q * E := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset α))
      (f := fun a => #{x ∈ s | x i = a})
    rw [hsum, Finset.card_univ, Nat.cast_id] at h
    rwa [show E = _ from sum_card_eq_eq_sum_sq s i]
  have hE : E ≤ #s ^ 2 := by omega
  have key : q * (#s ^ 2 - E) ≤ (q - 1) * #s ^ 2 := by
    rw [Nat.mul_sub, Nat.sub_mul, one_mul]
    omega
  calc q * ∑ x ∈ s, #{y ∈ s | x i ≠ y i} = q * (#s ^ 2 - E) := by rw [← hsplit, Nat.add_sub_cancel]
    _ ≤ (q - 1) * #s ^ 2 := key

omit [Fintype α] in
/-- The sum of all pairwise distances of the words of `s` is the sum, over the coordinates, of
the number of ordered pairs differing there. -/
theorem sum_sum_hammingDist (s : Finset (ι → α)) :
    ∑ x ∈ s, ∑ y ∈ s, hammingDist x y = ∑ i, ∑ x ∈ s, #{y ∈ s | x i ≠ y i} := by
  have h : ∀ x y : ι → α, hammingDist x y = ∑ i, if x i ≠ y i then (1 : ℕ) else 0 :=
    fun x y => by rw [hammingDist, Finset.card_filter]
  calc ∑ x ∈ s, ∑ y ∈ s, hammingDist x y
      = ∑ x ∈ s, ∑ i, ∑ y ∈ s, if x i ≠ y i then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp_rw [h]
        exact Finset.sum_comm
    _ = ∑ i, ∑ x ∈ s, ∑ y ∈ s, if x i ≠ y i then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ i, ∑ x ∈ s, #{y ∈ s | x i ≠ y i} := by
        simp only [Finset.card_filter]

/-- **The Plotkin bound** for a finite set of words: if distinct words of `s` are at distance at
least `d`, then `q d (K - 1) ≤ (q - 1) n K` with `K = #s` (MacWilliams-Sloane, Ch. 2, §2,
Theorem 1 and Problem 2). -/
theorem plotkin_bound_finset {s : Finset (ι → α)} {d : ℕ}
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d ≤ hammingDist x y) :
    Fintype.card α * d * (#s - 1) ≤ (Fintype.card α - 1) * Fintype.card ι * #s := by
  set q := Fintype.card α
  set n := Fintype.card ι
  rcases Nat.eq_zero_or_pos #s with h0 | hpos
  · simp [h0]
  have hlow : #s * ((#s - 1) * d) ≤ ∑ x ∈ s, ∑ y ∈ s, hammingDist x y := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    calc (#s - 1) * d = ∑ y ∈ s.erase x, d := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul]
      _ ≤ ∑ y ∈ s.erase x, hammingDist x y :=
          Finset.sum_le_sum fun y hy => hs x hx y (Finset.mem_of_mem_erase hy)
            (Finset.ne_of_mem_erase hy).symm
      _ ≤ ∑ y ∈ s, hammingDist x y :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset x s)
  have hup : q * ∑ x ∈ s, ∑ y ∈ s, hammingDist x y ≤ n * ((q - 1) * #s ^ 2) := by
    rw [sum_sum_hammingDist, Finset.mul_sum]
    calc ∑ i, q * ∑ x ∈ s, #{y ∈ s | x i ≠ y i} ≤ ∑ _i : ι, (q - 1) * #s ^ 2 :=
          Finset.sum_le_sum fun i _ => card_mul_sum_card_ne_le s i
      _ = n * ((q - 1) * #s ^ 2) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h : #s * (q * d * (#s - 1)) ≤ #s * ((q - 1) * n * #s) := by
    calc #s * (q * d * (#s - 1)) = q * (#s * ((#s - 1) * d)) := by ring
      _ ≤ q * ∑ x ∈ s, ∑ y ∈ s, hammingDist x y := Nat.mul_le_mul_left _ hlow
      _ ≤ n * ((q - 1) * #s ^ 2) := hup
      _ = #s * ((q - 1) * n * #s) := by ring
  exact Nat.le_of_mul_le_mul_left h hpos

/-- **The Plotkin bound**: a code with `K` words of length `n` over `q` letters and distance at
least `d` satisfies `q d (K - 1) ≤ (q - 1) n K` (MacWilliams-Sloane, Ch. 2, §2, Theorem 1 and
Problem 2). No linearity is assumed. -/
theorem plotkin_bound {C : ClassicalCode α ι} {d : ℕ} (hC : (d : ℕ∞) ≤ minDist C) :
    Fintype.card α * d * (C.ncard - 1) ≤ (Fintype.card α - 1) * Fintype.card ι * C.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card C]
  refine plotkin_bound_finset fun x hx y hy hxy => ?_
  exact natCast_le_minDist_iff.1 hC x (by simpa using hx) y (by simpa using hy) hxy

/-- **The Plotkin bound**, solved for the number of words: `K (q d - (q - 1) n) ≤ q d`, so
that `K ≤ q d / (q d - (q - 1) n)` when `q d > (q - 1) n` (MacWilliams-Sloane, Ch. 2, §2,
Theorem 1: `A(n, d) ≤ 2 ⌊d / (2 d - n)⌋` for `q = 2`, here without the integer part). -/
theorem ncard_mul_le_of_plotkin {C : ClassicalCode α ι} {d : ℕ} (hC : (d : ℕ∞) ≤ minDist C) :
    C.ncard * (Fintype.card α * d - (Fintype.card α - 1) * Fintype.card ι) ≤
      Fintype.card α * d := by
  have h := plotkin_bound hC
  set K := C.ncard
  set a := Fintype.card α * d
  set b := (Fintype.card α - 1) * Fintype.card ι
  rw [Nat.mul_sub_one] at h
  rw [Nat.mul_sub, mul_comm K a, mul_comm K b]
  omega

end ClassicalCode
