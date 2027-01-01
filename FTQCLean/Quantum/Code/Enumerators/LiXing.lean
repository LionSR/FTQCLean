/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.WeightEnumerator

/-!
# The Li–Xing linear program and the two-centre identity

Two general ingredients of Zhang and Chen's proof of the quantum Hamming bound for every qubit
code (Y.-X. Zhang and J.-L. Chen, *Degeneracy Cannot Violate the Quantum Hamming Bound*,
arXiv:2606.15558, "Fourier reduction" and Supplemental Material S1).

* `QCode.liXing`: **the Li–Xing linear-programming bound** for every quantum code on qubits, of
  any dimension `K`. Let `f : ℕ → ℝ` be nonnegative on `{0, …, n}` with `f 0 > 0`, and let
  `F j = ∑_{i ≤ n} f i K_i(j)`. If `F j ≤ 0` for `d ≤ j ≤ n` and `F j ≤ λ f j` for `j < d`, then
  every code of distance at least `d` has `2ⁿ K ≤ λ`. Zhang–Chen state it as "the Li–Xing
  linear-programming theorem [9]", in the form `2ᵏ ≤ 2⁻ⁿ max_{g ∈ S} f(g)/f_g`. The proof is the
  inverse MacWilliams identity `2ⁿ K A_j = ∑ B_i K_j(i)` (`QCode.macWilliams_dual`), with `A_j ≥ 0`,
  `B_j ≥ 0` and `A_j = B_j` for `j < d`.
* `Pauli.sum_lloyd_sq_mul_krawtchouk`: **the two-centre identity** (Zhang–Chen, eq. (3)):
  `∑_{i ≤ n} L_t(i)² K_i(s) = 4ⁿ |B_t ∩ (B_t + z)|` for `z` of weight `s`, where
  `L_t(i) = ∑_{k ≤ t} K_k(i)` is the Lloyd polynomial and `B_t` the Hamming ball of radius `t`
  in `F₄ⁿ`. With `f i = L_t(i)²` the function `F` of the linear program is `4ⁿ` times the size of
  the intersection of two balls whose centres are at distance `s`. It vanishes for `s > 2t`, and
  `F 0 = 4ⁿ V_t(n)`.
-/

open Finset Module

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- **The Li–Xing linear-programming bound** for every quantum code on qubits. With
`F j = ∑_{i ≤ n} f i K_i(j)`: if `f ≥ 0` on `{0, …, n}`, `f 0 > 0`, `F j ≤ 0` for `d ≤ j ≤ n`,
and `F j ≤ λ f j` for `j < d`, `j ≤ n`, then a code of positive dimension `K` and distance at
least `d` has `2ⁿ K ≤ λ` (Zhang–Chen, arXiv:2606.15558, the Li–Xing theorem quoted before
eq. (4)). -/
theorem liXing (hQ : Q ≠ ⊥) {d : ℕ} (hd : DistGE (X := fun _ : ι => F2) Q d) (f : ℕ → ℝ)
    (lam : ℝ) (hf : ∀ i ≤ Fintype.card ι, 0 ≤ f i) (hf0 : 0 < f 0)
    (hF : ∀ j ≤ Fintype.card ι, d ≤ j →
      ∑ i ∈ range (Fintype.card ι + 1), f i * (krawtchouk 3 (Fintype.card ι) i j : ℝ) ≤ 0)
    (hS : ∀ j ≤ Fintype.card ι, j < d →
      ∑ i ∈ range (Fintype.card ι + 1), f i * (krawtchouk 3 (Fintype.card ι) i j : ℝ) ≤
        lam * f j) :
    (2 : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) ≤ lam := by
  set n := Fintype.card ι
  set K := (finrank ℂ Q : ℝ)
  set F : ℕ → ℝ := fun j => ∑ i ∈ range (n + 1), f i * (krawtchouk 3 n i j : ℝ)
  set S := ∑ i ∈ range (n + 1), f i * Q.weightCoeff i
  -- the identity `2ⁿ K S = ∑_j B_j F j`
  have hid : (2 : ℝ) ^ n * K * S = ∑ j ∈ range (n + 1), Q.dualWeightCoeff j * F j := by
    calc (2 : ℝ) ^ n * K * S
        = ∑ i ∈ range (n + 1), f i * ((2 : ℝ) ^ n * K * Q.weightCoeff i) := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ range (n + 1), f i * ∑ j ∈ range (n + 1),
            Q.dualWeightCoeff j * (krawtchouk 3 n i j : ℝ) := by
          refine sum_congr rfl fun i _ => ?_
          rw [Q.macWilliams_dual i]
      _ = ∑ j ∈ range (n + 1), Q.dualWeightCoeff j * F j := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          simp only [F, mul_sum]
          exact sum_congr rfl fun i _ => by ring
  have hF0 : 0 < F 0 := by
    have hterm : ∀ i ∈ range (n + 1), 0 ≤ f i * (krawtchouk 3 n i 0 : ℝ) := fun i hi => by
      rw [krawtchouk_zero_right]
      exact mul_nonneg (hf i (Nat.lt_succ_iff.1 (mem_range.1 hi))) (by positivity)
    have h0 : f 0 * (krawtchouk 3 n 0 0 : ℝ) = f 0 := by simp
    have := single_le_sum hterm (mem_range.2 (Nat.succ_pos n))
    simp only [F]
    linarith
  have hd0 : 0 < d := by
    by_contra h
    exact absurd (hF 0 (Nat.zero_le _) (by omega)) (not_le.2 hF0)
  have hlam : 0 ≤ lam := by
    have h0 := hS 0 (Nat.zero_le _) hd0
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg.le hf0.le
    simp only [F] at hF0
    linarith
  -- the terms with `j ≥ d` are nonpositive, those with `j < d` are at most `λ f_j A_j`
  have hle : ∑ j ∈ range (n + 1), Q.dualWeightCoeff j * F j ≤ lam * S := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    by_cases hjd : j < d
    · rw [← hd.weightCoeff_eq hjd]
      have := mul_le_mul_of_nonneg_left (hS j hjn hjd) (Q.weightCoeff_nonneg j)
      nlinarith
    · have h1 := hF j hjn (Nat.le_of_not_lt hjd)
      have h2 := mul_nonpos_of_nonneg_of_nonpos (Q.dualWeightCoeff_nonneg j) h1
      have h3 := mul_nonneg (hf j hjn) (Q.weightCoeff_nonneg j)
      nlinarith
  -- `S ≥ f 0 > 0`
  have hSpos : 0 < S := by
    have h0 : f 0 * Q.weightCoeff 0 = f 0 := by rw [weightCoeff_zero Q hQ, mul_one]
    have : f 0 * Q.weightCoeff 0 ≤ S :=
      single_le_sum (f := fun i => f i * Q.weightCoeff i)
        (fun i hi => mul_nonneg (hf i (Nat.lt_succ_iff.1 (mem_range.1 hi)))
          (Q.weightCoeff_nonneg i)) (mem_range.2 (Nat.succ_pos n))
    linarith
  have := hid ▸ hle
  exact le_of_mul_le_mul_right this hSpos

end QCode

namespace Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Lloyd polynomial as a character sum over the ball: for `x` of weight `i`,
`∑_{k ≤ t} K_k(i) = ∑_{wt y ≤ t} (-1) ^ ⟨y, x⟩`. -/
theorem sum_krawtchouk_eq_sum_ball (t : ℕ) (x : Symp ι F2) :
    ∑ k ∈ range (t + 1), krawtchouk 3 (Fintype.card ι) k (Symp.weight x) =
      ∑ y : Symp ι F2 with Symp.weight y ≤ t, f2Sign (Symp.form y x) := by
  classical
  simp_rw [← sum_f2Sign_form x]
  have hmaps : ∀ y ∈ univ.filter (fun y : Symp ι F2 => Symp.weight y ≤ t),
      Symp.weight y ∈ range (t + 1) :=
    fun y hy => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hy).2)
  conv_rhs => rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k hk => ?_
  rw [filter_filter]
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro rfl; exact ⟨Nat.lt_succ_iff.1 (mem_range.1 hk), rfl⟩
  · exact fun h => h.2

omit [DecidableEq ι] in
/-- Products of commutation signs: `(-1)^⟨y,x⟩ (-1)^⟨y',x⟩ (-1)^⟨x,z⟩ = (-1)^⟨x, y + y' + z⟩`. -/
theorem f2Sign_form_mul_mul (x y y' z : Symp ι F2) :
    f2Sign (Symp.form y x) * f2Sign (Symp.form y' x) * f2Sign (Symp.form x z) =
      f2Sign (Symp.form x (y + y' + z)) := by
  rw [f2Sign_form_comm y x, f2Sign_form_comm y' x, map_add (Symp.form x),
    map_add (Symp.form x), AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]

/-- **The two-centre identity** (Zhang–Chen, arXiv:2606.15558, eq. (3)): with the Lloyd
polynomial `L_t(i) = ∑_{k ≤ t} K_k(i)`, for every `z`,
`∑_{i ≤ n} L_t(i)² K_i(wt z) = 4ⁿ |{y : wt y ≤ t, wt (y + z) ≤ t}|`. -/
theorem sum_lloyd_sq_mul_krawtchouk (t : ℕ) (z : Symp ι F2) :
    ∑ i ∈ range (Fintype.card ι + 1),
        (∑ k ∈ range (t + 1), krawtchouk 3 (Fintype.card ι) k i) ^ 2 *
          krawtchouk 3 (Fintype.card ι) i (Symp.weight z) =
      4 ^ Fintype.card ι *
        (#{y : Symp ι F2 | Symp.weight y ≤ t ∧ Symp.weight (y + z) ≤ t} : ℤ) := by
  classical
  set n := Fintype.card ι
  set B := univ.filter fun y : Symp ι F2 => Symp.weight y ≤ t
  -- the left side as a sum over all `x`
  have h1 : ∑ i ∈ range (n + 1), (∑ k ∈ range (t + 1), krawtchouk 3 n k i) ^ 2 *
        krawtchouk 3 n i (Symp.weight z) =
      ∑ x : Symp ι F2, (∑ y ∈ B, f2Sign (Symp.form y x)) ^ 2 * f2Sign (Symp.form x z) := by
    rw [sum_eq_sum_range_sum_weight]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_f2Sign_form z i, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← (mem_filter.1 hx).2, sum_krawtchouk_eq_sum_ball]
  rw [h1]
  -- expand the square and sum over `x` first
  have h2 : ∀ x : Symp ι F2, (∑ y ∈ B, f2Sign (Symp.form y x)) ^ 2 * f2Sign (Symp.form x z) =
      ∑ y ∈ B, ∑ y' ∈ B, f2Sign (Symp.form x (y + y' + z)) := by
    intro x
    rw [sq, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun y' _ => f2Sign_form_mul_mul x y y' z
  simp_rw [h2]
  have h4 : ∑ x : Symp ι F2, ∑ y ∈ B, ∑ y' ∈ B, f2Sign (Symp.form x (y + y' + z)) =
      ∑ y ∈ B, ∑ y' ∈ B, ∑ x : Symp ι F2, f2Sign (Symp.form x (y + y' + z)) := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_comm
  rw [h4]
  simp_rw [sum_f2Sign_form_univ]
  -- only `y' = y + z` contributes
  have h3 : ∀ y ∈ B, ∑ y' ∈ B, (if y + y' + z = 0 then (4 : ℤ) ^ n else 0) =
      if y + z ∈ B then 4 ^ n else 0 := by
    intro y _
    have hiff : ∀ y', y + y' + z = 0 ↔ y' = y + z := by
      intro y'
      constructor
      · intro h
        have := congrArg (· + (y + z)) h
        simp only [zero_add] at this
        rw [← this]
        have hyy : ∀ a : Symp ι F2, a + a = 0 := fun a => by
          rw [← two_smul F2 a, show (2 : F2) = 0 from rfl, zero_smul]
        calc y' = y' + (y + y) + (z + z) := by rw [hyy, hyy, add_zero, add_zero]
          _ = y + y' + z + (y + z) := by abel
      · rintro rfl
        have hyy : ∀ a : Symp ι F2, a + a = 0 := fun a => by
          rw [← two_smul F2 a, show (2 : F2) = 0 from rfl, zero_smul]
        calc y + (y + z) + z = (y + y) + (z + z) := by abel
          _ = 0 := by rw [hyy, hyy, add_zero]
    simp_rw [hiff]
    rw [sum_ite_eq']
  rw [sum_congr rfl h3, ← sum_filter, sum_const, nsmul_eq_mul]
  have hset : B.filter (fun y => y + z ∈ B) =
      univ.filter (fun y : Symp ι F2 => Symp.weight y ≤ t ∧ Symp.weight (y + z) ≤ t) := by
    ext y
    simp [B]
  rw [hset]
  ring

end Pauli
