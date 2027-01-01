/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.QuditEnumerator

/-!
# The Li–Xing linear program and the two-centre identity for qudit codes

The two general ingredients of the crude route to the quantum Hamming bound
(`docs/research/quantum-hamming/qhb_crude_route.md`,
`docs/research/quantum-hamming/qhb_qudit_uniform.md`), for codes on `n` qudits of any dimension `d`,
with the Krawtchouk polynomials `K_j = krawtchouk (d² − 1) n j` of the alphabet of `d²` Pauli
letters. They are the qudit versions of `QCode.liXing` and `Pauli.sum_lloyd_sq_mul_krawtchouk`
(Zhang–Chen, arXiv:2606.15558, the Li–Xing theorem and eq. (3), stated there for qubits).

* `QCode.quditLiXing`: **the Li–Xing bound.** Let `f ≥ 0` on `{0, …, n}` with `f 0 > 0`, and
  `F j = ∑_{i ≤ n} f i K_i(j)`. If `F j ≤ 0` for `δ ≤ j ≤ n` and `F j ≤ λ f j` for `j < δ`, then
  every qudit code of positive dimension `K` and distance at least `δ` has `dⁿ K ≤ λ`. The proof
  is the inverse MacWilliams identity `dⁿ K A_j = ∑ B_i K_j(i)` (`QCode.quditMacWilliams_dual`).
* `QuditPauli.sum_lloyd_sq_mul_krawtchouk`: **the two-centre identity.** With the Lloyd
  polynomial `L_t(i) = ∑_{k ≤ t} K_k(i)`, for every `z`,
  `∑_{i ≤ n} L_t(i)² K_i(wt z) = d²ⁿ #{y : wt y ≤ t, wt (z − y) ≤ t}`.

With `f = L_t²` these reduce the qudit quantum Hamming bound to the crude inequality
`V_t(n) c(s) ≤ L_t(s)²` (`FTQCLean.Quantum.Code.Qudit.Crude` bounds `c(s)`). The analysis that
proves the crude inequality for every `d ≥ 5` (`docs/research/quantum-hamming/qhb_qudit_uniform.md`)
is not in Lean.
-/

open Finset Module

namespace QCode

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → ZMod d))

/-- **The Li–Xing linear-programming bound for qudit codes.** With
`F j = ∑_{i ≤ n} f i K_i(j)` (Krawtchouk polynomials of `d²` letters): if `f ≥ 0` on
`{0, …, n}`, `f 0 > 0`, `F j ≤ 0` for `δ ≤ j ≤ n`, and `F j ≤ λ f j` for `j < δ`, `j ≤ n`, then
a qudit code of positive dimension `K` and distance at least `δ` has `dⁿ K ≤ λ` (the qudit form
of the Li–Xing theorem quoted by Zhang–Chen, arXiv:2606.15558, before eq. (4)). `f` is any
certificate, not necessarily a Lloyd polynomial; `QCode.quditHammingBound_of_crude` uses
`f = L_t²` and `λ = d^{2n} / V_t(n)`. The source states the theorem for qubits; this qudit form
is a generalization, not a quotation. -/
theorem quditLiXing (hQ : Q ≠ ⊥) {δ : ℕ} (hd : DistGE (X := fun _ : ι => ZMod d) Q δ)
    (f : ℕ → ℝ) (lam : ℝ) (hf : ∀ i ≤ Fintype.card ι, 0 ≤ f i) (hf0 : 0 < f 0)
    (hF : ∀ j ≤ Fintype.card ι, δ ≤ j →
      ∑ i ∈ range (Fintype.card ι + 1),
        f i * (krawtchouk (d ^ 2 - 1) (Fintype.card ι) i j : ℝ) ≤ 0)
    (hS : ∀ j ≤ Fintype.card ι, j < δ →
      ∑ i ∈ range (Fintype.card ι + 1),
        f i * (krawtchouk (d ^ 2 - 1) (Fintype.card ι) i j : ℝ) ≤ lam * f j) :
    (d : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) ≤ lam := by
  set n := Fintype.card ι
  set K := (finrank ℂ Q : ℝ)
  set F : ℕ → ℝ := fun j => ∑ i ∈ range (n + 1), f i * (krawtchouk (d ^ 2 - 1) n i j : ℝ)
  set S := ∑ i ∈ range (n + 1), f i * Q.quditWeightCoeff i
  have hid : (d : ℝ) ^ n * K * S = ∑ j ∈ range (n + 1), Q.quditDualWeightCoeff j * F j := by
    calc (d : ℝ) ^ n * K * S
        = ∑ i ∈ range (n + 1), f i * ((d : ℝ) ^ n * K * Q.quditWeightCoeff i) := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ range (n + 1), f i * ∑ j ∈ range (n + 1),
            Q.quditDualWeightCoeff j * (krawtchouk (d ^ 2 - 1) n i j : ℝ) := by
          refine sum_congr rfl fun i _ => ?_
          rw [Q.quditMacWilliams_dual i]
      _ = ∑ j ∈ range (n + 1), Q.quditDualWeightCoeff j * F j := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          simp only [F, mul_sum]
          exact sum_congr rfl fun i _ => by ring
  have hF0 : 0 < F 0 := by
    have hterm : ∀ i ∈ range (n + 1), 0 ≤ f i * (krawtchouk (d ^ 2 - 1) n i 0 : ℝ) :=
      fun i hi => by
        rw [krawtchouk_zero_right]
        exact mul_nonneg (hf i (Nat.lt_succ_iff.1 (mem_range.1 hi))) (by positivity)
    have h0 : f 0 * (krawtchouk (d ^ 2 - 1) n 0 0 : ℝ) = f 0 := by simp
    have := single_le_sum hterm (mem_range.2 (Nat.succ_pos n))
    simp only [F]
    linarith
  have hd0 : 0 < δ := by
    by_contra h
    exact absurd (hF 0 (Nat.zero_le _) (by omega)) (not_le.2 hF0)
  have hlam : 0 ≤ lam := by
    have h0 := hS 0 (Nat.zero_le _) hd0
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg.le hf0.le
    simp only [F] at hF0
    linarith
  have hle : ∑ j ∈ range (n + 1), Q.quditDualWeightCoeff j * F j ≤ lam * S := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    by_cases hjd : j < δ
    · rw [← hd.quditWeightCoeff_eq hjd]
      have := mul_le_mul_of_nonneg_left (hS j hjn hjd) (Q.quditWeightCoeff_nonneg j)
      nlinarith
    · have h1 := hF j hjn (Nat.le_of_not_lt hjd)
      have h2 := mul_nonpos_of_nonneg_of_nonpos (Q.quditDualWeightCoeff_nonneg j) h1
      have h3 := mul_nonneg (hf j hjn) (Q.quditWeightCoeff_nonneg j)
      nlinarith
  have hSpos : 0 < S := by
    have h0 : f 0 * Q.quditWeightCoeff 0 = f 0 := by rw [quditWeightCoeff_zero Q hQ, mul_one]
    have : f 0 * Q.quditWeightCoeff 0 ≤ S :=
      single_le_sum (f := fun i => f i * Q.quditWeightCoeff i)
        (fun i hi => mul_nonneg (hf i (Nat.lt_succ_iff.1 (mem_range.1 hi)))
          (Q.quditWeightCoeff_nonneg i)) (mem_range.2 (Nat.succ_pos n))
    linarith
  have := hid ▸ hle
  exact le_of_mul_le_mul_right this hSpos

end QCode

namespace QuditPauli

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Lloyd polynomial as a character sum over the ball: for `x` of weight `i`,
`∑_{k ≤ t} K_k(i) = ∑_{wt y ≤ t} ω^⟨y, x⟩`. -/
theorem sum_krawtchouk_eq_sum_ball (t : ℕ) (x : Symp ι (ZMod d)) :
    (∑ k ∈ range (t + 1), krawtchouk (d ^ 2 - 1) (Fintype.card ι) k (Symp.weight x) : ℂ) =
      ∑ y : Symp ι (ZMod d) with Symp.weight y ≤ t, phaseChar d (Symp.form y x) := by
  simp_rw [← sum_phaseChar_form x]
  have hmaps : ∀ y ∈ univ.filter (fun y : Symp ι (ZMod d) => Symp.weight y ≤ t),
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
/-- `ω^⟨y,x⟩ ω^⟨y',x⟩ ω^⟨x,z⟩ = ω^⟨x, z − y − y'⟩`. -/
theorem phaseChar_form_mul_mul (x y y' z : Symp ι (ZMod d)) :
    phaseChar d (Symp.form y x) * phaseChar d (Symp.form y' x) * phaseChar d (Symp.form x z) =
      phaseChar d (Symp.form x (z - y - y')) := by
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, Symp.form_swap y x,
    Symp.form_swap y' x]
  congr 1
  rw [LinearMap.map_sub, LinearMap.map_sub]
  ring

/-- **The two-centre identity for qudits** (the qudit form of Zhang–Chen, arXiv:2606.15558,
eq. (3)): with the Lloyd polynomial `L_t(i) = ∑_{k ≤ t} K_k(i)` of `d²` letters, for every `z`,
`∑_{i ≤ n} L_t(i)² K_i(wt z) = d²ⁿ #{y : wt y ≤ t, wt (z − y) ≤ t}`. -/
theorem sum_lloyd_sq_mul_krawtchouk (t : ℕ) (z : Symp ι (ZMod d)) :
    ∑ i ∈ range (Fintype.card ι + 1),
        (∑ k ∈ range (t + 1), krawtchouk (d ^ 2 - 1) (Fintype.card ι) k i) ^ 2 *
          krawtchouk (d ^ 2 - 1) (Fintype.card ι) i (Symp.weight z) =
      ((d : ℤ) ^ 2) ^ Fintype.card ι *
        (#{y : Symp ι (ZMod d) | Symp.weight y ≤ t ∧ Symp.weight (z - y) ≤ t} : ℤ) := by
  set n := Fintype.card ι
  set B := univ.filter fun y : Symp ι (ZMod d) => Symp.weight y ≤ t
  apply Int.cast_injective (α := ℂ)
  push_cast
  have h1 : ∑ i ∈ range (n + 1), (∑ k ∈ range (t + 1), (krawtchouk (d ^ 2 - 1) n k i : ℂ)) ^ 2 *
        (krawtchouk (d ^ 2 - 1) n i (Symp.weight z) : ℂ) =
      ∑ x : Symp ι (ZMod d), (∑ y ∈ B, phaseChar d (Symp.form y x)) ^ 2 *
        phaseChar d (Symp.form x z) := by
    rw [sum_eq_sum_range_sum_weight]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_phaseChar_form z i, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← (mem_filter.1 hx).2, sum_krawtchouk_eq_sum_ball]
  rw [h1]
  have h2 : ∀ x : Symp ι (ZMod d), (∑ y ∈ B, phaseChar d (Symp.form y x)) ^ 2 *
      phaseChar d (Symp.form x z) =
        ∑ y ∈ B, ∑ y' ∈ B, phaseChar d (Symp.form x (z - y - y')) := by
    intro x
    rw [sq, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun y' _ => phaseChar_form_mul_mul x y y' z
  simp_rw [h2]
  rw [sum_comm]
  rw [sum_congr rfl fun y _ => sum_comm]
  simp_rw [sum_phaseChar_form_univ]
  have h3 : ∀ y ∈ B, ∑ y' ∈ B, (if z - y - y' = 0 then ((d : ℂ) ^ 2) ^ n else 0) =
      if z - y ∈ B then ((d : ℂ) ^ 2) ^ n else 0 := by
    intro y _
    simp_rw [sub_eq_zero, eq_comm (a := z - y)]
    rw [sum_ite_eq']
  rw [sum_congr rfl h3, ← sum_filter, sum_const, nsmul_eq_mul]
  have hset : B.filter (fun y => z - y ∈ B) =
      univ.filter (fun y : Symp ι (ZMod d) => Symp.weight y ≤ t ∧ Symp.weight (z - y) ≤ t) := by
    ext y
    simp [B]
  rw [hset]
  ring

end QuditPauli
