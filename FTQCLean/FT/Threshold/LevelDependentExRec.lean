/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.LevelDependent

/-!
# Extended rectangles that grow with the level

Yamasaki and Koashi (arXiv:2207.08826v3) concatenate a different code at every level: the level
`l` code is the quantum Hamming code `Q_{l+2}` of `2^{l+2} - 1` qubits, and the size `A(l)` of its
extended rectangles grows with the block size. This file proves their threshold theorem for a
chain of `LevelReduction`s whose malignant sets are pairs of locations of extended rectangles of
at most `A(l)` locations:

* if `C(A(l), 2) ≤ 2^{α l}`, the accuracy at level `L` is `T (2^{2α} p)^{2^L} / 2^{α (L + 2)}`
  (`statDist_out_ideal_le_of_exRecs_of_le_two_rpow`) and the threshold is `2^{-2α}`
  (`exists_level_of_exRecs_of_le_two_rpow`), uniformly in the chains whose top circuit has at
  most `T` locations;
* extended rectangles polynomial in the block size, `A(l) ≤ a 2^{b (l + 2)}`, satisfy the
  hypothesis with `α = 6 (log₂ a + b)` (`choose_two_le_two_rpow_of_le_mul_two_rpow`).

The levels are counted from the physical circuit `M 0` to the circuit `M L` to be computed.

Source: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, Section "Proof of existence of threshold", eqs. `bound`, `p_th`,
`p_L`, and Theorem `general_logical_error_rate`, for `t = 1`.
-/

open Finset Filter Topology

universe u v

section Chain

variable {Out : Type v} [Fintype Out] {I : Type*} [Fintype I]

/-- **The accuracy of a chain of codes changing with the level** (Yamasaki–Koashi,
arXiv:2207.08826v3, Theorem `general_logical_error_rate` for `t = 1`, eqs. `bound` and `p_L`).
Let the level `m` simulate the level `m + 1` for `m < L`, with malignant pairs of locations of
extended rectangles of at most `A (m + 1)` locations, and let `C(A l, 2) ≤ 2^{α l}`. Under
adversarial local stochastic noise of rate `p` on the physical circuit `M 0`, the outcome
distribution is within `T (2^{2α} p)^{2^L} / 2^{α (L + 2)}` of the ideal one of `M L`, `T` the
number of locations of `M L`. -/
theorem statDist_out_ideal_le_of_exRecs_of_le_two_rpow {Loc : ℕ → Type u}
    [∀ m, DecidableEq (Loc m)] [∀ m, Finite (Loc m)] (M : ∀ m, NoisyCircuit (Loc m) Out) (L : ℕ)
    [Fintype (Loc L)]
    (R : ∀ m < L, LevelReduction (M m) (M (m + 1))) (E : ∀ m, Loc (m + 1) → Finset (Loc m))
    {A : ℕ → ℕ} (hE : ∀ m (hm : m < L) j, (R m hm).malignant j ⊆ (E m j).powersetCard 2)
    (hA : ∀ m < L, ∀ j, #(E m j) ≤ A (m + 1)) {α p : ℝ}
    (hα : ∀ m < L, ((A (m + 1)).choose 2 : ℝ) ≤ (2 : ℝ) ^ (α * (m + 1 : ℕ))) (hp : 0 ≤ p)
    (ν : AdvNoise (M 0) I) (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out (M L).ideal ≤
      Fintype.card (Loc L) * (((2 : ℝ) ^ (2 * α) * p) ^ 2 ^ L / (2 : ℝ) ^ (α * (L + 2 : ℕ))) :=
  statDist_out_ideal_le_of_le_two_rpow_mul M (c := fun l => ((A l).choose 2 : ℝ)) hp L
    (fun _ _ => Nat.cast_nonneg _) hα
    (fun m hm => (R m hm).levelReduces_choose (t := 1) (E m) (hE m hm) (hA m hm)
      (levelRate_nonneg (c := fun l => ((A l).choose 2 : ℝ)) hp (fun _ _ => Nat.cast_nonneg _) m
        hm.le)) ν hν

/-- Below the threshold `2^{-2α}` the bound of
`statDist_out_ideal_le_of_exRecs_of_le_two_rpow` tends to zero, uniformly in circuits of at most
`T` locations (Yamasaki–Koashi, arXiv:2207.08826v3, eqs. `p_th` and `p_L`). -/
theorem exists_level_mul_two_rpow_le {α p : ℝ} (hα : 0 ≤ α) (hp : 0 ≤ p)
    (hpth : p < (2 : ℝ) ^ (-(2 * α))) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ n ≤ T,
      (n : ℝ) * (((2 : ℝ) ^ (2 * α) * p) ^ 2 ^ L / (2 : ℝ) ^ (α * (L + 2 : ℕ))) ≤ ε := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos two_pos _
  set x := (2 : ℝ) ^ (2 * α) * p
  have hx0 : 0 ≤ x := mul_nonneg h2.le hp
  have hx1 : x < 1 := by
    calc x < (2 : ℝ) ^ (2 * α) * (2 : ℝ) ^ (-(2 * α)) := mul_lt_mul_of_pos_left hpth h2
      _ = 1 := by rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  have ht : Tendsto (fun n : ℕ => (T : ℝ) * x ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).const_mul (T : ℝ)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds hε))
  refine ⟨L₀, fun L hL n hn => (?_ : _ ≤ (T : ℝ) * x ^ 2 ^ L).trans
    (hL₀ _ (hL.trans Nat.lt_two_pow_self.le))⟩
  refine mul_le_mul (by exact_mod_cast hn) ?_ (div_nonneg (pow_nonneg hx0 _)
    (Real.rpow_nonneg zero_le_two _)) (Nat.cast_nonneg _)
  refine div_le_self (pow_nonneg hx0 _) (Real.one_le_rpow one_le_two ?_)
  positivity

/-- **The threshold `2^{-2α}` for codes changing with the level** (Yamasaki–Koashi,
arXiv:2207.08826v3, Theorem `general_logical_error_rate` for `t = 1`, eq. `p_th`). Let
`C(A l, 2) ≤ 2^{α l}` for `l ≥ 1`, `α ≥ 0` and `0 ≤ p < 2^{-2α}`. For every `T` and `ε > 0` there
is a level `L₀` such that for every `L ≥ L₀`, every chain of `L` level reductions with malignant
pairs of locations of extended rectangles of at most `A l` locations, whose top circuit has at
most `T` locations, computes the ideal outcome distribution of its top circuit within `ε` under
every adversarial local stochastic noise of rate `p` on its physical circuit. -/
theorem exists_level_of_exRecs_of_le_two_rpow {A : ℕ → ℕ} {α p : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ m, ((A (m + 1)).choose 2 : ℝ) ≤ (2 : ℝ) ^ (α * (m + 1 : ℕ))) (hp : 0 ≤ p)
    (hpth : p < (2 : ℝ) ^ (-(2 * α))) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
      ∀ (Loc : ℕ → Type u) [∀ m, DecidableEq (Loc m)] [∀ m, Finite (Loc m)] [Fintype (Loc L)]
      (M : ∀ m, NoisyCircuit (Loc m) Out) (R : ∀ m < L, LevelReduction (M m) (M (m + 1)))
      (E : ∀ m, Loc (m + 1) → Finset (Loc m)),
      (∀ m (hm : m < L) j, (R m hm).malignant j ⊆ (E m j).powersetCard 2) →
      (∀ m < L, ∀ j, #(E m j) ≤ A (m + 1)) → Fintype.card (Loc L) ≤ T →
      ∀ ν : AdvNoise (M 0) I, (∀ l, ν.rate l ≤ p) → statDist ν.out (M L).ideal ≤ ε := by
  obtain ⟨L₀, hL₀⟩ := exists_level_mul_two_rpow_le hα0 hp hpth T hε
  exact ⟨L₀, fun L hL Loc _ _ _ M R E hE hA hT ν hν =>
    (statDist_out_ideal_le_of_exRecs_of_le_two_rpow M L R E hE hA (fun m _ => hα m) hp ν hν).trans
      (hL₀ L hL _ hT)⟩

end Chain

/-! ### Extended rectangles polynomial in the block size -/

/-- An extended rectangle of at most `2^{β (l + 2)}` locations has at most `2^{6 β l}` pairs of
locations, for `l ≥ 1` (Yamasaki–Koashi, arXiv:2207.08826v3, the bound `A(l) ≤ 2^{α l}` from
eq. `G_l_def`). -/
theorem choose_two_le_two_rpow_of_le {A : ℕ} {β : ℝ} (hβ : 0 ≤ β) {l : ℕ} (hl : 1 ≤ l)
    (hA : (A : ℝ) ≤ (2 : ℝ) ^ (β * (l + 2))) : (A.choose 2 : ℝ) ≤ (2 : ℝ) ^ (6 * β * l) := by
  have hc : (A.choose 2 : ℝ) ≤ (A : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow A 2
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  calc (A.choose 2 : ℝ) ≤ (A : ℝ) ^ 2 := hc
    _ ≤ ((2 : ℝ) ^ (β * (l + 2))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hA 2
    _ = (2 : ℝ) ^ (2 * β * (l + 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        ring_nf
    _ ≤ (2 : ℝ) ^ (6 * β * l) := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)

/-- **Extended rectangles polynomial in the block size**: if `A ≤ a 2^{b (l + 2)}` with `a ≥ 1`
and `b ≥ 0`, then `C(A, 2) ≤ 2^{α l}` for `l ≥ 1`, with `α = 6 (log₂ a + b)`. The block size of
the level `l` code `Q_{l+2}` is `2^{l+2} - 1`, so a bound `a N^b` on the extended rectangles in
terms of the block size `N` is of this form (Yamasaki–Koashi, arXiv:2207.08826v3,
`A(l) ≤ 2^{α l}`). -/
theorem choose_two_le_two_rpow_of_le_mul_two_rpow {A : ℕ} {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    {l : ℕ} (hl : 1 ≤ l) (hA : (A : ℝ) ≤ a * (2 : ℝ) ^ (b * (l + 2))) :
    (A.choose 2 : ℝ) ≤ (2 : ℝ) ^ (6 * (Real.logb 2 a + b) * l) := by
  have hla : 0 ≤ Real.logb 2 a := Real.logb_nonneg one_lt_two ha
  refine choose_two_le_two_rpow_of_le (add_nonneg hla hb) hl (hA.trans ?_)
  have hl2 : (1 : ℝ) ≤ (l : ℝ) + 2 := by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  calc a * (2 : ℝ) ^ (b * (l + 2)) = (2 : ℝ) ^ (Real.logb 2 a) * (2 : ℝ) ^ (b * (l + 2)) := by
        rw [Real.rpow_logb two_pos (by norm_num) (by linarith)]
    _ ≤ (2 : ℝ) ^ (Real.logb 2 a * (l + 2)) * (2 : ℝ) ^ (b * (l + 2)) := by
        refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
          (Real.rpow_nonneg zero_le_two _)
        nlinarith
    _ = (2 : ℝ) ^ ((Real.logb 2 a + b) * (l + 2)) := by
        rw [← Real.rpow_add two_pos]
        ring_nf
