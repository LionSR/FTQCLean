/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Threshold

/-!
# Level reductions with a level-dependent constant

In the protocol of Yamasaki and Koashi the code changes from one level of concatenation to the
next, and the number of malignant pairs of an extended rectangle grows with the level: the
level `l` rectangles give the rate recursion `p_l ≤ A(l) p_{l-1}²` with `A(l) ≤ 2^{α l}`. The
threshold theorem of `FTQCLean.FT.Threshold.Threshold` fixes one constant for all levels; this
file iterates level reductions whose constants depend on the level, and solves the recursion.

The levels are counted as in the source: `M 0` is the physical (level `0`) circuit, and `M L` is
the level `L` circuit, the circuit to be computed. A level reduction from `M m` to `M (m + 1)`
turns noise of rate `q` into noise of rate `c (m + 1) * q ^ 2`.

Source: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, Section "Proof of existence of threshold", eqs. `bound`,
`bound_g_l`, `g`, `p_th`, `p_L`, `poly_overhead_threshold`, and Theorem
`general_logical_error_rate`; Nguyen, Pattison, arXiv:2411.03632v2, Lemma `concat-threshold`.

**Correction (Yamasaki–Koashi, Theorem `general_logical_error_rate`):** the theorem is printed
for codes correcting `t ≥ 1` errors with the rate `(p₀/p_th)^{(t+1)^l} p_th`, but its argument
(and the fault-tolerance conditions it relies on) is given only for `t = 1`; the hypothesis
`n_l = exp(O(poly l))` is not used, only the bound on the constants `A(l)`. This file states the
case `t = 1`, with the sharp condition `∑ 2^{-l} log A(l) < ∞` in place of the polynomial growth
hypothesis.

## Main definitions

* `levelRate c p`: the rates `q 0 = p`, `q (m + 1) = c (m + 1) * q m ^ 2`.

## Main statements

* `LevelReduces.trans`, `LevelReduces.chain`: level reductions compose along a finite chain.
* `statDist_out_ideal_le_levelRate`: iterated level reduction with
  level-dependent constants.
* `two_rpow_mul_le_of_rec`: the recursion `2^{g l} q_l ≤ (2^{g (l-1)} q_{l-1})²`.
* `le_div_two_rpow_of_rec_le_two_rpow_mul`, `le_threshold_of_rec_le_two_rpow_mul`: the case
  `c_l ≤ 2^{α l}` with threshold `2^{-2α}` (eqs. `bound`–`p_L`).
* `le_div_two_rpow_of_rec_le_two_rpow_sq`, `le_threshold_of_rec_le_two_rpow_sq`: the case
  `c_l ≤ 2^{α l²}` with threshold `2^{-6α}` (eq. `poly_overhead_threshold`).
* `exists_threshold_of_summable_log`: `∑ 2^{-l} log c_l < ∞` gives a positive threshold.
* `statDist_out_ideal_le_of_le_two_rpow_mul`: the two combined.
* `levelRatePow`, `two_rpow_mul_le_of_rec_pow`, `le_div_two_rpow_of_rec_pow`,
  `le_threshold_of_rec_pow_le_two_rpow_mul`, `exists_threshold_of_summable_log_pow`,
  `statDist_out_ideal_le_of_le_two_rpow_mul_pow`: the general exponent `r = t + 1 ≥ 2`
  generalizations (`q_L ≤ (q_0 / p_th)^{r^L} p_th`), covering Yamasaki–Koashi Theorem
  `general_logical_error_rate` for arbitrary `t ≥ 1` and Nguyen–Pattison Lemma `concat-threshold`
  for arbitrary `g ≥ 2`.
-/

open Finset

/-! ### Composition of level reductions -/

section Chain

variable {Out : Type*} [Fintype Out] {I : Type*} [Fintype I]

/-- Level reductions compose: if noise of rate `q` on `N₂` is simulated by noise of rate `q'` on
`N₁`, and noise of rate `q'` on `N₁` by noise of rate `q''` on `N₀`, then noise of rate `q` on
`N₂` is simulated by noise of rate `q''` on `N₀` (Gottesman, *Surviving as a Quantum Computer in
a Classical World*, Section 14.3.2, the induction over levels). -/
theorem LevelReduces.trans {Loc₂ Loc₁ Loc₀ : Type*} [DecidableEq Loc₂] [DecidableEq Loc₁]
    [DecidableEq Loc₀] {N₂ : NoisyCircuit Loc₂ Out} {N₁ : NoisyCircuit Loc₁ Out}
    {N₀ : NoisyCircuit Loc₀ Out} {q q' q'' : ℝ} (h₂₁ : LevelReduces I N₂ N₁ q q')
    (h₁₀ : LevelReduces I N₁ N₀ q' q'') : LevelReduces I N₂ N₀ q q'' := fun ν hν => by
  obtain ⟨ν₁, hout₁, hrate₁⟩ := h₂₁ ν hν
  obtain ⟨ν₀, hout₀, hrate₀⟩ := h₁₀ ν₁ hrate₁
  exact ⟨ν₀, hout₀.trans hout₁, hrate₀⟩

variable {Loc : ℕ → Type*} [∀ m, DecidableEq (Loc m)]

/-- Level reductions compose along a finite chain `M 0, M 1, …, M L` with rates `q 0, …, q L`:
if each level reduces the rate `q m` on `M m` to `q (m + 1)` on `M (m + 1)`, then noise of rate
`q 0` on `M 0` is simulated by noise of rate `q L` on `M L`. -/
theorem LevelReduces.chain (M : ∀ m, NoisyCircuit (Loc m) Out) (q : ℕ → ℝ) :
    ∀ L : ℕ, (∀ m < L, LevelReduces I (M m) (M (m + 1)) (q m) (q (m + 1))) →
      LevelReduces I (M 0) (M L) (q 0) (q L)
  | 0, _ => fun ν hν => ⟨ν, rfl, hν⟩
  | L + 1, h => (LevelReduces.chain M q L fun m hm => h m (by omega)).trans (h L (by omega))

/-- The rates of a chain of level reductions with level-dependent constants: `levelRate c p 0`
is the physical rate `p`, and `levelRate c p (m + 1) = c (m + 1) * (levelRate c p m) ^ 2` is the
rate at level `m + 1` (Yamasaki–Koashi, arXiv:2207.08826v3, the recursion `p_l ≤ A(l) p_{l-1}²`
preceding eq. `bound`). -/
noncomputable def levelRate (c : ℕ → ℝ) (p : ℝ) : ℕ → ℝ
  | 0 => p
  | m + 1 => c (m + 1) * levelRate c p m ^ 2

@[simp]
theorem levelRate_zero (c : ℕ → ℝ) (p : ℝ) : levelRate c p 0 = p := rfl

theorem levelRate_succ (c : ℕ → ℝ) (p : ℝ) (m : ℕ) :
    levelRate c p (m + 1) = c (m + 1) * levelRate c p m ^ 2 := rfl

theorem levelRate_nonneg {c : ℕ → ℝ} {p : ℝ} (hp : 0 ≤ p) {L : ℕ}
    (hc : ∀ m < L, 0 ≤ c (m + 1)) : ∀ m ≤ L, 0 ≤ levelRate c p m
  | 0, _ => hp
  | m + 1, hm => mul_nonneg (hc m (by omega)) (sq_nonneg _)

/-- **Iterated level reduction with level-dependent constants**. Let
`M 0, M 1, …, M L` be noisy circuits, `M 0` the physical circuit and `M L` the circuit to be
computed, and let the level `m` circuit reduce the rate `levelRate c p m` to the rate
`c (m + 1) * (levelRate c p m) ^ 2` on the level `m + 1` circuit. Then under adversarial local
stochastic noise of rate `p` on the physical circuit, the outcome distribution is within
`T * levelRate c p L` of the ideal outcome distribution of `M L`, where `T` is the number of
locations of `M L` (Yamasaki–Koashi, arXiv:2207.08826v3, Section "Proof of existence of
threshold", the recursive application of the argument of Gottesman preceding eq. `bound`). -/
theorem statDist_out_ideal_le_levelRate (M : ∀ m, NoisyCircuit (Loc m) Out)
    (c : ℕ → ℝ) (p : ℝ) (L : ℕ) [Fintype (Loc L)]
    (hred : ∀ m < L, LevelReduces I (M m) (M (m + 1)) (levelRate c p m)
      (c (m + 1) * levelRate c p m ^ 2))
    (ν : AdvNoise (M 0) I) (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out (M L).ideal ≤ Fintype.card (Loc L) * levelRate c p L := by
  obtain ⟨ν', hout, hrate⟩ := LevelReduces.chain M (levelRate c p) L hred ν hν
  rw [← hout]
  exact ν'.statDist_out_ideal_le_card_mul hrate

end Chain

/-! ### The recursion `q_l ≤ c_l q_{l-1}²` -/

section Recursion

/-- `2^a * 2^(2b - a) = (2^b)^2`. -/
private theorem two_rpow_mul_two_rpow_sub (a b : ℝ) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ (2 * b - a) = ((2 : ℝ) ^ b) ^ 2 := by
  rw [← Real.rpow_add two_pos, ← Real.rpow_mul_natCast zero_le_two]
  congr 1
  push_cast
  ring

/-- `(2^a x)^n / 2^b ≤ (x / 2^{-a})^n 2^{-a}` when `a ≤ b`. -/
/-- A power of `2ᵃ x` divided by `2ᵇ`, for `a ≤ b`, bounded by a power of `x / 2⁻ᵃ`. -/
theorem div_two_rpow_le {x : ℝ} (hx : 0 ≤ x) {a b : ℝ} (n : ℕ) (hab : a ≤ b) :
    ((2 : ℝ) ^ a * x) ^ n / (2 : ℝ) ^ b ≤ (x / (2 : ℝ) ^ (-a)) ^ n * (2 : ℝ) ^ (-a) := by
  rw [Real.rpow_neg zero_le_two a, div_inv_eq_mul, mul_comm x, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (mul_nonneg
    (Real.rpow_nonneg zero_le_two _) hx) _)
  exact inv_anti₀ (Real.rpow_pos_of_pos two_pos _)
    (Real.rpow_le_rpow_of_exponent_le one_le_two hab)

/-- **The normalized recursion** (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `bound_g_l`): if
`q_l ≤ c_l q_{l-1}²` with `q ≥ 0` and `c_l ≤ 2^{2 g(l-1) - g(l)}` for `1 ≤ l ≤ L`, then
`2^{g(L)} q_L ≤ (2^{g(0)} q_0)^{2^L}`. -/
theorem two_rpow_mul_le_of_rec {q c g : ℕ → ℝ} :
    ∀ L : ℕ, (∀ l ≤ L, 0 ≤ q l) → (∀ l < L, q (l + 1) ≤ c (l + 1) * q l ^ 2) →
      (∀ l < L, c (l + 1) ≤ (2 : ℝ) ^ (2 * g l - g (l + 1))) →
      (2 : ℝ) ^ g L * q L ≤ ((2 : ℝ) ^ g 0 * q 0) ^ 2 ^ L
  | 0, _, _, _ => by simp
  | L + 1, hq0, hrec, hc => by
    have ih := two_rpow_mul_le_of_rec L (fun l hl => hq0 l (by omega))
      (fun l hl => hrec l (by omega)) (fun l hl => hc l (by omega))
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ g (L + 1) := Real.rpow_nonneg zero_le_two _
    have hqL : 0 ≤ (2 : ℝ) ^ g L * q L := mul_nonneg (Real.rpow_nonneg zero_le_two _) (hq0 L
      (by omega))
    calc (2 : ℝ) ^ g (L + 1) * q (L + 1)
        ≤ (2 : ℝ) ^ g (L + 1) * ((2 : ℝ) ^ (2 * g L - g (L + 1)) * q L ^ 2) := by
          refine mul_le_mul_of_nonneg_left ((hrec L (by omega)).trans ?_) h2
          exact mul_le_mul_of_nonneg_right (hc L (by omega)) (sq_nonneg _)
      _ = ((2 : ℝ) ^ g L * q L) ^ 2 := by
          rw [← mul_assoc, two_rpow_mul_two_rpow_sub, mul_pow]
      _ ≤ (((2 : ℝ) ^ g 0 * q 0) ^ 2 ^ L) ^ 2 := pow_le_pow_left₀ hqL ih 2
      _ = ((2 : ℝ) ^ g 0 * q 0) ^ 2 ^ (L + 1) := by rw [← pow_mul, pow_succ]

/-- The normalized recursion, solved for `q_L`. -/
theorem le_div_two_rpow_of_rec {q c g : ℕ → ℝ} (L : ℕ) (hq0 : ∀ l ≤ L, 0 ≤ q l)
    (hrec : ∀ l < L, q (l + 1) ≤ c (l + 1) * q l ^ 2)
    (hc : ∀ l < L, c (l + 1) ≤ (2 : ℝ) ^ (2 * g l - g (l + 1))) :
    q L ≤ ((2 : ℝ) ^ g 0 * q 0) ^ 2 ^ L / (2 : ℝ) ^ g L := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos two_pos _), mul_comm]
  exact two_rpow_mul_le_of_rec L hq0 hrec hc

/-- **Doubly exponential suppression with exponentially growing constants** (Yamasaki–Koashi,
arXiv:2207.08826v3, eqs. `bound`, `bound_g_l`, `g` and the display before eq. `p_th`): if
`q_l ≤ c_l q_{l-1}²` with `q ≥ 0` and `c_l ≤ 2^{α l}` for `1 ≤ l ≤ L`, then
`q_L ≤ (2^{2α} q_0)^{2^L} / 2^{α (L + 2)}`. -/
theorem le_div_two_rpow_of_rec_le_two_rpow_mul {q c : ℕ → ℝ} {α : ℝ} (L : ℕ)
    (hq0 : ∀ l ≤ L, 0 ≤ q l) (hrec : ∀ l < L, q (l + 1) ≤ c (l + 1) * q l ^ 2)
    (hc : ∀ l < L, c (l + 1) ≤ (2 : ℝ) ^ (α * (l + 1 : ℕ))) :
    q L ≤ ((2 : ℝ) ^ (2 * α) * q 0) ^ 2 ^ L / (2 : ℝ) ^ (α * (L + 2 : ℕ)) := by
  have h := le_div_two_rpow_of_rec (g := fun l => α * (l + 2 : ℕ)) L hq0 hrec fun l hl => by
    refine (hc l hl).trans_eq ?_
    congr 1
    push_cast
    ring
  simpa [mul_comm α 2] using h

/-- **The threshold `2^{-2α}`** (Yamasaki–Koashi, arXiv:2207.08826v3, eqs. `p_th` and `p_L`):
if `q_l ≤ c_l q_{l-1}²` with `q ≥ 0` and `c_l ≤ 2^{α l}` for `1 ≤ l ≤ L`, where `α ≥ 0`, then
with `p_th = 2^{-2α}`, `q_L ≤ (q_0 / p_th)^{2^L} p_th`. -/
theorem le_threshold_of_rec_le_two_rpow_mul {q c : ℕ → ℝ} {α : ℝ} (hα : 0 ≤ α) (L : ℕ)
    (hq0 : ∀ l ≤ L, 0 ≤ q l) (hrec : ∀ l < L, q (l + 1) ≤ c (l + 1) * q l ^ 2)
    (hc : ∀ l < L, c (l + 1) ≤ (2 : ℝ) ^ (α * (l + 1 : ℕ))) :
    q L ≤ (q 0 / (2 : ℝ) ^ (-(2 * α))) ^ 2 ^ L * (2 : ℝ) ^ (-(2 * α)) := by
  refine (le_div_two_rpow_of_rec_le_two_rpow_mul L hq0 hrec hc).trans
    (div_two_rpow_le (hq0 0 (Nat.zero_le _)) _ ?_)
  push_cast
  nlinarith [(L.cast_nonneg : (0 : ℝ) ≤ L)]

/-- **Doubly exponential suppression with constants `2^{α l²}`** (Yamasaki–Koashi,
arXiv:2207.08826v3, the paragraph of eq. `poly_overhead_threshold`): if `q_l ≤ c_l q_{l-1}²`
with `q ≥ 0` and `c_l ≤ 2^{α l²}` for `1 ≤ l ≤ L`, then with `g(l) = α (l² + 4 l + 6)`,
`q_L ≤ (2^{6α} q_0)^{2^L} / 2^{g(L)}`. -/
theorem le_div_two_rpow_of_rec_le_two_rpow_sq {q c : ℕ → ℝ} {α : ℝ} (L : ℕ)
    (hq0 : ∀ l ≤ L, 0 ≤ q l) (hrec : ∀ l < L, q (l + 1) ≤ c (l + 1) * q l ^ 2)
    (hc : ∀ l < L, c (l + 1) ≤ (2 : ℝ) ^ (α * ((l + 1 : ℕ) : ℝ) ^ 2)) :
    q L ≤ ((2 : ℝ) ^ (6 * α) * q 0) ^ 2 ^ L
      / (2 : ℝ) ^ (α * (((L : ℕ) : ℝ) ^ 2 + 4 * L + 6)) := by
  have h := le_div_two_rpow_of_rec (g := fun l => α * (((l : ℕ) : ℝ) ^ 2 + 4 * l + 6)) L hq0
    hrec fun l hl => by
      refine (hc l hl).trans_eq ?_
      congr 1
      push_cast
      ring
  simpa [mul_comm α 6] using h

/-- **The threshold `2^{-6α}`** (Yamasaki–Koashi, arXiv:2207.08826v3, the paragraph of eq.
`poly_overhead_threshold`): if `q_l ≤ c_l q_{l-1}²` with `q ≥ 0` and `c_l ≤ 2^{α l²}` for
`1 ≤ l ≤ L`, where `α ≥ 0`, then with `p_th = 2^{-6α}`, `q_L ≤ (q_0 / p_th)^{2^L} p_th`. -/
theorem le_threshold_of_rec_le_two_rpow_sq {q c : ℕ → ℝ} {α : ℝ} (hα : 0 ≤ α) (L : ℕ)
    (hq0 : ∀ l ≤ L, 0 ≤ q l) (hrec : ∀ l < L, q (l + 1) ≤ c (l + 1) * q l ^ 2)
    (hc : ∀ l < L, c (l + 1) ≤ (2 : ℝ) ^ (α * ((l + 1 : ℕ) : ℝ) ^ 2)) :
    q L ≤ (q 0 / (2 : ℝ) ^ (-(6 * α))) ^ 2 ^ L * (2 : ℝ) ^ (-(6 * α)) := by
  refine (le_div_two_rpow_of_rec_le_two_rpow_sq L hq0 hrec hc).trans
    (div_two_rpow_le (hq0 0 (Nat.zero_le _)) _ ?_)
  have hL : (0 : ℝ) ≤ L := L.cast_nonneg
  nlinarith [mul_nonneg hα (add_nonneg (sq_nonneg (L : ℝ)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    hL))]

/-- **A positive threshold from `∑ 2^{-l} log c_l < ∞`** (Nguyen–Pattison, arXiv:2411.03632v2,
Lemma `concat-threshold`, for `g = 2`; the sharp form of the hypothesis
`A(l) = exp(O(poly l))` of Yamasaki–Koashi, arXiv:2207.08826v3, Theorem
`general_logical_error_rate`). If the constants are positive and
`∑_{l ≥ 1} log c_l / 2^l` converges, there is `p_th > 0` such that every nonnegative sequence
with `q_l ≤ c_l q_{l-1}²` satisfies `q_L ≤ (q_0 / p_th)^{2^L} p_th` for every `L`. -/
theorem exists_threshold_of_summable_log {c : ℕ → ℝ} (hc : ∀ l, 0 < c (l + 1))
    (hsum : Summable fun l : ℕ => Real.log (c (l + 1)) / 2 ^ (l + 1)) :
    ∃ pth : ℝ, 0 < pth ∧ ∀ q : ℕ → ℝ, (∀ l, 0 ≤ q l) →
      (∀ l, q (l + 1) ≤ c (l + 1) * q l ^ 2) → ∀ L, q L ≤ (q 0 / pth) ^ 2 ^ L * pth := by
  set a : ℕ → ℝ := fun l => Real.logb 2 (c (l + 1)) / 2 ^ (l + 1) with ha
  have hsa : Summable a := by
    have : a = fun l => (Real.log 2)⁻¹ * (Real.log (c (l + 1)) / 2 ^ (l + 1)) := by
      funext l
      simp only [ha, Real.logb]
      ring
    rw [this]
    exact hsum.mul_left _
  set B : ℝ := ∑' l, |a l| with hB
  have hB0 : 0 ≤ B := tsum_nonneg fun _ => abs_nonneg _
  have hpart : ∀ L, ∑ l ∈ range L, a l ≤ B := fun L =>
    (sum_le_sum fun l _ => le_abs_self (a l)).trans
      (hsa.abs.sum_le_tsum _ fun _ _ => abs_nonneg _)
  set g : ℕ → ℝ := fun L => 2 ^ L * (2 * B - ∑ l ∈ range L, a l) with hg
  refine ⟨(2 : ℝ) ^ (-(2 * B)), Real.rpow_pos_of_pos two_pos _, fun q hq0 hrec L => ?_⟩
  have hgc : ∀ l, c (l + 1) = (2 : ℝ) ^ (2 * g l - g (l + 1)) := by
    intro l
    have : 2 * g l - g (l + 1) = Real.logb 2 (c (l + 1)) := by
      simp only [hg, ha, sum_range_succ, pow_succ]
      field_simp
      ring
    rw [this, Real.rpow_logb two_pos (by norm_num) (hc l)]
  have h := le_div_two_rpow_of_rec (g := g) L (fun l _ => hq0 l) (fun l _ => hrec l)
    fun l _ => (hgc l).le
  have hg0 : g 0 = 2 * B := by simp [hg]
  have hgL : 2 * B ≤ g L := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp [hg0]
    · have h2L : (2 : ℝ) ≤ 2 ^ L := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ L := pow_le_pow_right₀ one_le_two hL
      have := hpart L
      simp only [hg]
      nlinarith
  rw [hg0] at h
  exact h.trans (div_two_rpow_le (hq0 0) _ hgL)

end Recursion

/-! ### Iterated level reduction with exponentially growing constants -/

section Combined

variable {Out : Type*} [Fintype Out] {I : Type*} [Fintype I] {Loc : ℕ → Type*}
  [∀ m, DecidableEq (Loc m)]

/-- **The threshold theorem with exponentially growing constants**, against the abstract
interface (Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_logical_error_rate` for
`t = 1`, with eqs. `A_n`, `bound` and `p_L`). Let `M 0, …, M L` be a chain of noisy circuits,
`M 0` physical, whose level `m` reduces the rate `levelRate c p m` to
`c (m + 1) * (levelRate c p m) ^ 2`, with `0 ≤ c l ≤ 2^{α l}` for `1 ≤ l ≤ L`. Then under
adversarial local stochastic noise of rate `p ≥ 0` the outcome distribution of the physical
circuit is within `T (2^{2α} p)^{2^L} / 2^{α (L + 2)}` of the ideal outcome distribution of
`M L`, where `T` is the number of locations of `M L`.

**Correction:** the case `t = 1` of the printed theorem; see the module docstring. -/
theorem statDist_out_ideal_le_of_le_two_rpow_mul
    (M : ∀ m, NoisyCircuit (Loc m) Out) {c : ℕ → ℝ} {α p : ℝ} (hp : 0 ≤ p) (L : ℕ)
    [Fintype (Loc L)] (hc0 : ∀ m < L, 0 ≤ c (m + 1))
    (hc : ∀ m < L, c (m + 1) ≤ (2 : ℝ) ^ (α * (m + 1 : ℕ)))
    (hred : ∀ m < L, LevelReduces I (M m) (M (m + 1)) (levelRate c p m)
      (c (m + 1) * levelRate c p m ^ 2))
    (ν : AdvNoise (M 0) I) (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out (M L).ideal
      ≤ Fintype.card (Loc L) * (((2 : ℝ) ^ (2 * α) * p) ^ 2 ^ L / (2 : ℝ) ^ (α * (L + 2 : ℕ))) :=
  (statDist_out_ideal_le_levelRate M c p L hred ν hν).trans
    (mul_le_mul_of_nonneg_left (le_div_two_rpow_of_rec_le_two_rpow_mul L
      (levelRate_nonneg hp hc0) (fun _ _ => le_rfl) hc) (Nat.cast_nonneg _))

end Combined

/-! ### General exponent `r = t + 1 ≥ 2` (`q_l ≤ c_l q_{l-1}^r`) -/

section GeneralPow

/-- Level-dependent rates under general exponent `r` (`r = t + 1` for `t`-error-correcting
codes): `levelRatePow r c p 0 = p`, `levelRatePow r c p (m + 1) = c (m + 1) * q_m ^ r`. -/
noncomputable def levelRatePow (r : ℕ) (c : ℕ → ℝ) (p : ℝ) : ℕ → ℝ
  | 0 => p
  | m + 1 => c (m + 1) * levelRatePow r c p m ^ r

@[simp]
theorem levelRatePow_zero (r : ℕ) (c : ℕ → ℝ) (p : ℝ) : levelRatePow r c p 0 = p := rfl

theorem levelRatePow_succ (r : ℕ) (c : ℕ → ℝ) (p : ℝ) (m : ℕ) :
    levelRatePow r c p (m + 1) = c (m + 1) * levelRatePow r c p m ^ r := rfl

theorem levelRatePow_nonneg {r : ℕ} {c : ℕ → ℝ} {p : ℝ} (hp : 0 ≤ p) {L : ℕ}
    (hc : ∀ m < L, 0 ≤ c (m + 1)) : ∀ m ≤ L, 0 ≤ levelRatePow r c p m
  | 0, _ => hp
  | m + 1, hm =>
      mul_nonneg (hc m (by omega)) (pow_nonneg (levelRatePow_nonneg hp hc m (by omega)) r)

/-- `2^a * 2^(r * b - a) = (2^b)^r`. -/
private theorem two_rpow_mul_two_rpow_sub_pow (r : ℕ) (a b : ℝ) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ ((r : ℝ) * b - a) = ((2 : ℝ) ^ b) ^ r := by
  rw [← Real.rpow_add two_pos, ← Real.rpow_mul_natCast zero_le_two]
  congr 1
  ring

/-- **Normalized general-`r` recursion**: if `q_l ≤ c_l q_{l-1}^r` with `q ≥ 0` and
`c_l ≤ 2^{r g(l-1) - g(l)}` for `1 ≤ l ≤ L`, then `2^{g(L)} q_L ≤ (2^{g(0)} q_0)^{r^L}`. -/
theorem two_rpow_mul_le_of_rec_pow {r : ℕ} {q c g : ℕ → ℝ} :
    ∀ L : ℕ, (∀ l ≤ L, 0 ≤ q l) → (∀ l < L, q (l + 1) ≤ c (l + 1) * q l ^ r) →
      (∀ l < L, c (l + 1) ≤ (2 : ℝ) ^ ((r : ℝ) * g l - g (l + 1))) →
      (2 : ℝ) ^ g L * q L ≤ ((2 : ℝ) ^ g 0 * q 0) ^ r ^ L
  | 0, _, _, _ => by simp
  | L + 1, hq0, hrec, hc => by
    have ih := two_rpow_mul_le_of_rec_pow L (fun l hl => hq0 l (by omega))
      (fun l hl => hrec l (by omega)) (fun l hl => hc l (by omega))
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ g (L + 1) := Real.rpow_nonneg zero_le_two _
    have hqL : 0 ≤ (2 : ℝ) ^ g L * q L :=
      mul_nonneg (Real.rpow_nonneg zero_le_two _) (hq0 L (by omega))
    calc (2 : ℝ) ^ g (L + 1) * q (L + 1)
        ≤ (2 : ℝ) ^ g (L + 1) * ((2 : ℝ) ^ ((r : ℝ) * g L - g (L + 1)) * q L ^ r) := by
          refine mul_le_mul_of_nonneg_left ((hrec L (by omega)).trans ?_) h2
          exact mul_le_mul_of_nonneg_right (hc L (by omega)) (pow_nonneg (hq0 L (by omega)) r)
      _ = ((2 : ℝ) ^ g L * q L) ^ r := by
          rw [← mul_assoc, two_rpow_mul_two_rpow_sub_pow, mul_pow]
      _ ≤ (((2 : ℝ) ^ g 0 * q 0) ^ r ^ L) ^ r := pow_le_pow_left₀ hqL ih r
      _ = ((2 : ℝ) ^ g 0 * q 0) ^ r ^ (L + 1) := by rw [← pow_mul, pow_succ]

/-- The normalized general-`r` recursion, solved for `q_L`. -/
theorem le_div_two_rpow_of_rec_pow {r : ℕ} {q c g : ℕ → ℝ} (L : ℕ)
    (hq0 : ∀ l ≤ L, 0 ≤ q l) (hrec : ∀ l < L, q (l + 1) ≤ c (l + 1) * q l ^ r)
    (hc : ∀ l < L, c (l + 1) ≤ (2 : ℝ) ^ ((r : ℝ) * g l - g (l + 1))) :
    q L ≤ ((2 : ℝ) ^ g 0 * q 0) ^ r ^ L / (2 : ℝ) ^ g L := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos two_pos _), mul_comm]
  exact two_rpow_mul_le_of_rec_pow L hq0 hrec hc

/-- **Doubly exponential suppression for general `r = t + 1 ≥ 2` with exponentially growing
constants `c_l ≤ 2^{α l}`** (Yamasaki–Koashi, arXiv:2207.08826v3, Theorem
`general_logical_error_rate` for arbitrary `t ≥ 1`). With
`g(l) = α (l / (r - 1) + r / (r - 1)^2)` and `p_th = 2^{-α r / (r - 1)^2}`,
`q_L ≤ (q_0 / p_th)^{r^L} p_th`. -/
theorem le_threshold_of_rec_pow_le_two_rpow_mul {r : ℕ} (hr : 2 ≤ r) {q c : ℕ → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (L : ℕ) (hq0 : ∀ l ≤ L, 0 ≤ q l)
    (hrec : ∀ l < L, q (l + 1) ≤ c (l + 1) * q l ^ r)
    (hc : ∀ l < L, c (l + 1) ≤ (2 : ℝ) ^ (α * (l + 1 : ℕ))) :
    let pth : ℝ := (2 : ℝ) ^ (-(α * (r : ℝ) / ((r : ℝ) - 1) ^ 2))
    q L ≤ (q 0 / pth) ^ r ^ L * pth := by
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  let g : ℕ → ℝ := fun l => α * ((l : ℝ) / ((r : ℝ) - 1) + (r : ℝ) / ((r : ℝ) - 1) ^ 2)
  have hdiv := le_div_two_rpow_of_rec_pow (r := r) (g := g) L hq0 hrec fun l hl => by
    refine (hc l hl).trans_eq ?_
    congr 1
    simp only [g]
    push_cast
    field_simp [hr1.ne']
    ring
  have hg0 : g 0 = α * (r : ℝ) / ((r : ℝ) - 1) ^ 2 := by
    simp only [g, Nat.cast_zero, zero_div, zero_add]
    ring
  have hg_le : g 0 ≤ g L := by
    simp only [g, Nat.cast_zero, zero_div, zero_add]
    have hterm : 0 ≤ α * ((L : ℝ) / ((r : ℝ) - 1)) := by positivity
    linarith
  dsimp only
  rw [← hg0]
  exact hdiv.trans (div_two_rpow_le (hq0 0 (Nat.zero_le _)) _ hg_le)

/-- **Nguyen–Pattison Lemma `concat-threshold` for arbitrary exponent `r ≥ 2`**
(arXiv:2411.03632v2, Lemma `concat-threshold`; Yamasaki–Koashi, Theorem
`general_logical_error_rate` for arbitrary `t = r - 1 ≥ 1`). If `c_l > 0` and
`∑_{l ≥ 1} log c_l / r^l` converges, there is `p_th > 0` such that every nonnegative sequence
with `q_l ≤ c_l q_{l-1}^r` satisfies `q_L ≤ (q_0 / p_th)^{r^L} p_th` for every `L`. -/
theorem exists_threshold_of_summable_log_pow {r : ℕ} (hr : 2 ≤ r) {c : ℕ → ℝ}
    (hc : ∀ l, 0 < c (l + 1))
    (hsum : Summable fun l : ℕ => Real.log (c (l + 1)) / (r : ℝ) ^ (l + 1)) :
    ∃ pth : ℝ, 0 < pth ∧ ∀ q : ℕ → ℝ, (∀ l, 0 ≤ q l) →
      (∀ l, q (l + 1) ≤ c (l + 1) * q l ^ r) → ∀ L, q L ≤ (q 0 / pth) ^ r ^ L * pth := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set a : ℕ → ℝ := fun l => Real.logb 2 (c (l + 1)) / (r : ℝ) ^ (l + 1) with ha
  have hsa : Summable a := by
    have : a = fun l => (Real.log 2)⁻¹ * (Real.log (c (l + 1)) / (r : ℝ) ^ (l + 1)) := by
      funext l
      simp only [ha, Real.logb]
      ring
    rw [this]
    exact hsum.mul_left _
  set B : ℝ := ∑' l, |a l| with hB
  have hB0 : 0 ≤ B := tsum_nonneg fun _ => abs_nonneg _
  have hpart : ∀ L, ∑ l ∈ range L, a l ≤ B := fun L =>
    (sum_le_sum fun l _ => le_abs_self (a l)).trans
      (hsa.abs.sum_le_tsum _ fun _ _ => abs_nonneg _)
  set g : ℕ → ℝ := fun L => (r : ℝ) ^ L * (2 * B - ∑ l ∈ range L, a l) with hg
  refine ⟨(2 : ℝ) ^ (-(2 * B)), Real.rpow_pos_of_pos two_pos _, fun q hq0 hrec L => ?_⟩
  have hgc : ∀ l, c (l + 1) = (2 : ℝ) ^ ((r : ℝ) * g l - g (l + 1)) := by
    intro l
    have hpow_ne : (r : ℝ) ^ l ≠ 0 := pow_ne_zero l hr_pos.ne'
    have : (r : ℝ) * g l - g (l + 1) = Real.logb 2 (c (l + 1)) := by
      simp only [hg, ha, sum_range_succ, pow_succ]
      field_simp [hr_pos.ne', hpow_ne]
      ring
    rw [this, Real.rpow_logb two_pos (by norm_num) (hc l)]
  have h := le_div_two_rpow_of_rec_pow (r := r) (g := g) L (fun l _ => hq0 l) (fun l _ => hrec l)
    fun l _ => (hgc l).le
  have hg0 : g 0 = 2 * B := by simp [hg]
  have hgL : 2 * B ≤ g L := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp [hg0]
    · have hrL : (2 : ℝ) ≤ (r : ℝ) ^ L := by
        calc (2 : ℝ) ≤ (r : ℝ) := hr2
          _ = (r : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (r : ℝ) ^ L := pow_le_pow_right₀ (by linarith) hL
      have := hpart L
      simp only [hg]
      nlinarith
  rw [hg0] at h
  exact h.trans (div_two_rpow_le (hq0 0) _ hgL)

/-- **Iterated level reduction for general `r = t + 1 ≥ 2`** with exponentially growing constants
`c_l ≤ 2^{α l}` (Yamasaki–Koashi, Theorem `general_logical_error_rate` for arbitrary `t ≥ 1`). -/
theorem statDist_out_ideal_le_of_le_two_rpow_mul_pow {Out : Type*} [Fintype Out]
    {I : Type*} [Fintype I] {Loc : ℕ → Type*} [∀ m, DecidableEq (Loc m)]
    {r : ℕ} (hr : 2 ≤ r) (M : ∀ m, NoisyCircuit (Loc m) Out) {c : ℕ → ℝ} {α p : ℝ}
    (hα : 0 ≤ α) (hp : 0 ≤ p) (L : ℕ) [Fintype (Loc L)]
    (hc0 : ∀ m < L, 0 ≤ c (m + 1))
    (hc : ∀ m < L, c (m + 1) ≤ (2 : ℝ) ^ (α * (m + 1 : ℕ)))
    (hred : ∀ m < L, LevelReduces I (M m) (M (m + 1)) (levelRatePow r c p m)
      (c (m + 1) * levelRatePow r c p m ^ r))
    (ν : AdvNoise (M 0) I) (hν : ∀ l, ν.rate l ≤ p) :
    let pth : ℝ := (2 : ℝ) ^ (-(α * (r : ℝ) / ((r : ℝ) - 1) ^ 2))
    statDist ν.out (M L).ideal ≤ Fintype.card (Loc L) * ((p / pth) ^ r ^ L * pth) := by
  obtain ⟨ν', hout, hrate⟩ := LevelReduces.chain M (levelRatePow r c p) L hred ν hν
  rw [← hout]
  refine (ν'.statDist_out_ideal_le_card_mul hrate).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact le_threshold_of_rec_pow_le_two_rpow_mul hr hα L (levelRatePow_nonneg hp hc0)
    (fun _ _ => le_rfl) hc

end GeneralPow
