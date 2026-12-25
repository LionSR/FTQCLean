/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.LevelReduction
import FTQCLean.ForMathlib.Probability.RateRecursion

/-!
# The threshold theorem against the abstract interface

A *tower* is a sequence `N 0, N 1, N 2, …` of noisy circuits with the same classical outcomes:
`N 0` is the circuit to be computed and `N (k + 1)` is a fault-tolerant simulation of `N k`.
Suppose every level reduces: noise of rate `q` on `N (k + 1)` is simulated by noise of rate at
most `c * q ^ (t + 1)` on `N k`, for all `q` up to the physical rate `p`. Then noise of rate `p`
on `N l` is simulated by noise on `N 0` of rate at most

`p * (c * p ^ t) ^ G l`, where `G l = ∑ j < l, (t + 1) ^ j` and `t * G l + 1 = (t + 1) ^ l`,

and the outcome distribution of `N l` is within `T` times this rate of the ideal outcome
distribution of `N 0`, where `T` is the number of locations of `N 0`. Below the threshold
`c * p ^ t < 1`, that is `p < c ^ (-1 / t)`, the error decays doubly exponentially in the number
of levels when `t ≥ 1`. For `t = 1` the bound is `T * p_T * (p / p_T) ^ (2 ^ l)` with
`p_T = 1 / c`, and `c` can be taken to be the number of pairs of locations of the largest
extended rectangle.

The hypothesis is provided, level by level, by a `LevelReduction`
(`LevelReduction.levelReduces_choose`, `LevelReduction.levelReduces_of_enumerator_le`); nothing
in this file refers to codes, gadgets or operators.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 and its
proof in Section 14.3.2 (eqs. (14.54)-(14.59)), Theorem 14.7 and Definition 14.10.

## Main definitions

* `ToleratesRate I N p`: arbitrary accuracy is reached at the physical rate `p`.

## Main statements

* `exists_advNoise_zero_of_levelReduces`: iterated level reduction.
* `totalVariationDistance_out_ideal_le_of_levelReduces`: the accuracy of the level `l` simulation.
* `toleratesRate_of_levelReduces`: below the threshold every accuracy is reached.
* `totalVariationDistance_out_ideal_le_of_levelReduces_sq`: the case `t = 1` in the form of
  Theorem 10.4.
* `totalVariationDistance_out_ideal_le_of_log_div_log_le`: the number of levels of eq. (14.58).
* `card_loc_le_pow_mul`: the size of the level `l` simulation.
* `exists_level_totalVariationDistance_le_and_card_le`: accuracy `ε` with polylogarithmic overhead.
* `toleratesRate_of_choose`: the threshold from the size of the largest extended rectangle.
* `toleratesRate_of_enumerator_le`: the threshold from the enumerators of malignant sets.
-/

open Finset

section Size

variable {Loc : ℕ → Type*} [∀ k, Fintype (Loc k)]

/-- If one level of simulation multiplies the number of locations by at most `B`, the level `l`
simulation has at most `B ^ l` times the locations of the original circuit
(Gottesman, Section 14.3.2, p. 272). -/
theorem card_loc_le_pow_mul {B : ℕ}
    (hB : ∀ k, Fintype.card (Loc (k + 1)) ≤ B * Fintype.card (Loc k)) (l : ℕ) :
    Fintype.card (Loc l) ≤ B ^ l * Fintype.card (Loc 0) := by
  induction l with
  | zero => simp
  | succ l ih =>
    calc Fintype.card (Loc (l + 1)) ≤ B * Fintype.card (Loc l) := hB l
      _ ≤ B * (B ^ l * Fintype.card (Loc 0)) := Nat.mul_le_mul_left B ih
      _ = B ^ (l + 1) * Fintype.card (Loc 0) := by ring

end Size

variable {Out : Type*} [Fintype Out] {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)]
  {I : Type*} [Fintype I]

/-- The tower `N` tolerates the physical rate `p`: for every accuracy `ε > 0`, all sufficiently
high levels of the tower, under any adversarial local stochastic noise with rates at most `p`,
have an outcome distribution within `ε` of the ideal outcome distribution of `N 0`. The
threshold of a fault-tolerant protocol is the supremum of the rates tolerated by all its towers
(Gottesman, Definition 14.10, p. 274). -/
def ToleratesRate (I : Type*) [Fintype I] (N : ∀ k, NoisyCircuit (Loc k) Out) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ ν : AdvNoise (N l) I,
    (∀ L, ν.rate L ≤ p) → totalVariationDistance ν.out (N 0).ideal ≤ ε

/-- Iterated level reduction. If, at every level of a tower, noise of rate `q ≤ p` is simulated
by noise of rate `c * q ^ (t + 1)` one level down, and `c * p ^ t ≤ 1`, then noise of rate `p`
on the level `l` is simulated by noise on the level `0` of rate `p * (c * p ^ t) ^ G l`, with
`G l = ∑ j < l, (t + 1) ^ j` (Gottesman, eqs. (14.55)-(14.57), p. 271). -/
theorem exists_advNoise_zero_of_levelReduces (N : ∀ k, NoisyCircuit (Loc k) Out) {c : ℝ}
    {t : ℕ} (hc : 0 ≤ c) :
    ∀ (l : ℕ) {p : ℝ}, 0 ≤ p → c * p ^ t ≤ 1 →
      (∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ (t + 1))) →
      ∀ ν : AdvNoise (N l) I, (∀ L, ν.rate L ≤ p) →
        ∃ ν₀ : AdvNoise (N 0) I, ν₀.out = ν.out ∧
          ∀ L, ν₀.rate L ≤ p * (c * p ^ t) ^ ∑ j ∈ range l, (t + 1) ^ j := by
  intro l
  induction l with
  | zero => exact fun _ _ _ ν hν => ⟨ν, rfl, by simpa using hν⟩
  | succ l ih =>
    intro p hp hθ hred ν hν
    obtain ⟨ν', hout', hrate'⟩ := hred l p hp le_rfl ν hν
    have hθ0 : 0 ≤ c * p ^ t := mul_nonneg hc (pow_nonneg hp t)
    have hp' : 0 ≤ c * p ^ (t + 1) := mul_nonneg hc (pow_nonneg hp _)
    have hp'p : c * p ^ (t + 1) ≤ p :=
      calc c * p ^ (t + 1) = p * (c * p ^ t) := by ring
        _ ≤ p := mul_le_of_le_one_right hp hθ
    have hθ' : c * (c * p ^ (t + 1)) ^ t ≤ 1 :=
      calc c * (c * p ^ (t + 1)) ^ t = (c * p ^ t) ^ (t + 1) := by ring
        _ ≤ 1 := pow_le_one₀ hθ0 hθ
    obtain ⟨ν₀, hout₀, hrate₀⟩ :=
      ih hp' hθ' (fun k q hq hq' => hred k q hq (hq'.trans hp'p)) ν' hrate'
    refine ⟨ν₀, hout₀.trans hout', fun L => (hrate₀ L).trans_eq ?_⟩
    rw [← iterate_mul_pow c t (c * p ^ (t + 1)) l, ← iterate_mul_pow c t p (l + 1),
      Function.iterate_succ_apply]

/-- The accuracy of the level `l` of a tower: under the hypotheses of iterated level reduction,
the outcome distribution of `N l` under noise of rate `p` is within
`T * p * (c * p ^ t) ^ G l` of the ideal outcome distribution of `N 0`, where `T` is the number
of locations of `N 0` (Gottesman, Theorem 10.4, p. 173, and eqs. (14.57), (14.59),
pp. 271-272, for a code correcting `t` errors). -/
theorem totalVariationDistance_out_ideal_le_of_levelReduces [Fintype (Loc 0)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) {c p : ℝ} {t : ℕ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hθ : c * p ^ t ≤ 1)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ (t + 1)))
    (l : ℕ) (ν : AdvNoise (N l) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (N 0).ideal
      ≤ Fintype.card (Loc 0) * (p * (c * p ^ t) ^ ∑ j ∈ range l, (t + 1) ^ j) := by
  obtain ⟨ν₀, hout₀, hrate₀⟩ := exists_advNoise_zero_of_levelReduces N hc l hp hθ hred ν hν
  rw [← hout₀]
  exact ν₀.totalVariationDistance_out_ideal_le_card_mul hrate₀

/-- The threshold theorem against the abstract interface: a tower whose levels reduce the rate
`q ≤ p` to `c * q ^ (t + 1)` tolerates the physical rate `p` as soon as `c * p ^ t < 1`
(Gottesman, Theorem 10.4, p. 173, first assertion). -/
theorem toleratesRate_of_levelReduces [Finite (Loc 0)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) {c p : ℝ} {t : ℕ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hθ : c * p ^ t < 1)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ (t + 1))) :
    ToleratesRate I N p := by
  cases nonempty_fintype (Loc 0)
  intro ε hε
  have hθ0 : 0 ≤ c * p ^ t := mul_nonneg hc (pow_nonneg hp t)
  have hlim : Filter.Tendsto (fun l : ℕ => (Fintype.card (Loc 0) : ℝ) *
      (p * (c * p ^ t) ^ ∑ j ∈ range l, (t + 1) ^ j)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_sum_range_pow hθ0 hθ t).const_mul p).const_mul
      (Fintype.card (Loc 0) : ℝ)
  obtain ⟨l₀, hl₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  exact ⟨l₀, fun l hl ν hν =>
    (totalVariationDistance_out_ideal_le_of_levelReduces N hc hp hθ.le hred l ν hν).trans
      (hl₀ l hl).le⟩

/-- The case `t = 1` in the form of the book: if every level reduces the rate `q ≤ p` to
`c * q ^ 2` and `p` is below the threshold `p_T = 1 / c`, the level `l` of the tower is within
`T * p_T * (p / p_T) ^ (2 ^ l)` of the ideal outcome distribution
(Gottesman, Theorem 10.4, p. 173, and eq. (14.57), p. 271). -/
theorem totalVariationDistance_out_ideal_le_of_levelReduces_sq [Fintype (Loc 0)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) {c p : ℝ}
    (hc : 0 < c) (hp0 : 0 ≤ p) (hp : p ≤ 1 / c)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ 2))
    (l : ℕ) (ν : AdvNoise (N l) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (N 0).ideal ≤ Fintype.card (Loc 0) * ((c * p) ^ (2 ^ l) / c) := by
  have hθ : c * p ^ 1 ≤ 1 := by
    rw [pow_one]
    calc c * p ≤ c * (1 / c) := mul_le_mul_of_nonneg_left hp hc.le
      _ = 1 := mul_one_div_cancel hc.ne'
  have h := totalVariationDistance_out_ideal_le_of_levelReduces N hc.le hp0 hθ hred l ν hν
  rwa [← iterate_mul_pow c 1 p l, iterate_sq_eq hc.ne' p l] at h

/-- The number of levels that reaches the accuracy `ε` when `t = 1`: it suffices that
`2 ^ l ≥ log (T p_T / ε) / log (p_T / p)` with `p_T = 1 / c`
(Gottesman, eq. (14.58), p. 272). -/
theorem totalVariationDistance_out_ideal_le_of_log_div_log_le [Fintype (Loc 0)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) {c p : ℝ}
    (hc : 0 < c) (hp0 : 0 < p) (hp : p < 1 / c)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ 2))
    {ε : ℝ} (hε : 0 < ε) {l : ℕ}
    (hl : Real.log (Fintype.card (Loc 0) / (c * ε)) / Real.log (1 / (c * p)) ≤ 2 ^ l)
    (ν : AdvNoise (N l) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (N 0).ideal ≤ ε := by
  have h := totalVariationDistance_out_ideal_le_of_levelReduces_sq N hc hp0.le hp.le hred l ν hν
  refine h.trans ?_
  rcases Nat.eq_zero_or_pos (Fintype.card (Loc 0)) with hT | hT
  · simp [hT, hε.le]
  have hT' : (0 : ℝ) < Fintype.card (Loc 0) := Nat.cast_pos.mpr hT
  have hθ0 : 0 < c * p := mul_pos hc hp0
  have hθ1 : c * p < 1 := by
    calc c * p < c * (1 / c) := mul_lt_mul_of_pos_left hp hc
      _ = 1 := mul_one_div_cancel hc.ne'
  have hδ : 0 < c * ε / Fintype.card (Loc 0) := div_pos (mul_pos hc hε) hT'
  have hlog : Real.log (c * ε / Fintype.card (Loc 0)) / Real.log (c * p)
      = Real.log (Fintype.card (Loc 0) / (c * ε)) / Real.log (1 / (c * p)) := by
    rw [← neg_div_neg_eq, ← Real.log_inv, ← Real.log_inv, inv_div, one_div]
  have hpow : (c * p) ^ (2 ^ l) ≤ c * ε / Fintype.card (Loc 0) :=
    pow_le_of_log_div_log_le hθ0 hθ1 hδ (by rw [hlog]; exact_mod_cast hl)
  calc (Fintype.card (Loc 0) : ℝ) * ((c * p) ^ (2 ^ l) / c)
      ≤ Fintype.card (Loc 0) * (c * ε / Fintype.card (Loc 0) / c) := by gcongr
    _ = ε := by field_simp

/-- The threshold theorem with its overhead, against the abstract interface, for `t = 1`. Let
every level of a tower reduce the rate `q ≤ p` to `c * q ^ 2` and multiply the number of
locations by at most `B`, and let `0 < p < p_T = 1 / c`. Then for every `ε > 0` some level of
the tower is within `ε` of the ideal outcome distribution under every noise of rate `p`, and has
at most `B * x ^ log₂ B` times the `T` locations of the original circuit, where
`x = max 1 (log (T p_T / ε) / log (p_T / p))` (Gottesman, Theorem 10.4, p. 173, and
Section 14.3.2, pp. 271-272).

**Book ambiguity:** the book writes the number of levels as a logarithm of a ratio of
logarithms, which is negative or undefined when `ε ≥ T p_T`; the maximum with `1` covers that
case, in which no encoding is needed. -/
theorem exists_level_totalVariationDistance_le_and_card_le [∀ k, Fintype (Loc k)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) {c p : ℝ} (hc : 0 < c) (hp0 : 0 < p) (hp : p < 1 / c)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ 2))
    {B : ℕ} (hB1 : 1 ≤ B) (hB : ∀ k, Fintype.card (Loc (k + 1)) ≤ B * Fintype.card (Loc k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (N l) I, (∀ L, ν.rate L ≤ p) →
        totalVariationDistance ν.out (N 0).ideal ≤ ε) ∧
      (Fintype.card (Loc l) : ℝ) ≤ B *
        max 1 (Real.log (Fintype.card (Loc 0) / (c * ε)) / Real.log (1 / (c * p)))
          ^ Real.logb 2 B * Fintype.card (Loc 0) := by
  set x : ℝ := max 1 (Real.log (Fintype.card (Loc 0) / (c * ε)) / Real.log (1 / (c * p)))
    with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  refine ⟨⌈Real.logb 2 x⌉₊, fun ν hν => ?_, ?_⟩
  · refine totalVariationDistance_out_ideal_le_of_log_div_log_le N hc hp0 hp hred hε ?_ ν hν
    calc Real.log (Fintype.card (Loc 0) / (c * ε)) / Real.log (1 / (c * p)) ≤ x :=
          le_max_right _ _
      _ = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb two_pos (by norm_num) hx0).symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ = 2 ^ ⌈Real.logb 2 x⌉₊ := Real.rpow_natCast 2 _
  · have h1 : (Fintype.card (Loc ⌈Real.logb 2 x⌉₊) : ℝ)
        ≤ (B : ℝ) ^ ⌈Real.logb 2 x⌉₊ * Fintype.card (Loc 0) := by
      exact_mod_cast card_loc_le_pow_mul hB ⌈Real.logb 2 x⌉₊
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact pow_natCeil_logb_le one_lt_two (by exact_mod_cast hB1) hx1

/-- The threshold from the size of the extended rectangles. Let every level of a tower be a
level reduction whose malignant sets are sets of `t + 1` locations of extended rectangles of at
most `A` locations. Then the tower tolerates every rate `p` with `A.choose (t + 1) * p ^ t < 1`;
for `t = 1` this is `p < 1 / A.choose 2` (Gottesman, Theorem 10.4, p. 173, with the threshold of
eq. (14.54), p. 271). -/
theorem toleratesRate_of_choose [∀ k, Finite (Loc k)] (N : ∀ k, NoisyCircuit (Loc k) Out)
    (R : ∀ k, LevelReduction (N (k + 1)) (N k)) {t A : ℕ}
    (E : ∀ k, Loc k → Finset (Loc (k + 1)))
    (hE : ∀ k L, (R k).malignant L ⊆ (E k L).powersetCard (t + 1)) (hA : ∀ k L, #(E k L) ≤ A)
    {p : ℝ} (hp : 0 ≤ p) (hθ : (A.choose (t + 1) : ℝ) * p ^ t < 1) : ToleratesRate I N p :=
  toleratesRate_of_levelReduces N (Nat.cast_nonneg _) hp hθ fun k _ hq _ =>
    (R k).levelReduces_choose (E k) (hE k) (hA k) hq

/-- The threshold from the enumerators of malignant sets. Let every level of a tower be a level
reduction whose malignant sets have more than `t` elements, with `t ≥ 1` in the applications,
and let `p₀ > 0` be a rate at which the enumerator of every location, at every level, is at most
`θ * p₀` with `θ < 1`. Then the tower tolerates the rate `p₀`.

**Book erratum:** the book defines the threshold as the supremum of the `p < 1` with
`p > ∑ r, M r * p ^ r` for all types of extended rectangle and argues from the monotonicity of
the right-hand side alone, which does not give the claim. What makes the recursion contract
below such a `p₀` is that the enumerator has no terms of degree at most one, so that its
quotient by `p` is nondecreasing; this is `LevelReduction.enumerator_mul_pow_le`. A uniform
`θ < 1` over the levels is automatic when the tower has finitely many types of extended
rectangle (Gottesman, Theorem 14.7, p. 273). -/
theorem toleratesRate_of_enumerator_le [∀ k, Finite (Loc k)] (N : ∀ k, NoisyCircuit (Loc k) Out)
    (R : ∀ k, LevelReduction (N (k + 1)) (N k)) {t : ℕ}
    (ht : ∀ k L, ∀ S ∈ (R k).malignant L, t + 1 ≤ #S) {p₀ θ : ℝ} (hp₀ : 0 < p₀) (hθ0 : 0 ≤ θ)
    (hθ : θ < 1) (henum : ∀ k L, (R k).enumerator L p₀ ≤ θ * p₀) : ToleratesRate I N p₀ :=
  toleratesRate_of_levelReduces N (c := θ / p₀ ^ t) (div_nonneg hθ0 (pow_nonneg hp₀.le t)) hp₀.le
    (by rwa [div_mul_cancel₀ _ (pow_pos hp₀ t).ne']) fun k _ hq hq' =>
      (R k).levelReduces_of_enumerator_le (ht k) hp₀ (henum k) hq hq'
