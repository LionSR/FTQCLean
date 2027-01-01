/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.GenericThreshold

/-!
# The threshold condition (14.61) always has a solution

Gottesman's Theorem 14.7 takes as threshold the supremum of the `p < 1` with

`p > ∑_{r = t + 1}^{A} M_r p ^ r`                                             (14.61)

for all types of extended rectangle, where `M_r` is the number of minimal malignant sets of `r`
locations of the exRec. The text after the theorem claims that (14.61) always has solutions,
and that there is at least one unstable fixed point of `p ↦ ∑ M_r p ^ r` between `0` and `1`
when the code corrects at least one error. This file proves these claims.

## The model

The right-hand side of (14.61) is `MalignantEnumerator.poly M t A p` for counts `M : ℕ → ℝ`
(nonnegative in all statements) and the degrees `t + 1 ≤ r ≤ A`. The solutions in `(0, 1)` form
the set `MalignantEnumerator.solSet M t A`, and the threshold value of (14.61) is its supremum
`MalignantEnumerator.fixedThreshold M t A`.

## Main statements

* `MalignantEnumerator.poly_mul_le_poly_mul`: the quotient `poly p / p` is nondecreasing, because
  the polynomial has no constant or linear term. So the solutions of (14.61) form an interval
  (`MalignantEnumerator.poly_lt_of_poly_lt`).
* `MalignantEnumerator.exists_poly_lt` (**(14.61) has solutions**): for `t ≥ 1` every small
  enough `p > 0` solves (14.61).
* `MalignantEnumerator.fixedThreshold_pos`, `fixedThreshold_le_one`,
  `poly_lt_of_lt_fixedThreshold`, `le_poly_of_fixedThreshold_lt`: the threshold of (14.61) is
  positive, every rate below it solves (14.61), and no rate between it and `1` does.
* `MalignantEnumerator.poly_fixedThreshold_eq` and `MalignantEnumerator.exists_fixedPoint`
  (**the unstable fixed point**): if the enumerator is at least `1` at `p = 1` (there is a
  malignant set), the threshold of (14.61) is a fixed point in `(0, 1]`, below which the rate
  decreases and above which it does not.
* `MalignantEnumerator.min_one_thresholdRate_le_fixedThreshold`: a bound `poly p ≤ c p ^ (t + 1)`
  on `[0, 1]` gives the threshold at least `min 1 (c ^ (-1 / t))` of eq. (14.50).
* `LevelReduction.enumerator_eq_poly`: the enumerator of a level reduction is the polynomial of
  (14.61) with `M_r` the number of malignant sets of `r` locations.
* `MalignantEnumerator.toleratesRate_of_lt_fixedThreshold` (**Theorem 14.7 with the threshold
  of (14.61)**): if the enumerators of every level of a tower are bounded by the polynomials of
  finitely many types of exRec, the tower tolerates every rate below all their thresholds.

## Remarks on the book

* The fixed point need not lie strictly between `0` and `1`: for a single malignant set of
  `t + 1` locations, `poly p = p ^ (t + 1)` has the fixed points `0` and `1` only. The correct
  statement is a fixed point in `(0, 1]` (`exists_fixedPoint`), and it needs a malignant set
  (`1 ≤ poly 1`); without malignant sets the enumerator vanishes and there is no fixed point.
* The book derives the fixed point by comparison with the simplified count `A.choose (t + 1)`.
  The comparison gives only the lower bound on the threshold
  (`min_one_thresholdRate_le_fixedThreshold`); the fixed point comes from continuity and
  `poly 1 ≥ 1`. What makes the set of solutions an interval, so that the supremum is the
  threshold, is that `poly p / p` is nondecreasing.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 14.7 and eq. (14.61), Section 14.7.2 (pp. 272–273), eq. (14.50).
-/

open Finset Filter Topology

namespace MalignantEnumerator

/-- The right-hand side of eq. (14.61): `∑_{r = t + 1}^{A} M r * p ^ r`. -/
noncomputable def poly (M : ℕ → ℝ) (t A : ℕ) (p : ℝ) : ℝ :=
  ∑ r ∈ Icc (t + 1) A, M r * p ^ r

variable {M : ℕ → ℝ} {t A : ℕ}

theorem poly_nonneg (hM : ∀ r, 0 ≤ M r) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ poly M t A p :=
  sum_nonneg fun r _ => mul_nonneg (hM r) (pow_nonneg hp r)

theorem continuous_poly (M : ℕ → ℝ) (t A : ℕ) : Continuous (poly M t A) :=
  continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_pow r)

/-- **The quotient `poly p / p` is nondecreasing** (in a form without division): for
`0 ≤ q ≤ p`, `poly q * p ≤ poly p * q`. Every term has degree at least `1`. -/
theorem poly_mul_le_poly_mul (hM : ∀ r, 0 ≤ M r) {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    poly M t A q * p ≤ poly M t A p * q := by
  unfold poly
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by have := (mem_Icc.mp hr).1; omega⟩
  have h : q ^ s ≤ p ^ s := pow_le_pow_left₀ hq hqp s
  calc M (s + 1) * q ^ (s + 1) * p = M (s + 1) * (p * q) * q ^ s := by ring
    _ ≤ M (s + 1) * (p * q) * p ^ s :=
        mul_le_mul_of_nonneg_left h (mul_nonneg (hM _) (mul_nonneg (hq.trans hqp) hq))
    _ = M (s + 1) * p ^ (s + 1) * q := by ring

/-- **The solutions of (14.61) form an interval**: if `p` solves it, so does every `q ∈ (0, p]`. -/
theorem poly_lt_of_poly_lt (hM : ∀ r, 0 ≤ M r) {p q : ℝ} (hp : poly M t A p < p) (hq : 0 < q)
    (hqp : q ≤ p) : poly M t A q < q := by
  have h1 := poly_mul_le_poly_mul (t := t) (A := A) hM hq.le hqp
  have h2 : poly M t A p * q < p * q := mul_lt_mul_of_pos_right hp hq
  have h3 := h1.trans_lt h2
  rw [mul_comm p q] at h3
  exact lt_of_mul_lt_mul_right h3 (hq.le.trans hqp)

/-- On `[0, 1]` the polynomial is at most the sum of the counts times `p ^ (t + 1)`. -/
theorem poly_le_sum_mul_pow (hM : ∀ r, 0 ≤ M r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    poly M t A p ≤ (∑ r ∈ Icc (t + 1) A, M r) * p ^ (t + 1) := by
  unfold poly
  rw [sum_mul]
  refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ (hM r)
  exact pow_le_pow_of_le_one hp0 hp1 (mem_Icc.mp hr).1

/-- **Eq. (14.61) has solutions** (Gottesman, p. 273): for a code correcting at least one error
(`t ≥ 1`), every small enough positive rate `p` satisfies `p > ∑ M_r p ^ r`. -/
theorem exists_poly_lt (hM : ∀ r, 0 ≤ M r) (ht : 1 ≤ t) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ ∀ p, 0 < p → p ≤ p₀ → poly M t A p < p := by
  set S := ∑ r ∈ Icc (t + 1) A, M r with hS
  have hS0 : 0 ≤ S := sum_nonneg fun r _ => hM r
  refine ⟨1 / (2 * (S + 1)), by positivity, ?_, fun p hp hpp => ?_⟩
  · rw [div_lt_one (by positivity)]
    linarith
  have hp1 : p ≤ 1 := hpp.trans (by rw [div_le_one (by positivity)]; linarith)
  have hSp : S * p < 1 := by
    calc S * p ≤ S * (1 / (2 * (S + 1))) := mul_le_mul_of_nonneg_left hpp hS0
      _ = S / (2 * (S + 1)) := by ring
      _ < 1 := by rw [div_lt_one (by positivity)]; linarith
  calc poly M t A p ≤ S * p ^ (t + 1) := poly_le_sum_mul_pow hM hp.le hp1
    _ ≤ S * p ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hp.le hp1 (by omega)) hS0
    _ = (S * p) * p := by ring
    _ < 1 * p := mul_lt_mul_of_pos_right hSp hp
    _ = p := one_mul p

/-! ### The threshold of eq. (14.61) -/

/-- The rates in `(0, 1)` satisfying eq. (14.61). -/
def solSet (M : ℕ → ℝ) (t A : ℕ) : Set ℝ :=
  {p | 0 < p ∧ p < 1 ∧ poly M t A p < p}

/-- **The threshold of eq. (14.61)** (Gottesman, Theorem 14.7): the supremum of the rates
`p < 1` with `p > ∑ M_r p ^ r`. -/
noncomputable def fixedThreshold (M : ℕ → ℝ) (t A : ℕ) : ℝ :=
  sSup (solSet M t A)

theorem bddAbove_solSet : BddAbove (solSet M t A) :=
  ⟨1, fun _ hp => hp.2.1.le⟩

theorem solSet_nonempty (hM : ∀ r, 0 ≤ M r) (ht : 1 ≤ t) : (solSet M t A).Nonempty := by
  obtain ⟨p₀, hp₀, hp₁, h⟩ := exists_poly_lt (A := A) hM ht
  exact ⟨p₀, hp₀, hp₁, h p₀ hp₀ le_rfl⟩

/-- The threshold of (14.61) is positive for a code correcting at least one error. -/
theorem fixedThreshold_pos (hM : ∀ r, 0 ≤ M r) (ht : 1 ≤ t) : 0 < fixedThreshold M t A := by
  obtain ⟨p, hp⟩ := solSet_nonempty (A := A) hM ht
  exact hp.1.trans_le (le_csSup bddAbove_solSet hp)

theorem fixedThreshold_le_one (hM : ∀ r, 0 ≤ M r) (ht : 1 ≤ t) : fixedThreshold M t A ≤ 1 :=
  csSup_le (solSet_nonempty hM ht) fun _ hp => hp.2.1.le

/-- **Every rate below the threshold of (14.61) satisfies (14.61).** -/
theorem poly_lt_of_lt_fixedThreshold (hM : ∀ r, 0 ≤ M r) (ht : 1 ≤ t) {p : ℝ} (hp : 0 < p)
    (hpT : p < fixedThreshold M t A) : poly M t A p < p := by
  obtain ⟨q, hq, hpq⟩ := exists_lt_of_lt_csSup (solSet_nonempty hM ht) hpT
  exact poly_lt_of_poly_lt hM hq.2.2 hp hpq.le

/-- A solution of (14.61) in `(0, 1)` lies strictly below the threshold: by continuity a
slightly larger rate is still a solution. -/
theorem lt_fixedThreshold_of_mem {p : ℝ} (hp : p ∈ solSet M t A) :
    p < fixedThreshold M t A := by
  obtain ⟨hp0, hp1, hpp⟩ := hp
  have hev : ∀ᶠ q in 𝓝 p, poly M t A q < q :=
    (continuous_poly M t A).continuousAt.eventually_lt continuousAt_id hpp
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set q := min (p + ε / 2) ((p + 1) / 2) with hqdef
  have hq1 : p < q := lt_min (by linarith) (by linarith)
  have hq2 : q < 1 := (min_le_right _ _).trans_lt (by linarith)
  have hqd : dist q p < ε := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    have := min_le_left (p + ε / 2) ((p + 1) / 2)
    linarith
  exact hq1.trans_le (le_csSup bddAbove_solSet ⟨hp0.trans hq1, hq2, hball hqd⟩)

/-- **Above the threshold no rate in `(0, 1)` satisfies (14.61)**: the threshold is the right end
of the interval of solutions. -/
theorem le_poly_of_fixedThreshold_lt (hM : ∀ r, 0 ≤ M r) (ht : 1 ≤ t) {p : ℝ}
    (hpT : fixedThreshold M t A < p) (hp1 : p < 1) : p ≤ poly M t A p := by
  by_contra h
  push Not at h
  have hp0 : 0 < p := (fixedThreshold_pos hM ht).trans hpT
  exact (lt_fixedThreshold_of_mem ⟨hp0, hp1, h⟩).not_gt hpT

/-- At the threshold, the enumerator is at most the rate (limit of solutions from below). -/
theorem poly_fixedThreshold_le (hM : ∀ r, 0 ≤ M r) (ht : 1 ≤ t) :
    poly M t A (fixedThreshold M t A) ≤ fixedThreshold M t A := by
  set pT := fixedThreshold M t A
  by_contra h
  push Not at h
  have hev : ∀ᶠ q in 𝓝 pT, q < poly M t A q :=
    continuousAt_id.eventually_lt (continuous_poly M t A).continuousAt h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨q, hq, hqT⟩ := exists_lt_of_lt_csSup (solSet_nonempty (A := A) hM ht)
    (show pT - ε < pT by linarith)
  have hqle : q ≤ pT := le_csSup bddAbove_solSet hq
  have hqd : dist q pT < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact (hball hqd).not_gt hq.2.2

/-- **The threshold of (14.61) is a fixed point** when it is below `1`. -/
theorem poly_fixedThreshold_eq (hM : ∀ r, 0 ≤ M r) (ht : 1 ≤ t)
    (h1 : fixedThreshold M t A < 1) :
    poly M t A (fixedThreshold M t A) = fixedThreshold M t A := by
  refine le_antisymm (poly_fixedThreshold_le hM ht) ?_
  by_contra h
  push Not at h
  exact (lt_fixedThreshold_of_mem ⟨fixedThreshold_pos hM ht, h1, h⟩).false

/-- **The unstable fixed point** (Gottesman, Section 14.7.2, p. 273): for a code correcting at
least one error and an exRec with a malignant set (`poly 1 ≥ 1`), the threshold `p_T` of (14.61)
is a fixed point `poly p_T = p_T` in `(0, 1]`; below it every rate decreases
(`poly p < p`), and between it and `1` no rate decreases. -/
theorem exists_fixedPoint (hM : ∀ r, 0 ≤ M r) (ht : 1 ≤ t) (h1 : 1 ≤ poly M t A 1) :
    ∃ pT : ℝ, 0 < pT ∧ pT ≤ 1 ∧ poly M t A pT = pT ∧
      (∀ p, 0 < p → p < pT → poly M t A p < p) ∧
      ∀ p, pT < p → p < 1 → p ≤ poly M t A p := by
  refine ⟨fixedThreshold M t A, fixedThreshold_pos hM ht, fixedThreshold_le_one hM ht, ?_,
    fun p hp hpT => poly_lt_of_lt_fixedThreshold hM ht hp hpT,
    fun p hpT hp1 => le_poly_of_fixedThreshold_lt hM ht hpT hp1⟩
  rcases (fixedThreshold_le_one (A := A) hM ht).lt_or_eq with hlt | heq
  · exact poly_fixedThreshold_eq hM ht hlt
  · refine le_antisymm (poly_fixedThreshold_le hM ht) ?_
    rw [heq]
    exact h1

/-- **Comparison with the crude count** (Gottesman, eqs. (14.50) and (14.61)): if the enumerator
is at most `c p ^ (t + 1)` on `[0, 1]`, for instance with `c = A.choose (t + 1)` when only sets of
`t + 1` locations are malignant, the threshold of (14.61) is at least
`min 1 (c ^ (-1 / t))`. -/
theorem min_one_thresholdRate_le_fixedThreshold (hM : ∀ r, 0 ≤ M r) (ht : 1 ≤ t) {c : ℝ}
    (hc : 0 < c) (hpoly : ∀ p, 0 ≤ p → p ≤ 1 → poly M t A p ≤ c * p ^ (t + 1)) :
    min 1 (thresholdRate c t) ≤ fixedThreshold M t A := by
  refine le_of_forall_lt fun p hp => ?_
  rcases le_or_gt p 0 with hp0 | hp0
  · exact hp0.trans_lt (fixedThreshold_pos hM ht)
  have hp1 : p < 1 := hp.trans_le (min_le_left _ _)
  have hpc : c * p ^ t < 1 :=
    (lt_thresholdRate_iff hc (by omega) hp0.le).mp (hp.trans_le (min_le_right _ _))
  have hmem : p ∈ solSet M t A := by
    refine ⟨hp0, hp1, ?_⟩
    calc poly M t A p ≤ c * p ^ (t + 1) := hpoly p hp0.le hp1.le
      _ = (c * p ^ t) * p := by ring
      _ < 1 * p := mul_lt_mul_of_pos_right hpc hp0
      _ = p := one_mul p
  exact lt_fixedThreshold_of_mem hmem

end MalignantEnumerator

/-! ### Enumerators of level reductions and Theorem 14.7 with the threshold of (14.61) -/

namespace LevelReduction

variable {Loc₁ Loc₀ Out : Type*} [Fintype Out] {N₁ : NoisyCircuit Loc₁ Out}
  {N₀ : NoisyCircuit Loc₀ Out}

/-- **The enumerator as the polynomial of (14.61)**: if every malignant set of `L` has between
`t + 1` and `A` locations, the enumerator `∑_S q ^ #S` is `∑_{r = t + 1}^{A} M_r q ^ r` with
`M_r` the number of malignant sets of `r` locations. -/
theorem enumerator_eq_poly (R : LevelReduction N₁ N₀) {L : Loc₀} {t A : ℕ}
    (h : ∀ S ∈ R.malignant L, #S ∈ Icc (t + 1) A) (q : ℝ) :
    R.enumerator L q =
      MalignantEnumerator.poly (fun r => (#((R.malignant L).filter fun S => #S = r) : ℝ)) t A
        q := by
  unfold enumerator MalignantEnumerator.poly
  rw [← sum_fiberwise_of_maps_to (g := fun S => #S) (t := Icc (t + 1) A) h]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2], sum_const, nsmul_eq_mul]

end LevelReduction

namespace MalignantEnumerator

variable {Out : Type*} [Fintype Out] {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)]
  {I : Type*} [Fintype I]

/-- **Theorem 14.7 with the threshold of eq. (14.61)** (Gottesman, p. 273). Let every level of a
tower be a level reduction whose malignant sets have more than `t ≥ 1` locations, and let the
enumerator of every location at every level be bounded, for all rates, by the polynomial of
(14.61) of one of finitely many types of exRec `i` (counts `M i`). Then the tower tolerates every
rate below the thresholds of (14.61) of all the types: the smallest solution governs. -/
theorem toleratesRate_of_lt_fixedThreshold [∀ k, Finite (Loc k)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) (R : ∀ k, LevelReduction (N (k + 1)) (N k))
    {ι : Type*} [Finite ι] [Nonempty ι] (M : ι → ℕ → ℝ) (hM : ∀ i r, 0 ≤ M i r) {t A : ℕ}
    (ht : 1 ≤ t) (hmal : ∀ k L, ∀ S ∈ (R k).malignant L, t + 1 ≤ #S)
    (htype : ∀ k L, ∃ i, ∀ q, 0 ≤ q → (R k).enumerator L q ≤ poly (M i) t A q)
    {p : ℝ} (hp0 : 0 < p) (hp : ∀ i, p < fixedThreshold (M i) t A) : ToleratesRate I N p := by
  have := Fintype.ofFinite ι
  set θ : ℝ := univ.sup' univ_nonempty fun i => poly (M i) t A p / p with hθ
  have hlt : ∀ i, poly (M i) t A p / p < 1 := fun i =>
    (div_lt_one hp0).mpr (poly_lt_of_lt_fixedThreshold (hM i) ht hp0 (hp i))
  have hθ1 : θ < 1 := (sup'_lt_iff univ_nonempty).mpr fun i _ => hlt i
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hθ0 : 0 ≤ θ := (div_nonneg (poly_nonneg (hM i₀) hp0.le) hp0.le).trans
    (le_sup' (fun i => poly (M i) t A p / p) (mem_univ i₀))
  refine toleratesRate_of_enumerator_le N R hmal hp0 hθ0 hθ1 fun k L => ?_
  obtain ⟨i, hi⟩ := htype k L
  calc (R k).enumerator L p ≤ poly (M i) t A p := hi p hp0.le
    _ = poly (M i) t A p / p * p := by field_simp
    _ ≤ θ * p := mul_le_mul_of_nonneg_right
        (le_sup' (fun i => poly (M i) t A p / p) (mem_univ i)) hp0.le

end MalignantEnumerator
