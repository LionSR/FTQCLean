/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostSelC4.Count
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The threshold recursion of the postselected `[[4, 2, 2]]` scheme

Aliferis, Gottesman and Preskill (arXiv:quant-ph/0703264, "AGP-PS") bound the failure probability
of a level-`k` exRec of the postselected `[[4, 2, 2]]` scheme, conditioned on global acceptance,
by a recursion in the level (AGP-PS eqs. (40), (54), (55)):
`ε⁽ᵏ⁾` for exRecs that may be truncated, `ε̃⁽ᵏ⁾` for untruncated ones,

`ε⁽ᵏ⁾ = Ã γ(ε⁽ᵏ⁻¹⁾)² (ε̃⁽ᵏ⁻¹⁾)² / C(ε⁽ᵏ⁻¹⁾) + B̃ γ(ε⁽ᵏ⁻¹⁾)⁴ (ε⁽ᵏ⁻¹⁾)³ / D(ε⁽ᵏ⁻¹⁾)`,

and the same with `Â` in place of `Ã` for `ε̃⁽ᵏ⁾`, starting from `ε⁽⁰⁾ = ε̃⁽⁰⁾ = ε`. Here `d = 4`
error detections per exRec, and for an exRec of `X` locations with error detections of `E`
locations

* `ω(ε) = e d ε E / (1 - ε)^(X - (d - 1) E)` and `γ = 1 / (1 - ω) - (1 - 1/e) ω -
  (1 - 3 (d - 1) / (2 e² d)) ω²` (`PostSelC4.omega`, `PostSelC4.gammaOf`),
* `C(ε) = (1 - ε)^(3 X - 10 E)`, `D(ε) = (1 - ε)^((d + 1) X - d² E)` (`PostSelC4.cOf`,
  `PostSelC4.dOf`),
* `B̃ = C(X, 3) - C(2 E, 3)` (`PostSelC4.bTilde`).

The first level uses the full exRec (`X = 116`, `E = 28`) and its counts, the higher levels the
contracted one (`X = 52`, `E = 12`) and its counts (`PostSelC4.recErr`).

With the counts of `FTQCLean.FT.Threshold.PostSelC4.Count` (`Ã = 1395`, `Â = 758`, `Ã' = 592`,
`Â' = 356`), the recursion tends to `0` for every `ε ≤ 9.4 × 10⁻⁴`
(`PostSelC4.tendsto_recErr`). AGP-PS report `ε₀ ≥ 1.04 × 10⁻³` (eq. (57)); Gottesman
quotes "at least `10⁻³`" (L8920–8921, L13863). With the printed recursion this value is not
reached, with AGP-PS's counts either (about `0.972 × 10⁻³`); `9.4 × 10⁻⁴` is the value the gadgets
of `FTQCLean.FT.Threshold.PostSelC4.ExRec` give.

**Scope restriction (arithmetic of the recursion):** this file proves the convergence of the
recursion. That `ε⁽ᵏ⁾` bounds the failure probability of a level-`k` exRec conditioned on global
acceptance is AGP-PS's level reduction for locally correlated stochastic noise (AGP-PS §§4–8),
which the source does not establish for `k ≥ 2`; the repaired argument, started at `ε / (1 - ε)`,
is `FTQCLean.FT.Threshold.PostSelC4.Threshold`, under the hypotheses recorded there. The recursion,
the counts and the gap are recorded in `docs/paper-gaps/postselection_c4_counts.tex`, the noise
model in `docs/paper-gaps/postselection_noise_model.tex`.

## Main statements

* `PostSelC4.recErr_le`: explicit bounds at levels `1`–`5` and halving from level `5` on.
* `PostSelC4.tendsto_recErr`: the recursion tends to `0` below `9.4 × 10⁻⁴`.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, eqs. (21), (22), (25), (38), (40), (41), (54)–(57) and
Fig. 24; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), L8920–8921, L13863.
-/

namespace PostSelC4

open Filter Topology

/-! ### The recursion -/

/-- `ω(ε)` of AGP-PS eq. (25) for `d = 4`, an exRec of `X` locations and error detections
of `E` locations. -/
noncomputable def omega (X E : ℕ) (e : ℝ) : ℝ :=
  Real.exp 1 * 4 * e * E / (1 - e) ^ (X - 3 * E)

/-- The bound on `γ` of AGP-PS eq. (54) as a function of `ω`, for `d = 4`:
`1 - 3 (d - 1) / (2 e² d) = 1 - 9 / (8 e²)`. -/
noncomputable def gammaOf (ω : ℝ) : ℝ :=
  1 / (1 - ω) - (1 - Real.exp (-1)) * ω - (1 - 9 / (8 * Real.exp 1 ^ 2)) * ω ^ 2

/-- `C(ε)` of AGP-PS eq. (41). -/
noncomputable def cOf (X E : ℕ) (e : ℝ) : ℝ :=
  (1 - e) ^ (3 * X - 10 * E)

/-- `D(ε)` of AGP-PS eq. (22) for `d = 4`. -/
noncomputable def dOf (X E : ℕ) (e : ℝ) : ℝ :=
  (1 - e) ^ (5 * X - 16 * E)

/-- `B̃ = C(X, 3) - C(m E, 3)` for `m = 2` blocks (AGP-PS eq. (38)). -/
def bTilde (X E : ℕ) : ℕ :=
  X.choose 3 - (2 * E).choose 3

/-- One term of the recursion (AGP-PS eqs. (40), (55)): the count `A`,
the failure probability `e` of the exRecs that may be truncated and `et` of the untruncated ones. -/
noncomputable def term (X E A : ℕ) (e et : ℝ) : ℝ :=
  A * gammaOf (omega X E e) ^ 2 * et ^ 2 / cOf X E e +
    bTilde X E * gammaOf (omega X E e) ^ 4 * e ^ 3 / dOf X E e

/-- One step of the recursion: `(ε⁽ᵏ⁾, ε̃⁽ᵏ⁾)` from `(ε⁽ᵏ⁻¹⁾, ε̃⁽ᵏ⁻¹⁾)`, with the counts `A`
(correctness or weak correctness) and `Ah` (correctness). -/
noncomputable def recStep (X E A Ah : ℕ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (term X E A q.1 q.2, term X E Ah q.1 q.2)

/-- **The recursion of AGP-PS** with the counts `A, Ah` of the full exRec at level `1` and `A', Ah'`
of the contracted exRec above. -/
noncomputable def recErr (A Ah A' Ah' : ℕ) (ε : ℝ) : ℕ → ℝ × ℝ
  | 0 => (ε, ε)
  | 1 => recStep 116 28 A Ah (ε, ε)
  | k + 2 => recStep 52 12 A' Ah' (recErr A Ah A' Ah' ε (k + 1))

/-! ### Bounds by rational numbers -/

/-- The bound on `ω` on `[0, s]`. -/
noncomputable def wUp (X E : ℕ) (s : ℝ) : ℝ :=
  27183 / 10000 * 4 * s * E / (1 - ((X - 3 * E : ℕ) : ℝ) * s)

/-- The bound on `γ` at the bound `W` on `ω`. -/
noncomputable def gUp (W : ℝ) : ℝ :=
  1 / (1 - W) - 632 / 1000 * W - 847 / 1000 * W ^ 2

/-- The bound on a term of the recursion: `e ≤ s` for `γ`, `C`, `D`, and `e ≤ u`, `et ≤ v`. -/
noncomputable def termUp (X E A : ℕ) (s u v : ℝ) : ℝ :=
  A * gUp (wUp X E s) ^ 2 * v ^ 2 / (1 - ((3 * X - 10 * E : ℕ) : ℝ) * s) +
    bTilde X E * gUp (wUp X E s) ^ 4 * u ^ 3 / (1 - ((5 * X - 16 * E : ℕ) : ℝ) * s)

theorem one_sub_mul_le_pow {e s : ℝ} (hes : e ≤ s) (hs : s ≤ 1) (N : ℕ) :
    1 - N * s ≤ (1 - e) ^ N := by
  have h := one_add_mul_le_pow (a := -e) (by linarith) N
  have h' : (N : ℝ) * e ≤ N * s := mul_le_mul_of_nonneg_left hes (Nat.cast_nonneg N)
  calc 1 - N * s ≤ 1 + N * (-e) := by linarith
    _ ≤ (1 + -e) ^ N := h
    _ = (1 - e) ^ N := by rw [← sub_eq_add_neg]

theorem exp_one_le : Real.exp 1 ≤ 27183 / 10000 := by
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

theorem exp_one_ge : 27182 / 10000 ≤ Real.exp 1 := by
  have := Real.exp_one_gt_d9
  norm_num at this
  linarith

theorem coeffA_bounds : 632 / 1000 ≤ 1 - Real.exp (-1) ∧ 1 - Real.exp (-1) ≤ 633 / 1000 := by
  have hpos := Real.exp_pos 1
  have h1 := exp_one_le
  have h2 := exp_one_ge
  rw [Real.exp_neg]
  constructor
  · have : (Real.exp 1)⁻¹ ≤ 368 / 1000 := by
      rw [inv_le_comm₀ hpos (by norm_num)]
      norm_num
      linarith
    linarith
  · have : 367 / 1000 ≤ (Real.exp 1)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hpos]
      norm_num
      linarith
    linarith

theorem coeffB_bounds :
    847 / 1000 ≤ 1 - 9 / (8 * Real.exp 1 ^ 2) ∧ 1 - 9 / (8 * Real.exp 1 ^ 2) ≤ 1 := by
  have h2 := exp_one_ge
  have hpos : 0 < 8 * Real.exp 1 ^ 2 := by positivity
  constructor
  · have : 9 / (8 * Real.exp 1 ^ 2) ≤ 153 / 1000 := by
      rw [div_le_iff₀ hpos]
      have h3 : (27182 / 10000 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
      linarith
    linarith
  · have : 0 ≤ 9 / (8 * Real.exp 1 ^ 2) := by positivity
    linarith

/-- The shape `1 / (1 - ω) - a ω - b ω²` of `γ` is monotone in `ω` on `[0, W]` when
`a + W ≤ 1` and `b ≤ 1`. -/
theorem shape_mono {a b ω W : ℝ} (hω : 0 ≤ ω) (hωW : ω ≤ W) (hW : W < 1) (hb1 : b ≤ 1)
    (haW : a + W ≤ 1) :
    1 / (1 - ω) - a * ω - b * ω ^ 2 ≤ 1 / (1 - W) - a * W - b * W ^ 2 := by
  have h1 : 0 < 1 - W := by linarith
  have h2 : 0 < 1 - ω := by linarith
  have key : (W - ω) * (1 + W) ≤ 1 / (1 - W) - 1 / (1 - ω) := by
    rw [div_sub_div _ _ h1.ne' h2.ne', le_div_iff₀ (mul_pos h1 h2)]
    have h3 : (1 + W) * (1 - W) ≤ 1 := by nlinarith
    have h4 : 0 ≤ W - ω := by linarith
    have h5 : (W - ω) * ((1 + W) * (1 - W)) * (1 - ω) ≤ (W - ω) * 1 * (1 - ω) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 h4) h2.le
    nlinarith
  have hWω : 0 ≤ W - ω := by linarith
  have hfac : 0 ≤ 1 + W - a - b * (W + ω) := by nlinarith
  nlinarith [mul_nonneg hWω hfac]

/-- `γ` lies between `1` and its bound. -/
theorem gammaOf_bounds {ω W : ℝ} (hω : 0 ≤ ω) (hωW : ω ≤ W) (hW : W ≤ 9 / 25) :
    1 ≤ gammaOf ω ∧ gammaOf ω ≤ gUp W := by
  obtain ⟨ha1, ha2⟩ := coeffA_bounds
  obtain ⟨hb1, hb2⟩ := coeffB_bounds
  constructor
  · have h := shape_mono (a := 1 - Real.exp (-1)) (b := 1 - 9 / (8 * Real.exp 1 ^ 2))
      (le_refl 0) hω (by linarith) hb2 (by linarith)
    simpa [gammaOf] using h
  · have h := shape_mono (a := 1 - Real.exp (-1)) (b := 1 - 9 / (8 * Real.exp 1 ^ 2))
      hω hωW (by linarith) hb2 (by linarith)
    have hW0 : 0 ≤ W := le_trans hω hωW
    have h3 : 632 / 1000 * W ≤ (1 - Real.exp (-1)) * W := mul_le_mul_of_nonneg_right ha1 hW0
    have h4 : 847 / 1000 * W ^ 2 ≤ (1 - 9 / (8 * Real.exp 1 ^ 2)) * W ^ 2 :=
      mul_le_mul_of_nonneg_right hb1 (sq_nonneg W)
    unfold gammaOf gUp
    linarith

/-- `ω` lies between `0` and its bound on `[0, s]`. -/
theorem omega_bounds {X E : ℕ} {e s : ℝ} (he : 0 ≤ e) (hes : e ≤ s) (hs : s ≤ 1)
    (h0 : ((X - 3 * E : ℕ) : ℝ) * s < 1) : 0 ≤ omega X E e ∧ omega X E e ≤ wUp X E s := by
  have hden := one_sub_mul_le_pow hes hs (X - 3 * E)
  have hpos : 0 < 1 - ((X - 3 * E : ℕ) : ℝ) * s := by linarith
  have hexp := exp_one_le
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  constructor
  · unfold omega
    have : 0 < (1 - e) ^ (X - 3 * E) := lt_of_lt_of_le hpos hden
    exact div_nonneg (by positivity) this.le
  · unfold omega wUp
    have hs0 : 0 ≤ s := he.trans hes
    refine div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) hs0) hE) ?_ hpos hden
    have h1 : Real.exp 1 * 4 * e ≤ 27183 / 10000 * 4 * s :=
      mul_le_mul (mul_le_mul_of_nonneg_right hexp (by norm_num)) hes he (by positivity)
    exact mul_le_mul_of_nonneg_right h1 hE

/-- **A term of the recursion is at most its rational bound.** -/
theorem term_le {X E A : ℕ} {e et s u v : ℝ} (he : 0 ≤ e) (hes : e ≤ s) (heu : e ≤ u)
    (het : 0 ≤ et) (hetv : et ≤ v) (hs : s ≤ 1) (h0 : ((X - 3 * E : ℕ) : ℝ) * s < 1)
    (h1 : ((3 * X - 10 * E : ℕ) : ℝ) * s < 1) (h2 : ((5 * X - 16 * E : ℕ) : ℝ) * s < 1)
    (hW : wUp X E s ≤ 9 / 25) : term X E A e et ≤ termUp X E A s u v := by
  obtain ⟨hω0, hωW⟩ := omega_bounds (X := X) (E := E) he hes hs h0
  obtain ⟨hγ1, hγG⟩ := gammaOf_bounds hω0 hωW hW
  have hγ0 : 0 ≤ gammaOf (omega X E e) := by linarith
  have hC := one_sub_mul_le_pow hes hs (3 * X - 10 * E)
  have hD := one_sub_mul_le_pow hes hs (5 * X - 16 * E)
  have hCp : 0 < 1 - ((3 * X - 10 * E : ℕ) : ℝ) * s := by linarith
  have hDp : 0 < 1 - ((5 * X - 16 * E : ℕ) : ℝ) * s := by linarith
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hB : (0 : ℝ) ≤ bTilde X E := Nat.cast_nonneg _
  have hg2 := pow_le_pow_left₀ hγ0 hγG 2
  have hg4 := pow_le_pow_left₀ hγ0 hγG 4
  have hv2 := pow_le_pow_left₀ het hetv 2
  have hu3 := pow_le_pow_left₀ he heu 3
  unfold term termUp cOf dOf
  refine add_le_add (div_le_div₀ (by positivity) ?_ hCp hC) (div_le_div₀ ?_ ?_ hDp hD)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hg2 hA) hv2 (by positivity) (by positivity)
  · have : 0 ≤ u := le_trans he heu
    exact mul_nonneg (mul_nonneg hB (by positivity)) (pow_nonneg this 3)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hg4 hB) hu3 (by positivity) (by positivity)

/-- A term of the recursion is nonnegative. -/
theorem term_nonneg {X E A : ℕ} {e et : ℝ} (he : 0 ≤ e) (he1 : e < 1) :
    0 ≤ term X E A e et := by
  have h : 0 < 1 - e := by linarith
  unfold term cOf dOf
  have hC : 0 < (1 - e) ^ (3 * X - 10 * E) := pow_pos h _
  have hD : 0 < (1 - e) ^ (5 * X - 16 * E) := pow_pos h _
  have h4 : 0 ≤ gammaOf (omega X E e) ^ 4 := by positivity
  have hB : (0 : ℝ) ≤ bTilde X E := Nat.cast_nonneg _
  exact add_nonneg (div_nonneg (by positivity) hC.le)
    (div_nonneg (mul_nonneg (mul_nonneg hB h4) (pow_nonneg he 3)) hD.le)

/-- The bound scales at least quadratically. -/
theorem termUp_scale {X E A : ℕ} {s u v t : ℝ} (hu : 0 ≤ u) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h1 : ((3 * X - 10 * E : ℕ) : ℝ) * s < 1) (h2 : ((5 * X - 16 * E : ℕ) : ℝ) * s < 1) :
    termUp X E A s (t * u) (t * v) ≤ t ^ 2 * termUp X E A s u v := by
  have hCp : 0 < 1 - ((3 * X - 10 * E : ℕ) : ℝ) * s := by linarith
  have hDp : 0 < 1 - ((5 * X - 16 * E : ℕ) : ℝ) * s := by linarith
  have hB : (0 : ℝ) ≤ bTilde X E := Nat.cast_nonneg _
  have hq : 0 ≤ bTilde X E * gUp (wUp X E s) ^ 4 * u ^ 3 /
      (1 - ((5 * X - 16 * E : ℕ) : ℝ) * s) := by
    have : 0 ≤ gUp (wUp X E s) ^ 4 := by positivity
    exact div_nonneg (mul_nonneg (mul_nonneg hB this) (pow_nonneg hu 3)) hDp.le
  have ht3 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
  unfold termUp
  rw [mul_pow, mul_pow]
  have e1 : (A : ℝ) * gUp (wUp X E s) ^ 2 * (t ^ 2 * v ^ 2) /
      (1 - ((3 * X - 10 * E : ℕ) : ℝ) * s) =
      t ^ 2 * (A * gUp (wUp X E s) ^ 2 * v ^ 2 / (1 - ((3 * X - 10 * E : ℕ) : ℝ) * s)) := by
    ring
  have e2 : (bTilde X E : ℝ) * gUp (wUp X E s) ^ 4 * (t ^ 3 * u ^ 3) /
      (1 - ((5 * X - 16 * E : ℕ) : ℝ) * s) =
      t ^ 3 * (bTilde X E * gUp (wUp X E s) ^ 4 * u ^ 3 /
        (1 - ((5 * X - 16 * E : ℕ) : ℝ) * s)) := by
    ring
  rw [e1, e2, mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht3 hq)

/-! ### The certificates -/

theorem bTilde_116_28 : bTilde 116 28 = 225740 := by
  decide +kernel

theorem bTilde_52_12 : bTilde 52 12 = 20076 := by
  decide +kernel

/-- The recursion with the counts of `FTQCLean.FT.Threshold.PostSelC4.Count`. -/
noncomputable def ourErr (ε : ℝ) : ℕ → ℝ × ℝ :=
  recErr 1395 758 592 356 ε

theorem ourErr_add_two (ε : ℝ) (k : ℕ) :
    ourErr ε (k + 2) = recStep 52 12 592 356 (ourErr ε (k + 1)) :=
  rfl

/-- One step of the contracted recursion under rational bounds. -/
theorem step_le {A Ah : ℕ} {e et s v U V : ℝ} (he : 0 ≤ e) (hes : e ≤ s) (het : 0 ≤ et)
    (hetv : et ≤ v) (hs : s ≤ 1) (h0 : ((52 - 3 * 12 : ℕ) : ℝ) * s < 1)
    (h1 : ((3 * 52 - 10 * 12 : ℕ) : ℝ) * s < 1) (h2 : ((5 * 52 - 16 * 12 : ℕ) : ℝ) * s < 1)
    (hW : wUp 52 12 s ≤ 9 / 25) (hU : termUp 52 12 A s s v ≤ U) (hV : termUp 52 12 Ah s s v ≤ V) :
    (recStep 52 12 A Ah (e, et)).1 ≤ U ∧ (recStep 52 12 A Ah (e, et)).2 ≤ V ∧
      0 ≤ (recStep 52 12 A Ah (e, et)).1 ∧ 0 ≤ (recStep 52 12 A Ah (e, et)).2 := by
  have he1 : e < 1 := by
    have h68 : ((5 * 52 - 16 * 12 : ℕ) : ℝ) = 68 := by norm_num
    rw [h68] at h2
    linarith
  exact ⟨(term_le he hes hes het hetv hs h0 h1 h2 hW).trans hU,
    (term_le he hes hes het hetv hs h0 h1 h2 hW).trans hV, term_nonneg he he1,
    term_nonneg he he1⟩

theorem ourErr_one {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 47 / 50000) :
    (ourErr ε 1).1 ≤ 2153 / 1000000 ∧ (ourErr ε 1).2 ≤ 1346 / 1000000 ∧ 0 ≤ (ourErr ε 1).1 ∧
      0 ≤ (ourErr ε 1).2 := by
  have hs : (47 / 50000 : ℝ) ≤ 1 := by norm_num
  have h0 : ((116 - 3 * 28 : ℕ) : ℝ) * (47 / 50000) < 1 := by norm_num
  have h1 : ((3 * 116 - 10 * 28 : ℕ) : ℝ) * (47 / 50000) < 1 := by norm_num
  have h2 : ((5 * 116 - 16 * 28 : ℕ) : ℝ) * (47 / 50000) < 1 := by norm_num
  have hW : wUp 116 28 (47 / 50000) ≤ 9 / 25 := by norm_num [wUp]
  have he1 : ε < 1 := by linarith
  have hU : termUp 116 28 1395 (47 / 50000) (47 / 50000) (47 / 50000) ≤ 2153 / 1000000 := by
    norm_num [termUp, gUp, wUp, bTilde_116_28]
  have hV : termUp 116 28 758 (47 / 50000) (47 / 50000) (47 / 50000) ≤ 1346 / 1000000 := by
    norm_num [termUp, gUp, wUp, bTilde_116_28]
  exact ⟨(term_le hε0 hε hε hε0 hε hs h0 h1 h2 hW).trans hU,
    (term_le hε0 hε hε hε0 hε hs h0 h1 h2 hW).trans hV, term_nonneg hε0 he1,
    term_nonneg hε0 he1⟩

theorem ourErr_two {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 47 / 50000) :
    (ourErr ε 2).1 ≤ 1968 / 1000000 ∧ (ourErr ε 2).2 ≤ 1350 / 1000000 ∧ 0 ≤ (ourErr ε 2).1 ∧
      0 ≤ (ourErr ε 2).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := ourErr_one hε0 hε
  exact step_le h3 h1 h4 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [wUp]) (by norm_num [termUp, gUp, wUp, bTilde_52_12])
    (by norm_num [termUp, gUp, wUp, bTilde_52_12])

theorem ourErr_three {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 47 / 50000) :
    (ourErr ε 3).1 ≤ 1785 / 1000000 ∧ (ourErr ε 3).2 ≤ 1190 / 1000000 ∧ 0 ≤ (ourErr ε 3).1 ∧
      0 ≤ (ourErr ε 3).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := ourErr_two hε0 hε
  exact step_le h3 h1 h4 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [wUp]) (by norm_num [termUp, gUp, wUp, bTilde_52_12])
    (by norm_num [termUp, gUp, wUp, bTilde_52_12])

theorem ourErr_four {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 47 / 50000) :
    (ourErr ε 4).1 ≤ 1316 / 1000000 ∧ (ourErr ε 4).2 ≤ 871 / 1000000 ∧ 0 ≤ (ourErr ε 4).1 ∧
      0 ≤ (ourErr ε 4).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := ourErr_three hε0 hε
  exact step_le h3 h1 h4 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [wUp]) (by norm_num [termUp, gUp, wUp, bTilde_52_12])
    (by norm_num [termUp, gUp, wUp, bTilde_52_12])

theorem ourErr_five {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 47 / 50000) :
    (ourErr ε 5).1 ≤ 613 / 1000000 ∧ (ourErr ε 5).2 ≤ 613 / 1000000 ∧ 0 ≤ (ourErr ε 5).1 ∧
      0 ≤ (ourErr ε 5).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := ourErr_four hε0 hε
  exact step_le h3 h1 h4 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [wUp]) (by norm_num [termUp, gUp, wUp, bTilde_52_12])
    (by norm_num [termUp, gUp, wUp, bTilde_52_12])

/-- One contracted step from level `5` on: the bound `t · 6.13 × 10⁻⁴` goes to
`(t / 2) · 6.13 × 10⁻⁴`. -/
theorem term_halve {A : ℕ} {u v t : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : u ≤ t * (613 / 1000000)) (hv : v ≤ t * (613 / 1000000))
    (hA : termUp 52 12 A (613 / 1000000) (613 / 1000000) (613 / 1000000) ≤
      1 / 2 * (613 / 1000000)) :
    term 52 12 A u v ≤ t * (1 / 2) * (613 / 1000000) := by
  have hs : (613 / 1000000 : ℝ) ≤ 1 := by norm_num
  have hsc : t * (613 / 1000000) ≤ 613 / 1000000 := by linarith
  have hg0 : ((52 - 3 * 12 : ℕ) : ℝ) * (613 / 1000000) < 1 := by norm_num
  have hg1 : ((3 * 52 - 10 * 12 : ℕ) : ℝ) * (613 / 1000000) < 1 := by norm_num
  have hg2 : ((5 * 52 - 16 * 12 : ℕ) : ℝ) * (613 / 1000000) < 1 := by norm_num
  have hW : wUp 52 12 (613 / 1000000) ≤ 9 / 25 := by norm_num [wUp]
  have htt : t ^ 2 ≤ t := by nlinarith
  calc term 52 12 A u v
      ≤ termUp 52 12 A (613 / 1000000) (t * (613 / 1000000)) (t * (613 / 1000000)) :=
        term_le hu0 (hu.trans hsc) hu hv0 hv hs hg0 hg1 hg2 hW
    _ ≤ t ^ 2 * termUp 52 12 A (613 / 1000000) (613 / 1000000) (613 / 1000000) :=
        termUp_scale (by norm_num) ht0 ht1 hg1 hg2
    _ ≤ t ^ 2 * (1 / 2 * (613 / 1000000)) := mul_le_mul_of_nonneg_left hA (by positivity)
    _ ≤ t * (1 / 2) * (613 / 1000000) := by nlinarith

/-- **The recursion halves from level `5` on**, for `0 ≤ ε ≤ 9.4 × 10⁻⁴`. -/
theorem recErr_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 47 / 50000) (k : ℕ) :
    (ourErr ε (k + 5)).1 ≤ (1 / 2) ^ k * (613 / 1000000) ∧
      (ourErr ε (k + 5)).2 ≤ (1 / 2) ^ k * (613 / 1000000) ∧ 0 ≤ (ourErr ε (k + 5)).1 ∧
      0 ≤ (ourErr ε (k + 5)).2 := by
  induction k with
  | zero => simpa using ourErr_five hε0 hε
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [show k + 1 + 5 = k + 4 + 2 by omega, ourErr_add_two, show k + 4 + 1 = k + 5 by omega]
    generalize ourErr ε (k + 5) = q at h1 h2 h3 h4 ⊢
    obtain ⟨u, v⟩ := q
    simp only [recStep] at h1 h2 h3 h4 ⊢
    have ht0 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    have ht1 : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hu1 : u < 1 := by linarith
    rw [pow_succ]
    exact ⟨term_halve h3 h4 ht0 ht1 h1 h2 (by norm_num [termUp, gUp, wUp, bTilde_52_12]),
      term_halve h3 h4 ht0 ht1 h1 h2 (by norm_num [termUp, gUp, wUp, bTilde_52_12]),
      term_nonneg h3 hu1, term_nonneg h3 hu1⟩

/-- **The threshold of the recursion** (AGP-PS eq. (55)) with the counts of
`FTQCLean.FT.Threshold.PostSelC4.Count`: for `0 ≤ ε ≤ 9.4 × 10⁻⁴` the bound on the failure
probability of a level-`k` exRec tends to `0`. The counts are the numbers of malignant pairs of
the full and the contracted `CNOT` exRec (`PostSelC4.malCount`).

**Scope restriction (arithmetic of the recursion):** this is the arithmetic only; the bound on
failure probabilities is `PostSelC4.sum_accWeight_le_errBound`, under the hypotheses recorded
there; see `docs/paper-gaps/postselection_c4_counts.tex`. -/
theorem tendsto_recErr {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 47 / 50000) :
    Tendsto (fun k => (recErr (malCount false allNotions) (malCount false correctness)
      (malCount true allNotions) (malCount true correctness) ε k).1) atTop (𝓝 0) := by
  rw [malCount_false_allNotions, malCount_false_correctness, malCount_true_allNotions,
    malCount_true_correctness, ← tendsto_add_atTop_iff_nat 5]
  have hlim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * (613 / 1000000)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const (613 / 1000000 : ℝ)
  exact squeeze_zero (fun k => (recErr_le hε0 hε k).2.2.1) (fun k => (recErr_le hε0 hε k).1)
    hlim

end PostSelC4
