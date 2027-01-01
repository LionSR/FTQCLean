/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.MalignantPairsOverlapping
import FTQCLean.FT.NearestNeighbor.Line.LineAmplitude
import FTQCLean.FT.Tower.Coherent.Clifford.Exact

/-!
# The `[[25, 1, 5]]` tower on a single line with exact leading coefficients (`250,000×` sharper)

`FTQCLean.FT.NearestNeighbor.Line.LineAmplitude` proves Lemma 15.7 for every level of the 1D
nearest-neighbour `[[25, 1, 5]]` Bacon–Shor line tower (`BS5Line.lineTower`) below `q ≤ 10⁻⁶⁰`,
using the truncated level map `CoherentTower.truncRate 5785 2` whose constant is
`truncConst 5785 2 = 128 · C(5785, 3) = 4,128,036,789,760` and using the coarse exponential bound
`(1 + 2 q) ^ (3 B) ≤ 2` (`LineCP.spreadRate_pow_three_le`).

Replacing `truncRate 5785 2` with the exact-coefficient level reduction
`CoherentTower.exactRate 5785 2 (1001 / 1000)` (`DagExRec.Wiring.isLocallyBounded_bad_exact`,
saving the factor `128`) and tightening `(1 + 2 q) ^ (3 B) ≤ 1001 / 1000` (saving another factor
of `2`) lowers the prefactor on `q √(2 q)` by `≈ 255×`. Because the contraction scales as
`q^(3/2) / q = q^(1/2)`, this raises the proved threshold on the line tower from `10⁻⁶⁰` to
`1 / (4 · 10⁵⁴) = 2.5 × 10⁻⁵⁵` — a **`250,000×` improvement**.

## Main definitions

* `BS5Line.cohStepExact`, `BS5Line.cohRateExact`: the exact-coefficient level map
  `q ↦ exactRate 5785 2 (1001 / 1000) (spreadRate (1440 · 151) q)` and its iterates.

## Main statements

* `LineCP.spreadRate_pow_three_le_of_le`: tight cubic bound on `spreadRate B q` under
  `(1 + 2 q) ^ (3 B) ≤ M`.
* `BS5Line.isLocallyBounded_lineLevel_exact`: one-level exact-coefficient Lemma 15.7 on the line.
* `BS5Line.cohStepExact_le_half`, `BS5Line.cohRateExact_le`: below `2.5 × 10⁻⁵⁵` (`1 / (4 · 10⁵⁴)`),
  the exact level map at least halves the amplitude.
* `BS5Line.isLocallyBounded_pushLine_exact`, `BS5Line.norm_sum_cbadLine_ne_le_exact`,
  `BS5Line.exists_level_norm_sum_cbadLine_le_exact`: multi-level tower contraction and threshold
  below `2.5 × 10⁻⁵⁵`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 16.3, Section 15.8.3 (Theorem 15.5, Lemma 15.7, Claim 15.8,
eqs. (15.63)-(15.102)), Procedure 14.1.
-/

open Finset BS5Tower CSSLine
open CSSTower hiding Input Inv Site TrRel ValidBlock ValidEC ValidGad bell_tower blockProg

namespace LineCP

/-- Tight cubic bound on `spreadRate B q`: when `(1 + 2 q) ^ (3 B) ≤ M`,
`spreadRate B q ^ 3 ≤ M B ^ 3 (2 q) √(2 q)`. -/
theorem spreadRate_pow_three_le_of_le (B : ℕ) {q M : ℝ} (hq : 0 ≤ q)
    (hM : (1 + 2 * q) ^ (3 * B) ≤ M) :
    spreadRate B q ^ 3 ≤ M * B ^ 3 * (2 * q) * Real.sqrt (2 * q) := by
  have hs : Real.sqrt (2 * q) ^ 3 = 2 * q * Real.sqrt (2 * q) := by
    rw [pow_succ, Real.sq_sqrt (by positivity)]
  have hpow : (1 + 2 * q) ^ (B * 3) ≤ M := by rwa [mul_comm B 3]
  calc spreadRate B q ^ 3
      = (B : ℝ) ^ 3 * (2 * q * Real.sqrt (2 * q)) * (1 + 2 * q) ^ (B * 3) := by
        rw [spreadRate, mul_pow, mul_pow, ← pow_mul, hs]
    _ ≤ (B : ℝ) ^ 3 * (2 * q * Real.sqrt (2 * q)) * M :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = M * B ^ 3 * (2 * q) * Real.sqrt (2 * q) := by ring

end LineCP

namespace BS5Line

/-! ### The exact-coefficient level map on the 1D line -/

/-- **The exact-coefficient coherent level map of the line tower**: `t = 2`, `A = 5785`,
`K = 1001 / 1000`, composed with parent-rate spreading `spreadRate (1440 · 151)`. -/
noncomputable def cohStepExact (q : ℝ) : ℝ :=
  CoherentTower.exactRate 5785 2 (1001 / 1000) (LineCP.spreadRate (1440 * 151) q)

/-- The amplitude after `m` exact-coefficient level reductions of the line tower. -/
noncomputable def cohRateExact (q : ℝ) (m : ℕ) : ℝ := cohStepExact^[m] q

theorem cohRateExact_zero (q : ℝ) : cohRateExact q 0 = q := Function.iterate_zero_apply _ _

theorem cohRateExact_succ (q : ℝ) (m : ℕ) :
    cohRateExact q (m + 1) = cohRateExact (cohStepExact q) m :=
  Function.iterate_succ_apply _ _ _

theorem cohStepExact_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ cohStepExact q :=
  CoherentTower.exactRate_nonneg _ _ (by norm_num) (LineCP.spreadRate_nonneg _ hq)

/-- Below `2.5 × 10⁻⁵⁵` (`1 / (4 · 10⁵⁴)`), `√(2 q) ≤ 71 / 100 / 10²⁷`. -/
theorem sqrt_two_mul_le_exact {q : ℝ} (hq' : q ≤ 1 / (4 * 10 ^ 54)) :
    Real.sqrt (2 * q) ≤ 71 / 100 / 10 ^ 27 :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num at hq' ⊢; linarith⟩

/-- Below `2.5 × 10⁻⁵⁵`, `(1 + 2 q) ^ (3 · 1440 · 151) ≤ 1001 / 1000`. -/
theorem pow_three_B_le_exact {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54)) :
    (1 + 2 * q) ^ (3 * (1440 * 151)) ≤ 1001 / 1000 :=
  AGPLemma10.one_add_mul_pow_le (3 * (1440 * 151)) (by norm_num) (by positivity)
    (by norm_num at hq' ⊢; linarith)

/-- Below `2.5 × 10⁻⁵⁵`, the spread parent amplitude is at most `2 / 10²²`. -/
theorem spreadRate_le_exact {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54)) :
    LineCP.spreadRate (1440 * 151) q ≤ 2 / 10 ^ 22 := by
  have hs := sqrt_two_mul_le_exact hq'
  have hpow : (1 + 2 * q) ^ (1440 * 151) ≤ 1001 / 1000 :=
    (pow_le_pow_right₀ (by linarith) (by omega : 1440 * 151 ≤ 3 * (1440 * 151))).trans
      (pow_three_B_le_exact hq hq')
  unfold LineCP.spreadRate
  have hprod : ((1440 * 151 : ℕ) : ℝ) * Real.sqrt (2 * q) * (1 + 2 * q) ^ (1440 * 151) ≤
      ((1440 * 151 : ℕ) : ℝ) * (71 / 100 / 10 ^ 27) * (1001 / 1000) := by
    gcongr
  refine hprod.trans ?_
  norm_num

/-- Below `2.5 × 10⁻⁵⁵`, the spread parent amplitude satisfies the exact-coefficient smallness
condition `(1 + 2 (1001 / 1000) ρ) ^ 5785 ≤ 1001 / 1000`. -/
theorem small_line_exact {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54)) :
    (1 + 2 * (1001 / 1000) * LineCP.spreadRate (1440 * 151) q) ^ 5785 ≤ 1001 / 1000 := by
  have hρ := spreadRate_le_exact hq hq'
  have hρ0 := LineCP.spreadRate_nonneg (1440 * 151) hq
  refine AGPLemma10.one_add_two_mul_pow_le 5785 (by norm_num) hρ0 ?_
  norm_num at hρ ⊢
  linarith

/-- **Below `2.5 × 10⁻⁵⁵` (`1 / (4 · 10⁵⁴)`), the exact-coefficient level map at least halves
the amplitude** (`250,000×` higher threshold than `cohStep_le_half` at `10⁻⁶⁰`). -/
theorem cohStepExact_le_half {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54)) :
    cohStepExact q ≤ q / 2 := by
  have hs := sqrt_two_mul_le_exact hq'
  have hρ := spreadRate_le_exact hq hq'
  have hρ0 := LineCP.spreadRate_nonneg (1440 * 151) hq
  have h3 := LineCP.spreadRate_pow_three_le_of_le (1440 * 151) hq (pow_three_B_le_exact hq hq')
  have hsq : (1 + (1001 / 1000) * LineCP.spreadRate (1440 * 151) q) ^ 5785 *
      (1 + (1001 / 1000) * LineCP.spreadRate (1440 * 151) q) ^ 5785 ≤ 1001 / 1000 :=
    AGPLemma10.one_add_mul_pow_sq_le 5785 (by norm_num) hρ0 (by norm_num at hρ ⊢; linarith)
  have hch : (Nat.choose 5785 3 : ℝ) = 32250287420 := by
    exact_mod_cast choose_5785
  have hbound : cohStepExact q ≤
      32250287420 * (1001 / 1000) ^ 4 * LineCP.spreadRate (1440 * 151) q ^ 3 := by
    unfold cohStepExact CoherentTower.exactRate
    rw [show (2 : ℕ) + 1 = 3 from rfl, hch, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (le_of_eq (by ring))
  clear hsq hρ
  generalize cohStepExact q = r at hbound ⊢
  generalize LineCP.spreadRate (1440 * 151) q = ρ at h3 hbound
  generalize Real.sqrt (2 * q) = s at hs h3
  push_cast at h3
  have hqs := mul_le_mul_of_nonneg_left hs hq
  norm_num at hbound h3 hqs ⊢
  nlinarith

theorem cohRateExact_nonneg {q : ℝ} (hq : 0 ≤ q) (m : ℕ) : 0 ≤ cohRateExact q m := by
  induction m generalizing q with
  | zero => rwa [cohRateExact_zero]
  | succ m ih =>
    rw [cohRateExact_succ]
    exact ih (cohStepExact_nonneg hq)

/-- **Geometric contraction of the exact-coefficient line amplitude** below `2.5 × 10⁻⁵⁵`. -/
theorem cohRateExact_le {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54)) (m : ℕ) :
    cohRateExact q m ≤ q / 2 ^ m := by
  induction m generalizing q with
  | zero => rw [cohRateExact_zero, pow_zero, div_one]
  | succ m ih =>
    have h1 := cohStepExact_le_half hq hq'
    have h2 : cohRateExact (cohStepExact q) m ≤ cohStepExact q / 2 ^ m :=
      ih (cohStepExact_nonneg hq) (h1.trans ((half_le_self hq).trans hq'))
    rw [cohRateExact_succ]
    refine h2.trans ?_
    rw [pow_succ, ← div_div, div_right_comm]
    exact div_le_div_of_nonneg_right h1 (by positivity)

/-! ### One level and the tower -/

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out] {N : ℕ}
  {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxRecDepth 4000 in
/-- **Exact-coefficient Lemma 15.7 for one level of the 1D line tower**. -/
theorem isLocallyBounded_lineLevel_exact (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    {W : Finset (lineConv (ftC false C) (e26 e)).L → E} {q : ℝ} (hq : 0 ≤ q)
    (hq1 : 2 * q ≤ 1)
    (hsmall : (1 + 2 * (1001 / 1000) * LineCP.spreadRate (1440 * 151) q) ^ 5785 ≤ 1001 / 1000)
    (hW : IsLocallyBounded W fun _ => q) :
    IsLocallyBounded
      (NonMarkovianLevel.levelWeight (lineLevelReduction C e hNN).bad (AddMonoidHom.id E) W)
      fun _ => cohStepExact q := by
  have hB : ∀ l, #(univ.filter fun x => l ∈ (lineRefinement C e hNN).parents x) ≤ 1440 * 151 :=
    fun l => card_fiber_le C e hNN l
  have hp : ∀ x : (lineConv (ftC false C) (e26 e)).L,
      #((lineRefinement C e hNN).parents x) ≤ 2 := fun x => card_parents_le _ _ _
  have h1 := LineCP.isLocallyBounded_parents (lineRefinement C e hNN).parents hB hp hq hq1 hW
  have h2 := DagExRec.Wiring.isLocallyBounded_bad_exact (W := wir C.nodup) (Le := ELab)
    (Lg := fun _ => Pos) (t := 2) (LineCP.spreadRate_nonneg _ hq) h1
    (fun j => card_exRec_le C j _) (by norm_num) hsmall
  intro S
  refine le_trans (le_of_eq ?_) (h2 S)
  congr 1
  refine sum_congr rfl fun Ω _ => ?_
  simp only [NonMarkovianLevel.levelWeight, AddMonoidHom.id_apply]
  exact BitTower.sum_filter_comp_eq (fun Φ => Φ.biUnion (lineRefinement C e hNN).parents)
    ((wir C.nodup).bad 2) W Ω

end Level

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Multi-level exact-coefficient Lemma 15.7 on the 1D line tower** for every coherent amplitude
`q ≤ 1 / (4 · 10⁵⁴) = 2.5 × 10⁻⁵⁵`. -/
theorem isLocallyBounded_pushLine_exact (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) :
    ∀ (m : ℕ) (Wt : Finset (lineTower X m).C.L → E) (q : ℝ),
      0 ≤ q → q ≤ 1 / (4 * 10 ^ 54) → IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (pushLine X h0 m Wt) fun _ => cohRateExact q m := by
  intro m
  induction m with
  | zero =>
    intro Wt q _ _ hW S
    have h : pushLine X h0 0 Wt = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset X.C.L => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, cohRateExact_zero]
    exact hW S
  | succ m ih =>
    intro Wt q hq hq' hW
    have hstep := isLocallyBounded_lineLevel_exact (lineTower X m).C (lineTower X m).e
      (lineNN_lineTower X h0 m) hq (by norm_num at hq' ⊢; linarith)
      (small_line_exact hq hq') hW
    have hstep' := ih _ (cohStepExact q) (cohStepExact_nonneg hq)
      ((cohStepExact_le_half hq hq').trans ((half_le_self hq).trans hq')) hstep
    have hpush : pushLine X h0 (m + 1) Wt = pushLine X h0 m
        (NonMarkovianLevel.levelWeight (lineLevelReduction (lineTower X m).C (lineTower X m).e
          (lineNN_lineTower X h0 m)).bad (AddMonoidHom.id E) Wt) := by
      funext Ω
      simp only [pushLine, NonMarkovianLevel.levelWeight, AddMonoidHom.id_apply]
      exact BitTower.sum_filter_comp_eq _ (cbadLine X h0 m) Wt Ω
    rw [hpush, cohRateExact_succ]
    exact hstep'

/-- **Bad-part operator norm bound on the 1D line tower** for every `q ≤ 2.5 × 10⁻⁵⁵`. -/
theorem norm_sum_cbadLine_ne_le_exact (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) (m : ℕ)
    (Wt : Finset (lineTower X m).C.L → E) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54))
    (hW : IsLocallyBounded Wt fun _ => q) :
    ‖∑ Φ with cbadLine X h0 m Φ ≠ ∅, Wt Φ‖ ≤
      (1 + q / 2 ^ m) ^ Fintype.card X.C.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_nonempty_le
    (isLocallyBounded_pushLine_exact X h0 m Wt q hq hq' hW)
  rw [prod_const, card_univ] at h
  have hfib : ∑ Φ with cbadLine X h0 m Φ ≠ ∅, Wt Φ =
      ∑ Ω with Ω.Nonempty, pushLine X h0 m Wt Ω := by
    unfold pushLine
    rw [sum_filter, sum_filter, ← sum_fiberwise univ (cbadLine X h0 m)
      (fun Φ => if cbadLine X h0 m Φ ≠ ∅ then Wt Φ else 0)]
    refine sum_congr rfl fun Ω _ => ?_
    by_cases hne : Ω.Nonempty
    · rw [ite_eq_left hne]
      refine sum_congr rfl fun Φ hΦ => ?_
      rw [(mem_filter.mp hΦ).2, ite_eq_left (ne_empty_iff_nonempty.mpr hne)]
    · rw [ite_eq_right hne]
      refine sum_eq_zero fun Φ hΦ => ?_
      rw [(mem_filter.mp hΦ).2, ite_eq_right fun h' => hne (ne_empty_iff_nonempty.mp h')]
  rw [hfib]
  refine h.trans ?_
  have hr0 := cohRateExact_nonneg hq m
  have hr := cohRateExact_le hq hq' m
  gcongr

/-- **Exact-coefficient 1D line-tower threshold (`2.5 × 10⁻⁵⁵`, `250,000×` above `10⁻⁶⁰`)**: for
every `q ≤ 1 / (4 · 10⁵⁴)` and every `ε > 0`, from some level on the bad fault paths have total
operator norm at most `ε`. -/
theorem exists_level_norm_sum_cbadLine_le_exact (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀, ∀ m ≥ m₀, ∀ (Wt : Finset (lineTower X m).C.L → E),
      IsLocallyBounded Wt (fun _ => q) → ‖∑ Φ with cbadLine X h0 m Φ ≠ ∅, Wt Φ‖ ≤ ε := by
  have hlim : Filter.Tendsto (fun m : ℕ => (1 + q / 2 ^ m) ^ Fintype.card X.C.L - 1)
      Filter.atTop (nhds 0) := by
    have hq0 : Filter.Tendsto (fun m : ℕ => q / (2 : ℝ) ^ m) Filter.atTop (nhds 0) := by
      have hhalf : Filter.Tendsto (fun m : ℕ => ((1 / 2 : ℝ) ^ m)) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have := hhalf.const_mul q
      rw [mul_zero] at this
      exact this.congr fun m => by rw [one_div, inv_pow, ← div_eq_mul_inv]
    have h1 := ((hq0.const_add 1).pow (Fintype.card X.C.L)).sub_const 1
    simpa only [add_zero, one_pow, sub_self] using h1
  obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp hlim ε hε)
  refine ⟨m₀, fun m hm Wt hW => (norm_sum_cbadLine_ne_le_exact X h0 m Wt hq hq' hW).trans ?_⟩
  have hdist := hm₀ m hm
  rw [Real.dist_eq, sub_zero] at hdist
  exact (le_abs_self _).trans hdist.le

end Tower

end BS5Line
