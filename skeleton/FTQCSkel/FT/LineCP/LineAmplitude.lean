/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BaconShor5Line
import FTQCLean.FT.Tower.CoherentCliffordTower
import FTQCSkel.FT.LineCP.SpreadAmplitude

/-!
# The `[[25, 1, 5]]` tower on a single line: the fault-path operators of coherent noise

Gottesman, Section 15.2.2 (p. 284): on a single line of qubits a faulty SWAP gate damages two
qubits of a block, and a distance-5 code is concatenated. `FTQCLean.FT.Tower.BaconShor5Line`
proves the threshold of this tower for stochastic Pauli faults. This file proves the half of
Theorem 15.5 (coherent, non-Markovian or completely positive noise, Section 15.8.3) that does not
depend on the semantics of the circuit: Lemma 15.7 for every level of the line tower. If the
fault-path operators of the level `m` (any operators `W_Φ` indexed by the sets of locations, for
instance those of eq. (15.34) of a purified completely positive noise) are locally bounded with
the amplitude `q ≤ 10⁻⁶⁰`, the fault paths whose level-`0` fault path is not empty contribute at
most `(1 + q / 2 ^ m) ^ T - 1`, `T` the number of locations of the logical circuit; the other
fault paths give the ideal outcome distribution for Pauli faults (`out_eq_of_cbadLine_eq_empty`).

## Main definitions

* `BS5Line.cohStep`, `BS5Line.cohRate`: the level map `q ↦ truncRate 5785 2 (spreadRate
  (1440 · 151) q)` of the line tower (of order `q ^ (3 / 2)`: a malignant triple of an exRec is
  reached by two faults of the line circuit) and its iterates.
* `BS5Line.cbadLine`: the level-`0` fault path of a fault path of the level `m`.
* `BS5Line.pushLine`: the level-`0` operators of the level `m`.

## Main statements

* `isLocallyBounded_lineLevel`: Lemma 15.7 for one level of the line tower.
* `cohStep_le_half`, `cohRate_le`: below `10⁻⁶⁰` the level map at least halves the amplitude.
* `isLocallyBounded_pushLine`, `norm_sum_cbadLine_ne_le`, `exists_level_norm_sum_cbadLine_le`: the
  tower.

## Restriction

The statements are on fault-path operators. The wrong-outcome bound of Theorem 15.5 for a
noise model on the qubits of the line (`QCoh.QNoise` on the levels of `BS5Line.lineTower`) is not
derived here: it needs the Born law of a line level from `|0…0⟩` for Pauli faults, hence that the
line levels act on prepared qubits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 16.3, Section 15.8.3 (Theorem 15.5, Lemma 15.7, Claim 15.8,
eqs. (15.63)-(15.102)), Procedure 14.1.
-/

open Finset BS5Tower CSSLine
open CSSTower hiding Input Inv Site TrRel ValidBlock ValidEC ValidGad bell_tower blockProg

namespace BS5Line

/-! ### The level map -/

/-- **The coherent level map of the line tower**: locations of amplitude `q` give parents of
amplitude `spreadRate (1440 · 151) q` (a SWAP fault has two parents) and exRecs of at most `5785`
locations that are bad with three faulty parents. -/
noncomputable def cohStep (q : ℝ) : ℝ :=
  CoherentTower.truncRate 5785 2 (LineCP.spreadRate (1440 * 151) q)

/-- The amplitude after `m` level reductions of the line tower. -/
noncomputable def cohRate (q : ℝ) (m : ℕ) : ℝ := cohStep^[m] q

theorem cohRate_zero (q : ℝ) : cohRate q 0 = q := Function.iterate_zero_apply _ _

theorem cohRate_succ (q : ℝ) (m : ℕ) : cohRate q (m + 1) = cohRate (cohStep q) m :=
  Function.iterate_succ_apply _ _ _

theorem cohStep_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ cohStep q :=
  CoherentTower.truncRate_nonneg _ _ (LineCP.spreadRate_nonneg _ hq)

-- SKEL unit=g15.line_amp size=S route=B √(2q) ≤ 217440 · 1.5e-30, then one_add_pow_le_two
/-- Below `10⁻⁶⁰` the parents satisfy the smallness condition of Lemma 15.7. -/
theorem small_line {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) :
    (1 + 4 * LineCP.spreadRate (1440 * 151) q) ^ 5785 ≤ 2 := by
  sorry

-- SKEL unit=g15.line_amp size=M route=truncRate_le, √(2q) ≤ 1.5e-30 and √(2q)^2 = 2q
/-- **Below `10⁻⁶⁰` the level map at least halves the amplitude.** -/
theorem cohStep_le_half {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) : cohStep q ≤ q / 2 := by
  sorry

theorem cohRate_nonneg {q : ℝ} (hq : 0 ≤ q) (m : ℕ) : 0 ≤ cohRate q m := by
  induction m generalizing q with
  | zero => rwa [cohRate_zero]
  | succ m ih =>
    rw [cohRate_succ]
    exact ih (cohStep_nonneg hq)

/-- **The amplitude decreases geometrically** along the levels of the line tower. -/
theorem cohRate_le {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) (m : ℕ) :
    cohRate q m ≤ q / 2 ^ m := by
  induction m generalizing q with
  | zero => rw [cohRate_zero, pow_zero, div_one]
  | succ m ih =>
    have h1 := cohStep_le_half hq hq'
    have h2 : cohRate (cohStep q) m ≤ cohStep q / 2 ^ m :=
      ih (cohStep_nonneg hq) (h1.trans ((half_le_self hq).trans hq'))
    rw [cohRate_succ]
    refine h2.trans ?_
    rw [pow_succ, ← div_div, div_right_comm]
    exact div_le_div_of_nonneg_right h1 (by positivity)

/-! ### One level -/

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out] {N : ℕ}
  {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxRecDepth 4000 in -- the parents of the refinement unfold through `refineW`
/-- **Lemma 15.7 for one level of the line tower** (Gottesman, Sections 15.2.2 and 15.8.3). If
the fault-path operators of the line circuit of `FT(C)` are locally bounded with the amplitude
`q`, the operators of `C` (eq. (15.67), with the bad locations of
`BS5Line.lineLevelReduction`) are locally bounded with the amplitude `cohStep q`. -/
theorem isLocallyBounded_lineLevel (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    {W : Finset (lineConv (ftC false C) (e26 e)).L → E} {q : ℝ} (hq : 0 ≤ q)
    (hq1 : 2 * q ≤ 1) (hsmall : (1 + 4 * LineCP.spreadRate (1440 * 151) q) ^ 5785 ≤ 2)
    (hW : IsLocallyBounded W fun _ => q) :
    IsLocallyBounded
      (NonMarkovianLevel.levelWeight (lineLevelReduction C e hNN).bad (AddMonoidHom.id E) W)
      fun _ => cohStep q := by
  have hB : ∀ l, #(univ.filter fun x => l ∈ (lineRefinement C e hNN).parents x) ≤ 1440 * 151 :=
    fun l => card_fiber_le C e hNN l
  have hp : ∀ x : (lineConv (ftC false C) (e26 e)).L,
      #((lineRefinement C e hNN).parents x) ≤ 2 := fun x => card_parents_le _ _ _
  have h1 := LineCP.isLocallyBounded_parents (lineRefinement C e hNN).parents hB hp hq hq1 hW
  have h2 := DagExRec.Wiring.isLocallyBounded_bad (W := wir C.nodup) (Le := ELab)
    (Lg := fun _ => Pos) (t := 2) (LineCP.spreadRate_nonneg _ hq) h1
    (fun j => card_exRec_le C j _) hsmall
  intro S
  refine le_trans (le_of_eq ?_) (h2 S)
  congr 1
  refine sum_congr rfl fun Ω _ => ?_
  simp only [NonMarkovianLevel.levelWeight, AddMonoidHom.id_apply]
  exact QCoh.sum_filter_comp_eq (fun Φ => Φ.biUnion (lineRefinement C e hNN).parents)
    ((wir C.nodup).bad 2) W Ω

end Level

/-! ### The tower -/

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The level-`0` fault path** of a fault path of the level `m` of the line tower: the bad
locations of `BS5Line.lineLevelReduction` at every level (Definition 15.1). -/
noncomputable def cbadLine (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) :
    (m : ℕ) → Finset (lineTower X m).C.L → Finset X.C.L
  | 0, Φ => Φ
  | m + 1, Φ => cbadLine X h0 m ((lineLevelReduction (lineTower X m).C (lineTower X m).e
      (lineNN_lineTower X h0 m)).bad Φ)

/-- **Lemma 14.5 and Theorem 14.6 iterated on the line**: Pauli faults confined to a fault path
of the level `m` whose level-`0` fault path is empty give the ideal outcome distribution of the
logical circuit. -/
theorem out_eq_of_cbadLine_eq_empty (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) :
    ∀ (m : ℕ) (Φ : Finset (lineTower X m).C.L) (r : (noisy (lineTower X m).C).Real Φ),
      cbadLine X h0 m Φ = ∅ → (noisy (lineTower X m).C).out r = (noisy X.C).ideal
  | 0, Φ, r, h => by
    change Φ = ∅ at h
    subst h
    exact (noisy X.C).out_empty r
  | m + 1, Φ, r, h => by
    obtain ⟨r', hr'⟩ := (lineLevelReduction (lineTower X m).C (lineTower X m).e
      (lineNN_lineTower X h0 m)).sim r
    exact hr'.symm.trans (out_eq_of_cbadLine_eq_empty X h0 m _ r' h)

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The level-`0` operators** of the level `m` of the line tower (eq. (15.67) iterated). -/
noncomputable def pushLine (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) (m : ℕ)
    (Wt : Finset (lineTower X m).C.L → E) (Ω : Finset X.C.L) : E :=
  ∑ Φ with cbadLine X h0 m Φ = Ω, Wt Φ

/-- **Lemma 15.7 for every level of the line tower, concatenated**: if the fault-path operators
of the level `m` are locally bounded with the amplitude `q ≤ 10⁻⁶⁰`, the level-`0` operators are
locally bounded with the amplitude `cohRate q m`. -/
theorem isLocallyBounded_pushLine (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) :
    ∀ (m : ℕ) (Wt : Finset (lineTower X m).C.L → E) (q : ℝ), 0 ≤ q → q ≤ 1 / 10 ^ 60 →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (pushLine X h0 m Wt) fun _ => cohRate q m := by
  intro m
  induction m with
  | zero =>
    intro Wt q _ _ hW S
    have h : pushLine X h0 0 Wt = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset X.C.L => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, cohRate_zero]
    exact hW S
  | succ m ih =>
    intro Wt q hq hle hW
    have hstep := isLocallyBounded_lineLevel (lineTower X m).C (lineTower X m).e
      (lineNN_lineTower X h0 m) hq (by linarith [show (1 : ℝ) / 10 ^ 60 ≤ 1 / 2 by norm_num])
      (small_line hq hle) hW
    have h1 := cohStep_le_half hq hle
    have h := ih _ (cohStep q) (cohStep_nonneg hq) (h1.trans ((half_le_self hq).trans hle)) hstep
    rw [cohRate_succ]
    refine fun S => le_trans (le_of_eq ?_) (h S)
    congr 1
    refine sum_congr rfl fun Ω _ => ?_
    simp only [pushLine, NonMarkovianLevel.levelWeight, AddMonoidHom.id_apply]
    exact QCoh.sum_filter_comp_eq _ (cbadLine X h0 m) Wt Ω

/-- **The bad part of the line tower under coherent noise** (eqs. (15.97)-(15.102)): the sum of
the fault-path operators of the level `m` over the fault paths with a nonempty level-`0` fault
path has norm at most `(1 + cohRate q m) ^ T - 1`, `T` the number of locations of the logical
circuit. -/
theorem norm_sum_cbadLine_ne_le (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) (m : ℕ) (Wt : Finset (lineTower X m).C.L → E)
    (hW : IsLocallyBounded Wt fun _ => q) :
    ‖∑ Φ with cbadLine X h0 m Φ ≠ ∅, Wt Φ‖ ≤ (1 + cohRate q m) ^ Fintype.card X.C.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_nonempty_le
    (isLocallyBounded_pushLine X h0 m Wt q hq hq' hW)
  rw [prod_const, card_univ] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  unfold pushLine
  rw [sum_filter, sum_filter, ← sum_fiberwise univ (cbadLine X h0 m)
    (fun Φ => if cbadLine X h0 m Φ ≠ ∅ then Wt Φ else 0)]
  refine sum_congr rfl fun Ω _ => ?_
  by_cases h : Ω.Nonempty
  · rw [ite_eq_left h]
    refine sum_congr rfl fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_left (ne_empty_iff_nonempty.mpr h)]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_right fun h' => h (ne_empty_iff_nonempty.mp h')]

-- SKEL unit=g15.line_amp size=S route=norm_sum_cbadLine_ne_le, cohRate_le, (1 + q / 2 ^ m) ^ T → 1
/-- **The threshold of the line tower for fault-path operators** (Gottesman, Section 15.2.2 with
Theorem 15.5): for every amplitude `q ≤ 10⁻⁶⁰` and every `ε > 0`, from some level on the fault
paths with a nonempty level-`0` fault path contribute at most `ε`, whatever the locally bounded
operators. -/
theorem exists_level_norm_sum_cbadLine_le (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ Wt : Finset (lineTower X m).C.L → E,
      IsLocallyBounded Wt (fun _ => q) → ‖∑ Φ with cbadLine X h0 m Φ ≠ ∅, Wt Φ‖ ≤ ε := by
  sorry

end Tower

end BS5Line
