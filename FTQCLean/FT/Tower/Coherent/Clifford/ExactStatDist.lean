/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.Clifford.Exact
import FTQCLean.FT.Tower.Coherent.Clifford.Polylog

/-!
# Theorem 15.5 as a statistical distance for every Clifford circuit with exact leading coefficients

`FTQCLean.FT.Tower.Coherent.Clifford.Polylog` proves Gottesman's Theorem 15.5 as a statistical
distance with polylogarithmic overhead for every Clifford circuit (random outcomes included)
under coherent non-Markovian noise below `1 / cohS = 1 / 10484640`, using the truncated Lemma 15.7
(`CoherentCliffordTower`). `FTQCLean.FT.Tower.Coherent.Clifford.Exact` improved the level-reduction
constant from `cohS = 10484640` to

`cohX = 327645 · (2601 / 2500) · (101 / 100) < 344292`

(`30.45×` higher threshold `1 / cohX > 1 / 344292 ≈ 2.904 × 10⁻⁶`), but only wired it to the
wrong-outcome probability (`QCoh.exists_level_wrongProbQ_exact`).

Because the operator-form / Gram-form / stabilizer-lifting chain of Lemma 15.7
(`QCoh.decodesIdeal_of_gramDecodes`, `QCoh.gramDecodes_of_recGram`, `QCoh.recGram_of_periodic`,
`QCoh.gramPeriodic_of_liftStab`, `QCoh.liftStab_of_liftSymp`, `QCoh.liftSymp_towerS`) is
independent of the level-reduction constant, swapping `norm_badOp_le` for
`norm_sum_cbadS_ne_le_exact` immediately lifts the full statistical-distance Theorem 15.5 (both for
random-outcome Clifford circuits and for deterministic-outcome Clifford circuits, with explicit
polylogarithmic overhead) from `1 / 10484640` to `1 / cohX > 1 / 344292`.

## Main statements

* `QCoh.cohX_lt`: `cohX < 344292` (and `30 * cohX < cohS`).
* `QCoh.statDist_tower_le_of_decodesIdeal_exact`: statistical distance bound from `DecodesIdeal`
  below `1 / cohX`.
* `QCoh.statDist_tower_le_clifford_exact`, `QCoh.exists_level_statDist_le_clifford_exact`,
  `QCoh.exists_level_polylog_statDist_clifford_exact`: **Theorem 15.5 as a statistical distance
  with polylogarithmic overhead for every Clifford circuit** (random outcomes included) for every
  coherent amplitude `0 < q < 1 / cohX` (`> 1 / 344292`, `30.45×` above `1 / 10484640`).
* `QCoh.statDist_tower_le_det_exact`, `QCoh.exists_level_statDist_le_det_exact`,
  `QCoh.exists_level_polylog_statDist_det_exact`: deterministic-answer statistical distance and
  polylogarithmic overhead below `1 / cohX` (without `BathIndep`).
* `QCoh.phaseMinus_rot_statDist_exact`: concrete coherent over-rotations `exp(-i θ Z)` on
  `S² H |0⟩` for `|θ| < 1 / cohX`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Theorem 15.5, Lemma 15.7, eqs. (15.59)-(15.104)).
-/

open Finset

namespace QCoh

open CSSTower HTower STower CoherentTower

/-- Exact upper bound `cohX < 344292` (`1 / cohX > 1 / 344292 ≈ 2.904 × 10⁻⁶`). -/
theorem cohX_lt : cohX < 344292 := by
  unfold cohX
  norm_num

/-- `cohX` improves on `cohS = 10484640` by more than a factor of `30` (`30.45×`). -/
theorem thirty_mul_cohX_lt_cohS : 30 * cohX < cohS := by
  rw [cohS_eq]
  unfold cohX
  norm_num

/-- General polylogarithmic-overhead arithmetic for any positive level-map constant `c`. -/
theorem polylog_level_bounds_of_const {c : ℝ} (hc : 0 < c) {T n : ℕ} {q : ℝ} (hq : 0 < q)
    (hq1 : q < 1 / c) {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : x = max 1 (Real.log (Real.exp 1 * T / (c * δ)) / Real.log (1 / (c * q))))
    (hn : n ≤ 450 ^ ⌈Real.logb 2 x⌉₊ * T) :
    0 ≤ (1 + NonMarkovianLevel.towerRate c 1 q ⌈Real.logb 2 x⌉₊) ^ T - 1 ∧
      (1 + NonMarkovianLevel.towerRate c 1 q ⌈Real.logb 2 x⌉₊) ^ T - 1 ≤ δ ∧
        (n : ℝ) ≤ 450 * x ^ Real.logb 2 450 * T := by
  have h2 := pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 450)
    (hx ▸ le_max_left _ _ : 1 ≤ x)
  refine ⟨sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right
    (NonMarkovianLevel.towerRate_nonneg (t := 1) hc hq.le _))), ?_, ?_⟩
  · rw [hx]
    have hcq : c * q < 1 := by
      have := (lt_div_iff₀ hc).mp hq1
      rwa [mul_comm] at this
    exact CoherentTower.one_add_towerRate_pow_sub_one_le hc T hq hcq hδ hδ1
  · calc (n : ℝ) ≤ 450 ^ ⌈Real.logb 2 x⌉₊ * T := by exact_mod_cast hn
      _ ≤ _ := by gcongr

section ExactStatDist

variable {Out : Type} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Nontrivial H]

/-- **The bad part is small with exact leading coefficients**: `‖bad‖ ≤ (1 + p_L) ^ T - 1`
with constant `cohX < 344292`. -/
theorem norm_badOp_le_exact (C : STower.Circuit Out) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hth : q₀ ≤ thresholdRate cohX 1) (N : QNoise (towerS C L) H q₀) :
    ‖badOp C L N‖ ≤ (1 + NonMarkovianLevel.towerRate cohX 1 q₀ L) ^ Fintype.card C.L - 1 :=
  norm_sum_cbadS_ne_le_exact C hq₀ hth L N.pathOp N.sum_pathOp_and_isLocallyBounded.2

/-- Norm bound on the bad part of the final state with exact leading coefficients. -/
theorem norm_badOp_initVec_le_exact (C : STower.Circuit Out) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hth : q₀ ≤ thresholdRate cohX 1) (N : QNoise (towerS C L) H q₀) (h₀ : H) :
    ‖badOp C L N (initVec _ _ h₀)‖ ≤
      ((1 + NonMarkovianLevel.towerRate cohX 1 q₀ L) ^ Fintype.card C.L - 1) * ‖h₀‖ := by
  refine ((badOp C L N).le_opNorm _).trans ?_
  rw [norm_initVec]
  gcongr
  exact norm_badOp_le_exact C L hq₀ hth N

variable [DecidableEq Out]

/-- **Theorem 15.5 as a statistical distance from `DecodesIdeal`, with exact leading coefficients**
(`q₀ ≤ 1 / cohX`, no separate smallness condition). -/
theorem statDist_tower_le_of_decodesIdeal_exact [Fintype Out] (C : STower.Circuit Out) (L : ℕ)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hth : q₀ ≤ thresholdRate cohX 1)
    (N : QNoise (towerS C L) H q₀) (hN : N.IsIsometric) (h₀ : H) (hn₀ : ‖h₀‖ = 1)
    (hdec : DecodesIdeal C (towerS C L) (goodOp C L N (initVec _ _ h₀))) :
    statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
      ((1 + NonMarkovianLevel.towerRate cohX 1 q₀ L) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohX 1 q₀ L) ^ Fintype.card C.L - 1)) := by
  obtain ⟨κ, hκ⟩ := hdec
  have hev : N.evolution (initVec _ _ h₀) =
      goodOp C L N (initVec _ _ h₀) + badOp C L N (initVec _ _ h₀) := by
    rw [evolution_eq_goodOp_add_badOp]
    rfl
  have hn : ‖N.evolution (initVec _ _ h₀)‖ = 1 := by
    rw [N.norm_evolution_initVec hN, hn₀]
  rw [hev] at hn ⊢
  have hb := norm_badOp_initVec_le_exact C L hq₀ hth N h₀
  rw [hn₀, mul_one] at hb
  exact statDist_outDistQ_le_of_factor _ hn hb (C.isProbDist_bornLaw 0) hκ

/-- **Level-`L` statistical distance for every Clifford circuit with exact leading coefficients**
(random outcomes included, below `1 / cohX > 1 / 344292`). -/
theorem statDist_tower_le_clifford_exact [Fintype Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hth : q₀ ≤ thresholdRate cohX 1) (N : QNoise (towerS C L) H q₀) (hN : N.IsIsometric)
    (hB : N.BathIndep) (h₀ : H) (hn₀ : ‖h₀‖ = 1) :
    statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
      ((1 + NonMarkovianLevel.towerRate cohX 1 q₀ L) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohX 1 q₀ L) ^ Fintype.card C.L - 1)) :=
  statDist_tower_le_of_decodesIdeal_exact C L hq₀ hth N hN h₀ hn₀
    (decodesIdeal_of_gramDecodes C L
      (gramDecodes_of_recGram C L
        (recGram_of_periodic C hC L
          (gramPeriodic_of_liftStab C (fun k => liftStab_of_liftSymp _ (liftSymp_towerS C hC k))
            L)))
      N hB h₀)

/-- **Theorem 15.5 as a statistical distance for every Clifford circuit, with exact leading
coefficients**: every coherent amplitude `q₀ < 1 / cohX` (`> 1 / 344292`, `30.45×` higher than
`1 / 10484640`) is unconditionally below threshold for arbitrary Clifford circuits (random
outcomes included). -/
theorem exists_level_statDist_le_clifford_exact [Fintype Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / cohX)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : QNoise (towerS C L) H q₀), N.IsIsometric → N.BathIndep →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀)))
          (C.bornLaw 0) ≤ ε := by
  have hth : q₀ < thresholdRate cohX 1 := by rw [thresholdRate_cohX]; exact hlt
  set δ := min 1 (ε / 5)
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohX_pos one_ne_zero hq₀ hth
    (Fintype.card C.L) hδ0
  refine ⟨L₀, fun L hL N hN hB h₀ hn₀ => ?_⟩
  refine (statDist_tower_le_clifford_exact C hC L hq₀ hth.le N hN hB h₀ hn₀).trans ?_
  set e := (1 + NonMarkovianLevel.towerRate cohX 1 q₀ L) ^ Fintype.card C.L - 1
  have he : e < δ := hL₀ L hL
  have he0 : 0 ≤ e := sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right
    (NonMarkovianLevel.towerRate_nonneg (t := 1) cohX_pos hq₀ L)))
  have h1 : δ ≤ 1 := min_le_left _ _
  have h2 : δ ≤ ε / 5 := min_le_right _ _
  nlinarith

/-- **Theorem 15.5 as a statistical distance with polylogarithmic overhead for every Clifford
circuit, at the exact-coefficient threshold** (`0 < q < 1 / cohX`, `> 1 / 344292`, `30.45×`
above `exists_level_polylog_statDist_clifford`). Random outcomes are included. -/
theorem exists_level_polylog_statDist_clifford_exact [Fintype Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {q : ℝ} (hq : 0 < q) (hq1 : q < 1 / cohX) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (N : QNoise (towerS C L) H q), N.IsIsometric → N.BathIndep → ∀ h₀ : H,
        ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
          5 * δ) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohX * δ)) /
          Real.log (1 / (cohX * q))) ^ Real.logb 2 450 * Fintype.card C.L := by
  obtain ⟨h0, hle, hn⟩ := polylog_level_bounds_of_const cohX_pos hq hq1 hδ hδ1 rfl
    (card_towerS_le C _)
  exact ⟨_, fun N hN hB h₀ hn₀ => (statDist_tower_le_clifford_exact C hC _ hq.le
    (by rw [thresholdRate_cohX]; exact hq1.le) N hN hB h₀ hn₀).trans (by nlinarith), hn⟩

/-- **Deterministic-answer statistical distance with exact leading coefficients** (no `BathIndep`
hypothesis needed, quadratic error `((1 + p_L) ^ T - 1) ^ 2`). -/
theorem statDist_tower_le_det_exact [Fintype Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hth : q₀ ≤ thresholdRate cohX 1) (N : QNoise (towerS C L) H q₀) (hN : N.IsIsometric)
    (h₀ : H) (hn₀ : ‖h₀‖ = 1) {o : Out} (hdet : ∀ o', o' ≠ o → C.bornLaw 0 o' = 0) :
    statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
      ((1 + NonMarkovianLevel.towerRate cohX 1 q₀ L) ^ Fintype.card C.L - 1) ^ 2 := by
  have hn : ‖N.evolution (initVec _ _ h₀)‖ = 1 := by
    rw [N.norm_evolution_initVec hN, hn₀]
  rw [bornLaw_eq_point C hdet, statDist_outDistQ_point _ hn]
  have h := wrongProbQ_tower_le_exact C hC L hq₀ hth N h₀
  rw [hn₀, mul_one] at h
  exact le_trans (le_of_eq (wrongProbQ_eq_of_det C _ _ hdet).symm) h

/-- **Deterministic-answer threshold in statistical distance with exact leading coefficients**
(`q₀ < 1 / cohX > 1 / 344292`, no `BathIndep` needed). -/
theorem exists_level_statDist_le_det_exact [Fintype Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / cohX)
    {o : Out} (hdet : ∀ o', o' ≠ o → C.bornLaw 0 o' = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : QNoise (towerS C L) H q₀), N.IsIsometric → ∀ h₀ : H, ‖h₀‖ = 1 →
      statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
        ε := by
  obtain ⟨L₀, hL₀⟩ := exists_level_wrongProbQ_exact (H := H) C hC hq₀ hlt (Real.sqrt_pos.mpr hε)
  refine ⟨L₀, fun L hL N hN h₀ hn₀ => ?_⟩
  have hn : ‖N.evolution (initVec _ _ h₀)‖ = 1 := by
    rw [N.norm_evolution_initVec hN, hn₀]
  rw [bornLaw_eq_point C hdet, statDist_outDistQ_point _ hn]
  have h := hL₀ L hL N h₀
  rw [hn₀, one_pow, mul_one, Real.sq_sqrt hε.le] at h
  exact le_trans (le_of_eq (wrongProbQ_eq_of_det C _ _ hdet).symm) h

/-- **Deterministic-answer statistical distance with polylogarithmic overhead at the exact
threshold** (`0 < q < 1 / cohX > 1 / 344292`, no `BathIndep` needed). -/
theorem exists_level_polylog_statDist_det_exact [Fintype Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {q : ℝ} (hq : 0 < q) (hq1 : q < 1 / cohX) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {o : Out} (hdet : ∀ o', o' ≠ o → C.bornLaw 0 o' = 0) :
    ∃ L : ℕ, (∀ (N : QNoise (towerS C L) H q), N.IsIsometric → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
          δ ^ 2) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohX * δ)) /
          Real.log (1 / (cohX * q))) ^ Real.logb 2 450 * Fintype.card C.L := by
  obtain ⟨h0, hle, hn⟩ := polylog_level_bounds_of_const cohX_pos hq hq1 hδ hδ1 rfl
    (card_towerS_le C _)
  refine ⟨_, fun N hN h₀ hn₀ => ?_, hn⟩
  exact (statDist_tower_le_det_exact C hC _ hq.le
    (by rw [thresholdRate_cohX]; exact hq1.le) N hN h₀ hn₀ hdet).trans (by gcongr)

/-- **Concrete coherent over-rotations on `S² H |0⟩` at the exact threshold**: every rotation
angle `|θ| < 1 / cohX` (`> 1 / 344292`, `30.45×` above `phaseMinus_rot_statDist`) is below
threshold in statistical distance. -/
theorem phaseMinus_rot_statDist_exact {θ : ℝ} (hθ : |θ| < 1 / cohX) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ h₀ : H, ‖h₀‖ = 1 →
      statDist (outDistQ (readQ (towerS phaseMinus L))
        ((rotNoise (towerS phaseMinus L) θ).evolution (initVec _ _ h₀)))
        (phaseMinus.bornLaw 0) ≤ ε := by
  have hdet : ∀ o', o' ≠ true → phaseMinus.bornLaw 0 o' = 0 := by
    intro o' ho'
    have h := congrFun phaseMinus_ideal o'
    rw [snoisy_ideal] at h
    rw [h]
    cases o' <;> simp_all
  obtain ⟨L₀, hL₀⟩ := exists_level_statDist_le_det_exact (H := H) phaseMinus prepFirstH_phaseMinus
    (Real.sqrt_nonneg _) ((sqrt_two_sub_two_cos_le θ).trans_lt hθ) hdet hε
  exact ⟨L₀, fun L hL h₀ hn₀ => hL₀ L hL _ (rotNoise_isIsometric _ θ) h₀ hn₀⟩

end ExactStatDist

end QCoh
