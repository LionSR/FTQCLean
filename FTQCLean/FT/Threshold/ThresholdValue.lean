/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SpaceTimeOverhead
import FTQCLean.FT.MalignantCounts
import FTQCLean.FT.ThresholdTheorem

/-!
# The value of the threshold

This file makes precise what "the threshold" is and computes with it.

1. **Definition 14.10.** A `ProtocolFamily` is a family of towers, one for every circuit the
   protocol can simulate. It *tolerates* the physical rate `p` if every circuit can be simulated to
   every accuracy `ε` at some level of its tower, under all adversarial local stochastic noise of
   rate `p`, with a circuit size overhead `O(polylog(T / ε))` whose constants do not depend on the
   circuit or on `ε` (`ProtocolFamily.Tolerates`). The threshold of the family is the supremum of
   the tolerated rates in `[0, 1]` (`ProtocolFamily.threshold`); the threshold of a code is the
   supremum over the protocols using it (`codeThreshold`), and the threshold of fault-tolerant
   quantum computation the supremum over codes (`overallThreshold`). Every tolerated rate is a
   lower bound (`ProtocolFamily.le_threshold`, `le_codeThreshold`, `le_overallThreshold`), every
   rate below the threshold is tolerated (`ProtocolFamily.tolerates_of_lt_threshold`), and the
   threshold is the largest `p_T` with that property (`ProtocolFamily.le_threshold_of_forall`).
   A family whose levels reduce `q ↦ c q²` and grow by a bounded factor has threshold at least
   `min 1 (1 / c)` (`ProtocolFamily.min_one_inv_le_threshold`).
2. **The flow picture of Section 14.7.2.** For the recursion `q ↦ C q ^ (t + 1)` of the bound
   `ConcatThreshold.levelErr`, the fixed points in `[0, ∞)` are `0` and `p_T = C ^ (-1 / t)`
   (`levelErr_succ_eq_self_iff`); below `p_T` the level error decreases to `0`, above it increases
   to infinity (`tendsto_levelErr_atTop`), so `p_T` is an unstable fixed point; `levelErr` is
   monotone in `p` (`levelErr_mono`).
3. **Eq. (14.32).** The truncated malignant count
   `Prob(malignant) ≤ M_{t+1} p^{t+1} + C(A, t+2) p^{t+2}`
   (`IsLocalStochastic.sum_mal_le_truncated`).
4. **Eqs. (14.62)–(14.63).** For the 7-qubit `CNOT` exRec bound `269745 p² / (1 - 63 p)⁸`: it is
   below `272000 p²` for `p ≤ 10⁻⁵`, its positive fixed point exceeds `3.6 × 10⁻⁶`, and a family
   whose levels reduce by this bound has threshold above `3.6 × 10⁻⁶`
   (`Steane7Threshold.threshold_gt`). That a family of 7-qubit circuits has levels reducing by
   this bound is a hypothesis; the library constructs no such family. Its concatenated 7-qubit
   towers have other constants (`1 / 206985` for CSS circuits,
   `CSSTower.SemMal.towerQ_born_toleratesRate_sem`; `1 / 38923` with the gadgets of Aliferis,
   Gottesman and Preskill, `AGP.tvDist_le`).
5. **Table 14.1.** The maximum length and the overhead of `l` levels of the 7-qubit code for
   `l = 0, …, 5`, with `p_T = 2.7 × 10⁻⁵`, `p = 0.1 p_T`, `ε = 0.01`, `B = 492`
   (`Steane7Threshold.table_14_1_maxLength`, `Steane7Threshold.table_14_1_overhead`; the corrected
   rectangle size is `490`, `Steane7Threshold.rectangle_totals`), and the
   statement that a computation of at most `T_max(l)` locations is `ε`-accurate at level `l`
   (`Steane7Threshold.statDist_le_of_le_maxLength`).

## Main definitions

* `ProtocolFamily`, `ProtocolFamily.Tolerates`, `ProtocolFamily.threshold`.
* `codeThreshold`, `overallThreshold`.
* `Steane7Threshold.cnotBound`, `Steane7Threshold.maxLength`.

## Errata

* Section 14.7.2 says that points above the threshold flow to the stable fixed point `p = 1`. For
  the bound `C p ^ (t + 1)` they flow to infinity; the probabilities themselves are capped at `1`
  (`eventually_one_le_levelErr`).
* Eq. (14.62) omits the term `8 (63 p)^N` for the event that all `N` attempts of an ancilla are
  rejected (already recorded in `FTQCLean.FT.MalignantCounts`); Section 14.7.4 inherits this.
* Section 14.7.5 and Table 14.1: the largest rectangle has `490` locations, not `B = 492`; the
  book's value inherits the miscount `282` (for `280`) of the checked magic state of eq. (14.41)
  (`Steane7Threshold.rectangle_totals`). With `B = 490` the overheads for `4` and `5` levels are
  `5.8 × 10¹⁰` and `2.8 × 10¹³` rather than `5.9 × 10¹⁰` and `2.9 × 10¹³`
  (`Steane7Threshold.table_14_1_overhead_corrected`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 14.5.1 (eq. (14.32), p. 259), Section 14.7.2 (pp. 272–273), Definition 14.10 (p. 274),
Section 14.7.4 (eqs. (14.62), (14.63), p. 275), Section 14.7.5 and Table 14.1 (p. 275).
-/

open Finset Filter Topology

universe u v w x y

/-! ### Definition 14.10: the threshold of a family, of a code, and overall -/

/-- A family of fault-tolerant protocols as Definition 14.10 sees it: for every circuit `C` it can
simulate, with outcomes in `Out C`, a tower of noisy circuits `tower C 0 = C`,
`tower C (k + 1)` a fault-tolerant simulation of `tower C k` (for a concatenated family, the
`k`-fold concatenation). -/
structure ProtocolFamily where
  /-- The circuits the family can simulate. -/
  Circ : Type x
  /-- The outcomes of a circuit. -/
  Out : Circ → Type v
  [instFintypeOut : ∀ C, Fintype (Out C)]
  /-- The locations of the level `k` simulation of a circuit. -/
  Loc : Circ → ℕ → Type u
  [instFintypeLoc : ∀ C k, Fintype (Loc C k)]
  [instDecEqLoc : ∀ C k, DecidableEq (Loc C k)]
  /-- The tower of simulations of a circuit. -/
  tower : ∀ C k, NoisyCircuit.{u, v, w} (Loc C k) (Out C)
  /-- Every simulation can run without faults. Without this, a family whose realizations are all
  empty would tolerate every rate, since no adversarial noise could act on it. -/
  nonempty_real : ∀ C k, Nonempty ((tower C k).Real ∅)

attribute [instance] ProtocolFamily.instFintypeOut ProtocolFamily.instFintypeLoc
  ProtocolFamily.instDecEqLoc

namespace ProtocolFamily

variable (F : ProtocolFamily.{u, v, w, x})

/-- **The family tolerates the physical rate `p`** (Gottesman, Definition 14.10 and Theorem 10.4):
there are constants `K` and `d` such that every circuit `C` with `T` locations and every accuracy
`ε > 0` have a level `l` of the tower of `C` with at most `K * max 1 (log (T / ε)) ^ d * T`
locations (polylogarithmic overhead) whose outcome distribution is within `ε` of the ideal one
under every adversarial local stochastic noise of rate at most `p`, whatever its hidden
variable. -/
def Tolerates (p : ℝ) : Prop :=
  ∃ K d : ℝ, ∀ (C : F.Circ) (ε : ℝ), 0 < ε → ∃ l : ℕ,
    (Fintype.card (F.Loc C l) : ℝ) ≤
      K * max 1 (Real.log (Fintype.card (F.Loc C 0) / ε)) ^ d * Fintype.card (F.Loc C 0) ∧
    ∀ (I : Type) [Fintype I] (ν : AdvNoise (F.tower C l) I), (∀ L, ν.rate L ≤ p) →
      totalVariationDistance ν.out (F.tower C 0).ideal ≤ ε

/-- **The threshold of the family** (Gottesman, Definition 14.10, p. 274): the supremum of the
rates in `[0, 1]` it tolerates, `0` if it tolerates none. -/
noncomputable def threshold : ℝ :=
  sSup {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ F.Tolerates p}

variable {F}

/-- A lower rate is tolerated with the same overhead. -/
theorem Tolerates.mono {p p' : ℝ} (h : F.Tolerates p) (hp : p' ≤ p) : F.Tolerates p' := by
  obtain ⟨K, d, h⟩ := h
  refine ⟨K, d, fun C ε hε => ?_⟩
  obtain ⟨l, hcard, hacc⟩ := h C ε hε
  exact ⟨l, hcard, fun I _ ν hν => hacc I ν fun L => (hν L).trans hp⟩

theorem bddAbove_tolerates : BddAbove {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ F.Tolerates p} :=
  ⟨1, fun _ hp => hp.1.2⟩

theorem threshold_nonneg : 0 ≤ F.threshold :=
  Real.sSup_nonneg fun _ hp => hp.1.1

theorem threshold_le_one : F.threshold ≤ 1 :=
  Real.sSup_le (fun _ hp => hp.1.2) zero_le_one

/-- **A tolerated rate is a lower bound on the threshold** (Gottesman, p. 274: "all we can ever
achieve is to find a lower bound on the threshold"). -/
theorem le_threshold {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : F.Tolerates p) : p ≤ F.threshold :=
  le_csSup bddAbove_tolerates ⟨⟨hp0, hp1⟩, h⟩

/-- **Below the threshold every rate is tolerated** (Gottesman, Definition 14.10: "if
`p < p_T`, arbitrarily long quantum computations are possible ... with only polylogarithmic
overhead"). -/
theorem tolerates_of_lt_threshold {p : ℝ} (hp0 : 0 ≤ p) (hp : p < F.threshold) :
    F.Tolerates p := by
  rcases Set.eq_empty_or_nonempty {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ F.Tolerates p} with he | hne
  · rw [threshold, he, Real.sSup_empty] at hp
    exact absurd hp0 (not_le.mpr hp)
  · obtain ⟨q, ⟨-, hq⟩, hpq⟩ := exists_lt_of_lt_csSup hne hp
    exact hq.mono hpq.le

/-- **The threshold is the largest such value** (Gottesman, Definition 14.10: "the largest value
of `p_T` for which this statement is true"): if every rate in `[0, p_T)` is tolerated and
`p_T ≤ 1`, then `p_T` is at most the threshold. -/
theorem le_threshold_of_forall {pT : ℝ} (hpT : pT ≤ 1)
    (h : ∀ p, 0 ≤ p → p < pT → F.Tolerates p) : pT ≤ F.threshold := by
  refine le_of_forall_lt_imp_le_of_dense fun p hp => ?_
  rcases lt_or_ge p 0 with hp0 | hp0
  · exact hp0.le.trans threshold_nonneg
  · exact le_threshold hp0 (hp.le.trans hpT) (h p hp0 hp)

/-- The threshold is characterized by the two properties of Definition 14.10. -/
theorem threshold_eq_of_forall {pT : ℝ} (hpT0 : 0 ≤ pT) (hpT : pT ≤ 1)
    (h : ∀ p, 0 ≤ p → p < pT → F.Tolerates p) (h' : ∀ p, pT < p → p ≤ 1 → ¬ F.Tolerates p) :
    F.threshold = pT := by
  refine le_antisymm (Real.sSup_le (fun p ⟨⟨_, hp1⟩, hp⟩ => ?_) hpT0) (le_threshold_of_forall hpT h)
  by_contra hlt
  exact h' p (not_le.mp hlt) hp1 hp

/-! #### Families from level reductions -/

/-- For `T ≥ 0`, `ε, c, b > 0`: `max 1 (log (T / (c ε)) / b) ≤ M * max 1 (log (T / ε))` with
`M = max 1 ((1 + |log c|) / b)`, a factor that does not depend on `T` or `ε`. -/
theorem max_one_log_div_le {T ε c b : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) (hc : 0 < c) (hb : 0 < b) :
    max 1 (Real.log (T / (c * ε)) / b) ≤
      max 1 ((1 + |Real.log c|) / b) * max 1 (Real.log (T / ε)) := by
  set m := max 1 (Real.log (T / ε))
  set M := max 1 ((1 + |Real.log c|) / b)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hM1 : 1 ≤ M := le_max_left _ _
  have hlog : Real.log (T / (c * ε)) ≤ m + |Real.log c| := by
    have he : T / (c * ε) = T / ε / c := by rw [div_div, mul_comm]
    rcases eq_or_lt_of_le (div_nonneg hT hε.le) with h0 | hpos
    · rw [he, ← h0, zero_div, Real.log_zero]
      positivity
    · rw [he, Real.log_div hpos.ne' hc.ne']
      have := le_max_right 1 (Real.log (T / ε))
      have := neg_abs_le (Real.log c)
      linarith
  refine max_le (one_le_mul_of_one_le_of_one_le hM1 hm1) ?_
  calc Real.log (T / (c * ε)) / b ≤ (m + |Real.log c|) / b := by gcongr
    _ ≤ m * ((1 + |Real.log c|) / b) := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hb]
        nlinarith [abs_nonneg (Real.log c)]
    _ ≤ m * M := mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    _ = M * m := mul_comm _ _

/-- **A family of level-reducing towers tolerates every rate below `1 / c`** (Gottesman,
Theorem 10.4 in the form of Definition 14.10). If, for every circuit and hidden variable, every
level reduces the rate `q ≤ p` to `c * q ^ 2`, and every level has at most `B` times the
locations of the level below, then the family tolerates every `p < 1 / c`, with overhead constants
`K = B * M ^ log₂ B`, `d = log₂ B` independent of the circuit. -/
theorem tolerates_of_levelReduces {c p : ℝ} (hc : 0 < c) (hp0 : 0 < p) (hp : p < 1 / c)
    (hred : ∀ (I : Type) [Fintype I] (C : F.Circ) k q, 0 ≤ q → q ≤ p →
      LevelReduces I (F.tower C (k + 1)) (F.tower C k) q (c * q ^ 2))
    {B : ℕ} (hB1 : 1 ≤ B)
    (hB : ∀ C k, Fintype.card (F.Loc C (k + 1)) ≤ B * Fintype.card (F.Loc C k)) :
    F.Tolerates p := by
  have hcp : 0 < c * p := mul_pos hc hp0
  have hcp1 : c * p < 1 := by
    calc c * p < c * (1 / c) := mul_lt_mul_of_pos_left hp hc
      _ = 1 := mul_one_div_cancel hc.ne'
  have hb : 0 < Real.log (1 / (c * p)) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hcp).mpr hcp1)
  set M := max 1 ((1 + |Real.log c|) / Real.log (1 / (c * p)))
  set d := Real.logb 2 B
  have hd : 0 ≤ d := Real.logb_nonneg one_lt_two (by exact_mod_cast hB1)
  refine ⟨B * M ^ d, d, fun C ε hε => ?_⟩
  set T : ℝ := (Fintype.card (F.Loc C 0) : ℝ)
  set X := max 1 (Real.log (T / (c * ε)) / Real.log (1 / (c * p)))
  have hX1 : 1 ≤ X := le_max_left _ _
  refine ⟨⌈Real.logb 2 X⌉₊, ?_, fun I _ ν hν => ?_⟩
  · have h1 := CircuitLayout.pow_natCeil_logb_two_le hB1 hX1 (card_loc_le_pow_mul (hB C) _)
    have hXM : X ≤ M * max 1 (Real.log (T / ε)) :=
      max_one_log_div_le (Nat.cast_nonneg _) hε hc hb
    have hpow : X ^ d ≤ M ^ d * max 1 (Real.log (T / ε)) ^ d := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hXM hd
    refine h1.trans ?_
    calc (B : ℝ) * X ^ d * T ≤ B * (M ^ d * max 1 (Real.log (T / ε)) ^ d) * T := by gcongr
      _ = B * M ^ d * max 1 (Real.log (T / ε)) ^ d * T := by ring
  · refine totalVariationDistance_out_ideal_le_of_log_div_log_le (F.tower C) hc hp0 hp
      (fun k q hq hq' => hred I C k q hq hq') hε ?_ ν hν
    calc Real.log (T / (c * ε)) / Real.log (1 / (c * p)) ≤ X := le_max_right _ _
      _ = (2 : ℝ) ^ Real.logb 2 X :=
          (Real.rpow_logb two_pos (by norm_num) (lt_of_lt_of_le one_pos hX1)).symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 X⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ = 2 ^ ⌈Real.logb 2 X⌉₊ := Real.rpow_natCast 2 _

/-- **A lower bound on the threshold of a family from its level reductions**: if every level of
every tower reduces `q ↦ c q²` below `1 / c` and grows by a bounded factor, the threshold of the
family is at least `min 1 (1 / c)` (Gottesman, Theorem 10.4 and Definition 14.10). -/
theorem min_one_inv_le_threshold {c : ℝ} (hc : 0 < c)
    (hred : ∀ (I : Type) [Fintype I] (C : F.Circ) k q, 0 ≤ q → q < 1 / c →
      LevelReduces I (F.tower C (k + 1)) (F.tower C k) q (c * q ^ 2))
    {B : ℕ} (hB1 : 1 ≤ B)
    (hB : ∀ C k, Fintype.card (F.Loc C (k + 1)) ≤ B * Fintype.card (F.Loc C k)) :
    min 1 (1 / c) ≤ F.threshold := by
  refine le_threshold_of_forall (min_le_left _ _) fun p hp0 hp => ?_
  have hp' : 0 < (p + min 1 (1 / c)) / 2 := by linarith
  have hpc : (p + min 1 (1 / c)) / 2 < 1 / c := by linarith [min_le_right 1 (1 / c)]
  exact (tolerates_of_levelReduces hc hp' hpc
    (fun I _ C k q hq hq' => hred I C k q hq (hq'.trans_lt hpc)) hB1 hB).mono (by linarith)

end ProtocolFamily
/-! #### The threshold of a code and the threshold of fault-tolerant quantum computation -/

/-- **The threshold of a code** (Gottesman, Definition 14.10): the supremum of the thresholds of
the families of protocols `F π` using the code, indexed by `π : Prot`. What makes a family a
protocol for the code (its concatenation from a fault-tolerant protocol for the code) is not
part of this definition: the index type `Prot` is supplied by the user. -/
noncomputable def codeThreshold {Prot : Type y} (F : Prot → ProtocolFamily.{u, v, w, x}) : ℝ :=
  ⨆ π, (F π).threshold

/-- **The threshold of fault-tolerant quantum computation** (Gottesman, Definition 14.10): the
supremum over the codes `Q` of the thresholds of `Q`, where `F Q π` are the families of protocols
using `Q`. -/
noncomputable def overallThreshold {Q : Type y} {Prot : Q → Type y}
    (F : ∀ q, Prot q → ProtocolFamily.{u, v, w, x}) : ℝ :=
  ⨆ q, codeThreshold (F q)

section CodeThreshold

variable {Prot : Type y} (F : Prot → ProtocolFamily.{u, v, w, x})

theorem bddAbove_range_threshold : BddAbove (Set.range fun π => (F π).threshold) :=
  ⟨1, by rintro _ ⟨π, rfl⟩; exact (F π).threshold_le_one⟩

theorem codeThreshold_nonneg : 0 ≤ codeThreshold F :=
  Real.iSup_nonneg fun π => (F π).threshold_nonneg

theorem codeThreshold_le_one : codeThreshold F ≤ 1 :=
  Real.iSup_le (fun π => (F π).threshold_le_one) zero_le_one

theorem threshold_le_codeThreshold (π : Prot) : (F π).threshold ≤ codeThreshold F :=
  le_ciSup (bddAbove_range_threshold F) π

variable {F}

/-- **Lower bounds on the threshold of a code** (Gottesman, p. 274: "when we perform a calculation
for a specific code with a specific fault-tolerant protocol, that only sets a lower bound on the
threshold for that code"). -/
theorem le_codeThreshold {π : Prot} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : (F π).Tolerates p) :
    p ≤ codeThreshold F :=
  ((F π).le_threshold hp0 hp1 h).trans (threshold_le_codeThreshold F π)

/-- Below the threshold of a code, some protocol using the code tolerates the rate. -/
theorem exists_tolerates_of_lt_codeThreshold {p : ℝ} (hp0 : 0 ≤ p) (hp : p < codeThreshold F) :
    ∃ π, (F π).Tolerates p := by
  have hne : Nonempty Prot := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [codeThreshold, Real.iSup_of_isEmpty] at hp
    exact absurd hp0 (not_le.mpr hp)
  obtain ⟨π, hπ⟩ := exists_lt_of_lt_ciSup hp
  exact ⟨π, (F π).tolerates_of_lt_threshold hp0 hπ⟩

end CodeThreshold

section OverallThreshold

variable {Q : Type y} {Prot : Q → Type y} (F : ∀ q, Prot q → ProtocolFamily.{u, v, w, x})

theorem overallThreshold_nonneg : 0 ≤ overallThreshold F :=
  Real.iSup_nonneg fun q => codeThreshold_nonneg (F q)

theorem overallThreshold_le_one : overallThreshold F ≤ 1 :=
  Real.iSup_le (fun q => codeThreshold_le_one (F q)) zero_le_one

theorem codeThreshold_le_overallThreshold (q : Q) : codeThreshold (F q) ≤ overallThreshold F :=
  le_ciSup (f := fun q => codeThreshold (F q))
    ⟨1, by rintro _ ⟨q, rfl⟩; exact codeThreshold_le_one (F q)⟩ q

variable {F}

/-- **Lower bounds on the threshold of fault-tolerant quantum computation** (Gottesman, p. 274:
"by considering specific protocols or specific codes and finding a value `p_T` such that the
threshold condition holds, all we can ever achieve is to find a lower bound on the threshold"). -/
theorem le_overallThreshold {q : Q} {π : Prot q} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : (F q π).Tolerates p) : p ≤ overallThreshold F :=
  (le_codeThreshold hp0 hp1 h).trans (codeThreshold_le_overallThreshold F q)

/-- Below the threshold of fault-tolerant quantum computation, some protocol using some code
tolerates the rate. -/
theorem exists_tolerates_of_lt_overallThreshold {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < overallThreshold F) : ∃ q π, (F q π).Tolerates p := by
  have hne : Nonempty Q := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [overallThreshold, Real.iSup_of_isEmpty] at hp
    exact absurd hp0 (not_le.mpr hp)
  obtain ⟨q, hq⟩ := exists_lt_of_lt_ciSup hp
  obtain ⟨π, hπ⟩ := exists_tolerates_of_lt_codeThreshold hp0 hq
  exact ⟨q, π, hπ⟩

end OverallThreshold

/-! ### Section 14.7.2: the flow picture -/

namespace ConcatThreshold

variable {C : ℝ} {t : ℕ}

/-- The level error is the closed form `p_T * (p / p_T) ^ ((t + 1) ^ L)` with
`p_T = C ^ (-1 / t)` (Gottesman, eq. (14.57) for every `t`). -/
theorem levelErr_eq_thresholdRate (hC : 0 < C) (ht : t ≠ 0) (p : ℝ) (L : ℕ) :
    levelErr C (t + 1) p L =
      thresholdRate C t * (p / thresholdRate C t) ^ ((t + 1) ^ L) := by
  rw [levelErr_eq_iterate, iterate_mul_pow, mul_pow_sum_eq_thresholdRate hC ht]

/-- **The fixed points of the flow** (Gottesman, Section 14.7.2): on `[0, ∞)` the map
`p ↦ C p ^ (t + 1)` fixes exactly `0` and the threshold `p_T = C ^ (-1 / t)`. -/
theorem levelErr_succ_eq_self_iff (hC : 0 < C) (ht : t ≠ 0) {p : ℝ} (hp : 0 ≤ p) :
    C * p ^ (t + 1) = p ↔ p = 0 ∨ p = thresholdRate C t := by
  have hT := thresholdRate_pos (t := t) hC
  constructor
  · intro h
    rcases eq_or_lt_of_le hp with h0 | hpos
    · exact Or.inl h0.symm
    · right
      have h1 : C * p ^ t = 1 := by
        have : p * (C * p ^ t) = p * 1 := by
          calc p * (C * p ^ t) = C * p ^ (t + 1) := by ring
            _ = p * 1 := by rw [h, mul_one]
        exact mul_left_cancel₀ hpos.ne' this
      have h2 : p ^ t = thresholdRate C t ^ t := by
        rw [thresholdRate_pow hC ht]
        field_simp
        linarith
      exact (pow_left_inj₀ hp hT.le ht).mp h2
  · rintro (rfl | rfl)
    · rw [zero_pow (Nat.succ_ne_zero t), mul_zero]
    · rw [pow_succ, thresholdRate_pow hC ht, ← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]

/-- The threshold is a fixed point of the flow at every level. -/
theorem levelErr_thresholdRate (hC : 0 < C) (ht : t ≠ 0) (L : ℕ) :
    levelErr C (t + 1) (thresholdRate C t) L = thresholdRate C t := by
  rw [levelErr_eq_thresholdRate hC ht, div_self (thresholdRate_pos hC).ne', one_pow, mul_one]

/-- **`levelErr` is monotone in the physical rate.** -/
theorem levelErr_mono {r : ℕ} (hC : 0 ≤ C) {p p' : ℝ} (hp : 0 ≤ p) (hpp' : p ≤ p') (L : ℕ) :
    levelErr C r p L ≤ levelErr C r p' L := by
  induction L with
  | zero => exact hpp'
  | succ L ih =>
    simp only [levelErr_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (levelErr_nonneg hC hp r L) ih r) hC

/-- **Below the threshold the flow decreases** (Gottesman, Section 14.7.2): for
`0 ≤ p ≤ p_T` the level error is antitone in the number of levels. -/
theorem antitone_levelErr (hC : 0 < C) (ht : t ≠ 0) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ thresholdRate C t) : Antitone (levelErr C (t + 1) p) := by
  have hT := thresholdRate_pos (t := t) hC
  intro L L' hLL'
  rw [levelErr_eq_thresholdRate hC ht, levelErr_eq_thresholdRate hC ht]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (div_nonneg hp0 hT.le)
    ((div_le_one hT).mpr hp) (Nat.pow_le_pow_right t.succ_pos hLL')) hT.le

/-- **Above the threshold the flow increases.** -/
theorem monotone_levelErr (hC : 0 < C) (ht : t ≠ 0) {p : ℝ} (hp : thresholdRate C t ≤ p) :
    Monotone (levelErr C (t + 1) p) := by
  have hT := thresholdRate_pos (t := t) hC
  intro L L' hLL'
  rw [levelErr_eq_thresholdRate hC ht, levelErr_eq_thresholdRate hC ht]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_div hT).mpr hp)
    (Nat.pow_le_pow_right t.succ_pos hLL')) hT.le

/-- **Below the threshold the flow goes to the stable fixed point `0`** (Gottesman,
Section 14.7.2). -/
theorem tendsto_levelErr_zero (hC : 0 < C) (ht : t ≠ 0) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thresholdRate C t) : Tendsto (levelErr C (t + 1) p) atTop (𝓝 0) := by
  refine tendsto_zero_levelErr_gen hC (by omega) hp0 ?_
  simpa using (lt_thresholdRate_iff hC ht hp0).mp hp

/-- **Above the threshold the flow diverges** (Gottesman, Section 14.7.2: "when `p > p_T` ...
the logical error rate actually increases as a double exponential as we add levels of
concatenation"): the bound `levelErr` tends to infinity. -/
theorem tendsto_levelErr_atTop (hC : 0 < C) (ht : t ≠ 0) {p : ℝ}
    (hp : thresholdRate C t < p) : Tendsto (levelErr C (t + 1) p) atTop atTop := by
  have hT := thresholdRate_pos (t := t) hC
  have h1 : 1 < p / thresholdRate C t := (one_lt_div hT).mpr hp
  have hexp : Tendsto (fun L : ℕ => (t + 1) ^ L) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by omega)
  have h2 := (tendsto_pow_atTop_atTop_of_one_lt h1).comp hexp
  have h3 := h2.const_mul_atTop hT
  refine h3.congr fun L => ?_
  simp only [Function.comp_apply]
  rw [levelErr_eq_thresholdRate hC ht]

/-- **Above the threshold the bound on the logical error rate eventually exceeds `1`**: the
probabilities, capped at `1`, flow to the fixed point `1` (Gottesman, Section 14.7.2). -/
theorem eventually_one_le_levelErr (hC : 0 < C) (ht : t ≠ 0) {p : ℝ}
    (hp : thresholdRate C t < p) : ∀ᶠ L in atTop, 1 ≤ levelErr C (t + 1) p L :=
  (tendsto_levelErr_atTop hC ht hp).eventually_ge_atTop 1

/-- **The threshold is an unstable fixed point** (Gottesman, Section 14.7.2: "the threshold is an
unstable fixed point for this flow diagram"): every nonnegative rate other than `p_T`, however
close, flows away from `p_T`, to `0` below and to infinity above. -/
theorem threshold_unstable (hC : 0 < C) (ht : t ≠ 0) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≠ thresholdRate C t) :
    ∀ δ > 0, ∀ᶠ L in atTop, δ ≤ |levelErr C (t + 1) p L - thresholdRate C t| ∨
      levelErr C (t + 1) p L ≤ δ := by
  intro δ hδ
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · filter_upwards [(tendsto_levelErr_zero hC ht hp0 hlt).eventually (ge_mem_nhds hδ)]
      with L hL using Or.inr hL
  · filter_upwards [(tendsto_levelErr_atTop hC ht hgt).eventually_ge_atTop
      (thresholdRate C t + δ)] with L hL
    left
    rw [abs_of_nonneg (by linarith)]
    linarith

end ConcatThreshold

/-! ### Eq. (14.32): the truncated malignant count -/

section Truncated

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc] {w : Finset Loc → ℝ} {p : Loc → ℝ}

/-- **Eq. (14.32)** (Gottesman, Section 14.5.1, p. 259). Let `E` be the locations of an exRec,
at most `A` of them, and `Mal` the fault paths on which it is malignant: malignancy depends only on
the faults in `E`, and needs more than `t` of them. Let `M_{t+1}` be the number of malignant sets
of `t + 1` locations of `E` (all of them minimal). Under local stochastic noise with rates at most
`q`, `Prob(malignant) ≤ M_{t+1} q^{t+1} + C(A, t+2) q^{t+2}`: the malignant sets of `t + 1`
locations are counted exactly, and every set of `t + 2` locations is counted as malignant. -/
theorem IsLocalStochastic.sum_mal_le_truncated (hw : IsLocalStochastic w p) (E : Finset Loc)
    (t : ℕ) (Mal : Finset Loc → Prop) [DecidablePred Mal]
    (hsmall : ∀ Φ, Mal Φ → t + 1 ≤ #(Φ ∩ E)) (hloc : ∀ Φ, Mal Φ → Mal (Φ ∩ E)) {A : ℕ}
    (hA : #E ≤ A) {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ l, p l ≤ q) :
    ∑ Φ with Mal Φ, w Φ ≤
      #{S ∈ E.powersetCard (t + 1) | Mal S} * q ^ (t + 1) + A.choose (t + 2) * q ^ (t + 2) := by
  set M := {S ∈ E.powersetCard (t + 1) | Mal S}
  have hdisj : Disjoint M (E.powersetCard (t + 2)) := by
    refine disjoint_left.mpr fun S hS hS' => ?_
    have h1 := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    have h2 := (mem_powersetCard.mp hS').2
    omega
  have hunion := hw.sum_le_sum_of_exists_subset Mal (M ∪ E.powersetCard (t + 2)) fun Φ hΦ => by
    rcases eq_or_lt_of_le (hsmall Φ hΦ) with h | h
    · exact ⟨Φ ∩ E, mem_union_left _ (mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨inter_subset_right, h.symm⟩, hloc Φ hΦ⟩), inter_subset_left⟩
    · obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (show t + 2 ≤ #(Φ ∩ E) by omega)
      exact ⟨S, mem_union_right _ (mem_powersetCard.mpr ⟨hS.trans inter_subset_right, hcard⟩),
        hS.trans inter_subset_left⟩
  rw [sum_union hdisj] at hunion
  refine hunion.trans (add_le_add ?_ ?_)
  · calc ∑ S ∈ M, ∏ l ∈ S, p l ≤ ∑ _S ∈ M, q ^ (t + 1) := sum_le_sum fun S hS => by
          rw [← (mem_powersetCard.mp (mem_filter.mp hS).1).2, ← prod_const]
          exact prod_le_prod₀ (fun l _ => hw.rate_nonneg l) fun l _ => hq l
      _ = #M * q ^ (t + 1) := by rw [sum_const, nsmul_eq_mul]
  · refine (PostSelect.sum_powersetCard_prod_le hw.rate_nonneg hq (t + 2)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose _ hA)
      (pow_nonneg hq0 _)

end Truncated

/-! ### Sections 14.7.4 and 14.7.5: the 7-qubit code -/

/-- Level reduction is monotone in the reduced rate. -/
theorem LevelReduces.mono_right {Loc₁ Loc₀ Out : Type*} [Fintype Out] [DecidableEq Loc₁]
    [DecidableEq Loc₀] {I : Type*} [Fintype I] {N₁ : NoisyCircuit Loc₁ Out}
    {N₀ : NoisyCircuit Loc₀ Out} {q q' q'' : ℝ} (h : LevelReduces I N₁ N₀ q q') (hq : q' ≤ q'') :
    LevelReduces I N₁ N₀ q q'' := fun ν hν => by
  obtain ⟨ν', hout, hrate⟩ := h ν hν
  exact ⟨ν', hout, fun L => (hrate L).trans hq⟩

namespace Steane7Threshold

/-- **The bound of eq. (14.62)** on the probability that the 7-qubit `CNOT` exRec, the largest
exRec of the protocol of Section 14.5.3, is bad: `269745 p² / (1 - 63 p)⁸`
(`Steane7Counts.cnot_exRec_bad_le`, without the term `8 (63 p)^N`). -/
noncomputable def cnotBound (p : ℝ) : ℝ :=
  269745 * p ^ 2 / (1 - 63 * p) ^ 8

/-- Bernoulli's inequality for the denominator: `(1 - 63 p)⁸ ≥ 1 - 504 p`. -/
theorem one_sub_le_pow {p : ℝ} (hp : p ≤ 1 / 63) : 1 - 504 * p ≤ (1 - 63 * p) ^ 8 := by
  have h := one_add_mul_le_pow (a := -(63 * p)) (by linarith) 8
  push_cast at h
  linarith

/-- **Eq. (14.63)**: for `0 < p ≤ 10⁻⁵`, `269745 p² / (1 - 63 p)⁸ < 272000 p²`. -/
theorem cnotBound_lt {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 100000) :
    cnotBound p < 272000 * p ^ 2 := by
  have hb := one_sub_le_pow (p := p) (by linarith)
  have hpos : 0 < (1 - 63 * p) ^ 8 := by linarith
  rw [cnotBound, div_lt_iff₀ hpos]
  have hp2 : 0 < p ^ 2 := by positivity
  nlinarith

theorem cnotBound_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 100000) :
    cnotBound p ≤ 272000 * p ^ 2 := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · simp [cnotBound]
  · exact (cnotBound_lt hp0' hp).le

/-- **The fixed point of eq. (14.63)** (Gottesman, p. 275: "we know the fixed point occurs for
`p < 1 / C < 10⁻⁵` ... so `p_T > 3.6 × 10⁻⁶`"): a positive fixed point of the 7-qubit `CNOT`
exRec bound in the range `p < 1 / 63` where it is meaningful exceeds `3.6 × 10⁻⁶`. -/
theorem lt_of_cnotBound_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 63) (h : cnotBound p = p) :
    36 / 10000000 < p := by
  have hpos : 0 < (1 - 63 * p) ^ 8 := pow_pos (by linarith) 8
  have hle : (1 - 63 * p) ^ 8 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h1 : 269745 * p = (1 - 63 * p) ^ 8 := by
    rw [cnotBound, div_eq_iff hpos.ne'] at h
    have : p * (269745 * p) = p * (1 - 63 * p) ^ 8 := by rw [← h]; ring
    exact mul_left_cancel₀ hp0.ne' this
  have hsmall : p ≤ 1 / 100000 := by linarith
  have h2 := cnotBound_lt hp0 hsmall
  rw [h] at h2
  nlinarith

/-- Below `3.6 × 10⁻⁶` the bound contracts: `269745 p² / (1 - 63 p)⁸ < p`. -/
theorem cnotBound_lt_self {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 36 / 10000000) : cnotBound p < p := by
  have h := cnotBound_lt hp0 (by linarith)
  nlinarith

/-- **The arithmetic of the 7-qubit tower below `3.6 × 10⁻⁶`** (Gottesman, Section 14.7.4): *if*
each level of a tower reduces the rate `q ≤ p` to the bound `269745 q² / (1 - 63 q)⁸` of the
largest exRec, then the tower tolerates every `p ≤ 3.6 × 10⁻⁶`. The level reduction `hred` is a
hypothesis, which the library does not prove for a tower of circuits with this constant. -/
theorem toleratesRate {Out : Type*} [Fintype Out] {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)]
    [Finite (Loc 0)] {I : Type*} [Fintype I] (N : ∀ k, NoisyCircuit (Loc k) Out) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 36 / 10000000)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (cnotBound q)) :
    ToleratesRate I N p :=
  toleratesRate_of_levelReduces N (c := 272000) (t := 1) (by norm_num) hp0 (by
    rw [pow_one]; linarith) fun k q hq hq' =>
      (hred k q hq hq').mono_right (cnotBound_le hq (by linarith))

/-- **`p_T > 3.6 × 10⁻⁶` for the 7-qubit code, from the level reduction** (Gottesman,
eqs. (14.62), (14.63), p. 275): *if* each level of a family of protocols reduces the rate by the
bound of the largest exRec and multiplies the number of locations by a bounded factor, then the
family has threshold (Definition 14.10) above `3.6 × 10⁻⁶`. The level reduction `hred` is a
hypothesis: the library constructs no family of 7-qubit circuits that satisfies it, so this is not
a proof that the 7-qubit code has this threshold. -/
theorem threshold_gt (F : ProtocolFamily.{u, v, w, x})
    (hred : ∀ (I : Type) [Fintype I] (C : F.Circ) k q, 0 ≤ q → q < 1 / 272000 →
      LevelReduces I (F.tower C (k + 1)) (F.tower C k) q (cnotBound q))
    {B : ℕ} (hB1 : 1 ≤ B)
    (hB : ∀ C k, Fintype.card (F.Loc C (k + 1)) ≤ B * Fintype.card (F.Loc C k)) :
    36 / 10000000 < F.threshold := by
  have h := F.min_one_inv_le_threshold (c := 272000) (by norm_num)
    (fun I _ C k q hq hq' => (hred I C k q hq hq').mono_right
      (cnotBound_le hq (by linarith))) hB1 hB
  have hmin : min 1 (1 / (272000 : ℝ)) = 1 / 272000 := min_eq_right (by norm_num)
  rw [hmin] at h
  linarith

/-! #### Table 14.1 -/

/-- **The maximum length of Table 14.1**: with `p_T = 2.7 × 10⁻⁵`, `p = 0.1 p_T` and `ε = 0.01`,
the largest number of locations `T` with `T p_T (p / p_T) ^ (2 ^ l) ≤ ε`, that is
`ε / (p_T (p / p_T) ^ (2 ^ l))` (Gottesman, Section 14.7.5, p. 275). -/
noncomputable def maxLength (l : ℕ) : ℝ :=
  (1 / 100) / (27 / 1000000 * (1 / 10) ^ (2 ^ l))

theorem maxLength_eq (l : ℕ) : maxLength l = 10000 / 27 * 10 ^ (2 ^ l) := by
  rw [maxLength, one_div_pow]
  field_simp
  ring

/-- `T_max(l) ≈ 3.7 × 10 ^ (2 ^ l + 2)`: the column "Max. Length" of Table 14.1 for every `l`. -/
theorem maxLength_bounds (l : ℕ) :
    37 / 10 * 10 ^ (2 ^ l + 2) ≤ maxLength l ∧ maxLength l < 371 / 100 * 10 ^ (2 ^ l + 2) := by
  rw [maxLength_eq, pow_add]
  have h : (0 : ℝ) < 10 ^ (2 ^ l) := by positivity
  constructor <;> nlinarith

/-- **Table 14.1, maximum length** (Gottesman, p. 275): `3.7 × 10³`, `3.7 × 10⁴`, `3.7 × 10⁶`,
`3.7 × 10¹⁰`, `3.7 × 10¹⁸`, `3.7 × 10³⁴` for `0, …, 5` levels (to two significant digits). -/
theorem table_14_1_maxLength :
    (37 / 10 * 10 ^ 3 ≤ maxLength 0 ∧ maxLength 0 < 371 / 100 * 10 ^ 3) ∧
    (37 / 10 * 10 ^ 4 ≤ maxLength 1 ∧ maxLength 1 < 371 / 100 * 10 ^ 4) ∧
    (37 / 10 * 10 ^ 6 ≤ maxLength 2 ∧ maxLength 2 < 371 / 100 * 10 ^ 6) ∧
    (37 / 10 * 10 ^ 10 ≤ maxLength 3 ∧ maxLength 3 < 371 / 100 * 10 ^ 10) ∧
    (37 / 10 * 10 ^ 18 ≤ maxLength 4 ∧ maxLength 4 < 371 / 100 * 10 ^ 18) ∧
    (37 / 10 * 10 ^ 34 ≤ maxLength 5 ∧ maxLength 5 < 371 / 100 * 10 ^ 34) :=
  ⟨maxLength_bounds 0, maxLength_bounds 1, maxLength_bounds 2, maxLength_bounds 3,
    maxLength_bounds 4, maxLength_bounds 5⟩

/-- **Table 14.1, overhead** (Gottesman, p. 275): `B ^ l` locations per logical location with the
rectangle size `B = 492`: `1`, `492`, `242064`, `1.2 × 10⁸`, `5.9 × 10¹⁰`, `2.9 × 10¹³`. -/
theorem table_14_1_overhead :
    492 ^ 0 = 1 ∧ 492 ^ 1 = 492 ∧ 492 ^ 2 = 242064 ∧ 492 ^ 3 = 119095488 ∧
      492 ^ 4 = 58594980096 ∧ 492 ^ 5 = 28828730207232 := by
  norm_num

/-- **The rectangle size `B` of Section 14.7.5, corrected.** The largest rectangle is the `π/8`
rectangle: the checked magic state with its EC step, the injection, and the trailing EC step,
`280 + 28 + 182 = 490` locations. The book's `B = 492` uses the miscount `282` of the checked
magic state (`Steane7Counts.magicPrepCheck_total`). The other rectangles are smaller: the `CNOT`
rectangle has `7 + 2 · 182 = 371`, the preparation rectangle `245` and a one-qubit gate rectangle
`189` locations (Gottesman, Section 14.7.5, p. 275). -/
theorem rectangle_totals :
    Steane7Counts.total Steane7Counts.magicPrepCheck + Steane7Counts.total Steane7Counts.injection +
        Steane7Counts.total Steane7Counts.ecGadget = 490 ∧
      282 + Steane7Counts.total Steane7Counts.injection +
        Steane7Counts.total Steane7Counts.ecGadget = 492 ∧
      Steane7Counts.total (Steane7Counts.transv 4) +
        2 * Steane7Counts.total Steane7Counts.ecGadget = 371 ∧
      Steane7Counts.total Steane7Counts.prepExRec = 245 ∧
      Steane7Counts.total (Steane7Counts.transv 0) +
        Steane7Counts.total Steane7Counts.ecGadget = 189 := by
  decide

/-- **Table 14.1, overhead with the corrected `B = 490`**: `1`, `490`, `240100`, `1.2 × 10⁸`,
`5.8 × 10¹⁰`, `2.8 × 10¹³` (the book's last two entries, `5.9 × 10¹⁰` and `2.9 × 10¹³`, come from
`B = 492`). -/
theorem table_14_1_overhead_corrected :
    490 ^ 0 = 1 ∧ 490 ^ 1 = 490 ∧ 490 ^ 2 = 240100 ∧ 490 ^ 3 = 117649000 ∧
      490 ^ 4 = 57648010000 ∧ 490 ^ 5 = 28247524900000 := by
  norm_num

/-- **The meaning of Table 14.1** (Gottesman, Section 14.7.5). Let every level of a tower reduce
the rate `q ≤ p = 0.1 p_T` to `q² / p_T` with `p_T = 2.7 × 10⁻⁵` and multiply the number of
locations by at most `492`. If the original circuit has at most `T_max(l)` locations, the level
`l` is within `ε = 0.01` of the ideal outcome distribution under every noise of rate `p`, and has
at most `492 ^ l` times as many locations. -/
theorem statDist_le_of_le_maxLength {Out : Type*} [Fintype Out] {Loc : ℕ → Type*}
    [∀ k, Fintype (Loc k)] [∀ k, DecidableEq (Loc k)] {I : Type*} [Fintype I]
    (N : ∀ k, NoisyCircuit (Loc k) Out)
    (hred : ∀ k q, 0 ≤ q → q ≤ 27 / 10000000 →
      LevelReduces I (N (k + 1)) (N k) q (1000000 / 27 * q ^ 2))
    (hB : ∀ k, Fintype.card (Loc (k + 1)) ≤ 492 * Fintype.card (Loc k)) (l : ℕ)
    (hT : (Fintype.card (Loc 0) : ℝ) ≤ maxLength l) :
    (∀ ν : AdvNoise (N l) I, (∀ L, ν.rate L ≤ 27 / 10000000) →
      totalVariationDistance ν.out (N 0).ideal ≤ 1 / 100) ∧
      Fintype.card (Loc l) ≤ 492 ^ l * Fintype.card (Loc 0) := by
  refine ⟨fun ν hν => ?_, card_loc_le_pow_mul hB l⟩
  have h := totalVariationDistance_out_ideal_le_of_levelReduces_sq N (c := 1000000 / 27)
    (p := 27 / 10000000) (by norm_num) (by norm_num) (by norm_num) hred l ν hν
  refine h.trans ?_
  have hc : (1000000 / 27 : ℝ) * (27 / 10000000) = 1 / 10 := by norm_num
  rw [hc]
  have hpos : (0 : ℝ) < (1 / 10) ^ (2 ^ l) := by positivity
  have hT' : (Fintype.card (Loc 0) : ℝ) * (27 / 1000000 * (1 / 10) ^ (2 ^ l)) ≤ 1 / 100 := by
    rw [maxLength, le_div_iff₀ (by positivity)] at hT
    exact hT
  calc (Fintype.card (Loc 0) : ℝ) * ((1 / 10) ^ (2 ^ l) / (1000000 / 27))
      = (Fintype.card (Loc 0) : ℝ) * (27 / 1000000 * (1 / 10) ^ (2 ^ l)) := by ring
    _ ≤ 1 / 100 := hT'

end Steane7Threshold
