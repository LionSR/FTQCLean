/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent.UnitaryExactThreshold
import FTQCLean.FT.Hamiltonian.Coherent.General157Mixed
import FTQCLean.FT.Hamiltonian.Model.LevelReduction
import FTQCLean.FT.Hamiltonian.Coherent.Coherent157Magic
import FTQCLean.FT.Hamiltonian.MagicTower.MagicRates
import FTQCLean.FT.Hamiltonian.Universal.UnivRates
import FTQCLean.FT.Hamiltonian.MagicTower.MalBound
import FTQCLean.FT.Hamiltonian.MagicTower.WordLevel
import FTQCLean.FT.Hamiltonian.MagicTower.RwFactor
import FTQCLean.FT.Hamiltonian.Model.NoiseModelLevelReduction

/-!
# Exact-coefficient thresholds for scheduled Clifford and universal Hamiltonian towers

This module lifts the scheduled waiting-step towers of `FTQCLean.FT.Hamiltonian` from the
coarse constant `cohS = 10484640` (and existential universal rates `∃ a b`) to the exact-coefficient
refined-pair overlapping bound `QCoh.cohRefined < 300000` (`B = 295425`, `A = 810` from
`FTQCLean.FT.Hamiltonian.Coherent.UnitaryExactThreshold`), together with two sharper arithmetic
estimates:

1. **Tight Bernoulli bound** (`QHam.one_add_pow_sub_one_le_succ`): for `0 ≤ p` and
   `N (N + 1) p ≤ 1`, `(1 + p) ^ N - 1 ≤ (N + 1) p` (in place of `2 N p`, saving a factor of `4`
   in the squared attribution constant and on `(1 + c) ^ 64817` in the magic-state register rate).
2. **Scheduled Clifford Hamiltonian tower** (`QHam.towerW` / `QHam.towerH`):
   `cohWExact = 1801 ^ 2 * cohRefined < 973080300000 < 10 ^ 12`, beating
   `cohW = 135880934400000` by **`139.6×`**, and lifting Lemma 15.7 (one-level and iterated, pure
   and mixed bath, integrable Dyson series and arbitrary unitary bath dynamics) and Theorem 15.5
   (with polylogarithmic overhead) to every rate `p < 1 / cohWExact` (in particular every
   `p ≤ 1 / 10 ^ 12`).
3. **Scheduled universal injected-magic-state tower** (`QHam.jlevelW` / `QHam.wlev`):
   * `QHam.isLocallyBounded_jbad_refined`: replaces `cohS = 10484640` with `cohRefined < 300000`
     (`34.95×`) in `MagicRates` via `DagExRec.Wiring.hasRep_subset_badCrit_of_witness` and
     `STower.card_refinedPairs_le`.
   * `QHam.rateAExact = 3602 ^ 2 * cohRefined < 3892321200000` (`139.7×` below `QHam.rateA`) and
     `QHam.bStepExact = 64820` (`4.00×` below `259274`).
   * `QHam.isLocallyBounded_jpushW_exact`: eliminates the `16 *` concatenation factor in
     `exists_rates_jpushW` (noting `4 ≤ rateAExact` at level `0` and using a `3 bStepExact`
     register-rate envelope), achieving explicit constants `a = rateAExact` and `b = 388920`
     under `rateAExact * c ≤ 1 / 2`.
   * **Explicit closed-form universal threshold**
     `QHam.qUnivExact = 1 / (2 * rateAExact) > 1 / (8 * 10 ^ 12)` (`> 1.25 × 10⁻¹³`): by noting
     that `6720 * bExact ≈ 2.61 × 10⁹ ≪ 2 * rateAExact < 7.79 × 10¹²`, the spurious product
     `1 / (6720 * a * b)` of `MalBound.rates_of_lt` is avoided, giving an explicit threshold over
     **`7.78 × 10¹²×`** above the implicit `1 / (6720 * a * b)` of `UnivRates` + `MalBound`
     (and **`2235×`** above `1 / (2 * (16 * rateA))`).

## Main definitions

* `QHam.cohWExact`, `QHam.levelRateWRefined`: exact-coefficient Clifford waiting-tower constant
  (`< 10 ^ 12`) and one-level rate.
* `QHam.rateAExact`, `QHam.bStepExact`, `QHam.bExact`, `QHam.qUnivExact`: explicit universal
  injected-magic-state constants and threshold (`> 1 / (8 * 10 ^ 12)`).

## Main statements

* `QHam.isLocallyBounded_levelW_refined`, `QHam.isLocallyBounded_pushW_refined`,
  `QHam.IsFaultFamily.level_refined`, `QHam.IsFaultFamily.tower_refined`,
  `QHam.exists_uniformTowerReduction_refined`, `QHam.exists_uniformTowerReduction_mixed_refined`,
  `QHam.exists_level_statDist_of_isFaultFamily_refined`,
  `QHam.exists_level_polylog_statDist_of_isFaultFamily_refined`,
  `QHam.exists_level_statDist_clifford_of_isFaultFamily_refined` (and mixed-bath versions).
* `QHam.isLocallyBounded_jbad_refined`, `QHam.isLocallyBounded_jbadW_exact`,
  `QHam.isLocallyBounded_levelJW_exact`, `QHam.isLocallyBounded_jpushW_exact`,
  `QHam.norm_sum_not_goodW_le_exact`, `QHam.statDist_of_isFFFaultFamily_exact`.
* `QHam.exists_uniformTowerReduction_univ_exact`,
  `QHam.exists_uniformTowerReduction_univ_ham_exact`,
  `QHam.exists_uniformTowerReduction_univ_ham_mixed_exact`.
* `QHam.exists_level_statDist_word_of_isFFFaultFamily_exact`,
  `QHam.exists_level_statDist_gateSet_of_isFFFaultFamily_exact` (and mixed-bath versions).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Definition 15.2, Theorem 15.5, Lemmas 15.6–15.7, eqs. (15.59)–(15.104));
Sections 13.2, 13.4–13.5, 15.1.1; P. Aliferis, D. Gottesman, J. Preskill,
arXiv:quant-ph/0504218v3, Section 11.5 (Lemma 10).
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn QRead CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded HilbertMB.MemTower
  AmplitudeRep

universe u

/-! ### Elementary tight Bernoulli bound and bounds on `cohRefined` -/

/-- **Tight Bernoulli upper bound**: `(1 + p) ^ N - 1 ≤ (N + 1) * p` whenever `0 ≤ p` and
`N (N + 1) p ≤ 1`. Uses `(1 + p) ^ N * (1 - p) ^ N ≤ 1` and `1 - N p ≤ (1 - p) ^ N`, avoiding any
exponential or high-degree tactic expansion. -/
theorem one_add_pow_sub_one_le_succ (N : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hNp : (N : ℝ) * ((N : ℝ) + 1) * p ≤ 1) :
    (1 + p) ^ N - 1 ≤ ((N : ℝ) + 1) * p := by
  cases N with
  | zero =>
    simp only [pow_zero, sub_self, Nat.cast_zero, zero_add, one_mul]
    exact hp
  | succ m =>
    set k : ℕ := m + 1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hkprod : (2 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
    have hp1 : p ≤ 1 := by nlinarith
    have hkp : (k : ℝ) * p ≤ 1 / 2 := by nlinarith
    have h1 : (1 + p) ^ k * (1 - p) ^ k ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have h2 : 1 - (k : ℝ) * p ≤ (1 - p) ^ k := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) k
      rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
      exact h
    have h3 : (1 + p) ^ k * (1 - (k : ℝ) * p) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
    have h4 : (1 + p) ^ k ≤ 1 + ((k : ℝ) + 1) * p := by
      refine le_of_mul_le_mul_right ?_ (show 0 < 1 - (k : ℝ) * p by linarith)
      have h5 : (1 + ((k : ℝ) + 1) * p) * (1 - (k : ℝ) * p) =
          1 + p * (1 - (k : ℝ) * ((k : ℝ) + 1) * p) := by ring
      have h6 : 0 ≤ p * (1 - (k : ℝ) * ((k : ℝ) + 1) * p) :=
        mul_nonneg hp (by linarith)
      linarith
    linarith

/-- Lower bound `295425 < cohRefined`, complementing `QCoh.cohRefined_lt : cohRefined < 300000`. -/
theorem lt_cohRefined : (295425 : ℝ) < cohRefined := by
  unfold cohRefined AGPLemma10.overlapConst
  have hterm : 0 ≤ (Nat.choose 810 (1 + 2) : ℝ) * ((10055 : ℝ) / 10000) ^ (1 + 2) *
      ((10028 : ℝ) / 10000) ^ 2 * ((1 : ℝ) / 300000) := by positivity
  have hmain : (295425 : ℝ) < (295425 : ℝ) * ((10055 : ℝ) / 10000) ^ (1 + 1) *
      ((10028 : ℝ) / 10000) := by norm_num
  linarith

/-- Exact-coefficient refined-pair rate is at most `cohRefined * r ^ 2` for `0 ≤ r ≤ 1 / 300000`. -/
theorem overlapRate_refined_le {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ 1 / 300000) :
    AGPLemma10.overlapRate 810 295425 1 (10055 / 10000) r ≤ cohRefined * r ^ 2 := by
  simpa [cohRefined] using AGPLemma10.overlapRate_le_mul_pow (A := 810) (B := 295425) (t := 1)
    (K := 10055 / 10000) (M := 10028 / 10000) (q₀ := 1 / 300000) hr hle (by norm_num)
    small_cohRefined_M

/-- Smallness `(1 + 2 K r) ^ 810 ≤ K` for `0 ≤ r ≤ 1 / 300000` with `K = 10055 / 10000`. -/
theorem small_cohRefined_of_le {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ 1 / 300000) :
    (1 + 2 * ((10055 : ℝ) / 10000) * r) ^ 810 ≤ (10055 : ℝ) / 10000 :=
  (pow_le_pow_left₀ (by positivity) (by nlinarith) 810).trans small_cohRefined_K

/-! ## Part 1: Exact-coefficient scheduled Clifford Hamiltonian tower (`cohWExact < 10 ^ 12`) -/

/-- **Exact-coefficient constant of the scheduled Clifford Hamiltonian tower**:
`1801 ^ 2 * cohRefined < 973080300000 < 10 ^ 12` (`139.6×` sharper than `QHam.cohW`). -/
noncomputable def cohWExact : ℝ := 1801 ^ 2 * cohRefined

theorem cohWExact_pos : 0 < cohWExact := by
  unfold cohWExact
  exact mul_pos (by norm_num) cohRefined_pos

theorem cohWExact_gt : (958240702425 : ℝ) < cohWExact := by
  unfold cohWExact
  have h := lt_cohRefined
  linarith

theorem cohWExact_lt_exact : cohWExact < 973080300000 := by
  unfold cohWExact
  have h := cohRefined_lt
  linarith

theorem cohWExact_lt : cohWExact < 10 ^ 12 :=
  cohWExact_lt_exact.trans (by norm_num)

theorem one_div_ten_pow_twelve_lt_inv_cohWExact : (1 : ℝ) / 10 ^ 12 < 1 / cohWExact :=
  one_div_lt_one_div_of_lt cohWExact_pos cohWExact_lt

theorem oneThirtyNine_mul_cohWExact_lt_cohW : 139 * cohWExact < cohW := by
  rw [cohW_eq]
  have h := cohWExact_lt_exact
  linarith

theorem thresholdRate_cohWExact : thresholdRate cohWExact 1 = 1 / cohWExact := by
  rw [thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one, one_div]

/-- **Refined-pair one-level rate of the scheduled Clifford Hamiltonian tower**:
`overlapRate 810 295425 1 (10055 / 10000) ((1 + p) ^ 1800 - 1)`. -/
noncomputable def levelRateWRefined (p : ℝ) : ℝ :=
  AGPLemma10.overlapRate 810 295425 1 (10055 / 10000) ((1 + p) ^ fillBound - 1)

theorem levelRateWRefined_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ levelRateWRefined p :=
  AGPLemma10.overlapRate_nonneg _ _ _ (by norm_num) (one_add_pow_sub_one_nonneg hp _)

/-- Tight attribution bound for `fillBound = 1800` under `cohWExact * p ≤ 1`:
`(1 + p) ^ 1800 - 1 ≤ 1801 * p ≤ 1 / 300000`. -/
theorem fill_rate_le_refined {p : ℝ} (hp : 0 ≤ p) (hsmall : cohWExact * p ≤ 1) :
    (1 + p) ^ fillBound - 1 ≤ 1801 * p ∧ (1 + p) ^ fillBound - 1 ≤ 1 / 300000 := by
  have hgt := cohWExact_gt
  have hp_ub : p ≤ 1 / 958240702425 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hfb : (fillBound : ℝ) = 1800 := by norm_num [fillBound]
  have h1 : (1 + p) ^ fillBound - 1 ≤ 1801 * p := by
    have h := one_add_pow_sub_one_le_succ fillBound hp (by rw [hfb]; linarith)
    rw [hfb] at h
    linarith
  exact ⟨h1, by linarith⟩

/-- **Exact-coefficient quadratic bound for one level of the Clifford waiting tower**:
`levelRateWRefined p ≤ cohWExact * p ^ 2` whenever `0 ≤ p` and `cohWExact * p ≤ 1`. -/
theorem levelRateWRefined_le {p : ℝ} (hp : 0 ≤ p) (hsmall : cohWExact * p ≤ 1) :
    levelRateWRefined p ≤ cohWExact * p ^ 2 := by
  obtain ⟨h1, h2⟩ := fill_rate_le_refined hp hsmall
  have hr0 := one_add_pow_sub_one_nonneg hp fillBound
  refine (overlapRate_refined_le hr0 h2).trans ?_
  calc cohRefined * ((1 + p) ^ fillBound - 1) ^ 2
      ≤ cohRefined * (1801 * p) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 h1 2) cohRefined_pos.le
    _ = cohWExact * p ^ 2 := by unfold cohWExact; ring

section CliffordExact

variable {Out : Type}

/-- **Lemma 15.7 (one level, refined pairs)** for any locally bounded weight on `ftW E σ`, under
`cohWExact * p ≤ 1` (`139.6×` sharper than `QHam.isLocallyBounded_levelW`). -/
theorem isLocallyBounded_levelW_refined {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : STower.Circuit Out) (σ : C.L → ℕ) (hσ : IsSched C.prog σ) (hfull : IsFull C.prog σ)
    {Wt : Finset (ftW C σ).L → E} {p : ℝ} (hp : 0 ≤ p) (hsmall : cohWExact * p ≤ 1)
    (hW : IsLocallyBounded Wt fun _ => p) :
    IsLocallyBounded (levelW C σ Wt) fun _ => levelRateWRefined p := by
  obtain ⟨-, h2⟩ := fill_rate_le_refined hp hsmall
  have hr0 := one_add_pow_sub_one_nonneg hp fillBound
  have himg := isLocallyBounded_image (E := E)
    (wattr (sft C.fixC).prog (sftTime C.fixC σ)) hp hW (n := fillBound)
    (card_wattr_fibre_le _ _ (isSched_fixC hσ) (isFull_fixC hfull))
  rw [levelW_eq]
  exact isLocallyBounded_badX_refined C.fixC.toHCircuit.toCircuit hr0 (by norm_num) himg
    (small_cohRefined_of_le hr0 h2)

/-- **Lemma 15.7 iterated over `m` levels of `towerW`, exact-coefficient refined pairs**:
under `q₀ ≤ 1 / cohWExact` (`> 1 / 10 ^ 12`, `139.6×` sharper than `isLocallyBounded_pushW`). -/
theorem isLocallyBounded_pushW_refined {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : STower.Circuit Out) (τ : C.L → ℕ) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {q₀ : ℝ} (hth : q₀ ≤ 1 / cohWExact) :
    ∀ (m : ℕ) (Wt : Finset (towerW C τ m).L → E) (q : ℝ), 0 ≤ q → q ≤ q₀ →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (pushW C τ m Wt) fun _ =>
          NonMarkovianLevel.towerRate cohWExact 1 q m := by
  have hc := cohWExact_pos
  intro m
  induction m with
  | zero =>
    intro Wt q _ _ hW S
    have h : pushW C τ 0 Wt = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset C.L => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, NonMarkovianLevel.towerRate_zero hc]
    exact hW S
  | succ m ih =>
    intro Wt q hq hle hW
    have hqc : q ≤ 1 / cohWExact := hle.trans hth
    have hcq : cohWExact * q ≤ 1 := by
      rw [le_div_iff₀ hc] at hqc
      linarith
    have hstep := isLocallyBounded_levelW_refined (towerW C τ m) (timeW C τ m)
      (isSched_towerW C τ hτ m) (isFull_towerW C τ hfull m) hq hcq hW
    have hstep' := NonMarkovianLevel.IsLocallyBounded.mono_const hstep
      (levelRateWRefined_nonneg hq) (levelRateWRefined_le hq hcq)
    have heq : levelW (towerW C τ m) (timeW C τ m) Wt =
        NonMarkovianLevel.levelWeight (badX (towerW C τ m).fixC.nodup) (AddMonoidHom.id E)
          (NonMarkovianLevel.levelWeight
            (fun Φ : Finset (towerW C τ (m + 1)).L =>
              Φ.image (wattr (sft (towerW C τ m).fixC).prog
                (sftTime (towerW C τ m).fixC (timeW C τ m)))) (AddMonoidHom.id E) Wt) :=
      levelW_eq (towerW C τ m) (timeW C τ m) Wt
    rw [heq] at hstep'
    have hq' : 0 ≤ cohWExact * q ^ 2 := by positivity
    have hle' : cohWExact * q ^ 2 ≤ q₀ := by
      have hsq : cohWExact * q ^ 2 = (cohWExact * q) * q := by ring
      rw [hsq]
      exact (mul_le_of_le_one_left hq hcq).trans hle
    have h := ih _ (cohWExact * q ^ 2) hq' hle' hstep'
    rw [pushW_succ]
    refine fun S => (h S).trans (le_of_eq ?_)
    congr 1
    rw [BitTower.towerRate_eq_iterate' 1 hc le_rfl,
      BitTower.towerRate_eq_iterate' 1 hc le_rfl, Function.iterate_succ_apply]

/-- `QHam.IsFaultFamily.level` with `cohWExact` (`139.6×` sharper). -/
theorem IsFaultFamily.level_refined {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {E : STower.Circuit Out} {σ : E.L → ℕ} (hσ : IsSched E.prog σ) (hfull : IsFull E.prog σ)
    {J : Type} [Fintype J] {dr : ((ftW E σ).L → Bool) → E.L → Bool}
    {Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)}
    (hDec : IsCircuitDecoder (ftW E σ) E (badW E σ) dr J Dec)
    {W : Finset (ftW E σ).L → H₀ →L[ℂ] StateSp (Cfg (ftW E σ).L (ftW E σ).Q) H} {p : ℝ}
    (hW : IsFaultFamily (ftW E σ) W p) (hp : 0 ≤ p) (hsmall : cohWExact * p ≤ 1) :
    IsFaultFamily E (decFam hDec W) (levelRateWRefined p) :=
  ⟨hDec.decFam_mem hW.mem, hDec.isLocallyBounded_decFam W
    (isLocallyBounded_levelW_refined E σ hσ hfull hp hsmall hW.bound)⟩

/-- `QHam.IsFaultFamily.tower` with `cohWExact` (`139.6×` sharper). -/
theorem IsFaultFamily.tower_refined {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {C : STower.Circuit Out} {τ : C.L → ℕ} (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {k : ℕ} {J : Type} [Fintype J] {dr : ((towerW C τ k).L → Bool) → C.L → Bool}
    {Dec : (Cfg (towerW C τ k).L (towerW C τ k).Q → ℂ) →ₗ[ℂ] (Cfg C.L C.Q × J → ℂ)}
    (hDec : IsCircuitDecoder (towerW C τ k) C (cbadW C τ k) dr J Dec)
    {W : Finset (towerW C τ k).L → H₀ →L[ℂ] StateSp (Cfg (towerW C τ k).L (towerW C τ k).Q) H}
    {p : ℝ} (hW : IsFaultFamily (towerW C τ k) W p) (hp : 0 ≤ p) (hth : p ≤ 1 / cohWExact) :
    IsFaultFamily C (decFam hDec W) (NonMarkovianLevel.towerRate cohWExact 1 p k) :=
  ⟨hDec.decFam_mem hW.mem, hDec.isLocallyBounded_decFam W
    (isLocallyBounded_pushW_refined C τ hτ hfull hth k W p hp le_rfl hW.bound)⟩

/-- **Lemma 15.7 for `k` levels of concatenation of a Clifford circuit under Hamiltonian noise
(Definition 15.2), exact-coefficient refined pairs** (`m * η ≤ 1 / cohWExact`, including every
`m * η ≤ 1 / 10 ^ 12`, `139.6×` sharper than `QHam.exists_uniformTowerReduction`). -/
theorem exists_uniformTowerReduction_refined [DecidableEq Out]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : STower.Circuit Out) (τ : C.L → ℕ) (hC : PrepFirstH C.gates ∅ C.prog)
    (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ) (k : ℕ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (towerW C τ k).L (towerW C τ k).Q → ℂ) →ₗ[ℂ] (Cfg C.L C.Q × J → ℂ))
      (hDec : IsCircuitDecoder (towerW C τ k) C (cbadW C τ k) (towerRec C τ k) J Dec),
      ∀ {r : ℕ} (M : HamNoise.HamModel (HamNoise.cliffordData (towerW C τ k)) H r) {η : ℝ} {m : ℕ},
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some l) ≤ m) → m * η ≤ 1 / cohWExact →
        (M.IsRegular →
          IsFaultFamily C (decFam hDec (onInit M.W))
              (NonMarkovianLevel.towerRate cohWExact 1 (m * η) k) ∧
            ∀ h₀ : H, ‖(∑ Ω, decFam hDec (onInit M.W) Ω) h₀‖ = ‖h₀‖ ∧
              ∀ o, outDistQ (readQ C) ((∑ Ω, decFam hDec (onInit M.W) Ω) h₀) o =
                outDistQ (readQ (towerW C τ k)) (M.evolution (initVec _ _ h₀)) o) ∧
        ∀ U : ℝ → H →L[ℂ] H, (∀ s, U s ∈ unitary (H →L[ℂ] H)) →
          (M.interactionPicture U).IsRegular →
          IsFaultFamily C (decFam hDec (onInit (M.bathW U)))
              (NonMarkovianLevel.towerRate cohWExact 1 (m * η) k) ∧
            ∀ h₀ : H, ‖(∑ Ω, decFam hDec (onInit (M.bathW U)) Ω) h₀‖ = ‖h₀‖ ∧
              ∀ o, outDistQ (readQ C) ((∑ Ω, decFam hDec (onInit (M.bathW U)) Ω) h₀) o =
                outDistQ (readQ (towerW C τ k)) (M.bathEvolution U (initVec _ _ h₀)) o := by
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_towerDecoder C τ hC hτ k
  refine ⟨J, hJ, Dec, hDec, fun M η m hη hm hth => ?_⟩
  have hp : 0 ≤ (m : ℝ) * η := HamNoise.HamModel.rate_nonneg hη
  refine ⟨fun hM => ?_, fun U hU hM => ?_⟩
  · have hW := hM.isFaultFamily hη hm
    refine ⟨hW.tower_refined hτ hfull hDec hp hth, fun h₀ => ⟨?_, fun o => ?_⟩⟩
    · rw [hDec.norm_sum_decFam, M.sum_onInit_W, hM.norm_evolution, norm_initVec]
    · rw [hDec.outDistQ_sum_decFam hW.mem, M.sum_onInit_W]
  · have hW := HamNoise.HamModel.isFaultFamily_bathEvolution hU hM hη hm
    refine ⟨hW.tower_refined hτ hfull hDec hp hth, fun h₀ => ⟨?_, fun o => ?_⟩⟩
    · rw [hDec.norm_sum_decFam, M.sum_onInit_bathW, HamNoise.HamModel.norm_bathEvolution hU hM,
        norm_initVec]
    · rw [hDec.outDistQ_sum_decFam hW.mem, M.sum_onInit_bathW]

/-- **Lemma 15.7 for `k` levels of a Clifford circuit from a mixed state of the bath**,
exact-coefficient refined pairs (`m * η ≤ 1 / cohWExact`, `139.6×` sharper than
`QHam.exists_uniformTowerReduction_mixed`). -/
theorem exists_uniformTowerReduction_mixed_refined [Fintype Out] [DecidableEq Out]
    (C : STower.Circuit Out) (τ : C.L → ℕ) (hC : PrepFirstH C.gates ∅ C.prog)
    (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ) (k : ℕ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (towerW C τ k).L (towerW C τ k).Q → ℂ) →ₗ[ℂ] (Cfg C.L C.Q × J → ℂ))
      (hDec : IsCircuitDecoder (towerW C τ k) C (cbadW C τ k) (towerRec C τ k) J Dec),
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
        (M : HamNoise.HamModel (HamNoise.cliffordData (towerW C τ k)) H r) {η : ℝ} {m : ℕ},
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some l) ≤ m) → m * η ≤ 1 / cohWExact →
        (M.IsRegular →
          IsFaultFamily C (decFam hDec (onInit M.W))
              (NonMarkovianLevel.towerRate cohWExact 1 (m * η) k) ∧
            ∀ {ι : Type} (ρ : BathMixture H ι),
              IsProbDist (ρ.law fun h =>
                outDistQ (readQ C) ((∑ Ω, decFam hDec (onInit M.W) Ω) h)) ∧
              (ρ.law fun h => outDistQ (readQ C) ((∑ Ω, decFam hDec (onInit M.W) Ω) h)) =
                ρ.law fun h => outDistQ (readQ (towerW C τ k)) (M.evolution (initVec _ _ h))) ∧
        ∀ U : ℝ → H →L[ℂ] H, (∀ s, U s ∈ unitary (H →L[ℂ] H)) →
          (M.interactionPicture U).IsRegular →
          IsFaultFamily C (decFam hDec (onInit (M.bathW U)))
              (NonMarkovianLevel.towerRate cohWExact 1 (m * η) k) ∧
            ∀ {ι : Type} (ρ : BathMixture H ι),
              IsProbDist (ρ.law fun h =>
                outDistQ (readQ C) ((∑ Ω, decFam hDec (onInit (M.bathW U)) Ω) h)) ∧
              (ρ.law fun h =>
                  outDistQ (readQ C) ((∑ Ω, decFam hDec (onInit (M.bathW U)) Ω) h)) =
                ρ.law fun h =>
                  outDistQ (readQ (towerW C τ k)) (M.bathEvolution U (initVec _ _ h)) := by
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_towerDecoder C τ hC hτ k
  refine ⟨J, hJ, Dec, hDec, fun {H} _ _ _ {r} M {η m} hη hm hth => ?_⟩
  have hp : 0 ≤ (m : ℝ) * η := HamNoise.HamModel.rate_nonneg hη
  refine ⟨fun hM => ?_, fun U hU hM => ?_⟩
  · have hW := hM.isFaultFamily hη hm
    refine ⟨hW.tower_refined hτ hfull hDec hp hth, fun ρ => ⟨ρ.isProbDist_law fun h hh => ?_, ?_⟩⟩
    · refine isProbDist_outDistQ _ ?_
      rw [hDec.norm_sum_decFam, M.sum_onInit_W, hM.norm_evolution, norm_initVec, hh]
    · refine congrArg ρ.law (funext fun h => funext fun o => ?_)
      rw [hDec.outDistQ_sum_decFam hW.mem, M.sum_onInit_W]
  · have hW := HamNoise.HamModel.isFaultFamily_bathEvolution hU hM hη hm
    refine ⟨hW.tower_refined hτ hfull hDec hp hth, fun ρ => ⟨ρ.isProbDist_law fun h hh => ?_, ?_⟩⟩
    · refine isProbDist_outDistQ _ ?_
      rw [hDec.norm_sum_decFam, M.sum_onInit_bathW, HamNoise.HamModel.norm_bathEvolution hU hM,
        norm_initVec, hh]
    · refine congrArg ρ.law (funext fun h => funext fun o => ?_)
      rw [hDec.outDistQ_sum_decFam hW.mem, M.sum_onInit_bathW]

/-- Statistical distance after `k` levels of `towerW` at `p ≤ 1 / cohWExact`. -/
theorem IsFaultFamily.statDist_towerW_le_refined [Fintype Out] [DecidableEq Out]
    {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {C : STower.Circuit Out} {τ : C.L → ℕ} (hC : PrepFirstH C.gates ∅ C.prog)
    (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ) {k : ℕ}
    {W : Finset (towerW C τ k).L → H₀ →L[ℂ] StateSp (Cfg (towerW C τ k).L (towerW C τ k).Q) H}
    {p : ℝ} (hW : IsFaultFamily (towerW C τ k) W p) (hp : 0 ≤ p) (hth : p ≤ 1 / cohWExact)
    {h₀ : H₀} (h1 : ‖h₀‖ ≤ 1) (hn : ‖(∑ Φ, W Φ) h₀‖ = 1) :
    statDist (outDistQ (readQ (towerW C τ k)) ((∑ Φ, W Φ) h₀)) (C.bornLaw 0) ≤
      ((1 + NonMarkovianLevel.towerRate cohWExact 1 p k) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohWExact 1 p k) ^ Fintype.card C.L - 1)) := by
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_towerDecoder C τ hC hτ k
  have h := (hW.tower_refined hτ hfull hDec hp hth).statDist_le hC h1
    ((hDec.norm_sum_decFam W h₀).trans hn)
  rwa [funext (hDec.outDistQ_sum_decFam hW.mem h₀)] at h

/-- **Theorem 15.5 for families of fault-path operators of Clifford circuits (exact-coefficient
refined pairs)**: holds for every `p < 1 / cohWExact` (in particular every `p ≤ 1 / 10 ^ 12`,
`139.6×` sharper than `QHam.exists_level_statDist_of_isFaultFamily`). -/
theorem exists_level_statDist_of_isFaultFamily_refined [Fintype Out] [DecidableEq Out]
    (C : STower.Circuit Out) (τ : C.L → ℕ) (hC : PrepFirstH C.gates ∅ C.prog)
    (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ) {p : ℝ} (hp : 0 ≤ p)
    (hlt : p < 1 / cohWExact) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (W : Finset (towerW C τ L).L →
        H₀ →L[ℂ] StateSp (Cfg (towerW C τ L).L (towerW C τ L).Q) H),
      IsFaultFamily (towerW C τ L) W p → ∀ h₀ : H₀, ‖h₀‖ ≤ 1 → ‖(∑ Φ, W Φ) h₀‖ = 1 →
        statDist (outDistQ (readQ (towerW C τ L)) ((∑ Φ, W Φ) h₀)) (C.bornLaw 0) ≤ ε := by
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohWExact_pos one_ne_zero hp
    (by rw [thresholdRate_cohWExact]; exact hlt) (Fintype.card C.L)
    (lt_min one_pos (by positivity : 0 < ε / 5))
  refine ⟨L₀, fun L hL H₀ _ _ H _ _ W hW h₀ h1 hn => ?_⟩
  have he := hL₀ L hL
  have he0 := one_add_pow_sub_one_nonneg
    (NonMarkovianLevel.towerRate_nonneg (t := 1) cohWExact_pos hp L) (Fintype.card C.L)
  refine (hW.statDist_towerW_le_refined hC hτ hfull hp hlt.le h1 hn).trans
    ((mul_two_add_three_mul_le he0 (he.le.trans (min_le_left _ _))).trans ?_)
  linarith [he.trans_le (min_le_right _ _)]

/-- Closed-form polylogarithmic level bound for `cohWExact` (`< 10 ^ 12`). -/
theorem exists_level_towerRate_polylog_refined (T : ℕ) {q : ℝ} (hq : 0 < q)
    (hlt : q < 1 / cohWExact) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (1 + NonMarkovianLevel.towerRate cohWExact 1 q L) ^ T - 1 ≤ δ ∧
      (810000 : ℝ) ^ L ≤ 810000 ^ 2 *
        max 1 (Real.log (Real.exp 1 * T / (cohWExact * δ)) / Real.log (1 / (cohWExact * q))) ^
          Real.logb 2 810000 := by
  set c : ℝ := cohWExact with hcdef
  have hc : 0 < c := cohWExact_pos
  have hcq : c * q < 1 := by
    calc c * q < c * (1 / c) := by gcongr
      _ = 1 := by field_simp
  have hcq0 : 0 < c * q := mul_pos hc hq
  set x := max 1 (Real.log (Real.exp 1 * T / (c * δ)) / Real.log (1 / (c * q))) with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  set L := ⌈Real.logb 2 x⌉₊ with hL
  have h2L : x ≤ ((2 ^ (L + 1) : ℕ) : ℝ) := by
    calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb two_pos (by norm_num) hx0).symm
      _ ≤ (2 : ℝ) ^ ((L : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ ≤ (2 : ℝ) ^ (((L + 1 : ℕ)) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast Nat.le_succ L)
      _ = ((2 ^ (L + 1) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
  refine ⟨L + 1, ?_, ?_⟩
  · rw [CoherentTower.towerRate_eq_iterate hc le_rfl, iterate_sq_eq hc.ne']
    have hrate0 : 0 ≤ (c * q) ^ 2 ^ (L + 1) / c := by positivity
    rcases Nat.eq_zero_or_pos T with hT0 | hTpos
    · rw [hT0, pow_zero, sub_self]
      exact hδ.le
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hTpos
    have he := Real.exp_pos 1
    have hδ' : 0 < c * δ / (Real.exp 1 * T) := by positivity
    have hlog : Real.log (c * δ / (Real.exp 1 * T)) / Real.log (c * q) ≤
        ((2 ^ (L + 1) : ℕ) : ℝ) := by
      refine le_trans (le_of_eq ?_) ((le_max_right _ _).trans h2L)
      have h1 : Real.log (c * δ / (Real.exp 1 * T)) = -Real.log (Real.exp 1 * T / (c * δ)) := by
        rw [← Real.log_inv, inv_div]
      have h2 : Real.log (c * q) = -Real.log (1 / (c * q)) := by
        rw [← Real.log_inv, one_div, inv_inv]
      rw [h1, h2, neg_div_neg_eq]
    have hpow := pow_le_of_log_div_log_le hcq0 hcq hδ' hlog
    have hp : (c * q) ^ 2 ^ (L + 1) / c ≤ δ / (Real.exp 1 * T) := by
      rw [div_le_iff₀ hc]
      calc (c * q) ^ 2 ^ (L + 1) ≤ c * δ / (Real.exp 1 * T) := hpow
        _ = δ / (Real.exp 1 * T) * c := by ring
    have hTp : (T : ℝ) * ((c * q) ^ 2 ^ (L + 1) / c) ≤ δ / Real.exp 1 := by
      calc (T : ℝ) * ((c * q) ^ 2 ^ (L + 1) / c) ≤ T * (δ / (Real.exp 1 * T)) :=
            mul_le_mul_of_nonneg_left hp hT0.le
        _ = δ / Real.exp 1 := by field_simp
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hTp1 : (T : ℝ) * ((c * q) ^ 2 ^ (L + 1) / c) ≤ 1 :=
      hTp.trans ((div_le_one he).mpr (hδ1.trans he1))
    refine (NonMarkovianOverhead.one_add_pow_sub_one_le hrate0 hTp1).trans ?_
    calc Real.exp 1 * (T * ((c * q) ^ 2 ^ (L + 1) / c)) ≤ Real.exp 1 * (δ / Real.exp 1) :=
          mul_le_mul_of_nonneg_left hTp he.le
      _ = δ := by field_simp
  · have h2 := pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 810000) hx1
    rw [pow_succ, mul_comm, _root_.sq, mul_assoc]
    gcongr

/-- **Theorem 15.5 with polylogarithmic overhead for Clifford circuits (exact-coefficient refined
pairs)**: holds for every `0 < p < 1 / cohWExact` (including every `0 < p ≤ 1 / 10 ^ 12`,
`139.6×` sharper than `QHam.exists_level_polylog_statDist_of_isFaultFamily`). -/
theorem exists_level_polylog_statDist_of_isFaultFamily_refined [Fintype Out] [DecidableEq Out]
    (C : STower.Circuit Out) (τ : C.L → ℕ) (hC : PrepFirstH C.gates ∅ C.prog)
    (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ) {p : ℝ} (hp : 0 < p)
    (hlt : p < 1 / cohWExact) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (W : Finset (towerW C τ L).L →
        H₀ →L[ℂ] StateSp (Cfg (towerW C τ L).L (towerW C τ L).Q) H),
      IsFaultFamily (towerW C τ L) W p → ∀ h₀ : H₀, ‖h₀‖ ≤ 1 → ‖(∑ Φ, W Φ) h₀‖ = 1 →
        statDist (outDistQ (readQ (towerW C τ L)) ((∑ Φ, W Φ) h₀)) (C.bornLaw 0) ≤ 5 * δ) ∧
      (Fintype.card (towerW C τ L).L : ℝ) ≤ 810000 ^ 2 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohWExact * δ)) /
          Real.log (1 / (cohWExact * p))) ^ Real.logb 2 810000 * Fintype.card C.L := by
  obtain ⟨L, h1, h2⟩ := exists_level_towerRate_polylog_refined (Fintype.card C.L) hp hlt hδ hδ1
  refine ⟨L, fun H₀ _ _ H _ _ W hW h₀ hh hn => ?_, ?_⟩
  · have he0 := one_add_pow_sub_one_nonneg
      (NonMarkovianLevel.towerRate_nonneg (t := 1) cohWExact_pos hp.le L) (Fintype.card C.L)
    refine (hW.statDist_towerW_le_refined hC hτ hfull hp.le hlt.le hh hn).trans
      ((mul_two_add_three_mul_le he0 (h1.trans hδ1)).trans ?_)
    linarith
  · have h3 : (Fintype.card (towerW C τ L).L : ℝ) ≤ ((810000 ^ L : ℕ) : ℝ) * Fintype.card C.L := by
      exact_mod_cast card_towerW_le C τ hτ hfull L
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    push_cast
    exact h2

/-- **Theorem 15.5 for arbitrary Clifford circuits with constructed schedule**, exact-coefficient
refined pairs (`p < 1 / cohWExact`, including every `p ≤ 1 / 10 ^ 12`). -/
theorem exists_level_statDist_clifford_of_isFaultFamily_refined [Fintype Out] [DecidableEq Out]
    (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) {p : ℝ} (hp : 0 ≤ p)
    (hlt : p < 1 / cohWExact) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (W : Finset (towerH C L).L → H₀ →L[ℂ] StateSp (Cfg (towerH C L).L (towerH C L).Q) H),
      IsFaultFamily (towerH C L) W p → ∀ h₀ : H₀, ‖h₀‖ ≤ 1 → ‖(∑ Φ, W Φ) h₀‖ = 1 →
        statDist (outDistQ (readQ (towerH C L)) ((∑ Φ, W Φ) h₀)) (C.bornLaw 0) ≤ ε := by
  have h := exists_level_statDist_of_isFaultFamily_refined (wfill C (seqTime C))
    (wtime C.prog (seqTime C)) (prepFirstH_wfill C _ (isSched_seqTime C) hC)
    (isSched_wprog (isSched_seqTime C)) (isFull_wprog _ _) hp hlt hε
  rw [bornLaw_wfill_zero C _ (isSched_seqTime C)] at h
  exact h

/-- Mixed-bath Clifford Theorem 15.5 at `p < 1 / cohWExact`. -/
theorem exists_level_statDist_of_isFaultFamily_mixed_refined [Fintype Out] [DecidableEq Out]
    (C : STower.Circuit Out) (τ : C.L → ℕ) (hC : PrepFirstH C.gates ∅ C.prog)
    (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ) {p : ℝ} (hp : 0 ≤ p)
    (hlt : p < 1 / cohWExact) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (W : Finset (towerW C τ L).L →
        H₀ →L[ℂ] StateSp (Cfg (towerW C τ L).L (towerW C τ L).Q) H),
      IsFaultFamily (towerW C τ L) W p → ∀ {ι : Type} (ρ : BathMixture H₀ ι),
        (ρ.avg fun h => ‖(∑ Φ, W Φ) h‖ ^ 2) = 1 →
        statDist (ρ.law fun h => outDistQ (readQ (towerW C τ L)) ((∑ Φ, W Φ) h)) (C.bornLaw 0) ≤
          ε := by
  obtain ⟨L₀, h⟩ := exists_level_statDist_of_isFaultFamily_refined C τ hC hτ hfull hp hlt hε
  refine ⟨L₀, fun L hL H₀ _ _ H _ _ W hW ι ρ hn => ?_⟩
  have h1 := h L hL (PureBath ι H₀) (PureBath ι H) _ hW.ampl ρ.purify ρ.norm_purify.le
  rw [← ampl_sum, ρ.outDistQ_ampl_purify] at h1
  exact h1 (ρ.norm_ampl_purify_eq_one hn)

/-- Mixed-bath Clifford Theorem 15.5 with polylogarithmic overhead at `p < 1 / cohWExact`. -/
theorem exists_level_polylog_statDist_of_isFaultFamily_mixed_refined [Fintype Out] [DecidableEq Out]
    (C : STower.Circuit Out) (τ : C.L → ℕ) (hC : PrepFirstH C.gates ∅ C.prog)
    (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ) {p : ℝ} (hp : 0 < p)
    (hlt : p < 1 / cohWExact) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (W : Finset (towerW C τ L).L →
        H₀ →L[ℂ] StateSp (Cfg (towerW C τ L).L (towerW C τ L).Q) H),
      IsFaultFamily (towerW C τ L) W p → ∀ {ι : Type} (ρ : BathMixture H₀ ι),
        (ρ.avg fun h => ‖(∑ Φ, W Φ) h‖ ^ 2) = 1 →
        statDist (ρ.law fun h => outDistQ (readQ (towerW C τ L)) ((∑ Φ, W Φ) h)) (C.bornLaw 0) ≤
          5 * δ) ∧
      (Fintype.card (towerW C τ L).L : ℝ) ≤ 810000 ^ 2 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohWExact * δ)) /
          Real.log (1 / (cohWExact * p))) ^ Real.logb 2 810000 * Fintype.card C.L := by
  obtain ⟨L, h, hL⟩ :=
    exists_level_polylog_statDist_of_isFaultFamily_refined C τ hC hτ hfull hp hlt hδ hδ1
  refine ⟨L, fun H₀ _ _ H _ _ W hW ι ρ hn => ?_, hL⟩
  have h1 := h (PureBath ι H₀) (PureBath ι H) _ hW.ampl ρ.purify ρ.norm_purify.le
  rw [← ampl_sum, ρ.outDistQ_ampl_purify] at h1
  exact h1 (ρ.norm_ampl_purify_eq_one hn)

/-- Mixed-bath Clifford Theorem 15.5 (schedule constructed) at `p < 1 / cohWExact`. -/
theorem exists_level_statDist_clifford_of_isFaultFamily_mixed_refined [Fintype Out]
    [DecidableEq Out] (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) {p : ℝ}
    (hp : 0 ≤ p) (hlt : p < 1 / cohWExact) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (W : Finset (towerH C L).L → H₀ →L[ℂ] StateSp (Cfg (towerH C L).L (towerH C L).Q) H),
      IsFaultFamily (towerH C L) W p → ∀ {ι : Type} (ρ : BathMixture H₀ ι),
        (ρ.avg fun h => ‖(∑ Φ, W Φ) h‖ ^ 2) = 1 →
        statDist (ρ.law fun h => outDistQ (readQ (towerH C L)) ((∑ Φ, W Φ) h)) (C.bornLaw 0) ≤
          ε := by
  obtain ⟨L₀, h⟩ := exists_level_statDist_clifford_of_isFaultFamily_refined C hC hp hlt hε
  refine ⟨L₀, fun L hL H₀ _ _ H _ _ W hW ι ρ hn => ?_⟩
  have h1 := h L hL (PureBath ι H₀) (PureBath ι H) _ hW.ampl ρ.purify ρ.norm_purify.le
  rw [← ampl_sum, ρ.outDistQ_ampl_purify] at h1
  exact h1 (ρ.norm_ampl_purify_eq_one hn)

end CliffordExact

/-! ## Part 2: Exact-coefficient universal injected-magic-state tower (`> 1 / (8 * 10 ^ 12)`) -/

section MagicRatesRefined

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- Exact-coefficient refined-pair amplitude representation on the simulation half `Sum.inr` of
`lv.next.B.L` for any subset `S : Finset lv.B.L`. -/
private theorem hasRepW_badX_refined (lv : JLevel A R) {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω)
    (hc_le : c ≤ 1 / 300000) (S : Finset lv.B.L) :
    HasRepW (rate2 lv.next c ω) (univ.map ⟨Sum.inr, Sum.inr_injective⟩)
      (fun Φ => if S ⊆ badX (fixT lv.B lv.regT).nodup
        (Φ.preimage Sum.inr Sum.inr_injective.injOn) then 1 else 0)
      (AGPLemma10.overlapRate 810 295425 1 (10055 / 10000) c ^ #S) := by
  classical
  set ρ := rate2 lv.next c ω with hρdef
  have hρ0 := rate2_nonneg lv.next hc hω
  have hρinr : ∀ s : (sft (fixT lv.B lv.regT)).L, ρ (Sum.inr s) = c := fun s => by
    simp only [hρdef, rate2]
    exact ite_eq_right fun ⟨r, h⟩ => Sum.inl_ne_inr h
  let D : CSSTower.Circuit (A.C.L → Bool) := (fixT lv.B lv.regT).toHCircuit.toCircuit
  let K : ℝ := 10055 / 10000
  let Crit : D.L → Finset (CSSTower.Site D.prog) → Prop := fun _ S' => 2 ≤ #S'
  have : ∀ j S', Decidable (Crit j S') := fun _ _ => inferInstanceAs (Decidable (2 ≤ _))
  have : ∀ j S', Decidable (AGPLemma10.MalSetCrit 1 (refinedPairs D) j S') :=
    fun _ _ => Classical.propDecidable _
  have h1 := (wir D.nodup).hasRep_subset_badCrit_of_witness (Le := Bool × HLoc)
    (Lg := fun _ => HLoc) Crit (AGPLemma10.MalSetCrit 1 (refinedPairs D))
    (AGPLemma10.malSetCrit_mono 1 (refinedPairs D))
    (fun T' Φ hT' j hj => mem_refinedPairs_inter_trR_of_subset_badX D hT' hj) hc S
  have hP : ∀ v ∈ S,
      ∑ Ξ ∈ ((wir D.nodup).trR (Le := Bool × HLoc) (Lg := fun _ => HLoc) S v).powerset with
        AGPLemma10.MalSetCrit 1 (refinedPairs D) v Ξ, (K * c) ^ #Ξ ≤
        295425 * (K * c) ^ (1 + 1) +
          (Nat.choose 810 (1 + 2) : ℝ) * (K * c) ^ (1 + 2) * (1 + K * c) ^ (810 - (1 + 2)) := by
    intro v _
    set C := (wir D.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) v fun _ => false
    have htr : ((wir D.nodup).trR (Le := Bool × HLoc) (Lg := fun _ => HLoc) S v).powerset.filter
        (AGPLemma10.MalSetCrit 1 (refinedPairs D) v) ⊆
        C.powerset.filter (AGPLemma10.MalSetCrit 1 (refinedPairs D) v) :=
      filter_subset_filter _ (powerset_mono.mpr ((wir D.nodup).trR_subset_full _ v))
    refine (sum_le_sum_of_subset_of_nonneg htr fun _ _ _ => by positivity).trans ?_
    have hsum :
        ∑ Ξ ∈ C.powerset with AGPLemma10.MalSetCrit 1 (refinedPairs D) v Ξ, (K * c) ^ #Ξ =
        ∑ Ξ ∈ C.powerset with ((∃ P ∈ refinedPairs D v, P ⊆ Ξ) ∨ 1 + 2 ≤ #Ξ), (K * c) ^ #Ξ :=
      sum_congr (by ext Ξ; rw [mem_filter, mem_filter]; rfl) fun _ _ => rfl
    rw [hsum]
    exact AGPLemma10.sum_powerset_malSetCrit_le
      (fun P hP => by
        have hm := mem_powersetCard.mp (mem_refinedPairs.mp hP).1
        exact ⟨hm.1, hm.2⟩)
      (card_refinedPairs_le D v) (lv.card_exJ_le v) (by positivity)
  have hbound := (wir D.nodup).exactSumCrit_le (Le := Bool × HLoc) (Lg := fun _ => HLoc)
    (AGPLemma10.MalSetCrit 1 (refinedPairs D)) S (fun j => lv.card_exJ_le j) hc
    (by norm_num : (1 : ℝ) ≤ K) (small_cohRefined_of_le hc hc_le) (by positivity) hP S
  rw [filter_false_of_mem fun _ hj h => h hj, filter_true_of_mem fun _ hj => hj,
    card_empty, pow_zero, one_mul] at hbound
  have h2 := (h1.toW (ρ := fun s => ρ (Sum.inr s)) (fun l _ => hρ0 _)
    (fun l _ => (hρinr l).le)).mono subset_rfl hbound
  exact h2.comap ⟨Sum.inr, Sum.inr_injective⟩

/-- **Lemma 15.7 for one level of a tower with magic states, exact-coefficient refined pairs**:
for `0 ≤ c ≤ 1 / 300000` and `0 ≤ ω`, replaces `cohS = 10484640` with `cohRefined < 300000`
(`34.95×` sharper than `QHam.norm_sum_superset_jbad_le`). -/
theorem norm_sum_superset_jbad_le_refined {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (lv : JLevel A R) (hg : LateMagic.JGood A lv) {Wt : Finset lv.next.B.L → E} {c ω : ℝ}
    (hc : 0 ≤ c) (hω : 0 ≤ ω) (hc_le : c ≤ 1 / 300000)
    (hW : IsLocallyBounded Wt (rate2 lv.next c ω)) (T : Finset lv.B.L) :
    ‖∑ Φ with T ⊆ jbad lv Φ, Wt Φ‖ ≤ ∏ l ∈ T, rate2 lv (cohRefined * c ^ 2)
      ((1 + ω) * (1 + c) ^ 17 * (1 + cohRefined * c ^ 2) - 1) l := by
  classical
  set ρ := rate2 lv.next c ω with hρdef
  have hρ0 := rate2_nonneg lv.next hc hω
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1 + ω) * (1 + c) ^ 17 := ⟨_, rfl⟩
  let Enc : R → Finset lv.next.B.L := fun r => univ.image (encLoc lv r)
  let eFun : R → Finset lv.next.B.L → ℝ := fun r Φ =>
    if ∃ k : Fin 18, encLoc lv r k ∈ Φ then 1 else 0
  have hEnc : ∀ r r', r ≠ r' → Disjoint (Enc r) (Enc r') := fun r r' hne =>
    disjoint_left.mpr fun l h1 h2 => by
      obtain ⟨k, -, rfl⟩ := mem_image.mp h1
      obtain ⟨k', -, hk'⟩ := mem_image.mp h2
      exact hne (encLoc_injective lv hk').1.symm
  have hEncD : ∀ s : Finset R, (s : Set R).PairwiseDisjoint Enc :=
    fun s r _ r' _ hne => hEnc r r' hne
  have repE : ∀ r, HasRepW ρ (Enc r) (eFun r) (a - 1) := fun r =>
    ha ▸ (hasRepW_encoder lv hc hω r).1
  have repN : ∀ r, HasRepW ρ (Enc r) (fun Φ => 1 - eFun r Φ) a := fun r =>
    ha ▸ (hasRepW_encoder lv hc hω r).2
  let T₀ : Finset lv.B.L := T.filter fun l => ¬ ∃ r, lv.wl r = l
  let RT : Finset R := univ.filter fun r => lv.wl r ∈ T
  let p' : ℝ := AGPLemma10.overlapRate 810 295425 1 (10055 / 10000) c
  let Xf : Finset R → Finset lv.next.B.L → ℝ := fun U Φ =>
    if T₀ ∪ U.image lv.wl ⊆ badX (fixT lv.B lv.regT).nodup
      (Φ.preimage Sum.inr Sum.inr_injective.injOn) then 1 else 0
  have hcard : ∀ U : Finset R, #(T₀ ∪ U.image lv.wl) = #T₀ + #U := fun U => by
    rw [card_union_of_disjoint, card_image_of_injective _ hg.wlinj]
    refine disjoint_left.mpr fun l h1 h2 => ?_
    obtain ⟨r, -, rfl⟩ := mem_image.mp h2
    exact (mem_filter.mp h1).2 ⟨r, rfl⟩
  have repX : ∀ U : Finset R, HasRepW ρ (univ.map ⟨Sum.inr, Sum.inr_injective⟩) (Xf U)
      (p' ^ (#T₀ + #U)) := fun U => by
    have h := hasRepW_badX_refined lv hc hω hc_le (T₀ ∪ U.image lv.wl)
    rwa [hcard] at h
  -- one term of the expansion over the register qubits of `T` without a faulty encoder
  let term : Finset R → Finset lv.next.B.L → ℝ := fun U Φ =>
    (∏ r ∈ RT \ U, eFun r Φ) * (∏ r ∈ U, (1 - eFun r Φ)) * Xf U Φ
  have repT : ∀ U, HasRepW ρ univ (term U) ((a - 1) ^ #(RT \ U) * a ^ #U * p' ^ (#T₀ + #U)) :=
      fun U => by
    have P1 := HasRepW.prod (RT \ U) (fun r _ => repE r) (hEncD _) hρ0
    have P2 := HasRepW.prod U (Gs := fun r Φ => 1 - eFun r Φ) (fun r _ => repN r)
      (hEncD _) hρ0
    have d12 : Disjoint ((RT \ U).biUnion Enc) (U.biUnion Enc) :=
      (disjoint_biUnion_left _ _ _).mpr fun r hr => (disjoint_biUnion_right _ _ _).mpr fun r' hr' =>
        hEnc r r' fun h => (mem_sdiff.mp hr).2 (h ▸ hr')
    have hinl : ∀ (s : Finset R) l, l ∈ s.biUnion Enc → ∃ r k, l = encLoc lv r k :=
      fun s l hl => by
        obtain ⟨r, -, hl⟩ := mem_biUnion.mp hl
        obtain ⟨k, -, rfl⟩ := mem_image.mp hl
        exact ⟨r, k, rfl⟩
    have d3 : Disjoint ((RT \ U).biUnion Enc ∪ U.biUnion Enc)
        (univ.map ⟨Sum.inr, Sum.inr_injective⟩) := disjoint_left.mpr fun l h1 h2 => by
      obtain ⟨r, k, rfl⟩ : ∃ r k, l = encLoc lv r k := by
        rcases mem_union.mp h1 with h | h
        exacts [hinl _ _ h, hinl _ _ h]
      obtain ⟨s, -, hs⟩ := mem_map.mp h2
      exact Sum.inl_ne_inr hs.symm
    exact ((P1.mul P2 d12 hρ0).mul (repX U) d3 hρ0).mono (subset_univ _)
      (le_of_eq (by rw [prod_const, prod_const]))
  -- the expansion
  have hid : ∀ Φ, (if T ⊆ jbad lv Φ then (1 : ℝ) else 0) = ∑ U ∈ RT.powerset, term U Φ :=
      fun Φ => by
    let U0 := RT.filter fun r => ¬ ∃ k, encLoc lv r k ∈ Φ
    rw [sum_eq_single_of_mem U0 (mem_powerset.mpr (filter_subset _ _))]
    · have e1 : ∏ r ∈ RT \ U0, eFun r Φ = 1 := prod_eq_one fun r hr => by
        have hk : ∃ k, encLoc lv r k ∈ Φ := by_contra fun h =>
          (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1, h⟩)
        exact ite_eq_left hk
      have e2 : ∏ r ∈ U0, (1 - eFun r Φ) = 1 := prod_eq_one fun r hr => by
        simp only [eFun]
        rw [ite_eq_right (mem_filter.mp hr).2, sub_zero]
      have hiff : T ⊆ jbad lv Φ ↔ T₀ ∪ U0.image lv.wl ⊆ badX (fixT lv.B lv.regT).nodup
          (Φ.preimage Sum.inr Sum.inr_injective.injOn) := by
        rw [jbad_eq lv hg Φ]
        constructor
        · intro h x hx
          rcases mem_union.mp hx with hx | hx
          · rcases mem_union.mp (h (mem_filter.mp hx).1) with h1 | h1
            · exact h1
            · obtain ⟨r, -, rfl⟩ := mem_image.mp h1
              exact absurd ⟨r, rfl⟩ (mem_filter.mp hx).2
          · obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
            rcases mem_union.mp (h (mem_filter.mp (mem_filter.mp hr).1).2) with h1 | h1
            · exact h1
            · obtain ⟨r', hr', he⟩ := mem_image.mp h1
              obtain rfl := hg.wlinj he
              exact absurd (mem_filter.mp hr').2 (mem_filter.mp hr).2
        · intro h x hx
          by_cases hw : ∃ r, lv.wl r = x
          · obtain ⟨r, rfl⟩ := hw
            by_cases hk : ∃ k, encLoc lv r k ∈ Φ
            · exact mem_union_right _ (mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hk⟩, rfl⟩)
            · exact mem_union_left _ (h (mem_union_right _ (mem_image.mpr
                ⟨r, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, hk⟩, rfl⟩)))
          · exact mem_union_left _ (h (mem_union_left _ (mem_filter.mpr ⟨hx, hw⟩)))
      simp only [term, e1, e2, one_mul, Xf]
      by_cases h : T ⊆ jbad lv Φ
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.mpr h')]
    · intro U hU hne
      obtain ⟨r, hr⟩ : ∃ r, (r ∈ U ∧ ∃ k, encLoc lv r k ∈ Φ) ∨
          (r ∈ RT \ U ∧ ¬ ∃ k, encLoc lv r k ∈ Φ) := by
        by_contra hc
        refine hne (ext fun r => ⟨fun hrU => mem_filter.mpr ⟨mem_powerset.mp hU hrU,
          fun hk => hc ⟨r, Or.inl ⟨hrU, hk⟩⟩⟩, fun hr0 => by_contra fun hrU => ?_⟩)
        exact hc ⟨r, Or.inr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hr0).1, hrU⟩,
          (mem_filter.mp hr0).2⟩⟩
      rcases hr with ⟨hrU, hk⟩ | ⟨hrd, hk⟩
      · have h0 : ∏ r ∈ U, (1 - eFun r Φ) = 0 := prod_eq_zero hrU (by
          simp only [eFun]
          rw [ite_eq_left hk, sub_self])
        simp only [term, h0, mul_zero, zero_mul]
      · have h0 : ∏ r ∈ RT \ U, eFun r Φ = 0 := prod_eq_zero hrd (ite_eq_right hk)
        simp only [term, h0, zero_mul]
  -- the bound
  have rep := (hasRepW_sum hρ0 RT.powerset fun U _ => repT U).congr fun Φ => (hid Φ).symm
  have hn := norm_sum_smul_le_of_hasRepW hW rep
  rw [sum_ite_one_smul] at hn
  refine hn.trans ?_
  have hS := cohRefined_pos
  have hp'0 : 0 ≤ p' := AGPLemma10.overlapRate_nonneg _ _ _ (by norm_num) hc
  have hp'le : p' ≤ cohRefined * c ^ 2 := overlapRate_refined_le hc hc_le
  have ha1 : 1 ≤ a := ha ▸ one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  clear_value p'
  have hX0 : 0 ≤ cohRefined * c ^ 2 := by positivity
  have hle : a * p' + (a - 1) ≤ (1 + ω) * (1 + c) ^ 17 * (1 + cohRefined * c ^ 2) - 1 := by
    have := mul_le_mul_of_nonneg_left hp'le (by linarith : (0 : ℝ) ≤ a)
    rw [← ha, mul_add, mul_one]
    linarith
  have h0 : 0 ≤ a * p' + (a - 1) :=
    add_nonneg (mul_nonneg (by linarith) hp'0) (by linarith)
  have hT : T = T₀ ∪ RT.image lv.wl := by
    ext x
    simp only [T₀, RT, mem_union, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · intro hx
      by_cases hw : ∃ r, lv.wl r = x
      · obtain ⟨r, rfl⟩ := hw
        exact Or.inr ⟨r, hx, rfl⟩
      · exact Or.inl ⟨hx, hw⟩
    · rintro (⟨hx, -⟩ | ⟨r, hr, rfl⟩)
      exacts [hx, hr]
  have hdisj : Disjoint T₀ (RT.image lv.wl) := disjoint_left.mpr fun l h1 h2 => by
    obtain ⟨r, -, rfl⟩ := mem_image.mp h2
    exact (mem_filter.mp h1).2 ⟨r, rfl⟩
  calc ∑ U ∈ RT.powerset, (a - 1) ^ #(RT \ U) * a ^ #U * p' ^ (#T₀ + #U)
      = ∑ U ∈ RT.powerset, p' ^ #T₀ * ((a * p') ^ #U * (a - 1) ^ (#RT - #U)) :=
        sum_congr rfl fun U hU => by
          rw [card_sdiff_of_subset (mem_powerset.mp hU)]
          ring
    _ = p' ^ #T₀ * (a * p' + (a - 1)) ^ #RT := by rw [← mul_sum, sum_pow_mul_eq_add_pow]
    _ ≤ (cohRefined * c ^ 2) ^ #T₀ *
          ((1 + ω) * (1 + c) ^ 17 * (1 + cohRefined * c ^ 2) - 1) ^ #RT :=
        mul_le_mul (pow_le_pow_left₀ hp'0 hp'le _) (pow_le_pow_left₀ h0 hle _)
          (pow_nonneg h0 _) (pow_nonneg hX0 _)
    _ = ∏ l ∈ T, rate2 lv (cohRefined * c ^ 2)
          ((1 + ω) * (1 + c) ^ 17 * (1 + cohRefined * c ^ 2) - 1) l := by
        have e1 : ∀ l ∈ T₀, rate2 lv (cohRefined * c ^ 2)
            ((1 + ω) * (1 + c) ^ 17 * (1 + cohRefined * c ^ 2) - 1) l = cohRefined * c ^ 2 :=
          fun l hl => ite_eq_right (mem_filter.mp hl).2
        have e2 : ∀ r ∈ RT, rate2 lv (cohRefined * c ^ 2)
            ((1 + ω) * (1 + c) ^ 17 * (1 + cohRefined * c ^ 2) - 1) (lv.wl r) =
              (1 + ω) * (1 + c) ^ 17 * (1 + cohRefined * c ^ 2) - 1 :=
          fun r _ => ite_eq_left ⟨r, rfl⟩
        rw [hT, prod_union hdisj, prod_image hg.wlinj.injOn, prod_congr rfl e1,
          prod_congr rfl e2, prod_const, prod_const]

/-- **One-level local boundedness of `jbad` with exact-coefficient refined pairs**
(`cohRefined < 300000`). -/
theorem isLocallyBounded_jbad_refined {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (lv : JLevel A R) (hg : LateMagic.JGood A lv) {Wt : Finset lv.next.B.L → E} {c ω : ℝ}
    (hc : 0 ≤ c) (hω : 0 ≤ ω) (hc_le : c ≤ 1 / 300000)
    (hW : IsLocallyBounded Wt (rate2 lv.next c ω)) :
    IsLocallyBounded (fun Ω : Finset lv.B.L => ∑ Φ with jbad lv Φ = Ω, Wt Φ)
      (rate2 lv (cohRefined * c ^ 2) ((1 + ω) * (1 + c) ^ 17 * (1 + cohRefined * c ^ 2) - 1)) :=
  NonMarkovianLevel.isLocallyBounded_levelWeight (bad := jbad lv) (AddMonoidHom.id E)
    (fun _ => le_rfl) (norm_sum_superset_jbad_le_refined lv hg hc hω hc_le hW)

end MagicRatesRefined

/-! ### Explicit constants and scheduled universal tower reduction (`rateAExact`, `qUnivExact`) -/

/-- **Exact-coefficient ordinary-location constant of one level of the scheduled universal tower**:
`3602 ^ 2 * cohRefined < 3892321200000` (`139.7×` below `QHam.rateA = 543825737170560`). -/
noncomputable def rateAExact : ℝ := 3602 ^ 2 * cohRefined

/-- **Register-rate step constant** of one level (`64820`, `4.00×` below `259274`). -/
def bStepExact : ℝ := 64820

/-- **Concatenated register-rate constant** (`388920 = 6 * 64820`, `2.67×` below `1037096`). -/
def bExact : ℝ := 388920

/-- **Explicit closed-form amplitude threshold for universal injected-magic-state computation**:
`qUnivExact = 1 / (2 * rateAExact) > 1 / (8 * 10 ^ 12) = 1.25 × 10⁻¹³`. -/
noncomputable def qUnivExact : ℝ := 1 / (2 * rateAExact)

theorem rateAExact_pos : 0 < rateAExact := by
  unfold rateAExact
  exact mul_pos (by norm_num) cohRefined_pos

theorem rateAExact_gt : (3832962809700 : ℝ) < rateAExact := by
  unfold rateAExact
  have h := lt_cohRefined
  linarith

theorem rateAExact_lt : rateAExact < 3892321200000 := by
  unfold rateAExact
  have h := cohRefined_lt
  linarith

theorem one_le_rateAExact : 1 ≤ rateAExact := by
  have h := rateAExact_gt
  linarith

theorem one_le_bExact : (1 : ℝ) ≤ bExact := by
  norm_num [bExact]

theorem oneThirtyNine_mul_rateAExact_lt_rateA : 139 * rateAExact < rateA := by
  rw [rateA_eq]
  have h := rateAExact_lt
  linarith

theorem qUnivExact_pos : 0 < qUnivExact := by
  unfold qUnivExact
  have := rateAExact_pos
  positivity

theorem one_div_7785G_lt_qUnivExact : (1 : ℝ) / 7785000000000 < qUnivExact := by
  unfold qUnivExact
  have h := rateAExact_lt
  have hpos := rateAExact_pos
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem one_div_eight_trillion_lt_qUnivExact : (1 : ℝ) / (8 * 10 ^ 12) < qUnivExact :=
  (by norm_num : (1 : ℝ) / (8 * 10 ^ 12) < 1 / 7785000000000).trans one_div_7785G_lt_qUnivExact

/-- Every rate `0 ≤ x ≤ qUnivExact` satisfies all three smallness hypotheses of `MalBound`
without multiplying `rateAExact` and `bExact`. -/
theorem rates_of_le_qUnivExact {x : ℝ} (hx : 0 ≤ x) (hle : x ≤ qUnivExact) :
    x ≤ 1 ∧ rateAExact * x ≤ 1 / 2 ∧ 3360 * (bExact * (2 * x)) ≤ 1 := by
  have hgt := rateAExact_gt
  have hpos := rateAExact_pos
  have hax : rateAExact * x ≤ 1 / 2 := by
    unfold qUnivExact at hle
    rw [le_div_iff₀ (by positivity)] at hle
    linarith
  have hx_ub : x ≤ 1 / (2 * 3832962809700) := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  refine ⟨by linarith, hax, ?_⟩
  norm_num [bExact]
  linarith

/-- Arithmetic helper for one level of `jlevelW`, with powers abstracted as scalar variables. -/
private theorem nextW_arith_exact_aux {c ω p0 p pcomb : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω)
    (hac : rateAExact * c ≤ 1) (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p) (hpcomb1 : 1 ≤ pcomb)
    (hc1_le : p - 1 ≤ 3602 * c) (hcomb_le : pcomb - 1 ≤ 64818 * c)
    (hprod_eq : p0 * p ^ 17 = pcomb) :
    0 ≤ p - 1 ∧ 0 ≤ (1 + ω) * p0 - 1 ∧ p - 1 ≤ 1 / 300000 ∧
      cohRefined * (p - 1) ^ 2 ≤ rateAExact * c ^ 2 ∧
      0 ≤ (1 + ((1 + ω) * p0 - 1)) * (1 + (p - 1)) ^ 17 * (1 + cohRefined * (p - 1) ^ 2) - 1 ∧
      (1 + ((1 + ω) * p0 - 1)) * (1 + (p - 1)) ^ 17 * (1 + cohRefined * (p - 1) ^ 2) - 1 ≤
        (1 + ω) * (1 + bStepExact * c) - 1 := by
  have hgt := rateAExact_gt
  have hc_ub : c ≤ 1 / 3832962809700 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith only [hc, hac, hgt]
  have hc1_nonneg : 0 ≤ p - 1 := by linarith only [hp1]
  have hω1_nonneg : 0 ≤ (1 + ω) * p0 - 1 := by nlinarith only [hω, hp0]
  have hc1_small : p - 1 ≤ 1 / 300000 := by linarith only [hc1_le, hc_ub]
  have hcc : cohRefined * (p - 1) ^ 2 ≤ rateAExact * c ^ 2 := by
    have hsq : (p - 1) ^ 2 ≤ (3602 * c) ^ 2 := pow_le_pow_left₀ hc1_nonneg hc1_le 2
    calc cohRefined * (p - 1) ^ 2
        ≤ cohRefined * (3602 * c) ^ 2 := mul_le_mul_of_nonneg_left hsq cohRefined_pos.le
      _ = rateAExact * c ^ 2 := by unfold rateAExact; ring
  have hq : cohRefined * (p - 1) ^ 2 ≤ c := by
    have hrc2 : rateAExact * c ^ 2 ≤ c := by
      have : rateAExact * c ^ 2 = (rateAExact * c) * c := by ring
      rw [this]
      nlinarith only [hc, hac]
    exact hcc.trans hrc2
  have hq0 : 0 ≤ cohRefined * (p - 1) ^ 2 := mul_nonneg cohRefined_pos.le (sq_nonneg _)
  have hprod_le : pcomb * (1 + cohRefined * (p - 1) ^ 2) ≤ 1 + bStepExact * c := by
    have h1 : pcomb ≤ 1 + 64818 * c := by linarith only [hcomb_le]
    have h2 : pcomb * (1 + cohRefined * (p - 1) ^ 2) ≤ (1 + 64818 * c) * (1 + c) :=
      mul_le_mul h1 (by linarith only [hq]) (by linarith only [hq0]) (by linarith only [hc])
    have h3 : (1 + 64818 * c) * (1 + c) ≤ 1 + bStepExact * c := by
      unfold bStepExact
      nlinarith only [hc, hc_ub]
    exact h2.trans h3
  have he : (1 + ((1 + ω) * p0 - 1)) * (1 + (p - 1)) ^ 17 * (1 + cohRefined * (p - 1) ^ 2) - 1 =
      (1 + ω) * (pcomb * (1 + cohRefined * (p - 1) ^ 2)) - 1 := by
    calc (1 + ((1 + ω) * p0 - 1)) * (1 + (p - 1)) ^ 17 * (1 + cohRefined * (p - 1) ^ 2) - 1
        = (1 + ω) * (p0 * p ^ 17 * (1 + cohRefined * (p - 1) ^ 2)) - 1 := by ring
      _ = _ := by rw [hprod_eq]
  refine ⟨hc1_nonneg, hω1_nonneg, hc1_small, hcc, ?_, ?_⟩
  · rw [he]
    have hge1 : 1 ≤ pcomb * (1 + cohRefined * (p - 1) ^ 2) :=
      one_le_mul_of_one_le_of_one_le hpcomb1 (by linarith only [hq0])
    nlinarith only [hω, hge1]
  · rw [he]
    nlinarith only [hω, hprod_le]

/-- Tight one-level arithmetic for `jlevelW` with `rateAExact` and `bStepExact = 64820`. -/
theorem nextW_arith_exact {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω) (hac : rateAExact * c ≤ 1) :
    0 ≤ (1 + c) ^ (fillJ + 1) - 1 ∧ 0 ≤ (1 + ω) * (1 + c) ^ fillJ - 1 ∧
      (1 + c) ^ (fillJ + 1) - 1 ≤ 1 / 300000 ∧
      cohRefined * ((1 + c) ^ (fillJ + 1) - 1) ^ 2 ≤ rateAExact * c ^ 2 ∧
      0 ≤ (1 + ((1 + ω) * (1 + c) ^ fillJ - 1)) * (1 + ((1 + c) ^ (fillJ + 1) - 1)) ^ 17 *
          (1 + cohRefined * ((1 + c) ^ (fillJ + 1) - 1) ^ 2) - 1 ∧
      (1 + ((1 + ω) * (1 + c) ^ fillJ - 1)) * (1 + ((1 + c) ^ (fillJ + 1) - 1)) ^ 17 *
          (1 + cohRefined * ((1 + c) ^ (fillJ + 1) - 1) ^ 2) - 1 ≤
        (1 + ω) * (1 + bStepExact * c) - 1 := by
  have hgt := rateAExact_gt
  have hc_ub : c ≤ 1 / 3832962809700 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith only [hc, hac, hgt]
  have hc1_le : (1 + c) ^ (fillJ + 1) - 1 ≤ 3602 * c := by
    change (1 + c) ^ 3601 - 1 ≤ 3602 * c
    have h := one_add_pow_sub_one_le_succ 3601 hc (by push_cast; linarith only [hc, hc_ub])
    push_cast at h
    exact h.trans_eq (by ring)
  have h64817 : (1 + c) ^ 64817 - 1 ≤ 64818 * c := by
    have h := one_add_pow_sub_one_le_succ 64817 hc (by push_cast; linarith only [hc, hc_ub])
    push_cast at h
    exact h.trans_eq (by ring)
  have hprod_eq : (1 + c) ^ fillJ * ((1 + c) ^ (fillJ + 1)) ^ 17 = (1 + c) ^ 64817 := by
    rw [← pow_mul, ← pow_add]
    rfl
  exact nextW_arith_exact_aux hc hω hac (one_le_pow₀ (by linarith only [hc]))
    (one_le_pow₀ (by linarith only [hc])) (one_le_pow₀ (by linarith only [hc]))
    hc1_le h64817 hprod_eq

/-- **Lemma 15.7 for one level with waits, exact-coefficient refined pairs**:
rates `(c, ω)` give `(rateAExact * c ^ 2, (1 + ω) (1 + 64820 c) - 1)` under `rateAExact * c ≤ 1`. -/
theorem isLocallyBounded_jbad_fillW_exact {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R]
    [DecidableEq R] {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (lv : JLevel A R)
    (hg : LateMagic.JGood A lv) (τ : lv.next.B.L → ℕ)
    (hτ : ∀ s, ∀ F : Finset (lv.next.fillW τ).B.L, (∀ x ∈ F, wattr lv.next.B.prog τ x = s) →
      F.card ≤ fillJ)
    (Wt : Finset (lv.next.fillW τ).B.L → E) {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω)
    (hac : rateAExact * c ≤ 1) (hW : IsLocallyBounded Wt (rate2 (lv.next.fillW τ) c ω)) :
    IsLocallyBounded
      (fun Ω : Finset lv.B.L =>
        ∑ Φ with jbad lv (Φ.image (wattr lv.next.B.prog τ)) = Ω, Wt Φ)
      (rate2 lv (rateAExact * c ^ 2) ((1 + ω) * (1 + bStepExact * c) - 1)) := by
  have h1 := isLocallyBounded_wattr_fillW lv.next τ (K := fillJ) (Wt := Wt) hτ hc hω hW
  obtain ⟨hc₁0, hω₁, hsm, hcc, hω0, hωω⟩ := nextW_arith_exact hc hω hac
  have h2 := isLocallyBounded_jbad_refined lv hg hc₁0 hω₁ hsm h1
  have he : (fun Ω : Finset lv.B.L =>
      ∑ Φ with jbad lv (Φ.image (wattr lv.next.B.prog τ)) = Ω, Wt Φ) =
      fun Ω => ∑ Ψ with jbad lv Ψ = Ω, ∑ Φ with Φ.image (wattr lv.next.B.prog τ) = Ψ, Wt Φ :=
    funext fun Ω =>
      BitTower.sum_filter_comp_eq (fun Φ => Φ.image (wattr lv.next.B.prog τ)) (jbad lv) Wt Ω
  rw [he]
  exact h2.mono_rate (rate2_nonneg _ (mul_nonneg cohRefined_pos.le (sq_nonneg _)) hω0)
    (rate2_le_rate2 _ hcc hωω)

/-- **Lemma 15.7 for one level of `jlevelW`, exact-coefficient refined pairs**:
`139.7×` sharper ordinary rate and `4.00×` sharper register rate than `isLocallyBounded_jbadW`. -/
theorem isLocallyBounded_jbadW_exact {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R]
    [DecidableEq R] {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜) {E : Type u} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (Wt : Finset (jlevelW M (n + 1)).B.L → E) {c ω : ℝ}
    (hc : 0 ≤ c) (hω : 0 ≤ ω) (hac : rateAExact * c ≤ 1)
    (hW : IsLocallyBounded Wt (rate2 (jlevelW M (n + 1)) c ω)) :
    IsLocallyBounded
      (fun Ω : Finset (jlevelW M n).B.L =>
        ∑ Φ with jbadW (jlevelW M n) (jtimeW M n) Φ = Ω, Wt Φ)
      (rate2 (jlevelW M n) (rateAExact * c ^ 2) ((1 + ω) * (1 + bStepExact * c) - 1)) :=
  isLocallyBounded_jbad_fillW_exact (jlevelW M n) (SMagic.jgood_levelW M n)
    ((jlevelW M n).injTime (jtimeW M n)) (fun s F hF => by
      classical
      refine (card_le_card fun x hx => ?_).trans (card_fibre_nextW_le M n s)
      exact mem_filter.mpr ⟨mem_univ _, hF x hx⟩) Wt hc hω hac hW

/-- One-level `levelJW` bound with `rateAExact` and `bStepExact = 64820`. -/
theorem isLocallyBounded_levelJW_exact {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R]
    [DecidableEq R] {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜) {E : Type u} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (Wt : Finset (jlevelW M (n + 1)).B.L → E) {c ω : ℝ}
    (hc : 0 ≤ c) (hω : 0 ≤ ω) (hac : rateAExact * c ≤ 1)
    (hW : IsLocallyBounded Wt (rate2 (jlevelW M (n + 1)) c ω)) :
    IsLocallyBounded (levelJW M n Wt)
      (rate2 (jlevelW M n) (rateAExact * c ^ 2) ((1 + ω) * (1 + bStepExact * c) - 1)) :=
  isLocallyBounded_jbadW_exact M n Wt hc hω hac hW

/-- Tight level-`0` arithmetic: because `4 ≤ r`, `(1 + c) ^ (N + 1) - 1 ≤ N * (r * c)` without any
spurious factor of `4`. -/
theorem jpushW_base_arith_exact {c ω r u : ℝ} {N : ℕ} (hc : 0 ≤ c) (hω : 0 ≤ ω) (hu : 0 ≤ u)
    (hr : 4 ≤ r) (hN : 1 ≤ N) (hNrc : N * (r * c) ≤ 1) :
    (1 + c) ^ (N + 1) - 1 ≤ N * (r * c) ∧
      (1 + ω) * (1 + c) ^ N - 1 ≤ (1 + ω) * (1 + u) * (1 + N * (r * c)) - 1 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNc : ((N : ℝ) + 1) * c ≤ 1 / 2 := by
    have h1 : (4 : ℝ) * ((N : ℝ) * c) ≤ (N : ℝ) * (r * c) := by
      have : 0 ≤ (N : ℝ) * c := by positivity
      nlinarith
    have h2 : ((N : ℝ) + 1) * c ≤ 2 * ((N : ℝ) * c) := by nlinarith
    linarith
  have h1 := one_add_pow_sub_one_le (N + 1) hc (by push_cast; linarith)
  push_cast at h1
  have h2 : (1 + c) ^ N ≤ (1 + c) ^ (N + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ N)
  have h3 : (1 + c) ^ (N + 1) - 1 ≤ (N : ℝ) * (r * c) := by
    have h4 : 2 * (((N : ℝ) + 1) * c) ≤ 4 * ((N : ℝ) * c) := by nlinarith
    have h5 : 4 * ((N : ℝ) * c) ≤ (N : ℝ) * (r * c) := by
      have : 0 ≤ (N : ℝ) * c := by positivity
      nlinarith
    linarith
  refine ⟨h3, ?_⟩
  have h4 : 0 ≤ (N : ℝ) * (r * c) := by positivity
  have h5 : (1 + c) ^ N ≤ (1 + u) * (1 + (N : ℝ) * (r * c)) := by nlinarith
  nlinarith

/-- Tight induction-step arithmetic with envelope `3 * b * c` (closing for `r * c ≤ 1 / 2` and
`b * c ≤ 1 / 10`). -/
theorem jpushW_step_arith_exact {c ω r b Y : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω) (hb : 0 ≤ b)
    (hY : 0 ≤ Y) (hrc : r * c ≤ 1 / 2) (hbc : b * c ≤ 1 / 10) :
    (1 + ((1 + ω) * (1 + b * c) - 1)) * (1 + 3 * b * (r * c ^ 2)) * (1 + Y) - 1 ≤
      (1 + ω) * (1 + 3 * b * c) * (1 + Y) - 1 := by
  have hbc0 : 0 ≤ b * c := mul_nonneg hb hc
  have h : (1 + b * c) * (1 + 3 * b * (r * c ^ 2)) ≤ 1 + 3 * b * c := by
    have e : 3 * b * (r * c ^ 2) = 3 * (r * c) * (b * c) := by ring
    rw [e]
    nlinarith [mul_nonneg hbc0 hbc0]
  have e2 : (1 + ((1 + ω) * (1 + b * c) - 1)) * (1 + 3 * b * (r * c ^ 2)) * (1 + Y) =
      (1 + ω) * (1 + Y) * ((1 + b * c) * (1 + 3 * b * (r * c ^ 2))) := by ring
  have e3 : (1 + ω) * (1 + 3 * b * c) * (1 + Y) = (1 + ω) * (1 + Y) * (1 + 3 * b * c) := by ring
  rw [e2, e3]
  have : 0 ≤ (1 + ω) * (1 + Y) := by positivity
  nlinarith

/-- Inductive concatenation of `jlevelW` with exact `rateAExact` (no `16 *` factor) and
`3 * bStepExact` register-rate envelope, for `rateAExact * c ≤ 1 / 2`. -/
theorem isLocallyBounded_jpushW_rateAExact {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R]
    [DecidableEq R] {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜) {E : Type u} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ∀ (n : ℕ) (Wt : Finset (jlevelW M n).B.L → E) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω →
      rateAExact * c ≤ 1 / 2 →
      (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * c) ^ 2 ^ n ≤ 1 →
      IsLocallyBounded Wt (rate2 (jlevelW M n) c ω) →
      IsLocallyBounded (jpushW M n Wt)
        (rate2 (jlev0 M) ((Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * c) ^ 2 ^ n)
          ((1 + ω) * (1 + 3 * bStepExact * c) *
            (1 + (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * c) ^ 2 ^ n) - 1)) := by
  have hgt := rateAExact_gt
  have hpos := rateAExact_pos
  intro n
  induction n with
  | zero =>
    intro Wt c ω hc hω hrc hN hW
    rw [pow_zero, pow_one] at hN ⊢
    have h := isLocallyBounded_wattr_fillW (jlev0 M) (jtime0 M)
      (K := Fintype.card (jlevelW M 0).B.L) (Wt := Wt) (fun _ F _ => card_le_univ F) hc hω hW
    have h0 : 1 ≤ (1 + c) ^ Fintype.card (jlevelW M 0).B.L := one_le_pow₀ (by linarith)
    have h0' : 1 ≤ (1 + c) ^ (Fintype.card (jlevelW M 0).B.L + 1) := one_le_pow₀ (by linarith)
    refine h.mono_rate (rate2_nonneg _ (by linarith) (by nlinarith)) fun l => ?_
    have hN1 : 1 ≤ Fintype.card (jlevelW M 0).B.L :=
      Fintype.card_pos_iff.mpr ⟨(Sum.inl l : (jlevelW M 0).B.L)⟩
    have hb0 : (0 : ℝ) ≤ bStepExact := by norm_num [bStepExact]
    obtain ⟨h1, h2⟩ := jpushW_base_arith_exact hc hω (u := 3 * bStepExact * c) (by positivity)
      (by linarith) hN1 hN
    exact rate2_le_rate2 _ h1 h2 l
  | succ n ih =>
    intro Wt c ω hc hω hrc hN hW
    have hac : rateAExact * c ≤ 1 := by linarith
    have hstep := isLocallyBounded_jbadW_exact M n Wt hc hω hac hW
    have hX : (rateAExact * (rateAExact * c ^ 2)) ^ 2 ^ n = (rateAExact * c) ^ 2 ^ (n + 1) := by
      rw [show rateAExact * (rateAExact * c ^ 2) = (rateAExact * c) ^ 2 by ring, ← pow_mul,
        pow_succ']
    have hrc0 : 0 ≤ rateAExact * c := by positivity
    have hb0 : (0 : ℝ) ≤ bStepExact := by norm_num [bStepExact]
    have hbc0 : 0 ≤ bStepExact * c := mul_nonneg hb0 hc
    have hω' : 0 ≤ (1 + ω) * (1 + bStepExact * c) - 1 := by nlinarith only [hω, hbc0]
    have h := ih _ (c := rateAExact * c ^ 2) (by positivity) hω'
      (by rw [show rateAExact * (rateAExact * c ^ 2) = (rateAExact * c) ^ 2 by ring]; nlinarith)
      (by rw [hX]; exact hN) hstep
    have he : jpushW M (n + 1) Wt = jpushW M n
        (fun Ω => ∑ Φ with jbadW (jlevelW M n) (jtimeW M n) Φ = Ω, Wt Φ) := by
      funext Ω
      exact BitTower.sum_filter_comp_eq (jbadW (jlevelW M n) (jtimeW M n)) (jbadToW M n) Wt Ω
    rw [he]
    rw [hX] at h
    have hY : 0 ≤ (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * c) ^ 2 ^ (n + 1) := by
      positivity
    refine h.mono_rate (rate2_nonneg _ hY (by
      have : 1 ≤ (1 + ((1 + ω) * (1 + bStepExact * c) - 1)) *
          (1 + 3 * bStepExact * (rateAExact * c ^ 2)) := by
        refine one_le_mul_of_one_le_of_one_le (by linarith) ?_
        have : 0 ≤ 3 * bStepExact * (rateAExact * c ^ 2) := by positivity
        linarith
      nlinarith)) (rate2_le_rate2 _ le_rfl ?_)
    have hbc : bStepExact * c ≤ 1 / 10 := by
      unfold bStepExact
      nlinarith
    exact jpushW_step_arith_exact hc hω hb0 hY hrc hbc

/-- **Lemma 15.7 for the scheduled universal tower with magic states, explicit exact-coefficient
constants**: `a = rateAExact < 3.9 × 10¹²` and `b = bExact = 388920`, under `rateAExact * c ≤ 1 / 2`
and `N (rateAExact * c) ^ (2 ^ n) ≤ 1`. -/
theorem isLocallyBounded_jpushW_exact {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R]
    [DecidableEq R] {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜) {E : Type u} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (Wt : Finset (jlevelW M n).B.L → E) {c ω : ℝ}
    (hc : 0 ≤ c) (hω : 0 ≤ ω) (hω1 : ω ≤ 1) (hac : rateAExact * c ≤ 1 / 2)
    (hN : (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * c) ^ 2 ^ n ≤ 1)
    (hW : IsLocallyBounded Wt (rate2 (jlevelW M n) c ω)) :
    IsLocallyBounded (jpushW M n Wt)
      (rate2 (jlev0 M) ((Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * c) ^ 2 ^ n)
        (bExact * (ω + c + (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * c) ^ 2 ^ n))) := by
  have hgt := rateAExact_gt
  have hpos := rateAExact_pos
  have h := isLocallyBounded_jpushW_rateAExact M n Wt hc hω hac hN hW
  set y := (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * c) ^ 2 ^ n with hydef
  set u := 3 * bStepExact * c with hudef
  have hy0 : 0 ≤ y := by positivity
  have hb0 : (0 : ℝ) ≤ bStepExact := by norm_num [bStepExact]
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    rw [hudef]
    unfold bStepExact
    nlinarith
  refine h.mono_rate (rate2_nonneg _ hy0 (by
    have : 1 ≤ (1 + ω) * (1 + u) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    nlinarith)) (rate2_le_rate2 _ le_rfl ?_)
  have e : (1 + ω) * (1 + u) * (1 + y) - 1 = ω + u + y + ω * u + ω * y + u * y + ω * u * y := by
    ring
  have h1 : ω * u ≤ u := mul_le_of_le_one_left hu0 hω1
  have h2 : ω * y ≤ y := mul_le_of_le_one_left hy0 hω1
  have h3 : u * y ≤ y := mul_le_of_le_one_left hy0 hu1
  have h4 : ω * u * y ≤ y := by
    have : ω * u ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left hy0 this
  rw [e]
  have hstep : ω + u + y + ω * u + ω * y + u * y + ω * u * y ≤ ω + 2 * u + 4 * y := by
    linarith only [h1, h2, h3, h4]
  rw [hudef] at hstep
  have hlin : ω + 2 * (3 * bStepExact * c) + 4 * y ≤ bExact * (ω + c + y) := by
    unfold bExact bStepExact
    linarith only [hω, hc, hy0]
  exact hstep.trans hlin

/-! ### Explicit `malBound`, `RwFactor`, and `WordLevel` (`rateAExact`, `bExact`, `qUnivExact`) -/

/-- Explicit malignant-set bound for `jpushW` with `rateAExact` and `bExact`. -/
theorem norm_sum_jpushW_malSet_le_exact {Out Rm : Type} [Fintype Rm] [DecidableEq Rm]
    {A : FCircuit Out} {M : MagicIn A Rm} {r : ℕ}
    {Λ : Listing (compW A M (Fac.depth r))} {𝓜 : Type}
    [SMagic 𝓜 (relist (compW A M (Fac.depth r)) Λ) (Rm × (Fac.depth r).Lv)] {S : 𝓜}
    (hS : IsLeafReg A M (Fac.depth r) S) (n : ℕ) {E : Type u} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Wt : Finset (jlevelW S n).B.L → E} {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hax : rateAExact * x ≤ 1 / 2)
    (hN : (Fintype.card (jlevelW S 0).B.L : ℝ) * (rateAExact * x) ^ 2 ^ n ≤ 1)
    (hW : IsLocallyBounded Wt (fun _ => x)) :
    ‖∑ Φ : Finset (compW A M (Fac.depth r)).C.L with ∃ T ∈ malSet A M (Fac.depth r), T ⊆ Φ,
        jpushW S n Wt Φ‖ ≤
      malBound rateAExact bExact (Fintype.card (jlevelW S 0).B.L)
        (Fintype.card (comp A M (Fac.depth r)).C.L) (Fintype.card Rm) r n x := by
  have hP := isLocallyBounded_jpushW_exact S n Wt hx hx hx1 hax hN
    (IsLocallyBounded.mono_rate hW (fun _ => hx) fun l => by
      unfold rate2
      split_ifs <;> exact le_rfl)
  have hc : 0 ≤ (Fintype.card (jlevelW S 0).B.L : ℝ) * (rateAExact * x) ^ 2 ^ n := by
    have := rateAExact_pos
    positivity
  rw [← two_mul] at hP
  have e : ∀ c ω : ℝ, rate2 (jlev0 S) c ω = rate2 (jlevel (compMagic A M (Fac.depth r)) 0) c ω :=
    fun c ω => by
      have hwl : (jlev0 S).wl = (jlevel (compMagic A M (Fac.depth r)) 0).wl := hS.wl
      funext l
      unfold rate2
      rw [hwl]
      rfl
  rw [e] at hP
  exact norm_sum_malSet_le A M r hc (by have := one_le_bExact; positivity) hP

/-- Explicit bad-path norm bound with `rateAExact` and `bExact`. -/
theorem norm_sum_not_goodW_le_exact {Out Rm : Type} [Fintype Rm] [DecidableEq Rm]
    {A : FCircuit Out} {M : MagicIn A Rm} {r : ℕ}
    {Λ : Listing (compW A M (Fac.depth r))} {𝓜 : Type}
    [SMagic 𝓜 (relist (compW A M (Fac.depth r)) Λ) (Rm × (Fac.depth r).Lv)] {S : 𝓜}
    (hS : IsLeafReg A M (Fac.depth r) S) (n : ℕ) {E : Type u} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Wt : Finset (jlevelW S n).B.L → E} {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hax : rateAExact * x ≤ 1 / 2)
    (hN : (Fintype.card (jlevelW S 0).B.L : ℝ) * (rateAExact * x) ^ 2 ^ n ≤ 1)
    (hW : IsLocallyBounded Wt (fun _ => x)) :
    ‖∑ Ω with ¬ goodW A M (Fac.depth r) S n Ω, Wt Ω‖ ≤
      malBound rateAExact bExact (Fintype.card (jlevelW S 0).B.L)
        (Fintype.card (comp A M (Fac.depth r)).C.L) (Fintype.card Rm) r n x := by
  refine (congrArg norm ?_).trans_le (norm_sum_jpushW_malSet_le_exact hS n hx hx1 hax hN hW)
  let dec : DecidablePred fun Φ : Finset (compW A M (Fac.depth r)).C.L =>
      ∃ T ∈ malSet A M (Fac.depth r), T ⊆ Φ := fun Φ => inferInstance
  refine Eq.trans ?_ (@SMagic.sum_jpushW _ _ _ _ _ _ _ _ _ S n Wt
    (fun Φ : Finset (compW A M (Fac.depth r)).C.L => ∃ T ∈ malSet A M (Fac.depth r), T ⊆ Φ)
    dec).symm
  exact sum_congr (@filter_congr _ (fun Ω => ¬ goodW A M (Fac.depth r) S n Ω)
    (fun Ω => ∃ T ∈ malSet A M (Fac.depth r), T ⊆ jbadToW S n Ω) _
    (fun Ω => dec (jbadToW S n Ω)) _ fun Ω _ => not_not) fun _ _ => rfl

/-- **Outcome distribution of a locally bounded family of fault-path operators with feed-forward,
explicit exact-coefficient constants `rateAExact` and `bExact`** (removes the existential
quantifier from `QHam.exists_statDist_of_isFFFaultFamily`). -/
theorem statDist_of_isFFFaultFamily_exact {Out Rm : Type} [Fintype Out] [DecidableEq Out]
    [Fintype Rm] [DecidableEq Rm] {A : FCircuit Out} {M : MagicIn A Rm} {r : ℕ}
    {Λ : Listing (compW A M (Fac.depth r))} {𝓜 : Type}
    [SMagic 𝓜 (relist (compW A M (Fac.depth r)) Λ) (Rm × (Fac.depth r).Lv)] {S : 𝓜}
    (hS : IsLeafReg A M (Fac.depth r) S) (n : ℕ) {H₀ : Type u} [NormedAddCommGroup H₀]
    [NormedSpace ℂ H₀] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {W : ((compW A M (Fac.depth r)).C.L → Bool) → Finset (SMagic.lvn S n).B.L →
      H₀ →L[ℂ] StateSp (Cfg (SMagic.lvn S n).B.L (SMagic.lvn S n).B.Q) H} {p : ℝ}
    (hW : IsFFFaultFamily (SMagic.lvn S n) (isoM (jlevelW S n).ι *ᵥ tT) W (fun _ => p))
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hap : rateAExact * p ≤ 1 / 2)
    (hN : (Fintype.card (jlevelW S 0).B.L : ℝ) * (rateAExact * p) ^ 2 ^ n ≤ 1)
    (h₀ : H₀) (h1 : ‖h₀‖ ≤ 1)
    (hn : ∀ g, IsCausalMap (relist (compW A M (Fac.depth r)) Λ) g →
      ‖(∑ Φ, ffFam (SMagic.lvn S n) g W Φ) h₀‖ = 1)
    (e : ℝ) (he : e = malBound rateAExact bExact (Fintype.card (jlevelW S 0).B.L)
      (Fintype.card (comp A M (Fac.depth r)).C.L) (Fintype.card Rm) r n p) :
    statDist (outDistQ (fun q => (compW A M (Fac.depth r)).C.readout
        ((SMagic.lvn S n).dec (regRec (SMagic.lvn S n).B.prog q.1)))
        ((∑ Φ, ffFam (SMagic.lvn S n) id W Φ) h₀))
      (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) := by
  have hg : IGood _ (SMagic.lvn S n) := (SMagic.jgood_levelW S n).igood isDensity_sigmaT
  exact statDist_ffFam_le hg hW (hd := Classical.decPred _)
    (gram_pair_rw hS (Fac.outputPair_depth r) n) h1 hn fun g hc =>
      (norm_sum_not_goodW_le_exact hS n hp hp1 hap hN (hW.bound g hc)).trans_eq he.symm

/-- Number of distillation rounds and tower levels for a word at every rate `0 ≤ x ≤ qUnivExact`. -/
theorem exists_rounds_level_word_exact {ι : Type} [Fintype ι] [DecidableEq ι] {x δ : ℝ}
    (hx : 0 ≤ x) (h : x ≤ qUnivExact) (hδ : 0 < δ) (gl : List (RGate ι)) :
    ∃ r n₀ : ℕ, ∀ n ≥ n₀,
      Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        x ≤ 1 ∧ rateAExact * x ≤ 1 / 2 ∧
        (Fintype.card (wlev gl r 0).B.L : ℝ) * (rateAExact * x) ^ 2 ^ n ≤ 1 ∧
        0 ≤ wordBound rateAExact bExact gl r n x ∧
        wordBound rateAExact bExact gl r n x ^ 2 ≤ δ ∧
        wordBound rateAExact bExact gl r n x *
          (2 + 2 * wordBound rateAExact bExact gl r n x) ≤ δ := by
  obtain ⟨h1, h2, h3⟩ := rates_of_le_qUnivExact hx h
  obtain ⟨r, hr⟩ := exists_rounds_forall_level rateAExact_pos.le
    (by have := one_le_bExact; linarith) hx h2 h3 hδ (Fintype.card (TIdx gl.get))
  obtain ⟨n₀, hn₀⟩ := hr (Fintype.card (wlev gl r 0).B.L)
    (Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L)
  exact ⟨r, n₀, fun n hn => ⟨card_wlev_le gl r n, h1, h2, hn₀ n hn⟩⟩

/-- Closed-form number of distillation rounds and tower level for a word at every rate
`0 ≤ x ≤ qUnivExact`, with explicit `quadBound K 29`. -/
theorem exists_rounds_level_word_le_exact : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
      (Fintype.card (wlev gl r n).B.L : ℝ) ≤ quadBound K 29 (gl.length + 2 * Fintype.card ι) δ ∧
      (δ ≤ 1 → ∀ {x : ℝ}, 0 ≤ x → x ≤ qUnivExact → x ≤ 1 ∧ rateAExact * x ≤ 1 / 2 ∧
        (Fintype.card (wlev gl r 0).B.L : ℝ) * (rateAExact * x) ^ 2 ^ n ≤ 1 ∧
          wordBound rateAExact bExact gl r n x *
            (2 + 2 * wordBound rateAExact bExact gl r n x) ≤ δ) := by
  obtain ⟨K, hK, hrn⟩ := exists_rounds_level_le one_le_bExact
  refine ⟨K, hK, fun {ι} _ _ gl δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hacc⟩ := hrn gl.length (Fintype.card ι) hδ
  refine ⟨r, n, le_trans (by exact_mod_cast card_wlev_le gl r n) hsz, fun hδ1 x hx hxT => ?_⟩
  obtain ⟨hr, hlev⟩ := hacc hδ1
  obtain ⟨h1, h2, h3⟩ := rates_of_le_qUnivExact hx hxT
  have hN₀ : (Fintype.card (wlev gl r 0).B.L : ℝ) ≤
      3 * (locB r gl.length (Fintype.card ι) : ℝ) ^ 2 := by
    have h := card_wlev_le gl r 0
    rw [pow_zero, one_mul] at h
    exact_mod_cast h
  have hN : Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L ≤
      locB r gl.length (Fintype.card ι) := by
    have := QCohU.card_comp_ccirc_le gl r
    unfold locB
    exact_mod_cast this
  obtain ⟨hn1, hn2, hn3⟩ := hlev _ (rateAExact * x) _
    (mul_nonneg rateAExact_pos.le hx) h2 (Nat.cast_nonneg _) hN₀ hN
  exact ⟨h1, h2, hn3, (malBound_le rateAExact_pos.le (by have := one_le_bExact; linarith) hx h3
    hδ.le hδ1 hn1 hn2 (hr _ (card_TIdx_le gl.get))).2.2⟩

/-! ### Universal Lemma 15.7 and Theorem 15.5 with explicit exact-coefficient thresholds -/

/-- **Lemma 15.7 for `n` levels of concatenation of a universal circuit, explicit exact-coefficient
constants** (`a = rateAExact`, `b = bExact = 388920`, under `rateAExact * p ≤ 1 / 2`). Removes the
existential constants from `QHam.exists_uniformTowerReduction_univ`. -/
theorem exists_uniformTowerReduction_univ_exact {Out : Type} {A : FCircuit Out} {R : Type}
    [Fintype R] [DecidableEq R] (M : MagicIn A R) (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (A.C.L → Bool) → ((Cfg (jlevelW M n).B.L (jlevelW M n).B.Q → ℂ) →ₗ[ℂ]
        (Cfg (jlevel M 0).B.L (jlevel M 0).B.Q × J → ℂ))),
      ∀ {σ : Matrix (R → F2) (R → F2) ℂ}, IsDensity σ →
      ∃ hDec : IsFFDecoder ((jlevelW M n).toI σ) ((jlevel M 0).toI σ) (inpR (jlevelW M n).ι)
        (inpR (jlevel M 0).ι) (jbadToW M n) (fun κ => towerRecW M κ n) J Dec,
      ∀ {H₀ : Type u} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] {H : Type u}
        [NormedAddCommGroup H] [InnerProductSpace ℂ H] {φ : (R → F2) → ℂ}
        {W : (A.C.L → Bool) → Finset (jlevelW M n).B.L →
          H₀ →L[ℂ] StateSp (Cfg (jlevelW M n).B.L (jlevelW M n).B.Q) H} {p : ℝ},
        IsFFFaultFamily ((jlevelW M n).toI σ) (inpR (jlevelW M n).ι φ) W (fun _ => p) →
        0 ≤ p → p ≤ 1 → rateAExact * p ≤ 1 / 2 →
        (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * p) ^ 2 ^ n ≤ 1 →
        IsFFFaultFamily ((jlevel M 0).toI σ) (inpR (jlevel M 0).ι φ) (hDec.fam W)
            (rate2 (jlevel M 0) ((Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * p) ^ 2 ^ n)
              (bExact * (2 * p +
                (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * p) ^ 2 ^ n))) ∧
          ∀ g, IsCausalMap A g → ∀ h₀ : H₀,
            ‖(∑ Ω, ffFam ((jlevel M 0).toI σ) g (hDec.fam W) Ω) h₀‖ =
                ‖(∑ Φ, ffFam ((jlevelW M n).toI σ) g W Φ) h₀‖ ∧
              ∀ κ, outDistQ (fun y => (((jlevel M 0).toI σ).withCtrl g).dec
                    (regRec (jlevel M 0).B.prog y.1))
                  ((∑ Ω, ffFam ((jlevel M 0).toI σ) g (hDec.fam W) Ω) h₀) κ =
                outDistQ (fun y => (((jlevelW M n).toI σ).withCtrl g).dec
                    (regRec (jlevelW M n).B.prog y.1))
                  ((∑ Φ, ffFam ((jlevelW M n).toI σ) g W Φ) h₀) κ := by
  obtain ⟨J, hJ, Dec, hD⟩ := exists_towerFFDecoder M n
  refine ⟨J, hJ, Dec, fun {σ} hσ => ⟨hD σ, ?_⟩⟩
  intro H₀ _ _ H _ _ φ W p hW hp hp1 hap hN
  have hg' := (jgood_levelW M n).igood hσ
  have hg := (jgood_level M 0).igood hσ
  refine ⟨⟨fun κ Ω h₀ => (hD σ).fam_mem (φ := φ) hW.mem κ Ω h₀, fun g hc => ?_⟩, fun g hc h₀ =>
    ⟨(hD σ).norm_sum_ffFam_fam hg' hg hc W h₀, (hD σ).outDistQ_sum_ffFam_fam hg' hg hc W h₀⟩⟩
  refine (hD σ).isLocallyBounded_fam hg' hg hc W ?_
  have hW' : IsLocallyBounded (ffFam ((jlevelW M n).toI σ) g W) (rate2 (jlevelW M n) p p) := by
    refine IsLocallyBounded.mono_rate (hW.bound g hc) (fun l => hp) fun l => ?_
    unfold rate2
    split_ifs <;> exact le_rfl
  have h := isLocallyBounded_jpushW_exact M n _ hp hp hp1 hap hN hW'
  rw [two_mul]
  exact h

/-- **Lemma 15.7 for `n` levels of a universal circuit under continuous-time Hamiltonian noise
(Definition 15.2 with feed-forward), explicit exact-coefficient constants** (`rateAExact`, `bExact`;
both integrable Dyson series and arbitrary unitary bath dynamics). -/
theorem exists_uniformTowerReduction_univ_ham_exact {Out : Type} {A : FCircuit Out} {R : Type}
    [Fintype R] [DecidableEq R] (M : MagicIn A R) (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (A.C.L → Bool) → ((Cfg (jlevelW M n).B.L (jlevelW M n).B.Q → ℂ) →ₗ[ℂ]
        (Cfg (jlevel M 0).B.L (jlevel M 0).B.Q × J → ℂ))),
      ∀ {ψ : (R → F2) → ℂ}, ∑ τ, ‖ψ τ‖ ^ 2 = 1 →
      ∃ hDec : IsFFDecoder ((jlevelW M n).toI (vecMulVec ψ (star ψ)))
        ((jlevel M 0).toI (vecMulVec ψ (star ψ))) (inpR (jlevelW M n).ι)
        (inpR (jlevel M 0).ι) (jbadToW M n) (fun κ => towerRecW M κ n) J Dec,
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
        (Mh : HamNoise.HamModel (HamNoise.levelData
          ((jlevelW M n).toI (vecMulVec ψ (star ψ)))) H r) {η : ℝ} {m : ℕ},
        (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB i s‖ ≤ η) →
        (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ m) → m * η ≤ 1 →
        rateAExact * (m * η) ≤ 1 / 2 →
        (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * (m * η)) ^ 2 ^ n ≤ 1 →
        (Mh.IsRegular →
          IsFFFaultFamily ((jlevel M 0).toI (vecMulVec ψ (star ψ))) (inpR (jlevel M 0).ι ψ)
              (hDec.fam (Mh.fam (inpR (jlevelW M n).ι ψ)))
              (rate2 (jlevel M 0)
                ((Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * (m * η)) ^ 2 ^ n)
                (bExact * (2 * (m * η) +
                  (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * (m * η)) ^ 2 ^ n))) ∧
            ∀ g (hc : IsCausalMap A g) (h₀ : H),
              ‖(∑ Ω, ffFam ((jlevel M 0).toI (vecMulVec ψ (star ψ))) g
                  (hDec.fam (Mh.fam (inpR (jlevelW M n).ι ψ))) Ω) h₀‖ = ‖h₀‖ ∧
                ∀ κ, outDistQ (fun y =>
                    (((jlevel M 0).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                      (regRec (jlevel M 0).B.prog y.1))
                    ((∑ Ω, ffFam ((jlevel M 0).toI (vecMulVec ψ (star ψ))) g
                      (hDec.fam (Mh.fam (inpR (jlevelW M n).ι ψ))) Ω) h₀) κ =
                  outDistQ (fun y =>
                    (((jlevelW M n).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                      (regRec (jlevelW M n).B.prog y.1))
                    ((Mh.withCtrl g hc).evolution (vec 0 (inpR (jlevelW M n).ι ψ) h₀)) κ) ∧
        ∀ U : ℝ → H →L[ℂ] H, (∀ s, U s ∈ unitary (H →L[ℂ] H)) →
          (Mh.interactionPicture U).IsRegular →
          IsFFFaultFamily ((jlevel M 0).toI (vecMulVec ψ (star ψ))) (inpR (jlevel M 0).ι ψ)
              (hDec.fam (Mh.bathFam U (inpR (jlevelW M n).ι ψ)))
              (rate2 (jlevel M 0)
                ((Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * (m * η)) ^ 2 ^ n)
                (bExact * (2 * (m * η) +
                  (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * (m * η)) ^ 2 ^ n))) ∧
            ∀ g (hc : IsCausalMap A g) (h₀ : H),
              ‖(∑ Ω, ffFam ((jlevel M 0).toI (vecMulVec ψ (star ψ))) g
                  (hDec.fam (Mh.bathFam U (inpR (jlevelW M n).ι ψ))) Ω) h₀‖ = ‖h₀‖ ∧
                ∀ κ, outDistQ (fun y =>
                    (((jlevel M 0).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                      (regRec (jlevel M 0).B.prog y.1))
                    ((∑ Ω, ffFam ((jlevel M 0).toI (vecMulVec ψ (star ψ))) g
                      (hDec.fam (Mh.bathFam U (inpR (jlevelW M n).ι ψ))) Ω) h₀) κ =
                  outDistQ (fun y =>
                    (((jlevelW M n).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                      (regRec (jlevelW M n).B.prog y.1))
                    ((Mh.withCtrl g hc).bathEvolution U
                      (vec 0 (inpR (jlevelW M n).ι ψ) h₀)) κ := by
  obtain ⟨J, hJ, Dec, hD⟩ := exists_uniformTowerReduction_univ_exact.{u} M n
  refine ⟨J, hJ, Dec, fun {ψ} hψ => ?_⟩
  have hσ : IsDensity (vecMulVec ψ (star ψ)) := MTower.isDensity_pure hψ
  obtain ⟨hDec, h⟩ := hD hσ
  refine ⟨hDec, ?_⟩
  intro H _ _ _ r Mh η m hη hm h1 hap hN
  have hg := (jgood_levelW M n).igood hσ
  have hp : 0 ≤ (m : ℝ) * η := HamNoise.HamModel.rate_nonneg hη
  have hφ := sum_norm_isoM (jgood_levelW M n).inj hσ
  refine ⟨fun hM => ?_, fun U hU hM => ?_⟩
  · obtain ⟨h3, h4⟩ := h (HamNoise.HamModel.isFFFaultFamily_mul
      (hM.isFFFaultFamily (φ := inpR (jlevelW M n).ι ψ) hg hφ hη) hη hm) hp h1 hap hN
    refine ⟨h3, fun g hc h₀ => ?_⟩
    have h5 := h4 g hc h₀
    rw [hM.sum_ffFam_fam hg _ hc] at h5
    exact ⟨h5.1.trans (((hM.withCtrl hc).norm_evolution _).trans
      (norm_vec_zero_of_normalized _ hφ h₀)), h5.2⟩
  · obtain ⟨h3, h4⟩ := h (HamNoise.HamModel.isFFFaultFamily_mul
      (HamNoise.HamModel.isFFFaultFamily_bathEvolution (φ := inpR (jlevelW M n).ι ψ) hU hM hg hφ
        hη) hη hm) hp h1 hap hN
    refine ⟨h3, fun g hc h₀ => ?_⟩
    have h5 := h4 g hc h₀
    rw [HamNoise.HamModel.sum_ffFam_bathFam hM hg _ hc] at h5
    exact ⟨h5.1.trans ((HamNoise.HamModel.norm_bathEvolution (M := Mh.withCtrl g hc) hU
      (hM.withCtrl hc) _).trans (norm_vec_zero_of_normalized _ hφ h₀)), h5.2⟩

/-- Mixed-bath universal Hamiltonian Lemma 15.7 with explicit `rateAExact`, `bExact`. -/
theorem exists_uniformTowerReduction_univ_ham_mixed_exact {Out : Type} {A : FCircuit Out}
    {R : Type} [Fintype R] [DecidableEq R] (M : MagicIn A R) (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (A.C.L → Bool) → ((Cfg (jlevelW M n).B.L (jlevelW M n).B.Q → ℂ) →ₗ[ℂ]
        (Cfg (jlevel M 0).B.L (jlevel M 0).B.Q × J → ℂ))),
      ∀ {ψ : (R → F2) → ℂ}, ∑ τ, ‖ψ τ‖ ^ 2 = 1 →
      ∃ hDec : IsFFDecoder ((jlevelW M n).toI (vecMulVec ψ (star ψ)))
        ((jlevel M 0).toI (vecMulVec ψ (star ψ))) (inpR (jlevelW M n).ι)
        (inpR (jlevel M 0).ι) (jbadToW M n) (fun κ => towerRecW M κ n) J Dec,
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
        (Mh : HamNoise.HamModel (HamNoise.levelData
          ((jlevelW M n).toI (vecMulVec ψ (star ψ)))) H r) {η : ℝ} {m : ℕ},
        (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB i s‖ ≤ η) →
        (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ m) → m * η ≤ 1 →
        rateAExact * (m * η) ≤ 1 / 2 →
        (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * (m * η)) ^ 2 ^ n ≤ 1 →
        (Mh.IsRegular →
          IsFFFaultFamily ((jlevel M 0).toI (vecMulVec ψ (star ψ))) (inpR (jlevel M 0).ι ψ)
              (hDec.fam (Mh.fam (inpR (jlevelW M n).ι ψ)))
              (rate2 (jlevel M 0)
                ((Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * (m * η)) ^ 2 ^ n)
                (bExact * (2 * (m * η) +
                  (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * (m * η)) ^ 2 ^ n))) ∧
            ∀ g (hc : IsCausalMap A g) {ι : Type} (ρ : BathMixture H ι),
              IsProbDist (ρ.law fun h => outDistQ (fun y =>
                  (((jlevel M 0).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                    (regRec (jlevel M 0).B.prog y.1))
                  ((∑ Ω, ffFam ((jlevel M 0).toI (vecMulVec ψ (star ψ))) g
                    (hDec.fam (Mh.fam (inpR (jlevelW M n).ι ψ))) Ω) h)) ∧
              (ρ.law fun h => outDistQ (fun y =>
                  (((jlevel M 0).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                    (regRec (jlevel M 0).B.prog y.1))
                  ((∑ Ω, ffFam ((jlevel M 0).toI (vecMulVec ψ (star ψ))) g
                    (hDec.fam (Mh.fam (inpR (jlevelW M n).ι ψ))) Ω) h)) =
                ρ.law fun h => outDistQ (fun y =>
                  (((jlevelW M n).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                    (regRec (jlevelW M n).B.prog y.1))
                  ((Mh.withCtrl g hc).evolution (vec 0 (inpR (jlevelW M n).ι ψ) h))) ∧
        ∀ U : ℝ → H →L[ℂ] H, (∀ s, U s ∈ unitary (H →L[ℂ] H)) →
          (Mh.interactionPicture U).IsRegular →
          IsFFFaultFamily ((jlevel M 0).toI (vecMulVec ψ (star ψ))) (inpR (jlevel M 0).ι ψ)
              (hDec.fam (Mh.bathFam U (inpR (jlevelW M n).ι ψ)))
              (rate2 (jlevel M 0)
                ((Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * (m * η)) ^ 2 ^ n)
                (bExact * (2 * (m * η) +
                  (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateAExact * (m * η)) ^ 2 ^ n))) ∧
            ∀ g (hc : IsCausalMap A g) {ι : Type} (ρ : BathMixture H ι),
              IsProbDist (ρ.law fun h => outDistQ (fun y =>
                  (((jlevel M 0).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                    (regRec (jlevel M 0).B.prog y.1))
                  ((∑ Ω, ffFam ((jlevel M 0).toI (vecMulVec ψ (star ψ))) g
                    (hDec.fam (Mh.bathFam U (inpR (jlevelW M n).ι ψ))) Ω) h)) ∧
              (ρ.law fun h => outDistQ (fun y =>
                  (((jlevel M 0).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                    (regRec (jlevel M 0).B.prog y.1))
                  ((∑ Ω, ffFam ((jlevel M 0).toI (vecMulVec ψ (star ψ))) g
                    (hDec.fam (Mh.bathFam U (inpR (jlevelW M n).ι ψ))) Ω) h)) =
                ρ.law fun h => outDistQ (fun y =>
                  (((jlevelW M n).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                    (regRec (jlevelW M n).B.prog y.1))
                  ((Mh.withCtrl g hc).bathEvolution U (vec 0 (inpR (jlevelW M n).ι ψ) h)) := by
  obtain ⟨J, hJ, Dec, hD⟩ := exists_uniformTowerReduction_univ_ham_exact.{u} M n
  refine ⟨J, hJ, Dec, fun {ψ} hψ => ?_⟩
  obtain ⟨hDec, h⟩ := hD hψ
  refine ⟨hDec, fun {H} _ _ _ {r} Mh {η m} hη hm h1 hap hN => ?_⟩
  obtain ⟨h2, h2'⟩ := h Mh hη hm h1 hap hN
  refine ⟨fun hM => ?_, fun U hU hM => ?_⟩
  · obtain ⟨h3, h4⟩ := h2 hM
    exact ⟨h3, fun g hc ι ρ => ⟨ρ.isProbDist_law fun h₀ hh =>
      isProbDist_outDistQ _ (((h4 g hc h₀).1).trans hh),
      congrArg ρ.law (funext fun h₀ => funext fun κ => (h4 g hc h₀).2 κ)⟩⟩
  · obtain ⟨h3, h4⟩ := h2' U hU hM
    exact ⟨h3, fun g hc ι ρ => ⟨ρ.isProbDist_law fun h₀ hh =>
      isProbDist_outDistQ _ (((h4 g hc h₀).1).trans hh),
      congrArg ρ.law (funext fun h₀ => funext fun κ => (h4 g hc h₀).2 κ)⟩⟩

/-- **Theorem 15.5 for families of fault-path operators of Clifford + `T` words, explicit
closed-form threshold `p ≤ qUnivExact`** (in particular every `p ≤ 1 / (8 * 10 ^ 12)`,
removing the existential threshold of `QHam.exists_level_statDist_word_of_isFFFaultFamily`). -/
theorem exists_level_statDist_word_of_isFFFaultFamily_exact {ι : Type} [Fintype ι] [DecidableEq ι]
    (gl : List (RGate ι)) {p : ℝ} (hp0 : 0 ≤ p) (hpT : p ≤ qUnivExact) {ε : ℝ} (hε : 0 < ε) :
    ∃ r n₀ : ℕ, ∀ n ≥ n₀,
      Fintype.card (wlev gl r n).B.L ≤
        (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
      ∀ (H₀ : Type u) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] (H : Type u)
        [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        (W : ((compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L → Bool) →
          Finset (wlev gl r n).B.L →
            H₀ →L[ℂ] StateSp (Cfg (wlev gl r n).B.L (wlev gl r n).B.Q) H),
        IsFFFaultFamily ((wlev gl r n).toI sigmaT) (isoM (wlev gl r n).ι *ᵥ tT) W
          (fun _ => p) →
        ∀ h₀ : H₀, ‖h₀‖ ≤ 1 →
          (∀ g, IsCausalMap (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)) g →
            ‖(∑ Φ, ffFam ((wlev gl r n).toI sigmaT) g W Φ) h₀‖ = 1) →
          statDist (outDistQ (fun q =>
              (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.readout
                (((wlev gl r n).toI sigmaT).dec (regRec (wlev gl r n).B.prog q.1)))
              ((∑ Φ, ffFam ((wlev gl r n).toI sigmaT) id W Φ) h₀))
            (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) ≤
              ε := by
  obtain ⟨r, n₀, h⟩ := exists_rounds_level_word_exact hp0 hpT hε gl
  refine ⟨r, n₀, fun n hnn => ?_⟩
  obtain ⟨hs, hp1, hap, hN, -, -, he⟩ := h n hnn
  refine ⟨hs, ?_⟩
  intro H₀ _ _ H _ _ W hW h₀ hh₀ hn
  rw [← adaptLaw_ccirc_word]
  exact (statDist_of_isFFFaultFamily_exact (Λ := .self _)
    (S := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)) ⟨rfl, rfl⟩
    n hW hp0 hp1 hap hN h₀ hh₀ hn _ rfl).trans he

/-- Mixed-bath Clifford + `T` word Theorem 15.5 at explicit `p ≤ qUnivExact`. -/
theorem exists_level_statDist_word_of_isFFFaultFamily_mixed_exact {ι : Type} [Fintype ι]
    [DecidableEq ι] (gl : List (RGate ι)) {p : ℝ} (hp0 : 0 ≤ p) (hpT : p ≤ qUnivExact)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r n₀ : ℕ, ∀ n ≥ n₀,
      Fintype.card (wlev gl r n).B.L ≤
        (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
      ∀ (H₀ : Type u) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] (H : Type u)
        [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        (W : ((compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L → Bool) →
          Finset (wlev gl r n).B.L →
            H₀ →L[ℂ] StateSp (Cfg (wlev gl r n).B.L (wlev gl r n).B.Q) H),
        IsFFFaultFamily ((wlev gl r n).toI sigmaT) (isoM (wlev gl r n).ι *ᵥ tT) W
          (fun _ => p) →
        ∀ {κ : Type} (ρ : BathMixture H₀ κ),
          (∀ g, IsCausalMap (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)) g →
            (ρ.avg fun h => ‖(∑ Φ, ffFam ((wlev gl r n).toI sigmaT) g W Φ) h‖ ^ 2) = 1) →
          statDist (ρ.law fun h => outDistQ (fun q =>
              (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.readout
                (((wlev gl r n).toI sigmaT).dec (regRec (wlev gl r n).B.prog q.1)))
              ((∑ Φ, ffFam ((wlev gl r n).toI sigmaT) id W Φ) h))
            (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) ≤
              ε := by
  obtain ⟨r, n₀, h⟩ := exists_level_statDist_word_of_isFFFaultFamily_exact.{u} gl hp0 hpT hε
  refine ⟨r, n₀, fun n hn => ⟨(h n hn).1, fun H₀ _ _ H _ _ W hW κ ρ hnorm => ?_⟩⟩
  exact statDist_law_ffFam_le ((wlev gl r n).toI sigmaT) W ρ _
    ((h n hn).2 (PureBath κ H₀) (PureBath κ H)) hW hnorm

section GateSetExact

variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

/-- **Theorem 15.5 for circuits over a finite gate set, explicit closed-form threshold
`p ≤ qUnivExact`** (in particular every `p ≤ 1 / (8 * 10 ^ 12)`). -/
theorem exists_level_statDist_gateSet_of_isFFFaultFamily_exact [Finite G]
    [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
      {p : ℝ}, 0 ≤ p → p ≤ qUnivExact → ∀ {ε : ℝ}, 0 < ε → ∃ gl : List (RGate ι),
      (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (ε / 2) ∧ ∃ r n₀ : ℕ, ∀ n ≥ n₀,
      Fintype.card (wlev gl r n).B.L ≤
        (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
      ∀ (H₀ : Type u) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] (H : Type u)
        [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        (W : ((compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L → Bool) →
          Finset (wlev gl r n).B.L →
            H₀ →L[ℂ] StateSp (Cfg (wlev gl r n).B.L (wlev gl r n).B.Q) H),
        IsFFFaultFamily ((wlev gl r n).toI sigmaT) (isoM (wlev gl r n).ι *ᵥ tT) W
          (fun _ => p) →
        ∀ h₀ : H₀, ‖h₀‖ ≤ 1 →
          (∀ g, IsCausalMap (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)) g →
            ‖(∑ Φ, ffFam ((wlev gl r n).toI sigmaT) g W Φ) h₀‖ = 1) →
          statDist (outDistQ (fun q =>
              (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.readout
                (((wlev gl r n).toI sigmaT).dec (regRec (wlev gl r n).B.prog q.1)))
              ((∑ Φ, ffFam ((wlev gl r n).toI sigmaT) id W Φ) h₀))
            (FProg.gateSetLaw U c) ≤ ε := by
  obtain ⟨K, hK, hw⟩ := FProg.exists_word_approx U
  refine ⟨K, hK, fun {ι} _ _ c p hp0 hp ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hε)
  obtain ⟨r, n₀, hS⟩ := exists_level_statDist_word_of_isFFFaultFamily_exact.{u} gl hp0 hp
    (half_pos hε)
  refine ⟨gl, hlen, r, n₀, fun n hn => ⟨(hS n hn).1, ?_⟩⟩
  intro H₀ _ _ H _ _ W hW h₀ hh₀ hnorm
  have h1 := (hS n hn).2 H₀ H W hW h₀ hh₀ hnorm
  exact (statDist_triangle _ _ _).trans ((add_le_add h1 hgl).trans (add_halves ε).le)

/-- Mixed-bath finite-gate-set Theorem 15.5 at explicit `p ≤ qUnivExact`. -/
theorem exists_level_statDist_gateSet_of_isFFFaultFamily_mixed_exact [Finite G]
    [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
      {p : ℝ}, 0 ≤ p → p ≤ qUnivExact → ∀ {ε : ℝ}, 0 < ε → ∃ gl : List (RGate ι),
      (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (ε / 2) ∧ ∃ r n₀ : ℕ, ∀ n ≥ n₀,
      Fintype.card (wlev gl r n).B.L ≤
        (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
      ∀ (H₀ : Type u) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] (H : Type u)
        [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        (W : ((compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L → Bool) →
          Finset (wlev gl r n).B.L →
            H₀ →L[ℂ] StateSp (Cfg (wlev gl r n).B.L (wlev gl r n).B.Q) H),
        IsFFFaultFamily ((wlev gl r n).toI sigmaT) (isoM (wlev gl r n).ι *ᵥ tT) W
          (fun _ => p) →
        ∀ {κ : Type} (ρ : BathMixture H₀ κ),
          (∀ g, IsCausalMap (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)) g →
            (ρ.avg fun h => ‖(∑ Φ, ffFam ((wlev gl r n).toI sigmaT) g W Φ) h‖ ^ 2) = 1) →
          statDist (ρ.law fun h => outDistQ (fun q =>
              (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.readout
                (((wlev gl r n).toI sigmaT).dec (regRec (wlev gl r n).B.prog q.1)))
              ((∑ Φ, ffFam ((wlev gl r n).toI sigmaT) id W Φ) h))
            (FProg.gateSetLaw U c) ≤ ε := by
  obtain ⟨K, hK, h⟩ :=
    exists_level_statDist_gateSet_of_isFFFaultFamily_exact.{u} (G := G) (ν := ν) U
  refine ⟨K, hK, fun c p hp hlt ε hε => ?_⟩
  obtain ⟨gl, hgl, r, n₀, h⟩ := h c hp hlt hε
  refine ⟨gl, hgl, r, n₀, fun n hn => ⟨(h n hn).1, fun H₀ _ _ H _ _ W hW κ ρ hnorm => ?_⟩⟩
  exact statDist_law_ffFam_le ((wlev gl r n).toI sigmaT) W ρ _
    ((h n hn).2 (PureBath κ H₀) (PureBath κ H)) hW hnorm

end GateSetExact

end QHam
