/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Lemma157Law
import FTQCLean.FT.Generic.Lemma157Steane
import FTQCLean.FT.Hamiltonian.WaitTower
import FTQCLean.FT.RoutedCP.Listed

/-!
# Lemma 15.7 for the towers of routed circuits

Gottesman, Sections 15.2.1-15.2.3 and 15.8.3. A level of a tower on a local architecture is the
Steane compilation of the level below, its `CNOT`s routed, every idle qubit given wait locations.
Each of the three changes is a step of Lemma 15.7 (`SteaneKit.cohClose_compile`,
`SteaneKit.cohClose_rconv`, `SteaneKit.cohClose_wfill`). With `M = (7 K + 1) rD K G` the number of
locations that a location of the compiled circuit stands for, a coherent family with the rate `p`
on a level gives one with the rate `C p ^ 2`, `C = 24 · 16305440 · M ^ 2`, on the level below, so
that after `l` levels the rate is `p_T (p / p_T) ^ (2 ^ l)`, `p_T = 1 / C`.

## Main definitions

* `MemTower.rH`: the constant `C` of the level reduction for coherent noise.

## Main statements

* `SteaneKit.cohClose_routed`: the step for a routed circuit with wait locations.
* `SteaneKit.cohClose_next`: the step of a level.
* `SteaneKit.cohClose_tower`: the levels of a tower.
* `SteaneKit.cohClose_tower_of_hasOneLaw`: the bound at a level, for a circuit with one outcome
  law.
* `SteaneKit.exists_level_cohClose_tower`: **below the threshold, some level is within any `ε` of
  the ideal outcome distribution**, for every coherent family of fault-path operators.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.6; Sections 15.2.1-15.2.3; Section 15.8.3, Lemma 15.7 and Theorem 15.5.
-/

open Finset

namespace HilbertMB

open HilbertStrip SteaneCh Kit QHam QCoh MemEC CoherentTower NonMarkovianLevel

namespace MemTower

/-- **The constant of the level reduction for coherent noise**: `24 · 16305440` times the square of
the number of locations (waits, routed gate and itself) a location stands for. The factor
`16305440` is that of the Steane kit (`SteaneKit.steane_cohThreshold`). -/
def rH (K G : ℕ) : ℕ := 24 * 16305440 * ((7 * K + 1) * rD K G) ^ 2

theorem one_le_rM (K G : ℕ) : 1 ≤ (7 * K + 1) * rD K G :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem rH_pos (K G : ℕ) : (0 : ℝ) < rH K G :=
  Nat.cast_pos.2 (Nat.mul_pos (by norm_num) (pow_pos (one_le_rM K G) 2))

variable {S Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} {R K G : ℕ}

/-- A routed circuit with wait locations has no injections if the circuit has none. -/
theorem noInj_routed {A : QSpec Q n Out} (h : A.NoInj) (rt : Routes Q R K) (τ : Fin (n + 2) → ℕ)
    (site : LQ Q R → S) : (A.routed rt τ site).spec.NoInj :=
  SteaneKit.noInj_wfill (SteaneKit.noInj_rconv h rt) _

/-- The levels of a tower have no injections if the level `0` has none. -/
theorem LevelLayout.noInj_tower (E : LevelLayout S R K G) {T : SiteSpec S Q Out}
    (h : T.spec.NoInj) : ∀ k, (E.tower T k).spec.NoInj
  | 0 => h
  | k + 1 => noInj_routed (noInj_tower E h k).compile _ _ _

/-- The circuit listed in the order of its steps has no injections if the circuit has none. -/
theorem SiteSpec.noInj_listed {T : SiteSpec S Q Out} (h : T.spec.NoInj) : T.listed.spec.NoInj :=
  fun _ => h _

end MemTower

namespace SteaneKit

open MemTower ACircuit

universe w

variable {S Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out] {R K G : ℕ}

/-- **The step of Lemma 15.7 for a routed circuit with wait locations**: the rate `p` becomes
`(1 + p) ^ M - 1`, `M = (7 K + 1) rD K G`. -/
theorem cohClose_routed {u : Prop} {A : QSpec Q n Out} (h : A.NoInj) {τ : Fin (n + 2) → ℕ}
    (hS : A.IsSched τ) (hG : ∀ j q, q ∈ A.blk j → A.gap τ j q ≤ G) (rt : Routes Q R K)
    (site : LQ Q R → S) {p ε : ℝ} {ν : Out → ℝ} (hp : 0 ≤ p)
    (hC : CohClose.{w} (circOf (u := u) A (injOK_of_noInj h))
      ((1 + p) ^ ((7 * K + 1) * rD K G) - 1) ν ε) :
    CohClose.{w} (circOf (u := u) (A.routed rt τ site).spec
      (injOK_of_noInj (noInj_routed h rt τ site))) p ν ε := by
  refine cohClose_wfill (noInj_rconv h rt) _ (m := rD K G) (QSpec.wlen_rtime_le hS hG rt) hp
    (cohClose_rconv h rt (sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right hp))) ?_)
  rwa [add_sub_cancel, ← pow_mul, mul_comm (rD K G)]

/-- The arithmetic of a level: `y ≤ c x ^ 2` with `x ≤ 2 M p` and `24 c M ^ 2 p ≤ 1`. -/
theorem level_rate_aux {c M p x y : ℝ} (hc : 1 ≤ c) (hM : 1 ≤ M) (hp : 0 ≤ p)
    (h : 24 * c * M ^ 2 * p ≤ 1) (hx0 : 0 ≤ x) (hx : x ≤ 2 * M * p) (hy : y ≤ c * x ^ (1 + 1)) :
    y ≤ 4 * c * M ^ 2 * p ^ 2 ∧ 24 * c * M ^ 2 * p ^ 2 ≤ 1 := by
  have h1 : x ^ (1 + 1) ≤ 4 * M ^ 2 * p ^ 2 :=
    (pow_le_pow_left₀ hx0 hx 2).trans (le_of_eq (by ring))
  have h2 := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hc)
  have h3 : 24 * c * M ^ 2 * p ^ 2 ≤ p := by
    have h4 := mul_le_mul_of_nonneg_right h hp
    rw [one_mul] at h4
    exact (le_of_eq (by ring)).trans h4
  have h5 : p ≤ 1 := by
    refine le_trans ?_ h
    have h6 : 1 ≤ 24 * c * M ^ 2 := by nlinarith [one_le_pow₀ hM (n := 2)]
    exact le_mul_of_one_le_left hp h6
  exact ⟨hy.trans (h2.trans (le_of_eq (by ring))), h3.trans h5⟩

/-- **The rates of one level**: below the threshold, the step of the extended rectangles for the
rate `(1 + p) ^ M - 1` gives a rate of at most `24 · 16305440 (M p) ^ 2`. -/
theorem level_rate_le {M : ℕ} (hM : 1 ≤ M) {p : ℝ} (hp : 0 ≤ p)
    (h : 24 * 16305440 * (M : ℝ) ^ 2 * p ≤ 1) :
    0 ≤ (1 + p) ^ M - 1 ∧ (1 + 4 * ((1 + p) ^ M - 1)) ^ 1010 ≤ 2 ∧
      (1 + truncRate 1010 1 ((1 + p) ^ M - 1)) ^ 3 - 1 ≤ 24 * 16305440 * (M : ℝ) ^ 2 * p ^ 2 := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : 0 ≤ M * p := by positivity
  have h1 : 24 * 16305440 * (M * p) ≤ 1 := by
    refine le_trans ?_ h
    have : (M : ℝ) * p ≤ M ^ 2 * p := mul_le_mul_of_nonneg_right (by nlinarith) hp
    nlinarith
  have hx0 : 0 ≤ (1 + p) ^ M - 1 := sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right hp))
  have hx : (1 + p) ^ M - 1 ≤ 2 * M * p := one_add_pow_sub_one_le M hp (by linarith)
  generalize (1 + p) ^ M - 1 = x at hx0 hx ⊢
  have hs : (1 + 4 * x) ^ 1010 ≤ 2 := one_add_pow_le_two 1010 (by linarith) (by linarith)
    (by push_cast; linarith)
  have hc : truncConst 1010 1 = 16305440 := by norm_num [truncConst, Nat.choose_two_right]
  have hy := truncRate_le (A := 1010) (t := 1) hx0 hs
  rw [hc] at hy
  have hy0 : 0 ≤ truncRate 1010 1 x := truncRate_nonneg _ _ hx0
  refine ⟨hx0, hs, ?_⟩
  clear hs hc
  generalize truncRate 1010 1 x = y at hy hy0 ⊢
  obtain ⟨h2, h3⟩ := level_rate_aux (by norm_num) hM' hp h hx0 hx hy
  refine (one_add_pow_sub_one_le 3 hy0 (by push_cast; linarith)).trans ?_
  push_cast
  linarith

section Levels

variable (E : LevelLayout S R K G) {T : SiteSpec S Q Out}

/-- **Lemma 15.7 for a level of a tower**: below the threshold, a bound for all coherent families of
the circuit with the rate `rH K G p ^ 2` holds for those of the next level with the rate `p`. -/
theorem cohClose_next (h : T.spec.NoInj) (hS : T.spec.IsSched T.time) (hF : T.spec.IsFull T.time)
    {p ε : ℝ} {ν : Out → ℝ} (hp : 0 ≤ p) (hle : rH K G * p ≤ 1)
    (hC : CohClose.{w} (circOf (u := False) T.spec (injOK_of_noInj h)) (rH K G * p ^ 2) ν ε) :
    CohClose.{w} (circOf (u := False) (E.next T).spec
      (injOK_of_noInj (noInj_routed h.compile _ _ _))) p ν ε := by
  have hc : (rH K G : ℝ) = 24 * 16305440 * (((7 * K + 1) * rD K G : ℕ) : ℝ) ^ 2 := by
    unfold rH
    push_cast
    ring
  rw [hc] at hle hC
  obtain ⟨h1, h2, h3⟩ := level_rate_le (one_le_rM K G) hp hle
  exact cohClose_routed h.compile (E.isSched_segTime hS) (E.gap_segTime_le hS hF) _ _ hp
    (cohClose_compile T.spec (injOK_of_noInj h) (injOK_of_noInj h.compile) not_false h1 h2
      (hC.anti (one_add_pow_sub_one_nonneg (truncRate_nonneg _ _ h1) 3) h3))

/-- **Lemma 15.7 for the levels of a tower** (Gottesman, eqs. (15.91)-(15.96)): below the threshold,
a bound for all coherent families of the level `0` with the rate `p_T (p / p_T) ^ (2 ^ k)`,
`p_T = 1 / rH K G`, holds for those of the level `k` with the rate `p`. -/
theorem cohClose_tower (h : T.spec.NoInj) (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) {ε : ℝ} {ν : Out → ℝ} : ∀ (k : ℕ) {p : ℝ}, 0 ≤ p →
      rH K G * p ≤ 1 →
      CohClose.{w} (circOf (u := False) T.spec (injOK_of_noInj h)) (towerRate (rH K G) 1 p k) ν ε →
      CohClose.{w} (circOf (u := False) (E.tower T k).spec (injOK_of_noInj (E.noInj_tower h k)))
        p ν ε
  | 0, p, _, _, hC => by
    rwa [towerRate_zero (rH_pos K G)] at hC
  | k + 1, p, hp, hle, hC => by
    have hq : (rH K G : ℝ) * p ^ 2 ≤ p := by nlinarith
    refine cohClose_next E (E.noInj_tower h k) (E.isSched_tower hS k) (E.isFull_tower hS hF k) hp
      hle (cohClose_tower h hS hF k (mul_nonneg (rH_pos K G).le (sq_nonneg p)) ?_ ?_)
    · exact (mul_le_mul_of_nonneg_left hq (rH_pos K G).le).trans hle
    · have hr : ∀ q m, towerRate (rH K G) 1 q m = (fun q => (rH K G : ℝ) * q ^ 2)^[m] q :=
        fun q m => towerRate_eq_iterate (r := 2) (rH_pos K G) le_rfl m
      rw [hr] at hC ⊢
      rwa [Function.iterate_succ_apply] at hC

end Levels

/-- The rate of the level `l`, written with `C = rH K G`. -/
theorem towerRate_rH (K G : ℕ) (p : ℝ) (l : ℕ) :
    towerRate (rH K G) 1 p l = 1 / rH K G * (rH K G * p) ^ 2 ^ l := by
  have h : thresholdRate (rH K G) 1 = 1 / rH K G := by
    rw [thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one, one_div]
  rw [towerRate, h, div_div_eq_mul_div, div_one, mul_comm p]

/-- **The bound at a level of a tower of routed circuits** (Gottesman, Theorem 15.5 with
Section 15.2.3). Let the circuit `A` have no injections and the outcome law `ν`, and let the
level `0` be `A` in a valid schedule in which a qubit waits for at most `G₀` steps, its `CNOT`s
routed, filled with wait locations. For a rate `p ≤ 1 / rH K G`, if the rates of the locations of
the level `0` below `l` levels sum to at most `ε / 10`, `ε ≤ 1`, then every coherent family of
fault-path operators of the rate `p` of the level `l`, its locations listed in the order of their
time steps, has an outcome distribution within `ε` of `ν`. -/
theorem cohClose_tower_of_hasOneLaw (E : LevelLayout S R K G) {A : QSpec Q n Out} (hA : A.NoInj)
    {ν : Out → ℝ} (hP : (circOf (u := False) A (injOK_of_noInj hA)).HasOneLaw ν)
    (hν : IsProbDist ν) {τ : Fin (n + 2) → ℕ} (hS : A.IsSched τ) {R₀ K₀ G₀ : ℕ}
    (hG : ∀ j q, q ∈ A.blk j → A.gap τ j q ≤ G₀) (rt : Routes Q R₀ K₀) (site : LQ Q R₀ → S) {p : ℝ}
    (hp : 0 ≤ p) (hle : rH K G * p ≤ 1) {ε : ℝ} (hε1 : ε ≤ 1) {l : ℕ}
    (hl : (((n + 2) * ((7 * K₀ + 1) * rD K₀ G₀) : ℕ) : ℝ) *
      (1 / rH K G * (rH K G * p) ^ 2 ^ l) ≤ ε / 10) :
    CohClose.{w} (circOf (u := False) (E.tower (A.routed rt τ site) l).listed.spec
      (injOK_of_noInj (SiteSpec.noInj_listed (E.noInj_tower (noInj_routed hA rt τ site) l))))
      p ν ε := by
  have hc := rH_pos K G
  have hS₀ := QSpec.isSched_routed hS rt site
  refine cohClose_relist (E.isSched_tower hS₀ l) (Tuple.monotone_sort _) _ _ hp
    (cohClose_tower E (noInj_routed hA rt τ site) hS₀ (QSpec.isFull_routed hS rt site) l hp hle ?_)
  rw [← towerRate_rH] at hl
  have hq := towerRate_nonneg (t := 1) hc hp l
  generalize towerRate (rH K G) 1 p l = q at hq hl
  refine cohClose_routed hA hS hG rt site hq fun H₀ H _ _ _ _ Wt hW h₀ h1 hn => ?_
  have h2 := hP.cohClose hν _ H₀ H Wt hW h₀ h1 hn
  rw [add_sub_cancel, ← pow_mul, mul_comm _ (n + 2)] at h2
  have he0 : 0 ≤ (1 + q) ^ ((n + 2) * ((7 * K₀ + 1) * rD K₀ G₀)) - 1 :=
    sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right hq))
  have h3 := one_add_pow_sub_one_le ((n + 2) * ((7 * K₀ + 1) * rD K₀ G₀)) hq (by linarith)
  refine h2.trans ?_
  rw [mul_assoc] at h3
  generalize (1 + q) ^ ((n + 2) * ((7 * K₀ + 1) * rD K₀ G₀)) - 1 = e at he0 h3 ⊢
  nlinarith

/-- **The threshold theorem for coherent noise on a tower of routed circuits** (Gottesman,
Theorem 15.5 with Section 15.2.3). Let the circuit `A` have no injections and one noiseless run, and
let the level `0` be `A` in a valid schedule, its `CNOT`s routed, filled with wait locations. For
`p < 1 / rH K G` and `ε > 0`, from some level on, every coherent family of fault-path operators of
the rate `p` of the level, its locations listed in the order of their time steps, has an outcome
distribution within `ε` of the ideal one of `A`. -/
theorem exists_level_cohClose_tower (E : LevelLayout S R K G) {A : QSpec Q n Out} (hA : A.NoInj)
    (hP : (circOf (u := False) A (injOK_of_noInj hA)).IsPure) {τ : Fin (n + 2) → ℕ}
    (hS : A.IsSched τ) {R₀ K₀ : ℕ} (rt : Routes Q R₀ K₀) (site : LQ Q R₀ → S) {p : ℝ}
    (hp : 0 ≤ p) (hlt : p < 1 / rH K G) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ l ≥ L₀, CohClose.{w} (circOf (u := False) (E.tower (A.routed rt τ site) l).listed.spec
      (injOK_of_noInj (SiteSpec.noInj_listed (E.noInj_tower (noInj_routed hA rt τ site) l))))
      p A.circuit.ideal ε := by
  have hc := rH_pos K G
  have hle : rH K G * p < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hc).1 hlt
  have hlt' : p < thresholdRate (rH K G) 1 := by
    rwa [lt_thresholdRate_iff hc one_ne_zero hp, pow_one]
  obtain ⟨G₀, hG⟩ : ∃ G₀, ∀ j q, q ∈ A.blk j → A.gap τ j q ≤ G₀ :=
    ⟨univ.sup τ, fun j q _ => (A.gap_le τ j q).trans (le_sup (mem_univ j))⟩
  have hM : (0 : ℝ) < ((n + 2) * ((7 * K₀ + 1) * rD K₀ G₀) : ℕ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos _) (one_le_rM K₀ G₀))
  have hP' := hP.hasOneLaw
  rw [cm_circOf] at hP'
  have hε' : (0 : ℝ) < min 1 ε / 10 := div_pos (lt_min one_pos hε) (by norm_num)
  obtain ⟨L₀, hL⟩ := Filter.eventually_atTop.1
    ((tendsto_towerRate hc one_ne_zero hp hlt').eventually (gt_mem_nhds (div_pos hε' hM)))
  refine ⟨L₀, fun l hl H₀ H _ _ _ _ Wt hW h₀ h1 hn => ?_⟩
  refine (cohClose_tower_of_hasOneLaw E hA hP' A.circuit.isProbDist_ideal hS hG rt site hp hle.le
    (min_le_left 1 ε) ?_ H₀ H Wt hW h₀ h1 hn).trans (min_le_right 1 ε)
  rw [← towerRate_rH, mul_comm]
  exact ((lt_div_iff₀ hM).1 (hL l hl)).le

end SteaneKit

end HilbertMB
