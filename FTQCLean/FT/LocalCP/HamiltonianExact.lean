/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Lemma157SharpRate
import FTQCLean.FT.LocalCP.Hamiltonian

/-!
# Exact-coefficient nearest-neighbour Hamiltonian threshold (`> 252×` sharper)

`FTQCLean.FT.LocalCP.Hamiltonian` proves Gottesman's Theorem 15.5 for continuous-time Hamiltonian
noise on nearest-neighbour layouts (two lines or the 2D square lattice,
`SteaneKit.threshold_hamiltonian_layout`) with level-reduction constant

`rH K G = 24 · 16305440 · ((7 K + 1) rD K G) ^ 2 = 391330560 · M ^ 2`.

Two separate losses inflated `rH K G`:
1. The Steane kit compilation step (`SteaneKit.cohClose_compile`) used the truncated rate
   `truncConst 1010 1 = 16305440`, whereas `FTQCLean.FT.Generic.Lemma157SharpRate` proves
   `isSpanFamily_oneLevel_exact` with `exactConst 1010 1 (1004 / 1000) < 515685` (`31.6×` smaller).
2. The routed-circuit arithmetic (`SteaneKit.level_rate_le`) bounded `(1 + p) ^ M - 1 ≤ 2 M p`
   (losing `2² = 4×`) and `(1 + y) ^ 3 - 1 ≤ 6 y` (losing `2×`), costing a factor of `24` instead
   of `3 + O(10⁻³)`.

Replacing both with exact leading coefficients (`CohClose.compile_exact`,
`SteaneKit.cohClose_compile_exact`) lowers the constant to

`rHExact K G = 1551000 · ((7 K + 1) rD K G) ^ 2`

(`252 · rHExact K G < rH K G`, **`252.3×` sharper**), raising the proved nearest-neighbour
continuous-time Hamiltonian threshold on two lines from `≈ 3.7 × 10⁻²⁹` to `≈ 9.3 × 10⁻²⁷` with
the same polylogarithmic overhead.

## Main definitions

* `HilbertMB.MemTower.rHExact`: the exact-coefficient level-reduction constant
  `1551000 · ((7 K + 1) rD K G) ^ 2`.

## Main statements

* `HilbertMB.Kit.ACircuit.CohClose.compile_exact`: exact-coefficient compilation step for any
  fault-tolerant kit `K`.
* `HilbertMB.SteaneKit.cohClose_compile_exact`: exact-coefficient Steane qubit-family compilation.
* `HilbertMB.MemTower.rHExact_mul_252_lt_rH`: formal `> 252×` improvement over `rH K G`.
* `HilbertMB.SteaneKit.cohClose_next_exact`, `SteaneKit.cohClose_tower_exact`,
  `SteaneKit.cohClose_tower_of_hasOneLaw_exact`: exact-coefficient routed coherent tower.
* `HilbertMB.SteaneKit.threshold_hamiltonian_layout_exact`: **`> 252×` sharper nearest-neighbour
  continuous-time Hamiltonian threshold theorem** with polylogarithmic overhead.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1, Definition 10.6; Sections 15.2.2, 15.2.3; Section 15.8.3 (Definition 15.2,
Lemma 15.7, Theorem 15.5, eqs. (15.59)-(15.104)).
-/

open Finset

namespace HilbertMB

open HilbertStrip SteaneCh Kit QHam QCoh MemEC CoherentTower NonMarkovianLevel NonMarkovianModel

universe w

/-! ### Exact-coefficient `CohClose` step for any fault-tolerant kit -/

namespace Kit.ACircuit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ}
  {B M Out : Type} [Fintype B] [DecidableEq B] [Fintype Out] [DecidableEq Out]

/-- **Exact-coefficient Lemma 15.7 compilation step for any fault-tolerant kit `K`**. -/
theorem CohClose.compile_exact [Inhabited Lb] {W Sc Rb : Type} [Fintype W] [DecidableEq W]
    [Nonempty W] [Finite Sc] [Fintype Rb] [DecidableEq Rb] {K : Kit A A W Sc Rb} {t : ℕ}
    {C : ACircuit A n B M Out} {κ p ε : ℝ} {τ : Out → ℝ}
    (hK : K.IsFT t) (hκ : 1 ≤ κ) (hp : 0 ≤ p) (hsmall : (1 + 2 * κ * p) ^ K.recSize t ≤ κ)
    (h : CohClose.{w} C (exactRate (K.recSize t) t κ p) τ ε) :
    CohClose.{w} (K.compile C) p τ ε := by
  classical
  obtain ⟨_⟩ := nonempty_fintype Sc
  intro H₀ H _ _ _ _ Wt hW h₀ h1 hn
  have hDec := isSpanDecoder_runDec (C := C) hK
  have h2 := h _ _ _ (isSpanFamily_oneLevel_exact hK hκ hp hsmall hW) h₀ h1
    ((hDec.norm_sum_spanFam Wt h₀).trans hn)
  rwa [funext (hDec.outDistQ_sum_spanFam Wt h₀)] at h2

end Kit.ACircuit

/-! ### Exact-coefficient routed tower constant (`> 252×` sharper) -/

namespace MemTower

/-- **Exact-coefficient routed tower constant**: `1551000 · ((7 K + 1) rD K G) ^ 2`, improving on
`rH K G = 24 · 16305440 · ((7 K + 1) rD K G) ^ 2` by more than `252×`. -/
def rHExact (K G : ℕ) : ℕ := 1551000 * ((7 * K + 1) * rD K G) ^ 2

theorem rHExact_pos (K G : ℕ) : (0 : ℝ) < rHExact K G :=
  Nat.cast_pos.2 (Nat.mul_pos (by norm_num) (pow_pos (one_le_rM K G) 2))

/-- Formal `> 252×` sharpening: `252 * rHExact K G < rH K G` for every routing geometry `(K, G)`. -/
theorem rHExact_mul_252_lt_rH (K G : ℕ) : 252 * rHExact K G < rH K G := by
  unfold rHExact rH
  have hpos : 0 < ((7 * K + 1) * rD K G) ^ 2 := pow_pos (one_le_rM K G) 2
  nlinarith

end MemTower

/-! ### Exact-coefficient Steane compilation and routed Hamiltonian threshold -/

namespace SteaneKit

open MemTower ACircuit FProg

/-- Sharp upper bound `(1 + p) ^ M - 1 ≤ (M * p) / (1 - M * p)` for `0 ≤ p ≤ 1`, `M * p < 1`. -/
private theorem one_add_pow_sub_one_le_div {p : ℝ} (M : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hMp : (M : ℝ) * p < 1) :
    (1 + p) ^ M - 1 ≤ ((M : ℝ) * p) / (1 - (M : ℝ) * p) := by
  have h1 : (1 + p) ^ M * (1 - p) ^ M ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h2 : 1 - (M : ℝ) * p ≤ (1 - p) ^ M := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) M
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    exact this
  have hpos : 0 < 1 - (M : ℝ) * p := by linarith
  have hle : (1 + p) ^ M ≤ 1 / (1 - (M : ℝ) * p) := by
    rw [le_div_iff₀ hpos]
    calc (1 + p) ^ M * (1 - (M : ℝ) * p) ≤ (1 + p) ^ M * (1 - p) ^ M :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 1 := h1
  have hsub : 1 / (1 - (M : ℝ) * p) - 1 = ((M : ℝ) * p) / (1 - (M : ℝ) * p) := by
    field_simp [hpos.ne']
    ring
  linarith

/-- **Exact-coefficient Lemma 15.7 for compiling a circuit of the qubit family** (`A = 1010`,
`κ = 1004 / 1000`). -/
theorem cohClose_compile_exact {u : Prop} {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ}
    {Out : Type} [Fintype Out] [DecidableEq Out] (S : QSpec Q n Out)
    (h : ∀ j, InjOK u (S.kind j).op) (hc : ∀ y, InjOK u (S.compile.kind y).op) (hu : ¬ u)
    {p ε : ℝ} {τ : Out → ℝ} (hp : 0 ≤ p)
    (hsmall : (1 + 2 * (1004 / 1000) * p) ^ 1010 ≤ 1004 / 1000)
    (hC : CohClose.{w} (circOf S h)
      ((1 + exactRate 1010 1 (1004 / 1000) p) ^ 3 - 1) τ ε) :
    CohClose.{w} (circOf S.compile hc) p τ ε := by
  classical
  have h1 := cohClose_tfill h (exactRate_nonneg _ _ (by norm_num) hp) hC
  rw [← recSize_steaneKit (u := u)] at h1 hsmall
  have h2 := CohClose.compile_exact (steane_isFT hu) (by norm_num) hp hsmall h1
  obtain ⟨Dec, hDec⟩ := exists_isSpanDecoder_compile S h hc hu
  refine CohClose.of_blkBad hDec (fun x x' y hy hy' => cor_disjoint S h hu hy hy') le_rfl
    (fun x => length_cor_le S h _) hp ?_
  rwa [pow_one, add_sub_cancel_left]

/-- **Exact-coefficient one-level arithmetic for routed circuits**: below `1551000 M ^ 2 p ≤ 1`,
`(1 + exactRate 1010 1 (1004 / 1000) ((1 + p) ^ M - 1)) ^ 3 - 1 ≤ 1551000 M ^ 2 p ^ 2`. -/
theorem level_rate_exact_le {M : ℕ} (hM : 1 ≤ M) {p : ℝ} (hp : 0 ≤ p)
    (h : 1551000 * (M : ℝ) ^ 2 * p ≤ 1) :
    0 ≤ (1 + p) ^ M - 1 ∧
      (1 + 2 * (1004 / 1000) * ((1 + p) ^ M - 1)) ^ 1010 ≤ 1004 / 1000 ∧
      (1 + exactRate 1010 1 (1004 / 1000) ((1 + p) ^ M - 1)) ^ 3 - 1 ≤
        1551000 * (M : ℝ) ^ 2 * p ^ 2 := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (M : ℝ) * p ≤ 1 / 1551000 := by
    have h1 : (M : ℝ) * p ≤ (M : ℝ) ^ 2 * p := mul_le_mul_of_nonneg_right (by nlinarith) hp
    linarith
  have hp1 : p ≤ 1 := by
    have h1 : p ≤ (M : ℝ) * p := le_mul_of_one_le_left hp hM'
    linarith
  have hx0 : 0 ≤ (1 + p) ^ M - 1 := sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right hp))
  have hx : (1 + p) ^ M - 1 ≤ (1001 / 1000) * (M : ℝ) * p := by
    have hdiv := one_add_pow_sub_one_le_div M hp hp1 (by linarith)
    have hden : (1000 : ℝ) / 1001 ≤ 1 - (M : ℝ) * p := by linarith
    refine hdiv.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have hMp0 : 0 ≤ (M : ℝ) * p := by positivity
    nlinarith
  generalize (1 + p) ^ M - 1 = x at hx0 hx ⊢
  have hx_le : x ≤ 1001 / 1551000000 := by nlinarith
  have hs : (1 + 2 * (1004 / 1000) * x) ^ 1010 ≤ 1004 / 1000 :=
    AGPLemma10.one_add_two_mul_pow_le 1010 (by norm_num) hx0 (by linarith)
  have hsq : (1 + (1004 / 1000) * x) ^ 1010 * (1 + (1004 / 1000) * x) ^ 1010 ≤ 1004 / 1000 :=
    AGPLemma10.one_add_mul_pow_sq_le 1010 (by norm_num) hx0 (by linarith)
  have hch : (Nat.choose 1010 2 : ℝ) = 509545 := by
    rw [Nat.choose_two_right]
    norm_num
  have hy_const : exactRate 1010 1 (1004 / 1000) x ≤ exactConst 1010 1 (1004 / 1000) * x ^ 2 := by
    unfold exactRate exactConst
    rw [show (1 : ℕ) + 1 = 2 from rfl, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (le_of_eq (by ring))
  have hsc : exactConst 1010 1 (1004 / 1000) < 515685 := by
    unfold exactConst
    rw [show (1 : ℕ) + 1 = 2 from rfl, hch]
    norm_num
  have hy : exactRate 1010 1 (1004 / 1000) x ≤ 515685 * x ^ 2 :=
    hy_const.trans (mul_le_mul_of_nonneg_right hsc.le (sq_nonneg x))
  have hy0 : 0 ≤ exactRate 1010 1 (1004 / 1000) x := exactRate_nonneg _ _ (by norm_num) hx0
  refine ⟨hx0, hs, ?_⟩
  clear hs hsq hy_const hsc hch
  generalize exactRate 1010 1 (1004 / 1000) x = y at hy hy0 ⊢
  have hxsq : x ^ 2 ≤ (1001 / 1000) ^ 2 * (M : ℝ) ^ 2 * p ^ 2 := by
    have h1 := pow_le_pow_left₀ hx0 hx 2
    refine h1.trans (le_of_eq ?_)
    ring
  have hy_mp : y ≤ 515685 * (1001 / 1000) ^ 2 * (M : ℝ) ^ 2 * p ^ 2 :=
    hy.trans ((mul_le_mul_of_nonneg_left hxsq (by norm_num)).trans (le_of_eq (by ring)))
  have hy_small : y ≤ 1 / 1000000 := by
    have : x ^ 2 ≤ (1001 / 1551000000 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx_le 2
    norm_num at this ⊢
    linarith
  have hcub : (1 + y) ^ 3 - 1 = y * (3 + 3 * y + y ^ 2) := by ring
  rw [hcub]
  have hfac : 3 + 3 * y + y ^ 2 ≤ 3000004 / 1000000 := by
    have : y ^ 2 ≤ (1 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ hy0 hy_small 2
    norm_num at this ⊢
    linarith
  calc y * (3 + 3 * y + y ^ 2)
      ≤ (515685 * (1001 / 1000) ^ 2 * (M : ℝ) ^ 2 * p ^ 2) * (3000004 / 1000000) :=
        mul_le_mul hy_mp hfac (by positivity) (by positivity)
    _ ≤ 1551000 * (M : ℝ) ^ 2 * p ^ 2 := by
        have hMp2 : 0 ≤ (M : ℝ) ^ 2 * p ^ 2 := by positivity
        nlinarith

section Levels

variable {S Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type} [Fintype Out] [DecidableEq Out]
  {R K G : ℕ} (E : LevelLayout S R K G) {T : SiteSpec S Q Out}

/-- **Exact-coefficient Lemma 15.7 for one level of a routed tower**. -/
theorem cohClose_next_exact (h : T.spec.NoInj) (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) {p ε : ℝ} {ν : Out → ℝ} (hp : 0 ≤ p)
    (hle : rHExact K G * p ≤ 1)
    (hC : CohClose.{w} (circOf (u := False) T.spec (injOK_of_noInj h))
      (rHExact K G * p ^ 2) ν ε) :
    CohClose.{w} (circOf (u := False) (E.next T).spec
      (injOK_of_noInj (noInj_routed h.compile _ _ _))) p ν ε := by
  have hc : (rHExact K G : ℝ) = 1551000 * (((7 * K + 1) * rD K G : ℕ) : ℝ) ^ 2 := by
    unfold rHExact
    push_cast
    ring
  rw [hc] at hle hC
  obtain ⟨h1, h2, h3⟩ := level_rate_exact_le (one_le_rM K G) hp hle
  exact cohClose_routed h.compile (E.isSched_segTime hS) (E.gap_segTime_le hS hF) _ _ hp
    (cohClose_compile_exact T.spec (injOK_of_noInj h) (injOK_of_noInj h.compile) not_false h1 h2
      (hC.anti (one_add_pow_sub_one_nonneg (exactRate_nonneg _ _ (by norm_num) h1) 3) h3))

/-- **Exact-coefficient Lemma 15.7 for all levels of a routed tower**. -/
theorem cohClose_tower_exact (h : T.spec.NoInj) (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) {ε : ℝ} {ν : Out → ℝ} : ∀ (k : ℕ) {p : ℝ}, 0 ≤ p →
      rHExact K G * p ≤ 1 →
      CohClose.{w} (circOf (u := False) T.spec (injOK_of_noInj h))
        (towerRate (rHExact K G) 1 p k) ν ε →
      CohClose.{w} (circOf (u := False) (E.tower T k).spec (injOK_of_noInj (E.noInj_tower h k)))
        p ν ε
  | 0, p, _, _, hC => by
    rwa [towerRate_zero (rHExact_pos K G)] at hC
  | k + 1, p, hp, hle, hC => by
    have hq : (rHExact K G : ℝ) * p ^ 2 ≤ p := by nlinarith
    refine cohClose_next_exact E (E.noInj_tower h k) (E.isSched_tower hS k)
      (E.isFull_tower hS hF k) hp hle
      (cohClose_tower_exact h hS hF k (mul_nonneg (rHExact_pos K G).le (sq_nonneg p)) ?_ ?_)
    · exact (mul_le_mul_of_nonneg_left hq (rHExact_pos K G).le).trans hle
    · have hr : ∀ q m, towerRate (rHExact K G) 1 q m =
          (fun q => (rHExact K G : ℝ) * q ^ 2)^[m] q :=
        fun q m => towerRate_eq_iterate (r := 2) (rHExact_pos K G) le_rfl m
      rw [hr] at hC ⊢
      rwa [Function.iterate_succ_apply] at hC

end Levels

theorem towerRate_rHExact (K G : ℕ) (p : ℝ) (l : ℕ) :
    towerRate (rHExact K G) 1 p l = 1 / rHExact K G * (rHExact K G * p) ^ 2 ^ l := by
  have h : thresholdRate (rHExact K G) 1 = 1 / rHExact K G := by
    rw [thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one, one_div]
  rw [towerRate, h, div_div_eq_mul_div, div_one, mul_comm p]

/-- **Exact-coefficient bound at level `l` of a routed tower**. -/
theorem cohClose_tower_of_hasOneLaw_exact {S Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ}
    {Out : Type} [Fintype Out] [DecidableEq Out] {R K G : ℕ} (E : LevelLayout S R K G)
    {A : QSpec Q n Out} (hA : A.NoInj) {ν : Out → ℝ}
    (hP : (circOf (u := False) A (injOK_of_noInj hA)).HasOneLaw ν) (hν : IsProbDist ν)
    {τ : Fin (n + 2) → ℕ} (hS : A.IsSched τ) {R₀ K₀ G₀ : ℕ}
    (hG : ∀ j q, q ∈ A.blk j → A.gap τ j q ≤ G₀) (rt : Routes Q R₀ K₀) (site : LQ Q R₀ → S)
    {p : ℝ} (hp : 0 ≤ p) (hle : rHExact K G * p ≤ 1) {ε : ℝ} (hε1 : ε ≤ 1) {l : ℕ}
    (hl : (((n + 2) * ((7 * K₀ + 1) * rD K₀ G₀) : ℕ) : ℝ) *
      (1 / rHExact K G * (rHExact K G * p) ^ 2 ^ l) ≤ ε / 10) :
    CohClose.{w} (circOf (u := False) (E.tower (A.routed rt τ site) l).listed.spec
      (injOK_of_noInj (SiteSpec.noInj_listed (E.noInj_tower (noInj_routed hA rt τ site) l))))
      p ν ε := by
  have hc := rHExact_pos K G
  have hS₀ := QSpec.isSched_routed hS rt site
  refine cohClose_relist (E.isSched_tower hS₀ l) (Tuple.monotone_sort _) _ _ hp
    (cohClose_tower_exact E (noInj_routed hA rt τ site) hS₀ (QSpec.isFull_routed hS rt site)
      l hp hle ?_)
  rw [← towerRate_rHExact] at hl
  have hq := towerRate_nonneg (t := 1) hc hp l
  generalize towerRate (rHExact K G) 1 p l = q at hq hl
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

/-- **Exact-coefficient threshold theorem for continuous-time Hamiltonian noise with
nearest-neighbour gates (`> 252×` sharper than `threshold_hamiltonian_layout`)** (Gottesman,
Theorem 15.5 with Sections 15.2.2, 15.2.3). Holds on every layout hosting two lines (two lines or
the 2D square lattice), with polylogarithmic overhead, for every Hamiltonian noise strength
`rHExact K G * (m * η) ≤ 1 / 2` (on two lines `≈ 9.3 × 10⁻²⁷`, vs `≈ 3.7 × 10⁻²⁹` before). -/
theorem threshold_hamiltonian_layout_exact {S : Type} {R K G : ℕ} (E : LevelLayout S R K G)
    {Adj : S → S → Prop} {e : ℕ × Bool → S} {a : ℕ} (hE : E.HostsLines Adj e a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out]
      [DecidableEq Out] {A : QSpec Q n Out} (hA : A.NoInj) {ν : Out → ℝ},
      (circOf (u := False) A (injOK_of_noInj hA)).HasOneLaw ν → IsProbDist ν →
      ∀ {τ : Fin (n + 2) → ℕ} {col : Q → ℕ} {H : ℕ}, A.OnLine τ col H → ∀ {D : ℕ},
      (∀ j q, q ∈ A.blk j → A.gap τ j q ≤ D) →
      ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, rHExact K G * (m * η) ≤ 1 / 2 → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ L, (((A.ftLine τ col H E e L).n + 2 : ℕ) : ℝ) ≤
          polyBound C a ((H + 1) ^ 2 * (D + 1) * (n + 2 + Fintype.card Q)) ε ∧
        ∀ l ≥ L, ∃ hT : (A.ftLine τ col H E e l).spec.NoInj,
          Monotone (A.ftLine τ col H E e l).time ∧
          (A.ftLine τ col H E e l).spec.IsSched (A.ftLine τ col H E e l).time ∧
          (A.ftLine τ col H E e l).spec.IsFull (A.ftLine τ col H E e l).time ∧
          (A.ftLine τ col H E e l).Placed Adj ∧
          SiteSpec.HamClose.{w} (u := False) (A.ftLine τ col H E e l) (injOK_of_noInj hT) η m
            ν ε := by
  have hC1 : (1 : ℝ) ≤ rHExact K G := Nat.one_le_cast.2 (Nat.cast_pos.1 (rHExact_pos K G))
  obtain ⟨C, hC0, hC⟩ := exists_level_polyBound hC1 (B := 2640) (by norm_num) (one_le_rF R K G)
    hE.size_le
  refine ⟨C, hC0, fun {Q} _ _ {n Out} _ _ {A} hA {ν} hP hν {τ col H} hL {D} hD {η} hη {m} hlt {ε}
    hε hε1 => ?_⟩
  have hp : (0 : ℝ) ≤ m * η := mul_nonneg m.cast_nonneg hη
  have hPl : (A.routed (Routes.lane Q col (H + 1)) τ (e ∘ lsite col)).Placed Adj :=
    SiteSpec.Placed.mapSite hL.placed_routed hE.inj hE.adj
  unfold QSpec.ftLine
  generalize Routes.lane Q col (H + 1) = rt at hPl ⊢
  generalize e ∘ lsite col = site at hPl ⊢
  set X := (4 * (H + 1) + 1) * Fintype.card Q + (n + 2) * ((7 * (H + 1) + 1) * rD (H + 1) D)
  have hX' : (X : ℝ) ≤ 264 * ((H + 1) ^ 2 * (D + 1) * (n + 2 + Fintype.card Q) : ℕ) := by
    exact_mod_cast routed_lane_coef_le H D (n + 2) (Fintype.card Q)
  obtain ⟨L, hL', hs⟩ := hC hp hlt (V := (H + 1) ^ 2 * (D + 1) * (n + 2 + Fintype.card Q))
    (Nat.mul_pos (by positivity) (by omega)) (X := 10 * X) (by positivity) (by linarith) hε hε1
  have hS₀ := QSpec.isSched_routed hL.sched rt site
  have hF₀ := QSpec.isFull_routed hL.sched rt site
  have hSl := E.isSched_tower hS₀
  refine ⟨L, ?_, fun l hl => ⟨SiteSpec.noInj_listed (E.noInj_tower (noInj_routed hA rt τ site) l),
    SiteSpec.monotone_listed _, SiteSpec.isSched_listed (hSl l),
    SiteSpec.isFull_listed (hSl l) (E.isFull_tower hS₀ hF₀ l),
    SiteSpec.placed_listed (hSl l) (LevelLayout.placed_tower hE.fits hS₀ hPl l), ?_⟩⟩
  · refine le_trans ?_ hs
    have h1 := (Nat.le_add_right _ _).trans ((E.tower_card_le hS₀ hF₀ L).trans
      (Nat.mul_le_mul_left _ (QSpec.routed_card_le hL.sched hD rt site)))
    refine (Nat.cast_le.2 h1).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))
      (by positivity)
  · refine fun H _ _ _ _ _ _ hM hη hm _ ρ =>
      (cohClose_tower_of_hasOneLaw_exact E hA hP hν hL.sched hD rt site hp (by linarith) hε1
        ?_).statDist_of_isRegular hM hη hm ρ
    have h1 := hL' l hl
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_left _ _)) ?_).trans
      ((le_div_iff₀ (by norm_num)).2 ((le_of_eq (by ring)).trans h1))
    exact mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (rHExact_pos K G).le hp) _)

end SteaneKit

end HilbertMB
