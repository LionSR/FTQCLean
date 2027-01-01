/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Threshold
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gottesman's exact eq. (15.66) rate for Lemma 15.7 with truncated extended rectangles

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Section 15.8.3,
Lemma 15.7 (eqs. (15.59)–(15.96)) and Theorem 15.5 (eqs. (15.91)–(15.104)).

In the book's proof of Lemma 15.7, eq. (15.72) is false for truncated extended rectangles
(`NonMarkovianLevel.badness_not_local`). `FTQCLean.FT.Generic.CoherentNoise.Tower` repairs the proof
for every multi-block fault-tolerant protocol (`Kit`) and proves the one-level rate
`truncRate A t p = C(A, t + 1) (4 p) ^ (t + 1) (1 + 4 p) ^ A` whenever `(1 + 4 p) ^ A ≤ 2`.

Because `4 < 2 e` (`e / 2 > 1.359`), for every `t ≥ 1` and every `0 ≤ p ≤ 1 / (8 A)` (indeed
whenever `(1 + 4 p) ^ A ≤ (e / 2) ^ (t + 1)`), one has
`(1 + 4 p) ^ A ≤ exp (4 A p) ≤ exp (1 / 2) < (e / 2) ^ 2 ≤ (e / 2) ^ (t + 1)` and hence

    truncRate A t p = C(A, t + 1) (4 p) ^ (t + 1) (1 + 4 p) ^ A
                    ≤ C(A, t + 1) (2 e p) ^ (t + 1),

recovering **Gottesman's exact printed eq. (15.66) rate `C(A, t + 1) (2 e p) ^ (t + 1)` with
constant `1`** for every multi-block fault-tolerant protocol (`t ≥ 1`) at every level of the
concatenation, with no extra constant factor. At `t = 1`, `4 e² < 32`, so the exact book rate
strictly improves the Steane coherent threshold from `1 / 16305440` to `> 1 / 15060227`.

## Main definitions

* `CoherentTower.bookRate`, `CoherentTower.bookConst`: Gottesman's eq. (15.66) rate
  `C(A, t + 1) (2 e q) ^ (t + 1)` and its constant `C(A, t + 1) (2 e) ^ (t + 1)`.
* `HilbertMB.Kit.bookThreshold`: the threshold rate using `bookConst`.

## Main statements

* `CoherentTower.truncRate_le_bookRate`, `CoherentTower.truncRate_le_bookRate_of_le`:
  `truncRate A t q ≤ bookRate A t q` for `t ≥ 1` and `8 A q ≤ 1` (or `(1 + 4 q) ^ A ≤ (e/2)^(t+1)`).
* `HilbertMB.Kit.isLocallyBounded_bad_bookRate`, `HilbertMB.Kit.isSpanFamily_oneLevel_bookRate`:
  **Lemma 15.7 (one level)** at Gottesman's exact eq. (15.66) rate `C(A, t + 1) (2 e p) ^ (t + 1)`.
* `HilbertMB.Kit.isLocallyBounded_badTow_bookRate`, `HilbertMB.Kit.isSpanFamily_tower_bookRate`:
  **Lemma 15.7 (all levels `k`)** at the exact eq. (15.66) tower rate.
* `HilbertMB.Kit.statDist_tower_le_bookRate`, `HilbertMB.Kit.exists_level_statDist_bookRate`,
  `HilbertMB.Kit.exists_level_statDist_mixed_bookRate`,
  `HilbertMB.Kit.exists_level_statDist_unitary_bookRate`: **Theorem 15.5** from Lemma 15.7 at
  the exact eq. (15.66) rate.
* `HilbertMB.SteaneKit.steane_bookThreshold_gt`,
  `HilbertMB.SteaneKit.steane_exists_level_statDist_bookRate`: Steane coherent threshold
  `> 1 / 15060227`.
-/

open Finset Matrix

namespace CoherentTower

/-- **Gottesman's eq. (15.66) rate**: `C(A, t + 1) (2 e q) ^ (t + 1)`. -/
noncomputable def bookRate (A t : ℕ) (q : ℝ) : ℝ :=
  A.choose (t + 1) * (2 * Real.exp 1 * q) ^ (t + 1)

/-- **Gottesman's eq. (15.66) level-reduction constant**: `C(A, t + 1) (2 e) ^ (t + 1)`. -/
noncomputable def bookConst (A t : ℕ) : ℝ :=
  A.choose (t + 1) * (2 * Real.exp 1) ^ (t + 1)

theorem bookRate_eq_mul_pow (A t : ℕ) (q : ℝ) :
    bookRate A t q = bookConst A t * q ^ (t + 1) := by
  unfold bookRate bookConst
  rw [mul_pow, mul_assoc]

theorem bookRate_nonneg (A t : ℕ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ bookRate A t q := by
  unfold bookRate
  positivity

theorem bookConst_pos {A t : ℕ} (hA : t + 1 ≤ A) : 0 < bookConst A t := by
  have : 0 < A.choose (t + 1) := Nat.choose_pos hA
  unfold bookConst
  positivity

/-- `exp (1 / 2) < (e / 2) ^ 2` (equivalently `16 < e ^ 3`). -/
theorem exp_half_lt_exp_div_two_sq : Real.exp (1 / 2 : ℝ) < (Real.exp 1 / 2) ^ 2 := by
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hsq_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hrhs_pos : 0 < (Real.exp 1 / 2) ^ 2 := by positivity
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hlt : Real.exp (1 / 2 : ℝ) ^ 2 < ((Real.exp 1 / 2) ^ 2) ^ 2 := by
    rw [hsq]
    have hcube : (16 : ℝ) < Real.exp 1 ^ 3 := by
      have h1 : (16 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
      exact h1.trans (pow_lt_pow_left₀ he (by norm_num) (by norm_num))
    have h4 : 16 * Real.exp 1 < Real.exp 1 ^ 4 := by
      calc 16 * Real.exp 1 < Real.exp 1 ^ 3 * Real.exp 1 :=
            mul_lt_mul_of_pos_right hcube (by linarith)
        _ = Real.exp 1 ^ 4 := by ring
    calc Real.exp 1 = (16 * Real.exp 1) / 16 := by ring
      _ < Real.exp 1 ^ 4 / 16 := div_lt_div_of_pos_right h4 (by norm_num)
      _ = ((Real.exp 1 / 2) ^ 2) ^ 2 := by ring
  nlinarith [sq_nonneg ((Real.exp 1 / 2) ^ 2 - Real.exp (1 / 2 : ℝ))]

/-- `exp (1 / 2) < 2`. -/
theorem exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have he : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  nlinarith

theorem one_add_four_mul_pow_le_exp_half (A : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (h8 : 8 * (A : ℝ) * q ≤ 1) : (1 + 4 * q) ^ A ≤ Real.exp (1 / 2 : ℝ) := by
  have h1 : (1 + 4 * q) ^ A ≤ Real.exp (4 * q) ^ A :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4 * q)]) A
  rw [← Real.exp_natCast_mul] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  linarith

theorem one_add_four_mul_pow_le_exp_div_two_pow (A : ℕ) {t : ℕ} (ht : 1 ≤ t) {q : ℝ} (hq : 0 ≤ q)
    (h8 : 8 * (A : ℝ) * q ≤ 1) : (1 + 4 * q) ^ A ≤ (Real.exp 1 / 2) ^ (t + 1) := by
  have he1 : (1 : ℝ) ≤ Real.exp 1 / 2 := by
    have := Real.exp_one_gt_d9
    linarith
  calc (1 + 4 * q) ^ A ≤ Real.exp (1 / 2 : ℝ) := one_add_four_mul_pow_le_exp_half A hq h8
    _ ≤ (Real.exp 1 / 2) ^ 2 := exp_half_lt_exp_div_two_sq.le
    _ ≤ (Real.exp 1 / 2) ^ (t + 1) := pow_le_pow_right₀ he1 (by omega)

/-- **Comparison with Gottesman's eq. (15.66) rate**: whenever `(1 + 4 q) ^ A ≤ (e / 2) ^ (t + 1)`,
the truncated-exRec rate `truncRate A t q` is bounded by Gottesman's exact printed rate
`C(A, t + 1) (2 e q) ^ (t + 1)`. -/
theorem truncRate_le_bookRate {A t : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hsmall : (1 + 4 * q) ^ A ≤ (Real.exp 1 / 2) ^ (t + 1)) :
    truncRate A t q ≤ bookRate A t q := by
  have h0 : 0 ≤ (A.choose (t + 1) : ℝ) * (4 * q) ^ (t + 1) := by positivity
  calc truncRate A t q = A.choose (t + 1) * (4 * q) ^ (t + 1) * (1 + 4 * q) ^ A := rfl
    _ ≤ A.choose (t + 1) * (4 * q) ^ (t + 1) * (Real.exp 1 / 2) ^ (t + 1) :=
        mul_le_mul_of_nonneg_left hsmall h0
    _ = A.choose (t + 1) * ((4 * q) * (Real.exp 1 / 2)) ^ (t + 1) := by
        rw [mul_assoc, ← mul_pow]
    _ = bookRate A t q := by
        unfold bookRate
        congr 2
        ring

/-- For every `t ≥ 1` and `0 ≤ q` with `8 A q ≤ 1`, `truncRate A t q` is bounded by Gottesman's
exact printed eq. (15.66) rate `C(A, t + 1) (2 e q) ^ (t + 1)`. -/
theorem truncRate_le_bookRate_of_le {A t : ℕ} (ht : 1 ≤ t) {q : ℝ} (hq : 0 ≤ q)
    (h8 : 8 * (A : ℝ) * q ≤ 1) :
    truncRate A t q ≤ bookRate A t q :=
  truncRate_le_bookRate hq (one_add_four_mul_pow_le_exp_div_two_pow A ht hq h8)

/-- At `t = 1`, Gottesman's constant `C(A, 2) (2 e)²` is strictly smaller than `truncConst A 1`
(`2 C(A, 2) 4² = 32 C(A, 2)`), since `4 e² < 32`. -/
theorem bookConst_one_lt_truncConst_one {A : ℕ} (hA : 2 ≤ A) :
    bookConst A 1 < truncConst A 1 := by
  have hch : (0 : ℝ) < A.choose 2 := Nat.cast_pos.2 (Nat.choose_pos hA)
  have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hsq : (2 * Real.exp 1) ^ 2 < 2 * (4 : ℝ) ^ 2 := by nlinarith
  unfold bookConst truncConst
  rw [show (1 : ℕ) + 1 = 2 from rfl]
  nlinarith

end CoherentTower

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianLevel

namespace Kit

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] [Inhabited Lb]

/-- **The threshold rate using Gottesman's exact eq. (15.66) constant**:
`min (1 / (8 A)) (bookConst A t ^ (-1 / t))`, `A = Kit.recSize`,
`bookConst A t = C(A, t + 1) (2 e) ^ (t + 1)`. -/
noncomputable def bookThreshold (K : Kit A' A W Sc Rb) (t : ℕ) : ℝ :=
  min (1 / (8 * K.recSize t)) (thresholdRate (bookConst (K.recSize t) t) t)

omit [Inhabited Lb] in
theorem bookConst_recSize_pos (K : Kit A' A W Sc Rb) (t : ℕ) :
    0 < bookConst (K.recSize t) t :=
  bookConst_pos (le_max_right _ _)

omit [Inhabited Lb] in
theorem bookThreshold_pos (K : Kit A' A W Sc Rb) (t : ℕ) : 0 < K.bookThreshold t := by
  have h : (0 : ℝ) < K.recSize t := Nat.cast_pos.2 (K.recSize_pos t)
  exact lt_min (by positivity) (thresholdRate_pos (K.bookConst_recSize_pos t))

omit [Inhabited Lb] in
theorem eight_mul_recSize_mul_le_one (K : Kit A' A W Sc Rb) {t : ℕ} {p : ℝ}
    (h : p ≤ K.bookThreshold t) : 8 * (K.recSize t : ℝ) * p ≤ 1 := by
  have hA : (0 : ℝ) < K.recSize t := Nat.cast_pos.2 (K.recSize_pos t)
  have h2 := h.trans (min_le_left _ _)
  rw [le_div_iff₀ (by positivity)] at h2
  linarith

omit [Inhabited Lb] in
/-- At `t = 1`, `bookThreshold` is at least `cohThreshold` (strictly greater whenever the
level-reduction term dominates `1 / (8 A)`). -/
theorem cohThreshold_one_le_bookThreshold_one (K : Kit A' A W Sc Rb) :
    K.cohThreshold 1 ≤ K.bookThreshold 1 := by
  have hA : 2 ≤ K.recSize 1 := le_max_right _ _
  have hlt := bookConst_one_lt_truncConst_one hA
  have hbp := K.bookConst_recSize_pos 1
  have htr : thresholdRate (truncConst (K.recSize 1) 1) 1 ≤
      thresholdRate (bookConst (K.recSize 1) 1) 1 := by
    simp only [thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one]
    exact inv_anti₀ hbp hlt.le
  exact min_le_min le_rfl htr

/-! ### Lemma 15.7 at Gottesman's exact eq. (15.66) rate -/

omit [Inhabited Lb] in
/-- **Lemma 15.7 (one level) at Gottesman's exact eq. (15.66) rate**: for any multi-block
fault-tolerant protocol (`t ≥ 1`) and `0 ≤ p ≤ 1 / (8 A)`, the sums of operators over fault paths
with the same bad truncated exRecs are locally bounded with Gottesman's exact printed rate
`C(A, t + 1) (2 e p) ^ (t + 1)` (constant `1`). -/
theorem isLocallyBounded_bad_bookRate (K : Kit A' A W Sc Rb) {n : ℕ} {B M Out : Type}
    [Fintype B] [DecidableEq B] [DecidableEq Out] (C : ACircuit A' n B M Out) {t : ℕ} (ht : 1 ≤ t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Wt : Finset (Fin (K.nc C + 2)) → E} {p : ℝ} (hp : 0 ≤ p)
    (h8 : 8 * (K.recSize t : ℝ) * p ≤ 1) (hW : IsLocallyBounded Wt fun _ => p) :
    IsLocallyBounded (fun Ω => ∑ F' with (K.level C).bad t F' = Ω, Wt F')
      fun _ => bookRate (K.recSize t) t p := by
  have hsmall : (1 + 4 * p) ^ K.recSize t ≤ 2 :=
    (one_add_four_mul_pow_le_exp_half (K.recSize t) hp h8).trans exp_half_lt_two.le
  exact (isLocallyBounded_bad K C t hp hsmall hW).mono_const
    (truncRate_nonneg _ _ hp) (truncRate_le_bookRate_of_le ht hp h8)

/-- **Lemma 15.7 (operator family, one level) at Gottesman's exact eq. (15.66) rate** (Gottesman,
Section 15.8.3, eqs. (15.59)–(15.66)): for any multi-block fault-tolerant kit (`t ≥ 1`) and
`0 ≤ p` with `8 A p ≤ 1`, the decoded family of a locally bounded family of rate `p` is locally
bounded with exact rate `C(A, t + 1) (2 e p) ^ (t + 1)`. -/
theorem isSpanFamily_oneLevel_bookRate {K : Kit A' A W Sc Rb} {n : ℕ} {B M Out : Type}
    [Fintype B] [DecidableEq B] [DecidableEq Out] {C : ACircuit A' n B M Out} {t : ℕ}
    (hK : K.IsFT t) (ht : 1 ≤ t) {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Wt : Finset (Fin (K.nc C + 2)) → H₀ →L[ℂ] StateSp ((K.compile C).Rec × (B × W → Lb)) H}
    {p : ℝ} (hp : 0 ≤ p) (h8 : 8 * (K.recSize t : ℝ) * p ≤ 1)
    (hW : IsSpanFamily (K.compile C).runSpan Wt p) :
    IsSpanFamily C.runSpan (spanFam (isSpanDecoder_runDec (C := C) hK) Wt)
      (bookRate (K.recSize t) t p) :=
  (isSpanDecoder_runDec hK).isSpanFamily hW.mem
    (isLocallyBounded_bad_bookRate K C ht hp h8 hW.bound)

section Tower

variable [Nonempty W] [Fintype Sc] [DecidableEq Sc] {Out : Type} [DecidableEq Out]

omit [Inhabited Lb] in
/-- **Lemma 15.7 for every level `k` at Gottesman's exact eq. (15.66) tower rate**:
for `p ≤ K.bookThreshold t`, the level-`k` bad-location sums are locally bounded with rate
`p_th (p / p_th) ^ ((t + 1) ^ k)`, where `p_th = (C(A, t + 1) (2 e) ^ (t + 1)) ^ (-1 / t)`. -/
theorem isLocallyBounded_badTow_bookRate (K : Kit A A W Sc Rb) {t : ℕ} (ht : 1 ≤ t)
    (s : KSpec A Out) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (k : ℕ) (Wt : Finset (Fin ((K.lev s k).n + 2)) → E) (p : ℝ), 0 ≤ p →
      p ≤ K.bookThreshold t → IsLocallyBounded Wt (fun _ => p) →
        IsLocallyBounded (fun Ω => ∑ Φ with K.badTow t s k Φ = Ω, Wt Φ)
          fun _ => towerRate (bookConst (K.recSize t) t) t p k
  | 0, Wt, p, _, _, hW => by
    have h : (fun Ω => ∑ Φ with K.badTow t s 0 Φ = Ω, Wt Φ) = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset (Fin (s.n + 2)) => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, towerRate_zero (K.bookConst_recSize_pos t)]
    exact hW
  | k + 1, Wt, p, hp, hle, hW => by
    have hc := K.bookConst_recSize_pos t
    have h8 := K.eight_mul_recSize_mul_le_one hle
    have h1 := isLocallyBounded_bad_bookRate K (K.lev s k).circ ht hp h8 hW
    rw [show (fun _ : Fin ((K.lev s k).n + 2) => bookRate (K.recSize t) t p) =
        fun _ => bookConst (K.recSize t) t * p ^ (t + 1) from
        funext fun _ => bookRate_eq_mul_pow _ _ _] at h1
    have hp' : 0 ≤ bookConst (K.recSize t) t * p ^ (t + 1) := by positivity
    have hle' : bookConst (K.recSize t) t * p ^ (t + 1) ≤ K.bookThreshold t := by
      refine (mul_pow_le_self hc (r := t + 1) (by omega) hp ?_).trans hle
      rw [Nat.add_sub_cancel]
      exact hle.trans (min_le_right _ _)
    have h2 := isLocallyBounded_badTow_bookRate K ht s k _ _ hp' hle' h1
    rw [BitTower.towerRate_eq_iterate' t hc ht,
      ← Function.iterate_succ_apply (fun q => _ * q ^ (t + 1)),
      ← BitTower.towerRate_eq_iterate' t hc ht] at h2
    have e : (fun Ω => ∑ Φ with K.badTow t s (k + 1) Φ = Ω, Wt Φ) = fun Ω =>
        ∑ Ψ with K.badTow t s k Ψ = Ω,
          ∑ F' with (K.level (K.lev s k).circ).bad t F' = Ψ, Wt F' :=
      funext fun Ω => BitTower.sum_filter_comp_eq _ (K.badTow t s k) Wt Ω
    rw [e]
    exact h2

omit [Inhabited Lb] in
/-- **Lemma 15.7 (operator family, all levels `k`) at Gottesman's exact eq. (15.66) rate**. -/
theorem isSpanFamily_tower_bookRate {K : Kit A A W Sc Rb} {t : ℕ} (ht : 1 ≤ t) {s : KSpec A Out}
    {k : ℕ} {J : Type} [Fintype J]
    {Dec : ((K.lev s k).circ.Rec × ((K.lev s k).B → Lb) → ℂ) →ₗ[ℂ]
      ((s.circ.Rec × (s.B → Lb)) × J → ℂ)}
    (hDec : IsSpanDecoder (K.lev s k).circ.runSpan s.circ.runSpan (K.badTow t s k)
      (K.lev s k).circ.readR s.circ.readR J Dec)
    {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Wt : Finset (Fin ((K.lev s k).n + 2)) →
      H₀ →L[ℂ] StateSp ((K.lev s k).circ.Rec × ((K.lev s k).B → Lb)) H}
    {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ K.bookThreshold t)
    (hW : IsSpanFamily (K.lev s k).circ.runSpan Wt p) :
    IsSpanFamily s.circ.runSpan (spanFam hDec Wt)
      (towerRate (bookConst (K.recSize t) t) t p k) :=
  hDec.isSpanFamily hW.mem (isLocallyBounded_badTow_bookRate K ht s k Wt p hp hle hW.bound)

variable [Fintype Out]

/-- **Distance to the ideal outcome distribution at level `k` using Gottesman's exact eq. (15.66)
rate** (Gottesman, eqs. (15.97)–(15.104)). -/
theorem statDist_tower_le_bookRate {K : Kit A A W Sc Rb} {t : ℕ} (hK : K.IsFT t) (ht : 1 ≤ t)
    {s : KSpec A Out} (hs : s.circ.IsPure) {k : ℕ}
    {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Wt : Finset (Fin ((K.lev s k).n + 2)) →
      H₀ →L[ℂ] StateSp ((K.lev s k).circ.Rec × ((K.lev s k).B → Lb)) H}
    {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ K.bookThreshold t)
    (hW : IsSpanFamily (K.lev s k).circ.runSpan Wt p) {h₀ : H₀} (h1 : ‖h₀‖ ≤ 1)
    (hn : ‖(∑ Φ, Wt Φ) h₀‖ = 1) :
    statDist (outDistQ (K.lev s k).circ.readR ((∑ Φ, Wt Φ) h₀)) s.circ.cm.ideal ≤
      ((1 + towerRate (bookConst (K.recSize t) t) t p k) ^ (s.n + 2) - 1) *
        (2 + 3 * ((1 + towerRate (bookConst (K.recSize t) t) t p k) ^ (s.n + 2) - 1)) := by
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_towDec hK s k
  have h := (isSpanFamily_tower_bookRate ht hDec hp hle hW).statDist_le (f := s.circ.readR)
    s.circ.cm.isProbDist_ideal (fun ξ hξ ξ' hξ' => hs.exists_gramQ_eq hξ hξ') h1
    ((hDec.norm_sum_spanFam Wt h₀).trans hn)
  rwa [funext (hDec.outDistQ_sum_spanFam Wt h₀), Fintype.card_fin] at h

/-- **Theorem 15.5 from Lemma 15.7 at Gottesman's exact eq. (15.66) rate**, pure bath state. -/
theorem exists_level_statDist_bookRate {K : Kit A A W Sc Rb} {t : ℕ} (hK : K.IsFT t) (ht : 1 ≤ t)
    (s : KSpec A Out) (hs : s.circ.IsPure) {p : ℝ} (hp : 0 ≤ p) (hlt : p < K.bookThreshold t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (Wt : Finset (Fin ((K.lev s L).n + 2)) →
        H₀ →L[ℂ] StateSp ((K.lev s L).circ.Rec × ((K.lev s L).B → Lb)) H),
      IsSpanFamily (K.lev s L).circ.runSpan Wt p → ∀ h₀ : H₀, ‖h₀‖ ≤ 1 →
        ‖(∑ Φ, Wt Φ) h₀‖ = 1 →
        statDist (outDistQ (K.lev s L).circ.readR ((∑ Φ, Wt Φ) h₀)) s.circ.cm.ideal ≤ ε := by
  have hc := K.bookConst_recSize_pos t
  obtain ⟨L₀, hL₀⟩ := exists_level_tower_lt hc (by omega : t ≠ 0) hp
    (hlt.trans_le (min_le_right _ _)) (s.n + 2) (lt_min one_pos (by positivity : 0 < ε / 5))
  refine ⟨L₀, fun L hL H₀ _ _ H _ _ Wt hW h₀ h1 hn => ?_⟩
  have he := hL₀ L hL
  have he0 := one_add_pow_sub_one_nonneg (towerRate_nonneg (t := t) hc hp L) (s.n + 2)
  refine (statDist_tower_le_bookRate hK ht hs hp hlt.le hW h1 hn).trans
    ((mul_two_add_three_mul_le he0 (he.le.trans (min_le_left _ _))).trans ?_)
  linarith [he.trans_le (min_le_right _ _)]

/-- **Theorem 15.5 from Lemma 15.7 at Gottesman's exact eq. (15.66) rate**, mixed bath state. -/
theorem exists_level_statDist_mixed_bookRate {K : Kit A A W Sc Rb} {t : ℕ} (hK : K.IsFT t)
    (ht : 1 ≤ t) (s : KSpec A Out) (hs : s.circ.IsPure) {p : ℝ} (hp : 0 ≤ p)
    (hlt : p < K.bookThreshold t) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (Wt : Finset (Fin ((K.lev s L).n + 2)) →
        H₀ →L[ℂ] StateSp ((K.lev s L).circ.Rec × ((K.lev s L).B → Lb)) H),
      IsSpanFamily (K.lev s L).circ.runSpan Wt p → ∀ {ι : Type} (ρ : BathMixture H₀ ι),
        (ρ.avg fun h => ‖(∑ Φ, Wt Φ) h‖ ^ 2) = 1 →
        statDist (ρ.law fun h => outDistQ (K.lev s L).circ.readR ((∑ Φ, Wt Φ) h))
          s.circ.cm.ideal ≤ ε := by
  obtain ⟨L₀, h⟩ := exists_level_statDist_bookRate hK ht s hs hp hlt hε
  refine ⟨L₀, fun L hL H₀ _ _ H _ _ Wt hW ι ρ hn => ?_⟩
  have h1 := h L hL (PureBath ι H₀) (PureBath ι H) (fun Φ => ampl ι (Wt Φ))
    ⟨fun Φ f => ampl_mem_span (hW.mem Φ) f, isLocallyBounded_ampl hW.bound⟩ ρ.purify
    ρ.norm_purify.le
  rw [← ampl_sum, ρ.outDistQ_ampl_purify] at h1
  exact h1 (ρ.norm_ampl_purify_eq_one hn)

/-- **Theorem 15.5 for circuits of unitary gates at Gottesman's exact eq. (15.66) rate**. -/
theorem exists_level_statDist_unitary_bookRate {K : Kit A A W Sc Rb} {t : ℕ} (hK : K.IsFT t)
    (ht : 1 ≤ t) (s : KSpec A Out) (hs : ∀ j, Subsingleton (A.O (s.circ.prog.sh j))) {p : ℝ}
    (hp : 0 ≤ p) (hlt : p < K.bookThreshold t) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (Wt : Finset (Fin ((K.lev s L).n + 2)) →
        H₀ →L[ℂ] StateSp ((K.lev s L).circ.Rec × ((K.lev s L).B → Lb)) H),
      IsSpanFamily (K.lev s L).circ.runSpan Wt p → ∀ {ι : Type} (ρ : BathMixture H₀ ι),
        (ρ.avg fun h => ‖(∑ Φ, Wt Φ) h‖ ^ 2) = 1 →
        statDist (ρ.law fun h => outDistQ (K.lev s L).circ.readR ((∑ Φ, Wt Φ) h))
          s.circ.cm.ideal ≤ ε :=
  exists_level_statDist_mixed_bookRate hK ht s (s.circ.isPure_of_subsingleton hs) hp hlt hε

end Tower

end Kit

/-! ### The Steane kit at Gottesman's exact eq. (15.66) rate -/

namespace SteaneKit

open Kit CoherentTower

variable {u : Prop}

/-- **Improved threshold of the Steane kit using Gottesman's exact eq. (15.66) rate**:
`C(1010, 2) (2 e)² < 15060227`, strictly improving `steane_cohThreshold = 1 / 16305440`. -/
theorem steane_bookThreshold_gt : (1 : ℝ) / 15060227 < (steaneKit u).bookThreshold 1 := by
  have h : (steaneKit u).recSize 1 = 1010 := by
    rw [recSize, steane_exRec_bound]
    norm_num
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hbc : bookConst 1010 1 < 15060227 := by
    have hch : (Nat.choose 1010 2 : ℝ) = 509545 := by
      rw [Nat.choose_two_right]
      norm_num
    unfold bookConst
    rw [show (1 : ℕ) + 1 = 2 from rfl, hch]
    have hsq : (2 * Real.exp 1) ^ 2 < (2 * (2.7182818286 : ℝ)) ^ 2 := by gcongr
    have hmul : (509545 : ℝ) * (2 * Real.exp 1) ^ 2 <
        (509545 : ℝ) * (2 * (2.7182818286 : ℝ)) ^ 2 := by gcongr
    exact hmul.trans (by norm_num)
  have hbc0 : 0 < bookConst 1010 1 := bookConst_pos (by norm_num)
  rw [bookThreshold, h, thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one]
  refine lt_min (by norm_num) ?_
  rw [one_div]
  exact inv_strictAnti₀ hbc0 hbc

/-- **Theorem 15.5 for the Steane protocol from Lemma 15.7 at the improved rate `1 / 15060227`**:
for circuits of unitary gates over the alphabet of the Steane kit, any input state and any mixed
state of the bath, up to `p ≤ 1 / 15060227` (strictly exceeding `1 / 16305440`). -/
theorem steane_exists_level_statDist_bookRate (hu : ¬u) {Out : Type} [Fintype Out] [DecidableEq Out]
    (s : KSpec (alphabet u) Out) (hs : ∀ j, Subsingleton ((alphabet u).O (s.circ.prog.sh j)))
    {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ 1 / 15060227) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (Wt : Finset (Fin (((steaneKit u).lev s L).n + 2)) → H₀ →L[ℂ]
        StateSp (((steaneKit u).lev s L).circ.Rec × (((steaneKit u).lev s L).B → F2)) H),
      IsSpanFamily ((steaneKit u).lev s L).circ.runSpan Wt p →
        ∀ {ι : Type} (ρ : BathMixture H₀ ι), (ρ.avg fun h => ‖(∑ Φ, Wt Φ) h‖ ^ 2) = 1 →
        statDist (ρ.law fun h => outDistQ ((steaneKit u).lev s L).circ.readR ((∑ Φ, Wt Φ) h))
          s.circ.cm.ideal ≤ ε :=
  exists_level_statDist_unitary_bookRate (steane_isFT hu) le_rfl s hs hp
    (hle.trans_lt steane_bookThreshold_gt) hε

end SteaneKit

end HilbertMB
