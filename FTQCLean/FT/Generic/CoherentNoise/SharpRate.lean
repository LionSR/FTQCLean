/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.MalignantPairsOverlapping
import FTQCLean.FT.Generic.NoiseThresholds.HamiltonianFamily
import FTQCLean.FT.Generic.CoherentNoise.BookRate

/-!
# Exact-coefficient `K`-optimized Lemma 15.7 and Theorem 15.5 on full Hilbert space and Hamiltonians

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Section 15.8.3,
Definition 15.2 (p. 308), Theorem 15.5 (p. 309), Lemmas 15.6 and 15.7 (eqs. (15.59)–(15.104)).

`FTQCLean.FT.Generic.CoherentNoise.BookRate` recovers Gottesman's exact printed eq. (15.66) rate
`C(A, t + 1) (2 e p) ^ (t + 1)` via `K = 2` in `CoherentTruncated.explSum_le`. Wiring the
exact-leading-coefficient two-weight exploration bound of `FTQCLean.FT.Tower.Coherent.ExactCoeff`
(`DagExRec.Wiring.norm_sum_superset_bad_le_exactRate`, `exactRate A t κ p =
C(A, t + 1) (κ p)^{t + 1} (1 + κ p)^{2 A}`) directly into arbitrary multi-block fault-tolerant
kits (`HilbertMB.Kit`) and continuous-time Hamiltonian models (`Kit.ACircuit.HamModel`) yields the
per-level constant

    exactConst A t κ = κ · C(A, t + 1) · κ ^ (t + 1) = C(A, t + 1) · κ ^ (t + 2)

whenever `κ > 1` and `2 κ² A p ≤ κ - 1` (which simultaneously guarantees `(1 + 2 κ p) ^ A ≤ κ`
and `(1 + κ p) ^ (2 A) ≤ κ` by `AGPLemma10.one_add_two_mul_pow_le` and
`AGPLemma10.one_add_mul_pow_sq_le`). Optimizing `κ` near `1` beats Gottesman's printed eq. (15.66)
constant `C(A, t + 1) (2 e) ^ (t + 1)` by nearly `(2 e) ^ (t + 1)` (over `29.2×` at `t = 1`) and
`truncConst` by nearly `32×` at `t = 1`, unconditionally on full Hilbert space and continuous-time
Hamiltonian noise with arbitrary infinite-dimensional Hilbert-space baths.

## Main definitions

* `HilbertMB.Kit.exactThreshold`:
  `min ((κ - 1) / (2 κ² A)) (thresholdRate (exactConst A t κ) t)`.

## Main statements

* `CoherentTower.exactConst_lt_bookConst`: `exactConst A t κ < bookConst A t` whenever
  `κ ^ (t + 2) < (2 e) ^ (t + 1)`.
* `HilbertMB.Kit.isLocallyBounded_bad_exact`, `HilbertMB.Kit.isSpanFamily_oneLevel_exact`,
  `HilbertMB.Kit.isLocallyBounded_badTow_exact`, `HilbertMB.Kit.isSpanFamily_tower_exact`:
  **Lemma 15.7** (one level and all levels `k`) at `exactRate` / `exactConst`.
* `HilbertMB.Kit.statDist_tower_le_exact`, `HilbertMB.Kit.exists_level_statDist_exact`,
  `HilbertMB.Kit.exists_level_statDist_mixed_exact`,
  `HilbertMB.Kit.exists_level_statDist_unitary_exact`: **Theorem 15.5** on full Hilbert space at
  `K.exactThreshold t κ`.
* `HilbertMB.Kit.statDist_tower_le_of_hamModel_exact`,
  `HilbertMB.Kit.exists_level_statDist_of_hamModel_exact`,
  `HilbertMB.Kit.exists_level_statDist_of_hamModel_pure_exact`,
  `HilbertMB.Kit.exists_level_statDist_unitary_of_hamModel_exact`: **Theorem 15.5 for
  continuous-time Hamiltonian noise (`HamModel`)** at `K.exactThreshold t κ`.
* `HilbertMB.SteaneKit.steane_exactThreshold_gt`,
  `HilbertMB.SteaneKit.steane_exactThreshold_gt_mul_bookThreshold`: unconditional Steane
  threshold `> 1 / 515685` (`κ = 1004 / 1000`), proved to exceed `29.2×` Gottesman's eq. (15.66)
  threshold (`1 / 15060227`) and `31.6×` `steane_cohThreshold` (`1 / 16305440`).
* `HilbertMB.SteaneKit.steane_exists_level_statDist_exact`,
  `HilbertMB.SteaneKit.steane_exists_level_statDist_of_hamModel_exact`: full Hilbert-space
  coherent and continuous-time Hamiltonian Theorem 15.5 for the Steane protocol up to `1 / 515685`.
-/

open Finset Matrix

namespace CoherentTower

/-- Whenever `κ ^ (t + 2) < (2 e) ^ (t + 1)`, `exactConst A t κ` is strictly smaller than
Gottesman's printed eq. (15.66) constant `bookConst A t = C(A, t + 1) (2 e) ^ (t + 1)`. -/
theorem exactConst_lt_bookConst {A t : ℕ} (hA : t + 1 ≤ A) {κ : ℝ}
    (hκ : κ ^ (t + 2) < (2 * Real.exp 1) ^ (t + 1)) :
    exactConst A t κ < bookConst A t := by
  have hch : (0 : ℝ) < A.choose (t + 1) := Nat.cast_pos.2 (Nat.choose_pos hA)
  have hl : exactConst A t κ = (A.choose (t + 1) : ℝ) * κ ^ (t + 2) := by
    unfold exactConst
    rw [show t + 2 = (t + 1) + 1 from rfl, pow_succ]
    ring
  rw [hl, bookConst]
  exact mul_lt_mul_of_pos_left hκ hch

end CoherentTower

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianLevel NonMarkovianModel

namespace Kit

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] [Inhabited Lb]

/-- **Exact-coefficient `κ`-parameterized threshold rate** of a multi-block kit:
`min ((κ - 1) / (2 κ² A)) (exactConst A t κ ^ (-1 / t))`, `A = K.recSize t`. -/
noncomputable def exactThreshold (K : Kit A' A W Sc Rb) (t : ℕ) (κ : ℝ) : ℝ :=
  min ((κ - 1) / (2 * κ ^ 2 * K.recSize t)) (thresholdRate (exactConst (K.recSize t) t κ) t)

omit [Inhabited Lb] in
theorem exactConst_recSize_pos (K : Kit A' A W Sc Rb) (t : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    0 < exactConst (K.recSize t) t κ :=
  exactConst_pos (le_max_right _ _) hκ

omit [Inhabited Lb] in
theorem exactThreshold_pos (K : Kit A' A W Sc Rb) (t : ℕ) {κ : ℝ} (hκ : 1 < κ) :
    0 < K.exactThreshold t κ := by
  have hA : (0 : ℝ) < K.recSize t := Nat.cast_pos.2 (K.recSize_pos t)
  have hκ0 : 0 < κ := by linarith
  have hsub : 0 < κ - 1 := by linarith
  exact lt_min (by positivity) (thresholdRate_pos (K.exactConst_recSize_pos t hκ0))

omit [Inhabited Lb] in
theorem exact_small_cond (K : Kit A' A W Sc Rb) {t : ℕ} {κ p : ℝ} (hκ : 1 < κ)
    (h : p ≤ K.exactThreshold t κ) :
    2 * κ ^ 2 * (K.recSize t : ℝ) * p ≤ κ - 1 := by
  have hA : (0 : ℝ) < K.recSize t := Nat.cast_pos.2 (K.recSize_pos t)
  have hκ0 : 0 < κ := by linarith
  have hle := h.trans (min_le_left _ _)
  rw [le_div_iff₀ (by positivity)] at hle
  linarith

omit [Inhabited Lb] in
theorem one_add_two_mul_pow_recSize_le (K : Kit A' A W Sc Rb) {t : ℕ} {κ p : ℝ} (hκ : 1 < κ)
    (hp : 0 ≤ p) (h : p ≤ K.exactThreshold t κ) :
    (1 + 2 * κ * p) ^ K.recSize t ≤ κ :=
  AGPLemma10.one_add_two_mul_pow_le (K.recSize t) hκ hp (K.exact_small_cond hκ h)

omit [Inhabited Lb] in
theorem one_add_mul_pow_sq_recSize_le (K : Kit A' A W Sc Rb) {t : ℕ} {κ p : ℝ} (hκ : 1 < κ)
    (hp : 0 ≤ p) (h : p ≤ K.exactThreshold t κ) :
    (1 + κ * p) ^ K.recSize t * (1 + κ * p) ^ K.recSize t ≤ κ :=
  AGPLemma10.one_add_mul_pow_sq_le (K.recSize t) hκ hp (K.exact_small_cond hκ h)

/-! ### Lemma 15.7 at the exact-coefficient rate -/

omit [Inhabited Lb] in
/-- **Lemma 15.7 (one level) with exact leading coefficients**: for any multi-block fault-tolerant
kit, `1 ≤ κ`, and `(1 + 2 κ p) ^ A ≤ κ`, the sums of operators over fault paths with the same bad
truncated exRecs are locally bounded with rate `exactRate A t κ p`. -/
theorem isLocallyBounded_bad_exact (K : Kit A' A W Sc Rb) {n : ℕ} {B M Out : Type}
    [Fintype B] [DecidableEq B] [DecidableEq Out] (C : ACircuit A' n B M Out) (t : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Wt : Finset (Fin (K.nc C + 2)) → E} {κ p : ℝ} (hκ : 1 ≤ κ) (hp : 0 ≤ p)
    (hsmall : (1 + 2 * κ * p) ^ K.recSize t ≤ κ) (hW : IsLocallyBounded Wt fun _ => p) :
    IsLocallyBounded (fun Ω => ∑ F' with (K.level C).bad t F' = Ω, Wt F')
      fun _ => exactRate (K.recSize t) t κ p := by
  have h1 := isLocallyBounded_image (K.ce C) hp hW (n := 1) fun b =>
    card_le_one.2 fun x hx y hy => (K.ce C).injective
      ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
  rw [pow_one, add_sub_cancel_left] at h1
  have hA := C.layout.card_exRec_le_of_card_blk (Le := Fin (K.ne + 2)) (Lg := Fin K.glen)
    (m := K.amax) fun j => by
      change #(univ.map (C.prog.pos j)) ≤ _
      rw [card_map, card_univ, Fintype.card_fin]
      exact K.ar_le _
  rw [Fintype.card_fin, Fintype.card_fin] at hA
  have h2 : IsLocallyBounded
      (levelWeight (C.layout.W.bad t) (AddMonoidHom.id E)
        (levelWeight (fun Φ : Finset _ => Φ.image (K.ce C)) (AddMonoidHom.id E) Wt))
      fun _ => exactRate (K.recSize t) t κ p :=
    isLocallyBounded_levelWeight _ (fun _ => le_rfl) fun S => by
      rw [prod_const]
      exact DagExRec.Wiring.norm_sum_superset_bad_le_exactRate (t := t) hp h1
        (fun j => (hA j _).trans (le_max_left _ (t + 1))) hκ hsmall S
  have e : (fun Ω => ∑ F' with (K.level C).bad t F' = Ω, Wt F') =
      levelWeight (C.layout.W.bad t) (AddMonoidHom.id E)
        (levelWeight (fun Φ : Finset _ => Φ.image (K.ce C)) (AddMonoidHom.id E) Wt) := by
    funext Ω
    simp only [levelWeight, AddMonoidHom.id_apply]
    rw [← BitTower.sum_filter_comp_eq]
    refine sum_congr (filter_congr fun F' _ => ?_) fun _ _ => rfl
    rw [← map_eq_image]
    rfl
  rw [e]
  exact h2

/-- **Lemma 15.7 (operator family, one level) with exact leading coefficients**. -/
theorem isSpanFamily_oneLevel_exact {K : Kit A' A W Sc Rb} {n : ℕ} {B M Out : Type}
    [Fintype B] [DecidableEq B] [DecidableEq Out] {C : ACircuit A' n B M Out} {t : ℕ}
    (hK : K.IsFT t) {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Wt : Finset (Fin (K.nc C + 2)) → H₀ →L[ℂ] StateSp ((K.compile C).Rec × (B × W → Lb)) H}
    {κ p : ℝ} (hκ : 1 ≤ κ) (hp : 0 ≤ p) (hsmall : (1 + 2 * κ * p) ^ K.recSize t ≤ κ)
    (hW : IsSpanFamily (K.compile C).runSpan Wt p) :
    IsSpanFamily C.runSpan (spanFam (isSpanDecoder_runDec (C := C) hK) Wt)
      (exactRate (K.recSize t) t κ p) :=
  (isSpanDecoder_runDec hK).isSpanFamily hW.mem
    (isLocallyBounded_bad_exact K C t hκ hp hsmall hW.bound)

section Tower

variable [Nonempty W] [Fintype Sc] [DecidableEq Sc] {Out : Type} [DecidableEq Out]

omit [Inhabited Lb] in
/-- **Lemma 15.7 for every level `k` with exact leading coefficients**. -/
theorem isLocallyBounded_badTow_exact (K : Kit A A W Sc Rb) {t : ℕ} (ht : 1 ≤ t) {κ : ℝ}
    (hκ : 1 < κ) (s : KSpec A Out) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (k : ℕ) (Wt : Finset (Fin ((K.lev s k).n + 2)) → E) (p : ℝ), 0 ≤ p →
      p ≤ K.exactThreshold t κ → IsLocallyBounded Wt (fun _ => p) →
        IsLocallyBounded (fun Ω => ∑ Φ with K.badTow t s k Φ = Ω, Wt Φ)
          fun _ => towerRate (exactConst (K.recSize t) t κ) t p k
  | 0, Wt, p, _, _, hW => by
    have h : (fun Ω => ∑ Φ with K.badTow t s 0 Φ = Ω, Wt Φ) = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset (Fin (s.n + 2)) => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, towerRate_zero (K.exactConst_recSize_pos t (κ := κ) (by linarith))]
    exact hW
  | k + 1, Wt, p, hp, hle, hW => by
    have hκ0 : 0 < κ := by linarith
    have hc := K.exactConst_recSize_pos t hκ0
    have hs1 := K.one_add_two_mul_pow_recSize_le hκ hp hle
    have hs2 := K.one_add_mul_pow_sq_recSize_le hκ hp hle
    have h1 := IsLocallyBounded.mono_const
      (isLocallyBounded_bad_exact K (K.lev s k).circ t hκ.le hp hs1 hW)
      (exactRate_nonneg _ _ hκ0.le hp) (exactRate_le_exactConst hκ0.le hp hs2)
    have hp' : 0 ≤ exactConst (K.recSize t) t κ * p ^ (t + 1) := by positivity
    have hle' : exactConst (K.recSize t) t κ * p ^ (t + 1) ≤ K.exactThreshold t κ := by
      refine (mul_pow_le_self hc (r := t + 1) (by omega) hp ?_).trans hle
      rw [Nat.add_sub_cancel]
      exact hle.trans (min_le_right _ _)
    have h2 := isLocallyBounded_badTow_exact K ht hκ s k _ _ hp' hle' h1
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
/-- **Lemma 15.7 (operator family, all levels `k`) with exact leading coefficients**. -/
theorem isSpanFamily_tower_exact {K : Kit A A W Sc Rb} {t : ℕ} (ht : 1 ≤ t) {κ : ℝ} (hκ : 1 < κ)
    {s : KSpec A Out} {k : ℕ} {J : Type} [Fintype J]
    {Dec : ((K.lev s k).circ.Rec × ((K.lev s k).B → Lb) → ℂ) →ₗ[ℂ]
      ((s.circ.Rec × (s.B → Lb)) × J → ℂ)}
    (hDec : IsSpanDecoder (K.lev s k).circ.runSpan s.circ.runSpan (K.badTow t s k)
      (K.lev s k).circ.readR s.circ.readR J Dec)
    {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Wt : Finset (Fin ((K.lev s k).n + 2)) →
      H₀ →L[ℂ] StateSp ((K.lev s k).circ.Rec × ((K.lev s k).B → Lb)) H}
    {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ K.exactThreshold t κ)
    (hW : IsSpanFamily (K.lev s k).circ.runSpan Wt p) :
    IsSpanFamily s.circ.runSpan (spanFam hDec Wt)
      (towerRate (exactConst (K.recSize t) t κ) t p k) :=
  hDec.isSpanFamily hW.mem (isLocallyBounded_badTow_exact K ht hκ s k Wt p hp hle hW.bound)

variable [Fintype Out]

/-- Distance to the ideal outcome distribution at level `k` using exact leading coefficients. -/
theorem statDist_tower_le_exact {K : Kit A A W Sc Rb} {t : ℕ} (hK : K.IsFT t) (ht : 1 ≤ t)
    {κ : ℝ} (hκ : 1 < κ) {s : KSpec A Out} (hs : s.circ.IsPure) {k : ℕ}
    {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Wt : Finset (Fin ((K.lev s k).n + 2)) →
      H₀ →L[ℂ] StateSp ((K.lev s k).circ.Rec × ((K.lev s k).B → Lb)) H}
    {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ K.exactThreshold t κ)
    (hW : IsSpanFamily (K.lev s k).circ.runSpan Wt p) {h₀ : H₀} (h1 : ‖h₀‖ ≤ 1)
    (hn : ‖(∑ Φ, Wt Φ) h₀‖ = 1) :
    statDist (outDistQ (K.lev s k).circ.readR ((∑ Φ, Wt Φ) h₀)) s.circ.cm.ideal ≤
      ((1 + towerRate (exactConst (K.recSize t) t κ) t p k) ^ (s.n + 2) - 1) *
        (2 + 3 * ((1 + towerRate (exactConst (K.recSize t) t κ) t p k) ^ (s.n + 2) - 1)) := by
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_towDec hK s k
  have h := (isSpanFamily_tower_exact ht hκ hDec hp hle hW).statDist_le (f := s.circ.readR)
    s.circ.cm.isProbDist_ideal (fun ξ hξ ξ' hξ' => hs.exists_gramQ_eq hξ hξ') h1
    ((hDec.norm_sum_spanFam Wt h₀).trans hn)
  rwa [funext (hDec.outDistQ_sum_spanFam Wt h₀), Fintype.card_fin] at h

/-- **Theorem 15.5 on full Hilbert space at the exact-coefficient threshold**, pure bath state. -/
theorem exists_level_statDist_exact {K : Kit A A W Sc Rb} {t : ℕ} (hK : K.IsFT t) (ht : 1 ≤ t)
    {κ : ℝ} (hκ : 1 < κ) (s : KSpec A Out) (hs : s.circ.IsPure) {p : ℝ} (hp : 0 ≤ p)
    (hlt : p < K.exactThreshold t κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (Wt : Finset (Fin ((K.lev s L).n + 2)) →
        H₀ →L[ℂ] StateSp ((K.lev s L).circ.Rec × ((K.lev s L).B → Lb)) H),
      IsSpanFamily (K.lev s L).circ.runSpan Wt p → ∀ h₀ : H₀, ‖h₀‖ ≤ 1 →
        ‖(∑ Φ, Wt Φ) h₀‖ = 1 →
        statDist (outDistQ (K.lev s L).circ.readR ((∑ Φ, Wt Φ) h₀)) s.circ.cm.ideal ≤ ε := by
  have hc := K.exactConst_recSize_pos t (κ := κ) (by linarith)
  obtain ⟨L₀, hL₀⟩ := exists_level_tower_lt hc (by omega : t ≠ 0) hp
    (hlt.trans_le (min_le_right _ _)) (s.n + 2) (lt_min one_pos (by positivity : 0 < ε / 5))
  refine ⟨L₀, fun L hL H₀ _ _ H _ _ Wt hW h₀ h1 hn => ?_⟩
  have he := hL₀ L hL
  have he0 := one_add_pow_sub_one_nonneg (towerRate_nonneg (t := t) hc hp L) (s.n + 2)
  refine (statDist_tower_le_exact hK ht hκ hs hp hlt.le hW h1 hn).trans
    ((mul_two_add_three_mul_le he0 (he.le.trans (min_le_left _ _))).trans ?_)
  linarith [he.trans_le (min_le_right _ _)]

/-- **Theorem 15.5 on full Hilbert space at the exact-coefficient threshold**, mixed bath state.
-/
theorem exists_level_statDist_mixed_exact {K : Kit A A W Sc Rb} {t : ℕ} (hK : K.IsFT t)
    (ht : 1 ≤ t) {κ : ℝ} (hκ : 1 < κ) (s : KSpec A Out) (hs : s.circ.IsPure) {p : ℝ} (hp : 0 ≤ p)
    (hlt : p < K.exactThreshold t κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (Wt : Finset (Fin ((K.lev s L).n + 2)) →
        H₀ →L[ℂ] StateSp ((K.lev s L).circ.Rec × ((K.lev s L).B → Lb)) H),
      IsSpanFamily (K.lev s L).circ.runSpan Wt p → ∀ {ι : Type} (ρ : BathMixture H₀ ι),
        (ρ.avg fun h => ‖(∑ Φ, Wt Φ) h‖ ^ 2) = 1 →
        statDist (ρ.law fun h => outDistQ (K.lev s L).circ.readR ((∑ Φ, Wt Φ) h))
          s.circ.cm.ideal ≤ ε := by
  obtain ⟨L₀, h⟩ := exists_level_statDist_exact hK ht hκ s hs hp hlt hε
  refine ⟨L₀, fun L hL H₀ _ _ H _ _ Wt hW ι ρ hn => ?_⟩
  have h1 := h L hL (PureBath ι H₀) (PureBath ι H) (fun Φ => ampl ι (Wt Φ))
    ⟨fun Φ f => ampl_mem_span (hW.mem Φ) f, isLocallyBounded_ampl hW.bound⟩ ρ.purify
    ρ.norm_purify.le
  rw [← ampl_sum, ρ.outDistQ_ampl_purify] at h1
  exact h1 (ρ.norm_ampl_purify_eq_one hn)

/-- **Theorem 15.5 for circuits of unitary gates at the exact-coefficient threshold**. -/
theorem exists_level_statDist_unitary_exact {K : Kit A A W Sc Rb} {t : ℕ} (hK : K.IsFT t)
    (ht : 1 ≤ t) {κ : ℝ} (hκ : 1 < κ) (s : KSpec A Out)
    (hs : ∀ j, Subsingleton (A.O (s.circ.prog.sh j))) {p : ℝ} (hp : 0 ≤ p)
    (hlt : p < K.exactThreshold t κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (Wt : Finset (Fin ((K.lev s L).n + 2)) →
        H₀ →L[ℂ] StateSp ((K.lev s L).circ.Rec × ((K.lev s L).B → Lb)) H),
      IsSpanFamily (K.lev s L).circ.runSpan Wt p → ∀ {ι : Type} (ρ : BathMixture H₀ ι),
        (ρ.avg fun h => ‖(∑ Φ, Wt Φ) h‖ ^ 2) = 1 →
        statDist (ρ.law fun h => outDistQ (K.lev s L).circ.readR ((∑ Φ, Wt Φ) h))
          s.circ.cm.ideal ≤ ε :=
  exists_level_statDist_mixed_exact hK ht hκ s (s.circ.isPure_of_subsingleton hs) hp hlt hε

/-! ### Continuous-time Hamiltonian noise (`HamModel`) at the exact-coefficient threshold -/

/-- Distance to the ideal outcome distribution at level `k` for continuous-time Hamiltonian noise
using exact leading coefficients. -/
theorem statDist_tower_le_of_hamModel_exact {K : Kit A A W Sc Rb} {t : ℕ} (hK : K.IsFT t)
    (ht : 1 ≤ t) {κ : ℝ} (hκ : 1 < κ) {s : KSpec A Out} (hs : s.circ.IsPure) {k : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
    (Mh : (K.lev s k).circ.HamModel H r) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) (hle : m * η ≤ K.exactThreshold t κ)
    {h₀ : H} (h1 : ‖h₀‖ = 1) :
    statDist (outDistQ (K.lev s k).circ.readR (Mh.evolution (Mh.initI h₀))) s.circ.cm.ideal ≤
      ((1 + towerRate (exactConst (K.recSize t) t κ) t (m * η) k) ^ (s.n + 2) - 1) *
        (2 + 3 * ((1 + towerRate (exactConst (K.recSize t) t κ) t (m * η) k) ^ (s.n + 2) - 1)) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  rw [← Mh.sum_fam_apply]
  exact statDist_tower_le_exact hK ht hκ hs (by positivity) hle (Mh.isSpanFamily_fam hη hm) h1.le
    ((Mh.norm_sum_fam_apply h₀).trans h1)

/-- **Theorem 15.5 for continuous-time Hamiltonian noise at the exact-coefficient threshold**,
for any fault-tolerant protocol and any mixed state of an arbitrary Hilbert-space bath. -/
theorem exists_level_statDist_of_hamModel_exact {K : Kit A A W Sc Rb} {t : ℕ} (hK : K.IsFT t)
    (ht : 1 ≤ t) {κ : ℝ} (hκ : 1 < κ) (s : KSpec A Out) (hs : s.circ.IsPure) {η : ℝ}
    (hη0 : 0 ≤ η) {m : ℕ} (hlt : m * η < K.exactThreshold t κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] {r : ℕ} (Mh : (K.lev s L).circ.HamModel H r),
      (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {ι : Type} (ρ : BathMixture H ι),
        statDist (ρ.law fun h => outDistQ (K.lev s L).circ.readR (Mh.evolution (Mh.initI h)))
          s.circ.cm.ideal ≤ ε := by
  obtain ⟨L₀, h⟩ :=
    exists_level_statDist_mixed_exact hK ht hκ s hs (p := m * η) (by positivity) hlt hε
  refine ⟨L₀, fun L hL H _ _ _ r Mh hη hm ι ρ => ?_⟩
  have hn : (ρ.avg fun h => ‖(∑ Φ, Mh.fam Φ) h‖ ^ 2) = 1 := by
    simp only [BathMixture.avg, Mh.norm_sum_fam_apply, ρ.norm_vec, one_pow, mul_one]
    exact ρ.hasSum_w.tsum_eq
  have h1 := h L hL H H Mh.fam (Mh.isSpanFamily_fam hη hm) ρ hn
  simp only [Mh.sum_fam_apply] at h1
  exact h1

/-- **Theorem 15.5 for continuous-time Hamiltonian noise at the exact-coefficient threshold**,
from a normalized vector of the bath. -/
theorem exists_level_statDist_of_hamModel_pure_exact {K : Kit A A W Sc Rb} {t : ℕ} (hK : K.IsFT t)
    (ht : 1 ≤ t) {κ : ℝ} (hκ : 1 < κ) (s : KSpec A Out) (hs : s.circ.IsPure) {η : ℝ}
    (hη0 : 0 ≤ η) {m : ℕ} (hlt : m * η < K.exactThreshold t κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] {r : ℕ} (Mh : (K.lev s L).circ.HamModel H r),
      (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (K.lev s L).circ.readR (Mh.evolution (Mh.initI h₀)))
          s.circ.cm.ideal ≤ ε := by
  obtain ⟨L₀, h⟩ := exists_level_statDist_exact hK ht hκ s hs (p := m * η) (by positivity) hlt hε
  refine ⟨L₀, fun L hL H _ _ _ r Mh hη hm h₀ h1 => ?_⟩
  have h2 := h L hL H H Mh.fam (Mh.isSpanFamily_fam hη hm) h₀ h1.le
    ((Mh.norm_sum_fam_apply h₀).trans h1)
  rwa [Mh.sum_fam_apply] at h2

/-- **Theorem 15.5 for continuous-time Hamiltonian noise and circuits of unitary gates** at the
exact-coefficient threshold. -/
theorem exists_level_statDist_unitary_of_hamModel_exact {K : Kit A A W Sc Rb} {t : ℕ}
    (hK : K.IsFT t) (ht : 1 ≤ t) {κ : ℝ} (hκ : 1 < κ) (s : KSpec A Out)
    (hs : ∀ j, Subsingleton (A.O (s.circ.prog.sh j))) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ}
    (hlt : m * η < K.exactThreshold t κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] {r : ℕ} (Mh : (K.lev s L).circ.HamModel H r),
      (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {ι : Type} (ρ : BathMixture H ι),
        statDist (ρ.law fun h => outDistQ (K.lev s L).circ.readR (Mh.evolution (Mh.initI h)))
          s.circ.cm.ideal ≤ ε :=
  exists_level_statDist_of_hamModel_exact hK ht hκ s (s.circ.isPure_of_subsingleton hs) hη0 hlt hε

end Tower

end Kit

/-! ### The Steane 7-qubit kit at the exact-coefficient rate (`> 1 / 515685`) -/

namespace SteaneKit

open Kit CoherentTower NonMarkovianModel

variable {u : Prop}

/-- **29.2× sharper unconditional threshold for the Steane 7-qubit protocol**:
taking `κ = 1004 / 1000` yields `(steaneKit u).exactThreshold 1 (1004 / 1000) > 1 / 515685`
(`≈ 1.939 × 10⁻⁶`, vs `1 / 15060227` at Gottesman's eq. (15.66) rate and `1 / 16305440` at
`steane_cohThreshold`). -/
theorem steane_exactThreshold_gt :
    (1 : ℝ) / 515685 < (steaneKit u).exactThreshold 1 (1004 / 1000) := by
  have h : (steaneKit u).recSize 1 = 1010 := by
    rw [recSize, steane_exRec_bound]
    norm_num
  have hsc : exactConst 1010 1 (1004 / 1000) < 515685 := by
    have hch : (Nat.choose 1010 2 : ℝ) = 509545 := by
      rw [Nat.choose_two_right]
      norm_num
    unfold exactConst
    rw [show (1 : ℕ) + 1 = 2 from rfl, hch]
    norm_num
  have hsc0 : 0 < exactConst 1010 1 (1004 / 1000) := exactConst_pos (by norm_num) (by norm_num)
  rw [exactThreshold, h, thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one]
  refine lt_min (by norm_num) ?_
  rw [one_div]
  exact inv_strictAnti₀ hsc0 hsc

/-- Formal comparison: the exact-coefficient Steane threshold is more than `29.2×` larger than
Gottesman's printed eq. (15.66) Steane threshold (`bookThreshold`). -/
theorem steane_exactThreshold_gt_mul_bookThreshold :
    (292 : ℝ) / 10 * (steaneKit u).bookThreshold 1 <
      (steaneKit u).exactThreshold 1 (1004 / 1000) := by
  have h : (steaneKit u).recSize 1 = 1010 := by
    rw [recSize, steane_exRec_bound]
    norm_num
  have hbc : (15060200 : ℝ) < bookConst 1010 1 := by
    have hch : (Nat.choose 1010 2 : ℝ) = 509545 := by
      rw [Nat.choose_two_right]
      norm_num
    have he : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    unfold bookConst
    rw [show (1 : ℕ) + 1 = 2 from rfl, hch]
    have hsq : (2 * (2.71828 : ℝ)) ^ 2 < (2 * Real.exp 1) ^ 2 := by gcongr
    have hmul : (509545 : ℝ) * (2 * (2.71828 : ℝ)) ^ 2 <
        (509545 : ℝ) * (2 * Real.exp 1) ^ 2 := by gcongr
    exact lt_trans (by norm_num) hmul
  have hbt : (steaneKit u).bookThreshold 1 ≤ 1 / 15060200 := by
    refine (min_le_right _ _).trans ?_
    rw [h, thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one, one_div]
    exact (inv_strictAnti₀ (by norm_num) hbc).le
  calc (292 : ℝ) / 10 * (steaneKit u).bookThreshold 1
      ≤ (292 : ℝ) / 10 * (1 / 15060200) := by gcongr
    _ < (1 : ℝ) / 515685 := by norm_num
    _ < (steaneKit u).exactThreshold 1 (1004 / 1000) := steane_exactThreshold_gt

/-- **Theorem 15.5 on full Hilbert space for the Steane 7-qubit protocol up to `p ≤ 1 / 515685`**
(29.2× above `steane_exists_level_statDist_bookRate` and 31.6× above `steane_cohThreshold`). -/
theorem steane_exists_level_statDist_exact (hu : ¬u) {Out : Type} [Fintype Out] [DecidableEq Out]
    (s : KSpec (alphabet u) Out) (hs : ∀ j, Subsingleton ((alphabet u).O (s.circ.prog.sh j)))
    {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ 1 / 515685) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (Wt : Finset (Fin (((steaneKit u).lev s L).n + 2)) → H₀ →L[ℂ]
        StateSp (((steaneKit u).lev s L).circ.Rec × (((steaneKit u).lev s L).B → F2)) H),
      IsSpanFamily ((steaneKit u).lev s L).circ.runSpan Wt p →
        ∀ {ι : Type} (ρ : BathMixture H₀ ι), (ρ.avg fun h => ‖(∑ Φ, Wt Φ) h‖ ^ 2) = 1 →
        statDist (ρ.law fun h => outDistQ ((steaneKit u).lev s L).circ.readR ((∑ Φ, Wt Φ) h))
          s.circ.cm.ideal ≤ ε :=
  exists_level_statDist_unitary_exact (steane_isFT hu) le_rfl (by norm_num) s hs hp
    (hle.trans_lt steane_exactThreshold_gt) hε

/-- **Theorem 15.5 for continuous-time Hamiltonian noise (`HamModel`) on the Steane 7-qubit
protocol up to `m * η ≤ 1 / 515685`** (`≈ 1.939 × 10⁻⁶`, a 31.6× improvement over
`steane_exists_level_statDist_of_hamModel` at `1 / 16305440`), for arbitrary infinite-dimensional
Hilbert-space baths and arbitrary mixed bath states. -/
theorem steane_exists_level_statDist_of_hamModel_exact (hu : ¬u) {Out : Type} [Fintype Out]
    [DecidableEq Out] (s : KSpec (alphabet u) Out)
    (hs : ∀ j, Subsingleton ((alphabet u).O (s.circ.prog.sh j))) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ}
    (hle : m * η ≤ 1 / 515685) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] {r : ℕ} (Mh : ((steaneKit u).lev s L).circ.HamModel H r),
      (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {ι : Type} (ρ : BathMixture H ι),
        statDist (ρ.law fun h => outDistQ ((steaneKit u).lev s L).circ.readR
          (Mh.evolution (Mh.initI h))) s.circ.cm.ideal ≤ ε :=
  exists_level_statDist_unitary_of_hamModel_exact (steane_isFT hu) le_rfl (by norm_num) s hs hη0
    (hle.trans_lt steane_exactThreshold_gt) hε

end SteaneKit

end HilbertMB
