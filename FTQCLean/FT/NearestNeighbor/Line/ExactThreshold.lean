/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Line.LineAmplitudeExact
import FTQCLean.FT.NearestNeighbor.Line.DiamondLine
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryThreshold
import FTQCLean.FT.NearestNeighbor.Line.RandomThreshold

/-!
# Exact-coefficient 1D nearest-neighbour universal thresholds

Gottesman, Section 15.2.2 (p. 284), Section 13.4, Section 15.8.2 (eqs. (15.31), (15.33)), and
Section 15.8.3 (Theorem 15.5, Lemma 15.7).

`FTQCLean/FT/NearestNeighbor/Line/LineAmplitudeExact.lean` replaced the truncated level map
`BS5Line.cohStep` (`10⁻⁶⁰`) of the 1D nearest-neighbour `[[25, 1, 5]]` Bacon–Shor line tower with
the exact-coefficient level map `BS5Line.cohStepExact` (`1 / (4 · 10⁵⁴) = 2.5 × 10⁻⁵⁵`, a
**`250,000×`** amplitude improvement).

This file lifts that `250,000×` amplitude improvement — and its squared **`6.25 × 10¹⁰×`**
diamond-norm improvement (`10⁻¹²⁰ / 4` → `1 / (64 · 10¹⁰⁸) = 1.5625 × 10⁻¹¹⁰`) — across
every layer of `FT/NearestNeighbor/Line/` and `FT/NearestNeighbor/LineMagic/`, while removing all
non-explicit constants (`∃ K`, `∃ q₀ > 0`, `∃ ε₁ > 0`) from the universal 1D line theorems with raw
magic-state encoding and in-line distillation:

1. **CSS circuits on a 1D line (`BS5Line`):** coherent non-Markovian noise (`QNoise`), independent
   completely positive noise (`ChanNoise`, full random-outcome `statDist`), and Gottesman eq.
   (15.31) diamond-norm noise (`DiamNoise`, including the 1D line memory `memLine T`), all at
   `q ≤ 1 / (4 · 10⁵⁴) = 2.5 × 10⁻⁵⁵` and `ε₀ ≤ 1 / (64 · 10¹⁰⁸) = 1.5625 × 10⁻¹¹⁰`.
2. **Universal circuits on a 1D line (`BS5Tower`):** coherent feed-forward noise (`UNoise`),
   independent Kraus noise (`UKNoise`), and diamond-norm noise (`UDiamNoise`), both directly on
   nearest-neighbour circuits and for arbitrary universal circuits routed onto a line by SWAP gates.
3. **Raw magic states encoded on the 1D line (`BS5Inj`):** replaces the non-explicit `∃ K` of
   `FT/NearestNeighbor/LineMagic/MagicThreshold.lean` with the explicit constant `K = 64002` (from
   `16000` per level in `isLocallyBounded_badJ_exact`) at `q ≤ 1 / (4 · 10⁵⁴)` and
   `ε₀ ≤ 1 / (64 · 10¹⁰⁸)`.
4. **Universal Clifford+`T` words with in-line magic-state distillation (`BS5Fac`):** since
   `64002 · (1 / (4 · 10⁵⁴)) < 1 / 5400`, the raw-encoder error is automatically below the factory
   threshold `1 / 5400` throughout the entire interval `0 ≤ q ≤ 1 / (4 · 10⁵⁴)`, removing the
   existentials `∃ q₀ > 0` and `∃ ε₁ > 0` of `FT/NearestNeighbor/LineMagic/FactoryThreshold.lean`
   completely:
   * `BS5Fac.threshold_word_coherent_exact` and `threshold_word_kraus_exact` at explicit
     `q ≤ 1 / (4 · 10⁵⁴) = 2.5 × 10⁻⁵⁵`;
   * `BS5Fac.threshold_word_diamond_exact` and `threshold_word_statDist_exact` at explicit
     `ε₀ ≤ 1 / (64 · 10¹⁰⁸) = 1.5625 × 10⁻¹¹⁰`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4, Section 15.2.2 (p. 284), Section 15.8.2 (eqs. (15.31), (15.33)), Section 15.8.3
(Theorem 15.5, Lemma 15.7).
-/

open Finset Matrix QCoh CoherentTower BS5Tower BS5Line BS5Inj CSSLine
open CSSTower (Circuit Op Fault)
open CSSInput (recDistI bornLawI rebase)
open BS5Compile (CTGate word)
open AmplitudeRep

set_option synthInstance.maxSize 1024

universe u

/-! ### Part 1: CSS circuits, random-outcome `statDist`, and diamond-norm noise on a 1D line -/

namespace BS5Line

open STower.Circuit (ofCSS ofCSS_bornLaw)

/-- A diamond distance `ε₀ ≤ 1 / (64 · 10¹⁰⁸) = 1.5625 × 10⁻¹¹⁰` (`6.25 × 10¹⁰×` above
`10⁻¹²⁰ / 4`) gives Kraus amplitude `2 √ε₀ ≤ 1 / (4 · 10⁵⁴) = 2.5 × 10⁻⁵⁵`. -/
theorem two_mul_sqrt_le_exact {ε₀ : ℝ} (hε₀' : ε₀ ≤ 1 / (64 * 10 ^ 108)) :
    2 * Real.sqrt ε₀ ≤ 1 / (4 * 10 ^ 54) := by
  have h : 2 * Real.sqrt ε₀ = Real.sqrt (4 * ε₀) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (4 * 10 ^ 54))]
  refine Real.sqrt_le_sqrt ?_
  calc 4 * ε₀ ≤ 4 * (1 / (64 * 10 ^ 108)) := by gcongr
    _ = (1 / (4 * 10 ^ 54)) ^ 2 := by norm_num

/-- **Theorem 15.5 on a single line, exact-coefficient bound (`2.5 × 10⁻⁵⁵`, `250,000×` sharper)**
(Gottesman, Section 15.2.2 with Theorem 15.5). -/
theorem wrongProbQ_line_le_exact {Out : Type} [Finite Out] [DecidableEq Out]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) (hP : ∀ a, FirstPrep X.C.prog a) (m : ℕ)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54))
    (N : QNoise (ofCSS (lineTower X m).C) H q) (h₀ : H) :
    wrongProbQ (ofCSS X.C) (ofCSS (lineTower X m).C) (N.evolution (initVec _ _ h₀)) ≤
      (((1 + q / 2 ^ m) ^ Fintype.card X.C.L - 1) * ‖h₀‖) ^ 2 := by
  have := Fintype.ofFinite Out
  obtain ⟨-, hW⟩ := N.sum_pathOp_and_isLocallyBounded
  refine wrongProbQ_le_of_good_bad N h₀ (cbadLine X h0 m) (fun Φ F hF h => ?_)
    (norm_sum_cbadLine_ne_le_exact X h0 m N.pathOp hq hq' hW)
  exact (ofCSS_bornLaw _ F).trans ((bornLaw_eq_of_cbadLine_eq_empty X h0 hP m Φ F hF h).trans
    (ofCSS_bornLaw X.C 0).symm)

/-- **Theorem 15.5 on a single line, uniform in the bath, below `2.5 × 10⁻⁵⁵`**. -/
theorem exists_level_wrongProbQ_line_uniform_exact {Out : Type} [Finite Out] [DecidableEq Out]
    (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [Nontrivial H] (N : QNoise (ofCSS (lineTower X m).C) H q) (h₀ : H),
      wrongProbQ (ofCSS X.C) (ofCSS (lineTower X m).C) (N.evolution (initVec _ _ h₀)) ≤
        ε ^ 2 * ‖h₀‖ ^ 2 := by
  have h0' : Filter.Tendsto (fun m : ℕ => q / 2 ^ m) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul q
  have hlim : Filter.Tendsto (fun m : ℕ => (1 + q / 2 ^ m) ^ Fintype.card X.C.L)
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0' |>.pow (Fintype.card X.C.L)
  obtain ⟨m₀, hm₀⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 + ε) (by linarith))
  refine ⟨m₀, fun m hm H _ _ _ N h₀ =>
    (wrongProbQ_line_le_exact X h0 hP m hq hq' N h₀).trans ?_⟩
  have h2 : (1 : ℝ) ≤ (1 + q / 2 ^ m) ^ Fintype.card X.C.L :=
    one_le_pow₀ (le_add_of_nonneg_right (div_nonneg hq (by positivity)))
  rw [← mul_pow]
  gcongr
  linarith [hm₀ m hm]

/-- **Random-outcome statistical distance on a single line below `2.5 × 10⁻⁵⁵`** (`250,000×` sharper
than `BS5Line.statDist_line_le`, Gottesman Section 15.2.2 with Theorem 15.5). -/
theorem statDist_line_le_exact {Out : Type} [Fintype Out] [DecidableEq Out]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) (hP : ∀ a, FirstPrep X.C.prog a) (m : ℕ)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54))
    (N : QNoise (ofCSS (lineTower X m).C) H q) (hN : N.IsIsometric) (hB : N.BathIndep) (h₀ : H)
    (hn₀ : ‖h₀‖ = 1) :
    statDist (outDistQ (readQ (ofCSS (lineTower X m).C)) (N.evolution (initVec _ _ h₀)))
        (X.C.bornLaw 0) ≤
      ((1 + q / 2 ^ m) ^ Fintype.card X.C.L - 1) *
        (2 + 3 * ((1 + q / 2 ^ m) ^ Fintype.card X.C.L - 1)) := by
  let : DecidablePred fun Φ : Finset (ofCSS (lineTower X m).C).L => cbadLine X h0 m Φ = ∅ :=
    fun Φ => decEq (cbadLine X h0 m Φ) ∅
  obtain ⟨-, hW⟩ := N.sum_pathOp_and_isLocallyBounded
  rw [← ofCSS_bornLaw X.C 0]
  exact (simData_lineTower X h0 hP m).statDist_le N hN hB h₀ hn₀
    (norm_sum_cbadLine_ne_le_exact X h0 m N.pathOp hq hq' hW)

/-- **Random-outcome statistical-distance threshold on a single line below `2.5 × 10⁻⁵⁵`**
(coherent non-Markovian noise with a shared bath). -/
theorem exists_level_statDist_line_exact {Out : Type} [Fintype Out] [DecidableEq Out]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) (hP : ∀ a, FirstPrep X.C.prog a)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : QNoise (ofCSS (lineTower X m).C) H q, N.IsIsometric →
      N.BathIndep → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (ofCSS (lineTower X m).C)) (N.evolution (initVec _ _ h₀)))
          (X.C.bornLaw 0) ≤ ε := by
  set δ := min 1 (ε / 5) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / 5 := min_le_right _ _
  have h0' : Filter.Tendsto (fun m : ℕ => q / 2 ^ m) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul q
  have hlim : Filter.Tendsto (fun m : ℕ => (1 + q / 2 ^ m) ^ Fintype.card X.C.L)
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0' |>.pow (Fintype.card X.C.L)
  obtain ⟨m₀, hm₀⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 + δ) (by linarith))
  refine ⟨m₀, fun m hm N hN hB h₀ hn₀ =>
    (statDist_line_le_exact X h0 hP m hq hq' N hN hB h₀ hn₀).trans ?_⟩
  have h2 : (1 : ℝ) ≤ (1 + q / 2 ^ m) ^ Fintype.card X.C.L :=
    one_le_pow₀ (le_add_of_nonneg_right (div_nonneg hq (by positivity)))
  have h3 := hm₀ m hm
  set a := (1 + q / 2 ^ m) ^ Fintype.card X.C.L - 1
  have ha0 : 0 ≤ a := by linarith
  have haδ : a ≤ δ := by linarith
  nlinarith

/-- **Random-outcome statistical-distance threshold on a single line under independent CP noise**
at `q ≤ 2.5 × 10⁻⁵⁵` (`250,000×` sharper than `BS5Line.exists_level_statDist_chan_line`). -/
theorem exists_level_statDist_chan_line_exact {Out : Type} [Fintype Out] [DecidableEq Out]
    {K : Type} [Fintype K] (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : ChanNoise (ofCSS (lineTower X m).C) K q,
      statDist N.law (X.C.bornLaw 0) ≤ ε := by
  obtain ⟨m₀, hm₀⟩ := exists_level_statDist_line_exact (H := Bath K) X h0 hP hq hq' hε
  exact ⟨m₀, fun m hm N =>
    hm₀ m hm N.val N.isIsometric N.property.2 (bathVac K) (norm_bathVac K)⟩

/-- **The single line under independent noise close to ideal in diamond norm** (Gottesman,
Section 15.2.2 with eq. (15.31)), at `ε₀ ≤ 1 / (64 · 10¹⁰⁸) = 1.5625 × 10⁻¹¹⁰` (**`6.25 × 10¹⁰×`**
sharper than `10⁻¹²⁰ / 4`). -/
theorem exists_level_wrongProb_diam_line_exact {Out : Type} [Fintype Out] [DecidableEq Out]
    (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) (hP : ∀ a, FirstPrep X.C.prog a)
    {ε₀ : ℝ} (hε₀ : ε₀ ≤ 1 / (64 * 10 ^ 108)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : DiamNoise (ofCSS (lineTower X m).C) ε₀,
      ∑ o with X.C.bornLaw 0 o = 0, N.law o ≤ ε := by
  have hq : 0 ≤ 2 * Real.sqrt ε₀ := by positivity
  obtain ⟨m₀, hm₀⟩ := exists_level_wrongProbQ_line_uniform_exact X h0 hP hq
    (two_mul_sqrt_le_exact hε₀) (Real.sqrt_pos.mpr hε)
  refine ⟨m₀, fun m hm N => (sum_law_eq_wrongProbQ X.C N.val).trans_le ?_⟩
  have h := hm₀ m hm _ N.val (bathVac _)
  rwa [norm_bathVac, one_pow, mul_one, Real.sq_sqrt hε.le] at h

/-- **Deterministic-outcome statistical distance under diamond-norm noise on a single line**
at `ε₀ ≤ 1 / (64 · 10¹⁰⁸)` (`6.25 × 10¹⁰×` sharper). -/
theorem exists_level_statDist_diam_line_det_exact {Out : Type} [Fintype Out] [DecidableEq Out]
    (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) (hP : ∀ a, FirstPrep X.C.prog a)
    {ε₀ : ℝ} (hε₀ : ε₀ ≤ 1 / (64 * 10 ^ 108))
    {o : Out} (hdet : ∀ o', o' ≠ o → X.C.bornLaw 0 o' = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : DiamNoise (ofCSS (lineTower X m).C) ε₀,
      statDist N.law (X.C.bornLaw 0) ≤ ε := by
  classical
  have hdet' : ∀ o', o' ≠ o → (ofCSS X.C).bornLaw 0 o' = 0 := fun o' ho' =>
    (congrFun (ofCSS_bornLaw X.C 0) o').trans (hdet o' ho')
  have hpt : X.C.bornLaw 0 = pointDistOn o :=
    (ofCSS_bornLaw X.C 0).symm.trans (bornLaw_eq_point (ofCSS X.C) hdet')
  have hq : 0 ≤ 2 * Real.sqrt ε₀ := by positivity
  obtain ⟨m₀, hm₀⟩ := exists_level_wrongProbQ_line_uniform_exact X h0 hP hq
    (two_mul_sqrt_le_exact hε₀) (Real.sqrt_pos.mpr hε)
  refine ⟨m₀, fun m hm N => ?_⟩
  have hn : ‖N.val.evolution (initVec _ _ (bathVac _))‖ = 1 := by
    rw [N.val.norm_evolution_initVec N.isIsometric, norm_bathVac]
  rw [hpt, DiamNoise.law, QNoise.law, statDist_outDistQ_point _ hn]
  have h := hm₀ m hm _ N.val (bathVac _)
  rw [norm_bathVac, one_pow, mul_one, Real.sq_sqrt hε.le] at h
  exact le_trans (le_of_eq (wrongProbQ_eq_of_det (ofCSS X.C) _ _ hdet').symm) h

/-- **The quantum memory on a single line under diamond-norm noise** (Gottesman, Section 15.2.2
with eq. (15.31)), at `ε₀ ≤ 1 / (64 · 10¹⁰⁸) = 1.5625 × 10⁻¹¹⁰` (**`6.25 × 10¹⁰×`** sharper). -/
theorem exists_level_statDist_diam_memLine_exact (T : ℕ) {ε₀ : ℝ}
    (hε₀ : ε₀ ≤ 1 / (64 * 10 ^ 108)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : DiamNoise (ofCSS (lineTower (memLine T) m).C) ε₀,
      statDist N.law (pointDistOn false) ≤ ε := by
  have hlaw : (memLine T).C.bornLaw 0 = pointDistOn false := by
    rw [Circuit.bornLaw_zero _ (prepFirst_of_firstPrep (firstPrep_memLine T)),
      CSSTower.noisy_ideal]
    have hg : (memC T).outcome 0 = fun _ => false := funext (outcome_memC T)
    funext x
    change CSSTower.lawOf ((memC T).outcome 0) x = _
    rw [hg]
    unfold CSSTower.lawOf pointDistOn
    cases x <;> simp
  have hdet : ∀ o', o' ≠ false → (memLine T).C.bornLaw 0 o' = 0 := fun o' ho' => by
    rw [hlaw]
    simp [pointDistOn, ho']
  obtain ⟨m₀, hm₀⟩ := exists_level_statDist_diam_line_det_exact (memLine T) (lineNN_memLine T)
    (firstPrep_memLine T) hε₀ hdet hε
  exact ⟨m₀, fun m hm N => hlaw ▸ hm₀ m hm N⟩

end BS5Line

/-! ### Part 2: Universal circuits on a 1D line (`BS5Tower`) -/

namespace BS5Tower

/-- **Exact-coefficient Lemma 15.7 for every level of the universal 1D line tower**: below
`q ≤ 1 / (4 · 10⁵⁴) = 2.5 × 10⁻⁵⁵`, level-`0` operators are locally bounded with
`BS5Line.cohRateExact q m`. -/
theorem isLocallyBounded_sum_cbadU_exact {Out : Type} (A : UCirc Out) {N₀ : ℕ}
    (e₀ : A.C.Q ≃ Fin N₀) (h0 : LineNN e₀ A.C.prog)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :
    ∀ (Wt : Finset (ultower A e₀ m).lv.B.L → E) (q : ℝ), 0 ≤ q → q ≤ 1 / (4 * 10 ^ 54) →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (fun Ω => ∑ Φ with cbadU A e₀ h0 m Φ = Ω, Wt Φ)
          fun _ => cohRateExact q m := by
  induction m with
  | zero =>
    intro Wt q _ _ hW S
    have h : (fun Ω => ∑ Φ with cbadU A e₀ h0 0 Φ = Ω, Wt Φ) = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset A.C.L => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, cohRateExact_zero]
    exact hW S
  | succ m ih =>
    intro Wt q hq hle hW
    have hstep := isLocallyBounded_lineLevel_exact ((ultower A e₀ m).lv.slice 0)
      (ultower A e₀ m).e (lineNN_ultower e₀ h0 m) hq
      (by linarith [show (1 : ℝ) / (4 * 10 ^ 54) ≤ 1 / 2 by norm_num])
      (small_line_exact hq hle) hW
    have h1 := cohStepExact_le_half hq hle
    have h := ih _ (cohStepExact q) (cohStepExact_nonneg hq)
      (h1.trans ((half_le_self hq).trans hle)) hstep
    rw [cohRateExact_succ]
    refine fun S => le_trans (le_of_eq ?_) (h S)
    congr 1
    refine sum_congr rfl fun Ω _ => ?_
    simp only [NonMarkovianLevel.levelWeight, AddMonoidHom.id_apply]
    exact BitTower.sum_filter_comp_eq _ (cbadU A e₀ h0 m) Wt Ω

/-- **Bad-part operator norm bound on the universal 1D line tower** below `2.5 × 10⁻⁵⁵`. -/
theorem norm_sum_cbadU_ne_le_exact {Out : Type} (A : UCirc Out) {N₀ : ℕ}
    (e₀ : A.C.Q ≃ Fin N₀) (h0 : LineNN e₀ A.C.prog)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54)) (m : ℕ)
    (Wt : Finset (ultower A e₀ m).lv.B.L → E) (hW : IsLocallyBounded Wt fun _ => q) :
    ‖∑ Φ with cbadU A e₀ h0 m Φ ≠ ∅, Wt Φ‖ ≤ (1 + cohRateExact q m) ^ Fintype.card A.C.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_nonempty_le
    (isLocallyBounded_sum_cbadU_exact A e₀ h0 m Wt q hq hq' hW)
  rw [prod_const, card_univ] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [sum_filter, sum_filter, ← sum_fiberwise univ (cbadU A e₀ h0 m)
    (fun Φ => if cbadU A e₀ h0 m Φ ≠ ∅ then Wt Φ else 0)]
  refine sum_congr rfl fun Ω _ => ?_
  by_cases hne : Ω.Nonempty
  · rw [ite_eq_left hne]
    refine sum_congr rfl fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_left (ne_empty_iff_nonempty.mpr hne)]
  · rw [ite_eq_right hne]
    refine sum_eq_zero fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_right fun h' => hne (ne_empty_iff_nonempty.mp h')]

/-- **Theorem 15.5 for universal circuits on a single line below `2.5 × 10⁻⁵⁵`** (`250,000×`
sharper than `BS5Tower.wrongRecU_le`). -/
theorem wrongRecU_le_exact {Out : Type} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] (A : UCirc Out) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀)
    (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) (m : ℕ)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54))
    (N : UNoise (ultower A e₀ m).lv H q) (h₀ : H) :
    ∑ p with A.recLaw ((ultower A e₀ m).lv.dec (regRec (ultower A e₀ m).lv.B.prog p.1)) = 0,
        ‖N.evolution (vec 0 (encU A e₀ m ψ) h₀) p‖ ^ 2 ≤
      (((1 + cohRateExact q m) ^ Fintype.card A.C.L - 1) * ‖h₀‖) ^ 2 := by
  have hg := ugood_ultower e₀ m
  obtain ⟨hsum, hW⟩ := N.sum_pathOp_and_isLocallyBounded hg
  set v : StateSp (Cfg (ultower A e₀ m).lv.B.L (ultower A e₀ m).lv.B.Q) H :=
    vec 0 (encU A e₀ m ψ) h₀
  set good := ∑ Φ with cbadU A e₀ h0 m Φ = ∅, N.pathOp Φ with hgooddef
  set bad := ∑ Φ with ¬ cbadU A e₀ h0 m Φ = ∅, N.pathOp Φ
  have hev : N.evolution = good + bad := by
    rw [← hsum]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hbad : ‖bad‖ ≤ (1 + cohRateExact q m) ^ Fintype.card A.C.L - 1 :=
    norm_sum_cbadU_ne_le_exact A e₀ h0 hq hq' m N.pathOp hW
  have hgood : ∀ p, A.recLaw ((ultower A e₀ m).lv.dec
      (regRec (ultower A e₀ m).lv.B.prog p.1)) = 0 → good v p = 0 := by
    intro p hp
    rw [hgooddef, FunLike.coe_sum, Finset.sum_apply, QCoh.sum_apply']
    refine sum_eq_zero fun Φ hΦ => ?_
    by_contra hne
    rw [UNoise.pathOp_apply N hg] at hne
    obtain ⟨F, hF, hpos⟩ := recDistI_pos_of_pathOp_ne_zero _ (N.N _) Φ _ h₀ p hne
    rw [← inp_ultower_eq e₀ hψ m] at hpos
    have h := recLaw_pos_of_recDistI_pos A e₀ h0 m Φ F hF (mem_filter.mp hΦ).2
      (regRec (ultower A e₀ m).lv.B.prog p.1) hpos
    rw [hp] at h
    exact lt_irrefl _ h
  have hnv : ‖v‖ = ‖h₀‖ := by
    have h := QRead.norm_vec_zero (L := (ultower A e₀ m).lv.B.L) (encU A e₀ m ψ) h₀
    rw [sum_norm_encU, A.sum_norm_of_pure hψ, one_mul] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  rw [hev]
  calc ∑ p with A.recLaw ((ultower A e₀ m).lv.dec (regRec (ultower A e₀ m).lv.B.prog p.1)) = 0,
        ‖(good + bad) v p‖ ^ 2
        = ∑ p with A.recLaw ((ultower A e₀ m).lv.dec
            (regRec (ultower A e₀ m).lv.B.prog p.1)) = 0, ‖bad v p‖ ^ 2 := by
        refine sum_congr rfl fun p hp => ?_
        rw [_root_.add_apply, PiLp.add_apply, hgood p (mem_filter.mp hp).2, zero_add]
    _ ≤ ∑ p, ‖bad v p‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = ‖bad v‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ _).symm
    _ ≤ (‖bad‖ * ‖v‖) ^ 2 := by gcongr; exact bad.le_opNorm v
    _ ≤ _ := by rw [hnv]; gcongr

/-- Outcome-level bound on the universal 1D line tower below `2.5 × 10⁻⁵⁵`. -/
theorem wrongProbU_le_exact {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] (A : UCirc Out) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀)
    (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) (m : ℕ)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54))
    (N : UNoise (ultower A e₀ m).lv H q) (h₀ : H) :
    ∑ p with A.bornLaw ((ultower A e₀ m).lv.readU p) = 0,
        ‖N.evolution (vec 0 (encU A e₀ m ψ) h₀) p‖ ^ 2 ≤
      (((1 + cohRateExact q m) ^ Fintype.card A.C.L - 1) * ‖h₀‖) ^ 2 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity)
    (wrongRecU_le_exact A e₀ h0 hψ m hq hq' N h₀)
  rw [mem_filter] at hp ⊢
  exact ⟨hp.1, A.recLaw_eq_zero_of_bornLaw hp.2⟩

/-- **Threshold for universal circuits on a single line below `2.5 × 10⁻⁵⁵`** (coherent noise
with feed-forward and a shared bath). -/
theorem exists_level_wrongProbU_exact {Out : Type} [DecidableEq Out] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] (A : UCirc Out) {N₀ : ℕ}
    (e₀ : A.C.Q ≃ Fin N₀) (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ}
    (hψ : A.ρ = vecMulVec ψ (star ψ)) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ (N : UNoise (ultower A e₀ m).lv H q) (h₀ : H),
      ∑ p with A.bornLaw ((ultower A e₀ m).lv.readU p) = 0,
          ‖N.evolution (vec 0 (encU A e₀ m ψ) h₀) p‖ ^ 2 ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  have h0' : Filter.Tendsto (fun m : ℕ => q / 2 ^ m) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul q
  have hlim : Filter.Tendsto (fun m : ℕ => (1 + q / 2 ^ m) ^ Fintype.card A.C.L)
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0' |>.pow (Fintype.card A.C.L)
  obtain ⟨m₀, hm₀⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 + ε) (by linarith))
  refine ⟨m₀, fun m hm N h₀ => (wrongProbU_le_exact A e₀ h0 hψ m hq hq' N h₀).trans ?_⟩
  have hr := cohRateExact_nonneg hq m
  have h1 : (1 + cohRateExact q m) ^ Fintype.card A.C.L ≤
      (1 + q / 2 ^ m) ^ Fintype.card A.C.L :=
    pow_le_pow_left₀ (by linarith) (by linarith [cohRateExact_le hq hq' m]) _
  have h2 : (1 : ℝ) ≤ (1 + cohRateExact q m) ^ Fintype.card A.C.L := one_le_pow₀ (by linarith)
  rw [← mul_pow]
  gcongr
  linarith [hm₀ m hm]

/-- **Deterministic-outcome statistical distance for universal circuits on a single line below
`2.5 × 10⁻⁵⁵`**. -/
theorem exists_level_statDistU_det_exact {Out : Type} [Fintype Out] [DecidableEq Out]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] (A : UCirc Out)
    {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀) (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ}
    (hψ : A.ρ = vecMulVec ψ (star ψ)) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54))
    {o : Out} (hdet : ∀ o', o' ≠ o → A.bornLaw o' = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UNoise (ultower A e₀ m).lv H q,
      (∀ κ, (N.N κ).IsIsometric) → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (ultower A e₀ m).lv.readU
          (N.evolution (vec 0 (encU A e₀ m ψ) h₀))) A.bornLaw ≤ ε := by
  have hP : IsProbDist A.bornLaw := by
    rw [← unoisy_ultower_zero_ideal e₀]
    exact (unoisy (ultower A e₀ 0).lv (ugood_ultower e₀ 0)).isProbDist_ideal
  have h1 : A.bornLaw o = 1 := by
    have h := hP.sum_eq_one
    rw [Fintype.sum_eq_add_sum_compl o, sum_eq_zero fun o' ho' => hdet o' (by simpa using ho'),
      add_zero] at h
    exact h
  have hpt : A.bornLaw = pointDistOn o := by
    funext o'
    unfold pointDistOn
    split_ifs with h
    · rw [h, h1]
    · exact hdet o' h
  obtain ⟨m₀, hm₀⟩ :=
    exists_level_wrongProbU_exact (H := H) A e₀ h0 hψ hq hq' (Real.sqrt_pos.mpr hε)
  refine ⟨m₀, fun m hm N hN h₀ hn₀ => ?_⟩
  have hv : ‖(vec 0 (encU A e₀ m ψ) h₀ :
      StateSp (Cfg (ultower A e₀ m).lv.B.L (ultower A e₀ m).lv.B.Q) H)‖ = 1 := by
    have h := QRead.norm_vec_zero (L := (ultower A e₀ m).lv.B.L) (encU A e₀ m ψ) h₀
    rw [sum_norm_encU, A.sum_norm_of_pure hψ, one_mul, hn₀, one_pow] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have hn : ‖N.evolution (vec 0 (encU A e₀ m ψ) h₀)‖ = 1 := by
    rw [N.norm_evolution (ugood_ultower e₀ m) hN (QRead.vec_zero_clearOff _ _), hv]
  rw [hpt, statDist_outDistQ_point _ hn]
  have h := hm₀ m hm N h₀
  rw [hn₀, one_pow, mul_one, Real.sq_sqrt hε.le] at h
  refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) h
  ext p
  simp only [mem_filter, mem_univ, true_and, hpt]
  unfold pointDistOn
  split_ifs with h' <;> simp [h']

/-- **Every universal circuit laid out on a line by SWAP gates below `2.5 × 10⁻⁵⁵`**. -/
theorem exists_level_wrongProbU_loc_exact {Out : Type} [DecidableEq Out] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] {N₁ : ℕ} (A : UCirc Out)
    (e : A.C.Q ≃ Fin N₁) {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ))
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ (N : UNoise (ultower (A.loc e) e m).lv H q) (h₀ : H),
      ∑ p with A.bornLaw ((ultower (A.loc e) e m).lv.readU p) = 0,
          ‖N.evolution (vec 0 (encU (A.loc e) e m ψ) h₀) p‖ ^ 2 ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  have h := exists_level_wrongProbU_exact (H := H) (A.loc e) e (isNN_lineConv A.C e)
    (ψ := ψ) hψ hq hq' hε
  rwa [UCirc.loc_bornLaw] at h

/-- **Universal circuits on a line under independent diamond-norm noise** at
`ε₀ ≤ 1 / (64 · 10¹⁰⁸) = 1.5625 × 10⁻¹¹⁰` (**`6.25 × 10¹⁰×`** sharper than `10⁻¹²⁰ / 4`). -/
theorem exists_level_wrongProb_udiam_exact {Out : Type} [Fintype Out] [DecidableEq Out]
    {N₀ : ℕ} (A : UCirc Out) (e₀ : A.C.Q ≃ Fin N₀) (h0 : LineNN e₀ A.C.prog)
    {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) {ε₀ : ℝ}
    (hε₀ : ε₀ ≤ 1 / (64 * 10 ^ 108)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UDiamNoise (ultower A e₀ m).lv ε₀,
      ∑ o with A.bornLaw o = 0, N.law (encU A e₀ m ψ) o ≤ ε := by
  have hq : 0 ≤ 2 * Real.sqrt ε₀ := by positivity
  have hq' := BS5Line.two_mul_sqrt_le_exact hε₀
  have h0' : Filter.Tendsto (fun m : ℕ => (2 * Real.sqrt ε₀) / 2 ^ m) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (2 * Real.sqrt ε₀)
  have hlim : Filter.Tendsto (fun m : ℕ => (1 + (2 * Real.sqrt ε₀) / 2 ^ m) ^ Fintype.card A.C.L)
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0' |>.pow (Fintype.card A.C.L)
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hlim).2 (1 + Real.sqrt ε) (by linarith [Real.sqrt_pos.mpr hε]))
  refine ⟨m₀, fun m hm N => ?_⟩
  have h1 := wrongProbU_le_exact A e₀ h0 hψ m hq hq' N.toUKNoise.val (bathVac _)
  rw [norm_bathVac, mul_one] at h1
  have h2 : ∑ o with A.bornLaw o = 0, N.law (encU A e₀ m ψ) o =
      ∑ p with A.bornLaw ((ultower A e₀ m).lv.readU p) = 0,
        ‖N.toUKNoise.val.evolution (vec 0 (encU A e₀ m ψ) (bathVac _)) p‖ ^ 2 := by
    change ∑ o with A.bornLaw o = 0, N.toUKNoise.law (encU A e₀ m ψ) o = _
    unfold UKNoise.law
    exact sum_outDistQ_filter _ _ _
  rw [h2]
  refine h1.trans ?_
  have hr := cohRateExact_nonneg hq m
  have hle1 : (1 + cohRateExact (2 * Real.sqrt ε₀) m) ^ Fintype.card A.C.L ≤
      (1 + (2 * Real.sqrt ε₀) / 2 ^ m) ^ Fintype.card A.C.L :=
    pow_le_pow_left₀ (by linarith) (by linarith [cohRateExact_le hq hq' m]) _
  have hle2 : (1 : ℝ) ≤ (1 + cohRateExact (2 * Real.sqrt ε₀) m) ^ Fintype.card A.C.L :=
    one_le_pow₀ (by linarith)
  have hle3 : (1 + cohRateExact (2 * Real.sqrt ε₀) m) ^ Fintype.card A.C.L - 1 ≤ Real.sqrt ε := by
    linarith [hm₀ m hm]
  calc ((1 + cohRateExact (2 * Real.sqrt ε₀) m) ^ Fintype.card A.C.L - 1) ^ 2
      ≤ Real.sqrt ε ^ 2 := by gcongr
    _ = ε := Real.sq_sqrt hε.le

end BS5Tower

/-! ### Part 3: Raw magic states prepared on the 1D line (`BS5Inj`), explicit `K = 64002` -/

namespace BS5Inj

/-- **The explicit raw-encoder amplitude multiplier on the 1D line tower**: `K = 64002`, removing
the existential `∃ K` of `FT/NearestNeighbor/LineMagic/MagicAmplitude.lean` and
`MagicThreshold.lean`. -/
def kEncLine : ℝ := 64002

/-- **Exact-coefficient Lemma 15.7 for the gadgets of one 1D line level with injection** below
`c ≤ 1 / (4 · 10⁵⁴) = 2.5 × 10⁻⁵⁵`. -/
theorem norm_sum_badS_le_exact {Out : Type} (C : Circuit Out) (R : Finset C.Q) {N : ℕ}
    (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog) {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {V : Finset (lineRJ C R e).L → E} {c : ℝ} (hc : 0 ≤ c)
    (hc' : c ≤ 1 / (4 * 10 ^ 54)) (hV : IsLocallyBounded V fun _ => c) (T : Finset C.L) :
    ‖∑ Φ with T ⊆ badS C.nodup (Φ.biUnion (parS C R e)), V Φ‖ ≤ cohStepExact c ^ #T := by
  have h1 := LineCP.isLocallyBounded_parents (parS C R e) (card_fiber_parS_le C R e hNN)
    (card_parS_le C R e) hc
    (by linarith [show (1 : ℝ) / (4 * 10 ^ 54) ≤ 1 / 2 by norm_num]) hV
  have h2 := DagExRec.Wiring.isLocallyBounded_bad_exact (W := CSSTower.wir C.nodup)
    (Le := ELab) (Lg := fun _ => Pos) (t := 2) (LineCP.spreadRate_nonneg _ hc) h1
    (fun j => card_exRec_le C j _) (by norm_num) (small_line_exact hc hc') T
  rw [NonMarkovianLevel.sum_superset_levelWeight, prod_const] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [AddMonoidHom.id_apply, sum_filter_comp_mem (fun Φ => Φ.biUnion (parS C R e))
    (fun Ψ => T ⊆ badS C.nodup Ψ) V]
  rfl

/-- `(1 + c) ^ 7550 ≤ 1 + 15100 c` below `2.5 × 10⁻⁵⁵`. -/
theorem one_add_pow_7550_le_exact {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / (4 * 10 ^ 54)) :
    (1 + c) ^ 7550 ≤ 1 + 15100 * c := by
  have h0 : (7550 : ℝ) * c ≤ 1 := by
    nlinarith [show (1 : ℝ) / (4 * 10 ^ 54) ≤ 1 / 7550 by norm_num]
  have hx : (0 : ℝ) ≤ 7550 * c := by positivity
  have h1 : (1 + c) ^ 7550 ≤ Real.exp (7550 * c) := by
    have he : Real.exp (7550 * c) = Real.exp c ^ 7550 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [he]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp c]) _
  have h2 := Real.abs_exp_sub_one_le ((abs_of_nonneg hx).le.trans h0)
  rw [abs_of_nonneg hx] at h2
  have h3 := le_abs_self (Real.exp (7550 * c) - 1)
  generalize (1 + c) ^ 7550 = b at h1 ⊢
  linarith

/-- **Exact-coefficient Lemma 15.7 for one 1D line level with noisy encoders** below
`c ≤ 2.5 × 10⁻⁵⁵`: amplitude `cohStepExact c` off the register waits and
`ω (1 + 16000 c) + 16000 c` on them. -/
theorem norm_sum_superset_badJ_le_exact {Out : Type} (C : Circuit Out) (R : Finset C.Q)
    {wl : C.Q → C.L} (hok : InjOK C R wl) {N : ℕ} (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Finset (lineRJ C R e).L → E} {c ω : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / (4 * 10 ^ 54))
    (hcω : c ≤ ω) (hW : IsLocallyBounded W (regRate ((regJ C R).image (wlJ C R e wl)) c ω))
    (T : Finset C.L) :
    ‖∑ Φ with T ⊆ badJ C R wl e Φ, W Φ‖ ≤
      ∏ l ∈ T, regRate (R.image wl) (cohStepExact c) (ω * (1 + 16000 * c) + 16000 * c) l := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = regRate ((regJ C R).image (wlJ C R e wl)) c ω := ⟨_, rfl⟩
  rw [← hρ] at hW
  have hω : 0 ≤ ω := hc.trans hcω
  have hρ0 : ∀ y, 0 ≤ ρ y := fun y => by rw [hρ]; exact regRate_nonneg _ hc hω y
  have hρc : ∀ y : (lineRJ C R e).L, (∃ s, y.val.1 = Sum.inr s) → ρ y = c := fun y ⟨s, hs⟩ => by
    rw [hρ]; exact regRate_eq_of_inr C R e c ω hs
  have hwl := wl_injective C R hok
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1 + ω) * (1 + c) ^ 7550 := ⟨_, rfl⟩
  have hprod : ∀ r, ∏ y ∈ encF C R e r, (1 + ρ y) ≤ a := fun r => by
    rw [hρ, ha]; exact prod_one_add_regRate_le C R e hNN hc hcω r
  have ha1 : 1 ≤ a := (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hω)
    (one_le_pow₀ (le_add_of_nonneg_right hc))).trans_eq ha.symm
  have ha2 : a ≤ (1 + ω) * (1 + 15100 * c) :=
    ha.trans_le (mul_le_mul_of_nonneg_left (one_add_pow_7550_le_exact hc hc')
      (add_nonneg zero_le_one hω))
  clear ha
  let eFun : RQ C R → Finset (lineRJ C R e).L → ℝ := fun r Φ =>
    if ∃ y ∈ Φ, y ∈ encF C R e r then 1 else 0
  have repE : ∀ r, HasRepW ρ (encF C R e r) (eFun r) (a - 1) := fun r =>
    (hasRepW_encF C R e hρ0 r (hprod r)).1
  have repN : ∀ r, HasRepW ρ (encF C R e r) (fun Φ => 1 - eFun r Φ) a := fun r =>
    (hasRepW_encF C R e hρ0 r (hprod r)).2
  have hEncD : ∀ s : Finset (RQ C R), (s : Set (RQ C R)).PairwiseDisjoint (encF C R e) :=
    fun s r _ r' _ hne => disjoint_encF C R e hne
  let T₀ : Finset C.L := T.filter fun l => ¬∃ r : RQ C R, wl r.val = l
  let RT : Finset (RQ C R) := univ.filter fun r => wl r.val ∈ T
  have hcard : ∀ U : Finset (RQ C R), #(T₀ ∪ U.image fun r => wl r.val) = #T₀ + #U := fun U => by
    rw [card_union_of_disjoint, card_image_of_injective _ hwl]
    refine disjoint_left.mpr fun l h1 h2 => ?_
    obtain ⟨r, -, rfl⟩ := mem_image.mp h2
    exact (mem_filter.mp h1).2 ⟨r, rfl⟩
  let g : Finset (RQ C R) → Finset (lineRJ C R e).L → ℝ := fun U Φ =>
    (∏ r ∈ RT \ U, eFun r Φ) * ∏ r ∈ U, (1 - eFun r Φ)
  have repG : ∀ U, HasRepW ρ ((RT \ U).biUnion (encF C R e) ∪ U.biUnion (encF C R e)) (g U)
      ((a - 1) ^ #(RT \ U) * a ^ #U) := fun U => by
    have P1 := HasRepW.prod (RT \ U) (fun r _ => repE r) (hEncD _) hρ0
    have P2 := HasRepW.prod U (Gs := fun r Φ => 1 - eFun r Φ) (fun r _ => repN r) (hEncD _) hρ0
    have d12 : Disjoint ((RT \ U).biUnion (encF C R e)) (U.biUnion (encF C R e)) :=
      (disjoint_biUnion_left _ _ _).mpr fun r hr => (disjoint_biUnion_right _ _ _).mpr
        fun r' hr' => disjoint_encF C R e fun h => (mem_sdiff.mp hr).2 (h ▸ hr')
    exact (P1.mul P2 d12 hρ0).mono subset_rfl (le_of_eq (by rw [prod_const, prod_const]))
  have hid : ∀ Φ, (if T ⊆ badJ C R wl e Φ then (1 : ℝ) else 0) =
      ∑ U ∈ RT.powerset, g U Φ * if T₀ ∪ U.image (fun r => wl r.val) ⊆
        badS C.nodup (Φ.biUnion (parS C R e)) then 1 else 0 := fun Φ => by
    let U0 := RT.filter fun r => ¬∃ y ∈ Φ, y ∈ encF C R e r
    rw [sum_eq_single_of_mem U0 (mem_powerset.mpr (filter_subset _ _))]
    · have e1 : ∏ r ∈ RT \ U0, eFun r Φ = 1 := prod_eq_one fun r hr => by
        have hk : ∃ y ∈ Φ, y ∈ encF C R e r := by_contra fun h =>
          (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1, h⟩)
        exact ite_eq_left hk
      have e2 : ∏ r ∈ U0, (1 - eFun r Φ) = 1 := prod_eq_one fun r hr => by
        simp only [eFun]; rw [ite_eq_right (mem_filter.mp hr).2, sub_zero]
      have hiff : T ⊆ badJ C R wl e Φ ↔ T₀ ∪ U0.image (fun r => wl r.val) ⊆
          badS C.nodup (Φ.biUnion (parS C R e)) := by
        rw [badJ_eq C R e hok Φ]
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
              obtain rfl := hwl he
              exact absurd (mem_filter.mp hr').2 (mem_filter.mp hr).2
        · intro h x hx
          by_cases hw : ∃ r : RQ C R, wl r.val = x
          · obtain ⟨r, rfl⟩ := hw
            by_cases hk : ∃ y ∈ Φ, y ∈ encF C R e r
            · exact mem_union_right _ (mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hk⟩, rfl⟩)
            · exact mem_union_left _ (h (mem_union_right _ (mem_image.mpr
                ⟨r, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, hk⟩, rfl⟩)))
          · exact mem_union_left _ (h (mem_union_left _ (mem_filter.mpr ⟨hx, hw⟩)))
      simp only [g, e1, e2, one_mul]
      by_cases h : T ⊆ badJ C R wl e Φ
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.mpr h')]
    · intro U hU hne
      obtain ⟨r, hr⟩ : ∃ r, (r ∈ U ∧ ∃ y ∈ Φ, y ∈ encF C R e r) ∨
          (r ∈ RT \ U ∧ ¬∃ y ∈ Φ, y ∈ encF C R e r) := by
        by_contra hc
        refine hne (ext fun r => ⟨fun hrU => mem_filter.mpr ⟨mem_powerset.mp hU hrU,
          fun hk => hc ⟨r, Or.inl ⟨hrU, hk⟩⟩⟩, fun hr0 => by_contra fun hrU => ?_⟩)
        exact hc ⟨r, Or.inr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hr0).1, hrU⟩,
          (mem_filter.mp hr0).2⟩⟩
      rcases hr with ⟨hrU, hk⟩ | ⟨hrd, hk⟩
      · have h0 : ∏ r ∈ U, (1 - eFun r Φ) = 0 := prod_eq_zero hrU (by
          simp only [eFun]; rw [ite_eq_left hk, sub_self])
        simp only [g, h0, mul_zero, zero_mul]
      · have h0 : ∏ r ∈ RT \ U, eFun r Φ = 0 := prod_eq_zero hrd (ite_eq_right hk)
        simp only [g, h0, zero_mul]
  have hsplit : ∑ Φ with T ⊆ badJ C R wl e Φ, W Φ = ∑ U ∈ RT.powerset, ∑ Φ,
      (g U Φ * if T₀ ∪ U.image (fun r => wl r.val) ⊆
        badS C.nodup (Φ.biUnion (parS C R e)) then 1 else 0) • W Φ := by
    refine Eq.trans ?_ sum_comm
    rw [← QHam.sum_ite_one_smul]
    exact sum_congr rfl fun Φ _ => by rw [hid Φ, sum_smul]
  have hp0 := cohStepExact_nonneg hc
  have hterm : ∀ U ∈ RT.powerset, ‖∑ Φ, (g U Φ * if T₀ ∪ U.image (fun r => wl r.val) ⊆
      badS C.nodup (Φ.biUnion (parS C R e)) then 1 else 0) • W Φ‖ ≤
        (a - 1) ^ #(RT \ U) * a ^ #U * cohStepExact c ^ (#T₀ + #U) := fun U _ => by
    have hD : ∀ y ∈ (RT \ U).biUnion (encF C R e) ∪ U.biUnion (encF C R e),
        ¬∃ s, y.val.1 = Sum.inr s := fun y hy ⟨s, hs⟩ => by
      rcases mem_union.mp hy with h | h <;> exact ne_inr_of_mem_biUnion_encF C R e h s hs
    rw [← hcard U]
    have : DecidablePred fun y : (lineRJ C R e).L => ∃ s, y.val.1 = Sum.inr s :=
      Classical.decPred _
    exact norm_sum_smul_ite_le hρ0 hc hρc hW hD
      (repG U) _ (fun Φ => by rw [biUnion_filter_parS C R e _ fun y s hs => ⟨s, hs⟩])
      (pow_nonneg hp0 _) fun V hV => norm_sum_badS_le_exact C R e hNN hc hc' hV _
  rw [hsplit]
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  have hp := cohStepExact_le_half hc hc'
  generalize cohStepExact c = p at hp hp0 ⊢
  have hq : 15100.5 * c + 7550 * c ^ 2 ≤ 16000 * c := by
    nlinarith [show (1 : ℝ) / (4 * 10 ^ 54) ≤ 1 / 10 by norm_num]
  have hle : a * p + (a - 1) ≤ ω * (1 + 16000 * c) + 16000 * c := by
    calc a * p + (a - 1) ≤ a * (1 + c / 2) - 1 := by
          nlinarith [mul_le_mul_of_nonneg_left hp (by linarith : (0 : ℝ) ≤ a)]
      _ ≤ (1 + ω) * (1 + 15100 * c) * (1 + c / 2) - 1 :=
        sub_le_sub_right (mul_le_mul_of_nonneg_right ha2 (by linarith)) 1
      _ ≤ ω * (1 + 16000 * c) + 16000 * c := by
        nlinarith [mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ 1 + ω)]
  have h0 : 0 ≤ a * p + (a - 1) :=
    add_nonneg (mul_nonneg (by linarith) hp0) (by linarith)
  have hT : T = T₀ ∪ RT.image fun r => wl r.val := by
    ext x
    simp only [T₀, RT, mem_union, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · intro hx
      by_cases hw : ∃ r : RQ C R, wl r.val = x
      · obtain ⟨r, rfl⟩ := hw; exact Or.inr ⟨r, hx, rfl⟩
      · exact Or.inl ⟨hx, hw⟩
    · rintro (⟨hx, -⟩ | ⟨r, hr, rfl⟩); exacts [hx, hr]
  have hdisj : Disjoint T₀ (RT.image fun r => wl r.val) := disjoint_left.mpr fun l h1 h2 => by
    obtain ⟨r, -, rfl⟩ := mem_image.mp h2
    exact (mem_filter.mp h1).2 ⟨r, rfl⟩
  calc ∑ U ∈ RT.powerset, (a - 1) ^ #(RT \ U) * a ^ #U * p ^ (#T₀ + #U)
      = ∑ U ∈ RT.powerset, p ^ #T₀ * ((a * p) ^ #U * (a - 1) ^ (#RT - #U)) :=
        sum_congr rfl fun U hU => by rw [card_sdiff_of_subset (mem_powerset.mp hU)]; ring
    _ = p ^ #T₀ * (a * p + (a - 1)) ^ #RT := by rw [← mul_sum, sum_pow_mul_eq_add_pow]
    _ ≤ p ^ #T₀ * (ω * (1 + 16000 * c) + 16000 * c) ^ #RT :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle _) (pow_nonneg hp0 _)
    _ = ∏ l ∈ T, regRate (R.image wl) p (ω * (1 + 16000 * c) + 16000 * c) l := by
        have e1 : ∀ l ∈ T₀, regRate (R.image wl) p
            (ω * (1 + 16000 * c) + 16000 * c) l = p := fun l hl =>
          ite_eq_right fun h => by
            obtain ⟨q, hq, rfl⟩ := mem_image.mp h
            exact (mem_filter.mp hl).2 ⟨⟨q, hq⟩, rfl⟩
        have e2 : ∀ r ∈ RT, regRate (R.image wl) p
            (ω * (1 + 16000 * c) + 16000 * c) (wl r.val) = ω * (1 + 16000 * c) + 16000 * c :=
          fun r _ => ite_eq_left (mem_image_of_mem _ r.property)
        rw [hT, prod_union hdisj, prod_image hwl.injOn, prod_congr rfl e1,
          prod_congr rfl e2, prod_const, prod_const]

/-- **Exact-coefficient Lemma 15.7 for one 1D line level with noisy encoders** (`K = 16000`). -/
theorem isLocallyBounded_badJ_exact {Out : Type} (C : Circuit Out) (R : Finset C.Q)
    {wl : C.Q → C.L} (hok : InjOK C R wl) {N : ℕ} (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Finset (lineRJ C R e).L → E) {c ω : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / (4 * 10 ^ 54))
    (hcω : c ≤ ω) (hW : IsLocallyBounded W (regRate ((regJ C R).image (wlJ C R e wl)) c ω)) :
    IsLocallyBounded (fun Ω => ∑ Φ with badJ C R wl e Φ = Ω, W Φ)
      (regRate (R.image wl) (cohStepExact c) (ω * (1 + 16000 * c) + 16000 * c)) :=
  fun S => by
    have h := norm_sum_superset_badJ_le_exact C R hok e hNN hc hc' hcω hW S
    rwa [sum_filter_comp_mem (badJ C R wl e) (fun Ω => S ⊆ Ω) W] at h

/-- Multi-level induction for the 1D line tower with noisy encoders below `2.5 × 10⁻⁵⁵`. -/
theorem isLocallyBounded_sum_cbadJ_aux_exact {Out : Type} {A : UCirc Out} (M : MagicU A)
    {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀) (h0 : LineNN e₀ A.C.prog) {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ)
    (Wt : Finset (jltower M e₀ m).X.lv.B.L → E) {c ω : ℝ} (hc : 0 ≤ c)
    (hc' : c ≤ 1 / (4 * 10 ^ 54)) (hcω : c ≤ ω)
    (h2 : (1 + ω) * ∏ j ∈ range m, (1 + 16000 * cohRateExact c j) ≤ 2)
    (hW : IsLocallyBounded Wt
      (regRate ((jltower M e₀ m).X.R.image (jltower M e₀ m).X.wl) c ω)) :
    IsLocallyBounded (fun Ω => ∑ Φ with cbadJ M e₀ m Φ = Ω, Wt Φ)
      (regRate (M.R.image M.wl) (cohRateExact c m)
        ((1 + ω) * ∏ j ∈ range m, (1 + 16000 * cohRateExact c j) - 1)) := by
  induction m generalizing c ω with
  | zero =>
    have h : (fun Ω => ∑ Φ with cbadJ M e₀ 0 Φ = Ω, Wt Φ) = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset A.C.L => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, cohRateExact_zero, range_zero, prod_empty, mul_one, add_sub_cancel_left]
    exact hW
  | succ m ih =>
    have hω0 : 0 ≤ ω := hc.trans hcω
    have hstep := isLocallyBounded_badJ_exact ((jltower M e₀ m).X.lv.slice 0) (jltower M e₀ m).X.R
      ((jgood_jltower M e₀ h0 m).ok_slice 0) (jltower M e₀ m).e (lineNN_jltower M e₀ h0 m) Wt hc
      hc' hcω hW
    have h1 := cohStepExact_le_half hc hc'
    have hsc : cohStepExact c ≤ c := h1.trans (half_le_self hc)
    have hprod : ∀ n, ∏ j ∈ range n, (1 + 16000 * cohRateExact (cohStepExact c) j) =
        ∏ j ∈ range n, (1 + 16000 * cohRateExact c (j + 1)) := fun n =>
      prod_congr rfl fun j _ => by rw [cohRateExact_succ]
    have hsplit : (1 + (ω * (1 + 16000 * c) + 16000 * c)) *
        ∏ j ∈ range m, (1 + 16000 * cohRateExact (cohStepExact c) j) =
        (1 + ω) * ∏ j ∈ range (m + 1), (1 + 16000 * cohRateExact c j) := by
      rw [hprod, prod_range_succ', cohRateExact_zero]
      ring
    have h := ih _ (cohStepExact_nonneg hc) (hsc.trans hc')
      (hsc.trans (hcω.trans (by nlinarith))) (by rw [hsplit]; exact h2) hstep
    rw [hsplit, ← cohRateExact_succ] at h
    refine fun S => le_trans (le_of_eq ?_) (h S)
    refine congrArg _ (sum_congr rfl fun Ω _ => ?_)
    exact BitTower.sum_filter_comp_eq _ (cbadJ M e₀ m) Wt Ω

/-- **Exact-coefficient Lemma 15.7 for the 1D line tower with raw magic states encoded on the
line, explicit `K = 64002`** below `q ≤ 1 / (4 · 10⁵⁴) = 2.5 × 10⁻⁵⁵` (`250,000×` sharper). -/
theorem isLocallyBounded_sum_cbadJ_exact {Out : Type} {A : UCirc Out} (M : MagicU A) {N₀ : ℕ}
    (e₀ : A.C.Q ≃ Fin N₀) (h0 : LineNN e₀ A.C.prog) (m : ℕ) {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Wt : Finset (jltower M e₀ m).X.lv.B.L → E) {q : ℝ} (hq : 0 ≤ q)
    (hq' : q ≤ 1 / (4 * 10 ^ 54)) (hW : IsLocallyBounded Wt (fun _ => q)) :
    IsLocallyBounded (fun Ω => ∑ Φ with cbadJ M e₀ m Φ = Ω, Wt Φ)
      (regRate (M.R.image M.wl) (cohRateExact q m) (kEncLine * q)) := by
  have hsum : ∑ j ∈ range m, cohRateExact q j ≤ 2 * q := by
    calc ∑ j ∈ range m, cohRateExact q j ≤ ∑ j ∈ range m, q * (1 / 2) ^ j :=
          sum_le_sum fun j _ =>
            (cohRateExact_le hq hq' j).trans_eq (by rw [_root_.one_div_pow, mul_one_div])
      _ = q * ∑ j ∈ range m, (1 / 2 : ℝ) ^ j := (mul_sum _ _ _).symm
      _ ≤ q * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le m) hq
      _ = 2 * q := mul_comm _ _
  have hexp : (1 + q) * ∏ j ∈ range m, (1 + 16000 * cohRateExact q j) ≤
      Real.exp ((2 * 16000 + 1) * q) := by
    calc (1 + q) * ∏ j ∈ range m, (1 + 16000 * cohRateExact q j) ≤
          Real.exp q * ∏ j ∈ range m, Real.exp (16000 * cohRateExact q j) :=
          mul_le_mul (by linarith [Real.add_one_le_exp q])
            (prod_le_prod₀ (fun j _ => by positivity [cohRateExact_nonneg hq j])
              fun j _ => by linarith [Real.add_one_le_exp (16000 * cohRateExact q j)])
            (prod_nonneg fun j _ => by positivity [cohRateExact_nonneg hq j]) (Real.exp_nonneg _)
      _ = Real.exp (q + 16000 * ∑ j ∈ range m, cohRateExact q j) := by
          rw [← Real.exp_sum, ← Real.exp_add, mul_sum]
      _ ≤ Real.exp ((2 * 16000 + 1) * q) := Real.exp_le_exp.mpr (by nlinarith)
  have hy : (2 * 16000 + 1) * q ≤ 1 := by
    nlinarith [show (1 : ℝ) / (4 * 10 ^ 54) ≤ 1 / 100000 by norm_num]
  have hy0 : 0 ≤ (2 * 16000 + 1) * q := by positivity
  have hexp1 : Real.exp ((2 * 16000 + 1) * q) - 1 ≤ 2 * ((2 * 16000 + 1) * q) := by
    have h := Real.abs_exp_sub_one_le (x := (2 * 16000 + 1) * q) (by rwa [abs_of_nonneg hy0])
    rw [abs_of_nonneg hy0] at h
    exact (le_abs_self _).trans h
  have h := isLocallyBounded_sum_cbadJ_aux_exact M e₀ h0 m Wt hq hq' le_rfl
    (hexp.trans (by linarith)) (by rw [regRate_self]; exact hW)
  have hp : 0 ≤ (1 + q) * ∏ j ∈ range m, (1 + 16000 * cohRateExact q j) - 1 := by
    have h1 : 1 ≤ ∏ j ∈ range m, (1 + 16000 * cohRateExact q j) := one_le_prod₀ fun j _ =>
      le_add_of_nonneg_right (by positivity [cohRateExact_nonneg hq j])
    nlinarith
  refine fun S => (h S).trans (prod_le_prod₀ (fun l _ => regRate_nonneg _
    (cohRateExact_nonneg hq m) hp l) fun l _ => ?_)
  unfold regRate kEncLine
  split_ifs
  · linarith
  · exact le_rfl

/-- **Exact-coefficient Theorem 15.5 on the 1D line with raw magic states encoded on the line,
explicit `K = 64002`** below `q ≤ 2.5 × 10⁻⁵⁵`. -/
theorem wrongProbJ_le_exact {Out : Type} [DecidableEq Out] {A : UCirc Out} (M : MagicU A)
    {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀) (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ}
    (hψ : A.ρ = vecMulVec ψ (star ψ)) (m : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hq' : q ≤ 1 / (4 * 10 ^ 54)) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] (N : UNoise (jltower M e₀ m).X.lv H q) (h₀ : H)
    {η : ℝ} (htol : A.IsTolerant.{u} (regRate (M.R.image M.wl) (cohRateExact q m)
      (kEncLine * q)) η) :
    ∑ p with A.bornLaw ((jltower M e₀ m).X.lv.readU p) = 0,
        ‖N.evolution (vec 0 (jinV M e₀ m ψ) h₀) p‖ ^ 2 ≤ (η * ‖h₀‖) ^ 2 := by
  obtain ⟨𝒯, hsem, hbd⟩ := htol
  have hg := (jgood_jltower M e₀ h0 m).ug
  obtain ⟨hsum, hW⟩ := N.sum_pathOp_and_isLocallyBounded hg
  set v : StateSp (Cfg (jltower M e₀ m).X.lv.B.L (jltower M e₀ m).X.lv.B.Q) H :=
    vec 0 (jinV M e₀ m ψ) h₀
  set good := ∑ Φ with cbadJ M e₀ m Φ ∈ 𝒯, N.pathOp Φ with hgooddef
  set bad := ∑ Φ with cbadJ M e₀ m Φ ∉ 𝒯, N.pathOp Φ with hbaddef
  have hev : N.evolution = good + bad := by
    rw [← hsum]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hbad : ‖bad‖ ≤ η := by
    refine le_trans (le_of_eq ?_)
      (hbd _ _ (isLocallyBounded_sum_cbadJ_exact M e₀ h0 m N.pathOp hq hq' hW))
    refine congrArg _ ?_
    rw [hbaddef, sum_filter]
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun Φ _ => ?_
    rw [sum_ite_eq]
    simp only [mem_compl]
  have hgood : ∀ p, A.bornLaw ((jltower M e₀ m).X.lv.readU p) = 0 → good v p = 0 := by
    intro p hp
    rw [hgooddef, FunLike.coe_sum, Finset.sum_apply, QCoh.sum_apply']
    refine sum_eq_zero fun Φ hΦ => ?_
    by_contra hne
    rw [UNoise.pathOp_apply N hg] at hne
    set r := regRec (jltower M e₀ m).X.lv.B.prog p.1
    set κ := (jltower M e₀ m).X.lv.dec r
    obtain ⟨F, hF, hpos⟩ := recDistI_pos_of_pathOp_ne_zero _ (N.N κ) Φ _ h₀ p hne
    rw [← inp_jltower_eq hψ m] at hpos
    obtain ⟨G, hG, hlaw⟩ := exists_fault_of_cbadJ M e₀ h0 m Φ κ F hF
    have h1 : 0 < bornLawI ((jltower M e₀ m).X.lv.slice κ) (jltower M e₀ m).X.lv.inp F κ := by
      rw [bornLawI]
      refine sum_pos' (fun r' _ => ?_) ⟨r, mem_univ _, ?_⟩
      · split_ifs
        · exact CSSInput.recDistI_nonneg ((jltower M e₀ m).X.lv.slice _) hg.inp.psd F r'
        · exact le_rfl
      · rw [ite_eq_left (ULevel.roK_dec hg _)]
        exact hpos
    rw [hlaw, bornLawI_slice_zero_fault] at h1
    have h2 := faultLaw_pos_of_recDistI_pos A G _ h1
    exact h2.ne' (hsem _ (mem_filter.mp hΦ).2 G hG _ hp)
  have hnv : ‖v‖ = ‖h₀‖ := by
    have h := QRead.norm_vec_zero (L := (jltower M e₀ m).X.lv.B.L) (jinV M e₀ m ψ) h₀
    rw [sum_norm_jinV, A.sum_norm_of_pure hψ, one_mul] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  rw [hev]
  calc ∑ p with A.bornLaw ((jltower M e₀ m).X.lv.readU p) = 0, ‖(good + bad) v p‖ ^ 2
      = ∑ p with A.bornLaw ((jltower M e₀ m).X.lv.readU p) = 0, ‖bad v p‖ ^ 2 := by
        refine sum_congr rfl fun p hp => ?_
        rw [_root_.add_apply, PiLp.add_apply, hgood p (mem_filter.mp hp).2, zero_add]
    _ ≤ ∑ p, ‖bad v p‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = ‖bad v‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ _).symm
    _ ≤ (‖bad‖ * ‖v‖) ^ 2 := by gcongr; exact bad.le_opNorm v
    _ ≤ _ := by rw [hnv]; gcongr

/-- Below `2.5 × 10⁻⁵⁵`, `cohRateExact q m` drops below any `c₀ > 0` for all large enough `m`. -/
theorem exists_level_cohRateExact_le_of_pos {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54))
    {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → cohRateExact q m ≤ c₀ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc₀ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, fun m hm => (cohRateExact_le hq hq' m).trans ?_⟩
  have h1 : q ≤ 1 := hq'.trans (by norm_num)
  calc q / 2 ^ m ≤ 1 / 2 ^ m := by gcongr
    _ = (1 / 2) ^ m := (one_div_pow 2 m).symm
    _ ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    _ ≤ c₀ := hn.le

/-- **Threshold on the 1D line with raw magic states encoded on the line, explicit `K = 64002`**
below `q ≤ 2.5 × 10⁻⁵⁵` (coherent non-Markovian noise with feed-forward). -/
theorem exists_level_wrongProbJ_exact {Out : Type} [DecidableEq Out] {A : UCirc Out}
    (M : MagicU A) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀) (h0 : LineNN e₀ A.C.prog)
    {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) {q : ℝ} (hq : 0 ≤ q)
    (hq' : q ≤ 1 / (4 * 10 ^ 54)) {c₀ η₀ : ℝ} (hc₀ : 0 < c₀)
    (htol : ∀ c, 0 ≤ c → c ≤ c₀ → A.IsTolerant.{u} (regRate (M.R.image M.wl) c (kEncLine * q)) η₀) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [Nontrivial H] (N : UNoise (jltower M e₀ m).X.lv H q) (h₀ : H),
      ∑ p with A.bornLaw ((jltower M e₀ m).X.lv.readU p) = 0,
          ‖N.evolution (vec 0 (jinV M e₀ m ψ) h₀) p‖ ^ 2 ≤ (η₀ * ‖h₀‖) ^ 2 := by
  obtain ⟨m₀, hm₀⟩ := exists_level_cohRateExact_le_of_pos hq hq' hc₀
  exact ⟨m₀, fun m hm _ _ _ _ N h₀ =>
    wrongProbJ_le_exact M e₀ h0 hψ m hq hq' N h₀
      (htol _ (cohRateExact_nonneg hq m) (hm₀ m hm))⟩

/-- **Independent Kraus noise on the 1D line with raw magic states encoded on the line, explicit
`K = 64002`** below `q ≤ 2.5 × 10⁻⁵⁵`. -/
theorem exists_level_wrongProb_jk_exact {Out : Type} [Fintype Out] [DecidableEq Out]
    {A : UCirc Out} (M : MagicU A) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀) (h0 : LineNN e₀ A.C.prog)
    {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) {q : ℝ} (hq : 0 ≤ q)
    (hq' : q ≤ 1 / (4 * 10 ^ 54)) {c₀ η₀ : ℝ} (hc₀ : 0 < c₀)
    (htol : ∀ c, 0 ≤ c → c ≤ c₀ → A.IsTolerant.{0} (regRate (M.R.image M.wl) c (kEncLine * q)) η₀) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ {Kr : Type} [Fintype Kr]
      (N : UKNoise (jltower M e₀ m).X.lv Kr q),
      ∑ o with A.bornLaw o = 0, N.law (jinV M e₀ m ψ) o ≤ η₀ ^ 2 := by
  obtain ⟨m₀, hm₀⟩ := exists_level_wrongProbJ_exact.{0} M e₀ h0 hψ hq hq' hc₀ htol
  refine ⟨m₀, fun m hm Kr _ N => ?_⟩
  have h' := hm₀ m hm N.val (bathVac Kr)
  rw [norm_bathVac, mul_one] at h'
  unfold UKNoise.law
  rw [sum_outDistQ_filter]
  exact h'

/-- **Diamond-norm noise on the 1D line with raw magic states encoded on the line, explicit
`K = 64002`** at `ε₀ ≤ 1 / (64 · 10¹⁰⁸)` (**`6.25 × 10¹⁰×`** sharper than `10⁻¹²⁰ / 4`). -/
theorem exists_level_wrongProb_jdiam_exact {Out : Type} [Fintype Out] [DecidableEq Out]
    {A : UCirc Out} (M : MagicU A) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀) (h0 : LineNN e₀ A.C.prog)
    {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) {ε₀ : ℝ}
    (hε₀' : ε₀ ≤ 1 / (64 * 10 ^ 108)) {c₀ η₀ : ℝ} (hc₀ : 0 < c₀)
    (htol : ∀ c, 0 ≤ c → c ≤ c₀ →
      A.IsTolerant.{0} (regRate (M.R.image M.wl) c (kEncLine * (2 * Real.sqrt ε₀))) η₀) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UDiamNoise (jltower M e₀ m).X.lv ε₀,
      ∑ o with A.bornLaw o = 0, N.law (jinV M e₀ m ψ) o ≤ η₀ ^ 2 := by
  obtain ⟨m₀, hm₀⟩ := exists_level_wrongProb_jk_exact M e₀ h0 hψ (by positivity)
    (BS5Line.two_mul_sqrt_le_exact hε₀') hc₀ htol
  exact ⟨m₀, fun m hm N => hm₀ m hm N.toUKNoise⟩

/-- **Deterministic-outcome statistical distance under diamond-norm noise on the 1D line with
raw magic states encoded on the line, explicit `K = 64002`** at `ε₀ ≤ 1 / (64 · 10¹⁰⁸)`. -/
theorem exists_level_statDist_jdiam_det_exact {Out : Type} [Fintype Out] [DecidableEq Out]
    {A : UCirc Out} (M : MagicU A) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀) (h0 : LineNN e₀ A.C.prog)
    {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) {ε₀ : ℝ}
    (hε₀' : ε₀ ≤ 1 / (64 * 10 ^ 108)) {o : Out} (hdet : ∀ o', o' ≠ o → A.bornLaw o' = 0)
    {c₀ η₀ : ℝ} (hc₀ : 0 < c₀)
    (htol : ∀ c, 0 ≤ c → c ≤ c₀ →
      A.IsTolerant.{0} (regRate (M.R.image M.wl) c (kEncLine * (2 * Real.sqrt ε₀))) η₀) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UDiamNoise (jltower M e₀ m).X.lv ε₀,
      statDist (N.law (jinV M e₀ m ψ)) A.bornLaw ≤ η₀ ^ 2 := by
  obtain ⟨m₀, hm₀⟩ := exists_level_wrongProb_jdiam_exact M e₀ h0 hψ hε₀' hc₀ htol
  refine ⟨m₀, fun m hm N => ?_⟩
  have hd : IsProbDist (N.law (jinV M e₀ m ψ)) := isProbDist_law_jk M e₀ h0 hψ m N.toUKNoise
  rw [statDist_eq_sum_of_det hd A.isProbDist_bornLaw hdet]
  exact hm₀ m hm N

end BS5Inj

/-! ### Part 4: Universal Clifford+`T` words on a 1D line with in-line distillation, closed-form -/

namespace BS5Fac

/-- Below `q ≤ 1 / (4 · 10⁵⁴)`, the raw-encoder error `64002 q` is well below the factory
distillation threshold `1 / 5400`. -/
theorem kEncLine_mul_le_factory {q : ℝ} (hq' : q ≤ 1 / (4 * 10 ^ 54)) :
    kEncLine * q ≤ 1 / 5400 := by
  unfold kEncLine
  have h1 : (64002 : ℝ) * (1 / (4 * 10 ^ 54)) ≤ 1 / 5400 := by norm_num
  linarith

/-- **Explicit closed-form universal Clifford+`T` threshold on a single 1D line with in-line
magic-state distillation, coherent non-Markovian noise** (Gottesman, Section 15.2.2 with Section
13.4 and Theorem 15.5): holds for EVERY amplitude `0 ≤ q ≤ 1 / (4 · 10⁵⁴) = 2.5 × 10⁻⁵⁵`
(**`250,000×`** sharper than `10⁻⁶⁰`, with NO existential `∃ q₀ > 0` and NO tolerance
hypothesis). -/
theorem threshold_word_coherent_exact {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (g : Fin k → CTGate ι) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ {N : ℕ} (e : (facF g r).Q ≃ Fin N),
      ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [Nontrivial H]
        (Ns : UNoise (jltower (MagicU.waits ((facU g r).loc e)) e m).X.lv H q) (h₀ : H),
        ∑ p with word g (Pi.single 0 1)
            ((jltower (MagicU.waits ((facU g r).loc e)) e m).X.lv.readU p) = 0,
          ‖Ns.evolution (vec 0 (jinV (MagicU.waits ((facU g r).loc e)) e m (linePsi g r)) h₀)
            p‖ ^ 2 ≤ ε * ‖h₀‖ ^ 2 := by
  have hk0 : 0 ≤ kEncLine * q := by unfold kEncLine; positivity
  obtain ⟨r, hr⟩ := exists_isTolerant_lineU.{u} g hk0 (kEncLine_mul_le_factory hq')
    (Real.sqrt_pos.mpr hε)
  refine ⟨r, fun {N} e => ?_⟩
  obtain ⟨c₀, hc₀, htol⟩ := hr e
  obtain ⟨m₀, hm₀⟩ := BS5Inj.exists_level_wrongProbJ_exact.{u} (MagicU.waits ((facU g r).loc e)) e
    (lineNN_lineU g r e) (lineU_rho g r e) hq hq' hc₀ htol
  refine ⟨m₀, fun m hm H _ _ _ Ns h₀ => ?_⟩
  have h1 := hm₀ m hm Ns h₀
  rw [mul_pow, Real.sq_sqrt hε.le] at h1
  refine le_of_eq_of_le (sum_congr (filter_congr fun p _ => ?_) fun _ _ => rfl) h1
  exact (bornLaw_lineU_eq_zero_iff g r e _).symm

/-- **Explicit closed-form universal Clifford+`T` threshold on a single 1D line with in-line
magic-state distillation, independent Kraus noise** at `0 ≤ q ≤ 1 / (4 · 10⁵⁴) = 2.5 × 10⁻⁵⁵`. -/
theorem threshold_word_kraus_exact {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (g : Fin k → CTGate ι) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / (4 * 10 ^ 54))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ {N : ℕ} (e : (facF g r).Q ≃ Fin N),
      ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ {Kr : Type} [Fintype Kr]
        (Ns : UKNoise (jltower (MagicU.waits ((facU g r).loc e)) e m).X.lv Kr q),
        ∑ o with word g (Pi.single 0 1) o = 0,
          Ns.law (jinV (MagicU.waits ((facU g r).loc e)) e m (linePsi g r)) o ≤ ε := by
  have hk0 : 0 ≤ kEncLine * q := by unfold kEncLine; positivity
  obtain ⟨r, hr⟩ := exists_isTolerant_lineU.{0} g hk0 (kEncLine_mul_le_factory hq')
    (Real.sqrt_pos.mpr hε)
  refine ⟨r, fun {N} e => ?_⟩
  obtain ⟨c₀, hc₀, htol⟩ := hr e
  obtain ⟨m₀, hm₀⟩ := BS5Inj.exists_level_wrongProb_jk_exact (MagicU.waits ((facU g r).loc e)) e
    (lineNN_lineU g r e) (lineU_rho g r e) hq hq' hc₀ htol
  refine ⟨m₀, fun m hm Kr _ Ns => ?_⟩
  have h1 := hm₀ m hm Ns
  rw [Real.sq_sqrt hε.le] at h1
  refine le_of_eq_of_le (sum_congr (filter_congr fun o _ => ?_) fun _ _ => rfl) h1
  exact (bornLaw_lineU_eq_zero_iff g r e o).symm

/-- **Explicit closed-form universal Clifford+`T` threshold on a single 1D line with in-line
magic-state distillation, independent diamond-norm noise** (Gottesman, Section 15.2.2 with
eq. (15.31) and Section 13.4): holds for EVERY location diamond-norm error
`0 ≤ ε₀ ≤ 1 / (64 · 10¹⁰⁸) = 1.5625 × 10⁻¹¹⁰` (**`6.25 × 10¹⁰×`** sharper than `10⁻¹²⁰ / 4`,
with NO existential `∃ ε₁ > 0`). -/
theorem threshold_word_diamond_exact {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (g : Fin k → CTGate ι) {ε₀ : ℝ} (hε₀' : ε₀ ≤ 1 / (64 * 10 ^ 108))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ {N : ℕ} (e : (facF g r).Q ≃ Fin N),
      ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
        ∀ Ns : UDiamNoise (jltower (MagicU.waits ((facU g r).loc e)) e m).X.lv ε₀,
        ∑ o with word g (Pi.single 0 1) o = 0,
          Ns.law (jinV (MagicU.waits ((facU g r).loc e)) e m (linePsi g r)) o ≤ ε := by
  have hk0 : 0 ≤ kEncLine * (2 * Real.sqrt ε₀) := by unfold kEncLine; positivity
  obtain ⟨r, hr⟩ := exists_isTolerant_lineU.{0} g hk0
    (kEncLine_mul_le_factory (BS5Line.two_mul_sqrt_le_exact hε₀')) (Real.sqrt_pos.mpr hε)
  refine ⟨r, fun {N} e => ?_⟩
  obtain ⟨c₀, hc₀, htol⟩ := hr e
  obtain ⟨m₀, hm₀⟩ := BS5Inj.exists_level_wrongProb_jdiam_exact (MagicU.waits ((facU g r).loc e)) e
    (lineNN_lineU g r e) (lineU_rho g r e) hε₀' hc₀ htol
  refine ⟨m₀, fun m hm Ns => ?_⟩
  have h1 := hm₀ m hm Ns
  rw [Real.sq_sqrt hε.le] at h1
  refine le_of_eq_of_le (sum_congr (filter_congr fun o _ => ?_) fun _ _ => rfl) h1
  exact (bornLaw_lineU_eq_zero_iff g r e o).symm

/-- **Explicit closed-form deterministic-outcome statistical distance for universal Clifford+`T`
words on a single 1D line with in-line magic-state distillation** under independent diamond-norm
noise `ε₀ ≤ 1 / (64 · 10¹⁰⁸) = 1.5625 × 10⁻¹¹⁰` (**`6.25 × 10¹⁰×`** sharper). -/
theorem threshold_word_statDist_exact {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (g : Fin k → CTGate ι) {o : ι → F2} (hw : ∀ o', o' ≠ o → word g (Pi.single 0 1) o' = 0)
    {ε₀ : ℝ} (hε₀' : ε₀ ≤ 1 / (64 * 10 ^ 108)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ {N : ℕ} (e : (facF g r).Q ≃ Fin N),
      ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
        ∀ Ns : UDiamNoise (jltower (MagicU.waits ((facU g r).loc e)) e m).X.lv ε₀,
        statDist (Ns.law (jinV (MagicU.waits ((facU g r).loc e)) e m (linePsi g r)))
          (fun o' => ‖word g (Pi.single 0 1) o'‖ ^ 2) ≤ ε := by
  have hk0 : 0 ≤ kEncLine * (2 * Real.sqrt ε₀) := by unfold kEncLine; positivity
  obtain ⟨r, hr⟩ := exists_isTolerant_lineU.{0} g hk0
    (kEncLine_mul_le_factory (BS5Line.two_mul_sqrt_le_exact hε₀')) (Real.sqrt_pos.mpr hε)
  refine ⟨r, fun {N} e => ?_⟩
  obtain ⟨c₀, hc₀, htol⟩ := hr e
  obtain ⟨m₀, hm₀⟩ := BS5Inj.exists_level_statDist_jdiam_det_exact
    (MagicU.waits ((facU g r).loc e)) e (lineNN_lineU g r e) (lineU_rho g r e) hε₀'
    (fun o' ho' => (bornLaw_lineU_eq_zero_iff g r e o').mpr (hw o' ho')) hc₀ htol
  refine ⟨m₀, fun m hm Ns => ?_⟩
  have h1 := hm₀ m hm Ns
  rw [Real.sq_sqrt hε.le] at h1
  exact le_of_eq_of_le (congrArg _ (funext fun o' => (bornLaw_lineU g r e o').symm)) h1

end BS5Fac
