/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.UnivThreshold
import FTQCSkel.FT.LineCP5.DiamondLine

/-!
# Universal circuits on a single line under independent quantum operations

Gottesman, Section 15.2.2 (p. 284) with Section 15.8.2: a fault-tolerant quantum computer on a
single line of qubits with a distance-5 code, every location a quantum operation close to the
ideal one. This file states the independent noise of Section 15.8.2 on the universal
`[[25, 1, 5]]` line tower, whose locations are chosen by a classical controller from the
decoded logical record, in Kraus form (`BS5Tower.UKNoise`, eq. (15.33)) and in diamond norm
(`BS5Tower.UDiamNoise`, eq. (15.31)), and derives the threshold from the bound for coherent
noise with feed-forward (`BS5Tower.wrongProbU_le`) by purification. The bound holds at every
level whatever the bath, so the levels from which the threshold holds do not depend on the
Kraus labels, which for the diamond norm are those of the level.

## Main definitions

* `BS5Tower.UKNoise`, `BS5Tower.UKNoise.law`: independent noise in Kraus form with
  feed-forward, and its outcome distribution (the Born rule on the adaptive runs).
* `BS5Tower.UDiamNoise`, `BS5Tower.UDiamNoise.law`: the same with every location a channel
  within `ε` of the ideal one in diamond norm.
* `BS5Tower.UKNoise.toUNoiseOfUGood`, `BS5Tower.UDiamNoise.toUKNoiseOfUGood`: the purification
  and the Kraus form on a level whose bases are causal (`BS5Tower.UGood`).

## Main statements

* `BS5Tower.UKNoise.outDistQ_toUNoiseOfUGood`: tracing out the bath gives back the outcome law.
* `BS5Tower.wrongProb_uk_le`: the bound at one level for Kraus amplitudes `q ≤ 10⁻⁶⁰`.
* `BS5Tower.exists_level_wrongProb_uk`, `BS5Tower.exists_level_statDist_uk_det`: the threshold
  for Kraus amplitudes `q ≤ 10⁻⁶⁰`.
* `BS5Tower.exists_level_wrongProb_udiam`, `BS5Tower.exists_level_statDist_udiam_det`,
  `BS5Tower.exists_level_wrongProb_udiam_loc`: the threshold for diamond distances
  `ε₀ ≤ 10⁻¹²⁰ / 4`, and every universal circuit laid out on the line.

## Restrictions

As in `FTQCSkel.FT.LineCP5.UnivThreshold`: the non-Clifford resources are a noiseless pure
input encoded once more per level; the general statement is on impossible outcomes, the
statistical distance for deterministic outcomes.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 15.8.2 (eqs. (15.31)-(15.38)), Theorem 15.5, Section 13.2.
-/

open Finset Matrix QCoh CoherentTower BS5Line CSSLine
open CSSTower (Circuit Op Fault)

namespace BS5Tower

variable {Out : Type} {A : UCirc Out}

/-- The ideal location of a slice depends on the logical record only through the basis that
the level chooses at the location. -/
theorem idealK_sliceS (lv : ULevel A) {κ κ' : A.C.L → Bool} {l : lv.B.L}
    (h : lv.basK κ l = lv.basK κ' l) :
    idealK (lv.sliceS κ) (l, opOf (lv.sliceS κ) l) =
      idealK (lv.sliceS κ') (l, opOf (lv.sliceS κ') l) := by
  funext b
  change STower.skraus (lv.basK κ l) false false false (opOf (lv.sliceS κ) l) 0 b =
    STower.skraus (lv.basK κ' l) false false false (opOf (lv.sliceS κ') l) 0 b
  rw [h]
  rfl

/-! ### Kraus form -/

/-- **Independent noise in Kraus form on a level of the universal tower, with feed-forward**:
for every logical record `κ` an independent noise in Kraus form on the CSS branch of `κ`
(`QCoh.KNoise`, eq. (15.33)), **causal**: the location `l` depends only on the outcomes decided
before `l`. The physical location `l` is that of the branch decoded from the register. -/
structure UKNoise (lv : ULevel A) (K : Type) [Fintype K] (q : ℝ) where
  /-- The noise of the level on every logical record. -/
  N : (κ : A.C.L → Bool) → KNoise (lv.sliceS κ) K q
  /-- The noise at a location depends only on the outcomes decided before it. -/
  causal : ∀ κ κ' l, (∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) →
    (N κ).M l = (N κ').M l ∧ (N κ).c l = (N κ').c l

namespace UKNoise

variable {lv : ULevel A} {K : Type} [Fintype K] {q : ℝ}

/-- **The outcome distribution of a level with independent noise and feed-forward, on the
input `φ`** (the Born rule): the total weight `‖K_{k, s} φ‖²` of the runs with the Kraus labels
`k` and the register `s` read out as `o`, where `K_{k, s}` is the product of the Kraus operators
of the branch that the controller decodes from `s`. By causality every location of this
product is the one the controller has chosen from the outcomes before it. -/
noncomputable def law [DecidableEq Out] (N : UKNoise lv K q) (φ : (lv.B.Q → F2) → ℂ)
    (o : Out) : ℝ :=
  ∑ s : lv.B.L → Bool with A.C.readout (lv.dec (regRec lv.B.prog s)) = o,
    ∑ k : lv.B.L → K, ∑ y,
      Complex.normSq (((N.N (lv.dec (regRec lv.B.prog s))).kraus k s *ᵥ φ) y)

variable [DecidableEq K]

-- SKEL unit=g15.lu5_chan size=M route=KNoise.toQNoise fields; opOf of slices agree: ctl_congr
theorem toQNoise_causal (N : UKNoise lv K q) (hq : 0 ≤ q) (κ κ' : A.C.L → Bool) (l : lv.B.L)
    (h : ∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) :
    ((N.N κ).toQNoise hq).V l = ((N.N κ').toQNoise hq).V l ∧
      ((N.N κ).toQNoise hq).G l = ((N.N κ').toQNoise hq).G l := by
  sorry

/-- **Causality passes to the purification on a level with causal bases**: the purified
location `l` depends only on the outcomes decided before `l` when the Kraus operators, the
amplitudes and the basis of `l` do. -/
theorem toQNoise_causal_of_uGood (N : UKNoise lv K q) (hq : 0 ≤ q) (hg : UGood A lv)
    (κ κ' : A.C.L → Bool) (l : lv.B.L) (h : ∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) :
    ((N.N κ).toQNoise hq).V l = ((N.N κ').toQNoise hq).V l ∧
      ((N.N κ).toQNoise hq).G l = ((N.N κ').toQNoise hq).G l := by
  obtain ⟨hM, hc⟩ := N.causal κ κ' l h
  refine ⟨?_, ?_⟩
  · change slotSum l ((N.N κ).M l) bathS = slotSum l ((N.N κ').M l) bathS
    rw [hM]
  · change slotOp l (idealK (lv.sliceS κ) (l, opOf (lv.sliceS κ) l))
        (fun b => ∑ k, (N.N κ).c l k b • (bathS k).toContinuousLinearMap) =
      slotOp l (idealK (lv.sliceS κ') (l, opOf (lv.sliceS κ') l))
        (fun b => ∑ k, (N.N κ').c l k b • (bathS k).toContinuousLinearMap)
    rw [hc, idealK_sliceS lv (hg.bas κ κ' l h)]

/-- **The purification of independent noise with feed-forward on a level with causal bases**:
coherent noise with feed-forward on the bath of the Kraus labels, with the noise of
`BS5Tower.UKNoise.toUNoise`. -/
noncomputable def toUNoiseOfUGood (N : UKNoise lv K q) (hq : 0 ≤ q) (hg : UGood A lv) :
    UNoise lv (Bath K) q where
  N κ := (N.N κ).toQNoise hq
  causal κ κ' l := N.toQNoise_causal_of_uGood hq hg κ κ' l

/-- **The outcome distribution of the purified noise is the outcome law**, on every input and
for every bath vector of norm `1`. -/
theorem outDistQ_toUNoiseOfUGood [DecidableEq Out] (N : UKNoise lv K q) (hq : 0 ≤ q)
    (hg : UGood A lv) (φ : (lv.B.Q → F2) → ℂ) {h₀ : Bath K} (hn : ‖h₀‖ = 1) :
    outDistQ lv.readU ((N.toUNoiseOfUGood hq hg).evolution (vec 0 φ h₀)) = N.law φ := by
  funext o
  have e : ∀ p : Cfg lv.B.L lv.B.Q,
      ‖(N.toUNoiseOfUGood hq hg).evolution (vec 0 φ h₀) p‖ ^ 2 =
        ∑ k, Complex.normSq (((N.N (lv.dec (regRec lv.B.prog p.1))).kraus k p.1 *ᵥ φ) p.2) := by
    intro p
    rw [UNoise.evolution_apply _ hg]
    exact (N.N _).norm_sq_toQNoise_evolution_apply hq φ hn p
  rw [outDistQ, law]
  simp only [e]
  rw [sum_filter, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : A.C.readout (lv.dec (regRec lv.B.prog s)) = o
  · simp only [ULevel.readU, h, ite_true]
    rw [sum_comm]
  · simp only [ULevel.readU, h, ite_false, sum_const_zero]

/-- **The purification of independent noise with feed-forward**: coherent noise with
feed-forward on the bath of the Kraus labels. -/
noncomputable def toUNoise (N : UKNoise lv K q) (hq : 0 ≤ q) : UNoise lv (Bath K) q where
  N κ := (N.N κ).toQNoise hq
  causal := N.toQNoise_causal hq

theorem toUNoise_isIsometric (N : UKNoise lv K q) (hq : 0 ≤ q) (κ : A.C.L → Bool) :
    ((N.toUNoise hq).N κ).IsIsometric :=
  (N.N κ).toQNoise_isIsometric hq

/-- **The outcome distribution of the purified noise is the outcome law.** -/
theorem outDistQ_toUNoise [DecidableEq Out] (N : UKNoise lv K q) (hq : 0 ≤ q) (hg : UGood A lv)
    (φ : (lv.B.Q → F2) → ℂ) {h₀ : Bath K} (hn : ‖h₀‖ = 1) :
    outDistQ lv.readU ((N.toUNoise hq).evolution (vec 0 φ h₀)) = N.law φ :=
  N.outDistQ_toUNoiseOfUGood hq hg φ hn

end UKNoise

section KrausThreshold

/-- **The probability of a set of outcomes of a readout** is the weight of the configurations
read out in that set. -/
theorem sum_outDistQ_filter {X O : Type} [Fintype X] [Fintype O] [DecidableEq O] {H : Type*}
    [NormedAddCommGroup H] (f : X → O) (Ψ : StateSp X H) (P : O → Prop) [DecidablePred P] :
    ∑ o with P o, outDistQ f Ψ o = ∑ p with P (f p), ‖Ψ p‖ ^ 2 := by
  unfold outDistQ
  rw [← sum_fiberwise_of_maps_to (s := {p | P (f p)}) (t := {o | P o}) (g := f)
    fun p hp => by simpa using hp]
  refine sum_congr rfl fun o ho => sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and] at ho ⊢
  exact ⟨fun h => ⟨by rw [h]; exact ho, h⟩, And.right⟩

/-- **The statistical distance to a deterministic distribution**: if `b` is a probability
distribution vanishing outside `o`, the statistical distance of a probability distribution `d`
to `b` is the weight that `d` gives to the zeros of `b`. -/
theorem statDist_eq_sum_of_det {O : Type} [Fintype O] {d b : O → ℝ} (hd : IsProbDist d)
    (hb : IsProbDist b) {o : O} (hdet : ∀ o', o' ≠ o → b o' = 0) :
    statDist d b = ∑ o' with b o' = 0, d o' := by
  classical
  have hb1 : b o = 1 := by
    have h := hb.sum_eq_one
    rw [Fintype.sum_eq_add_sum_compl o, sum_eq_zero fun o' ho' => hdet o' (by simpa using ho'),
      add_zero] at h
    exact h
  have hpt : b = PauliFrame.pointDistOn o := by
    funext o'
    unfold PauliFrame.pointDistOn
    split_ifs with h
    · rw [h, hb1]
    · exact hdet o' h
  have hfil : ({o' | b o' = 0} : Finset O) = {o}ᶜ := by
    ext o'
    simp only [mem_filter, mem_univ, true_and, mem_compl, mem_singleton]
    exact ⟨fun h h' => one_ne_zero ((hb1.symm.trans (congrArg b h'.symm)).trans h), hdet o'⟩
  have h := hd.sum_eq_one
  rw [Fintype.sum_eq_add_sum_compl o] at h
  rw [hfil, hpt, BitTower.statDist_pointDistOn_eq hd]
  linarith

/-- **The ideal outcome distribution of a universal circuit is a probability distribution**:
the Born probabilities with causal adaptive bases sum to `1`. -/
theorem UCirc.isProbDist_bornLaw [Fintype Out] [DecidableEq Out] (A : UCirc Out) :
    IsProbDist A.bornLaw where
  nonneg o := sum_nonneg fun r _ => by
    split_ifs
    · exact CSSInput.recDistI_nonneg (CSSInput.rebase A.C (A.bas r)) A.hρ.psd 0 r
    · exact le_rfl
  sum_eq_one := by
    unfold UCirc.bornLaw
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    have h := CSSInput.sum_adaptive_recDistI A.causal A.ρ 0
    rw [A.hρ.trace_eq, Complex.one_re] at h
    exact h

/-- **The bound of the universal line tower vanishes with the level**: for every amplitude
`q ≤ 10⁻⁶⁰`, every number `T` of locations and every `ε > 0`, the bound
`((1 + q_m) ^ T - 1) ^ 2` of the level `m` is at most `ε` from some level on. -/
theorem exists_level_cohRate_le (T : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ}
    (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ((1 + BS5Line.cohRate q m) ^ T - 1) ^ 2 ≤ ε := by
  have h0 : Filter.Tendsto (fun m : ℕ => q / 2 ^ m) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul q
  have hlim : Filter.Tendsto (fun m : ℕ => (1 + q / 2 ^ m) ^ T) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0 |>.pow T
  have hs := Real.sqrt_pos.mpr hε
  obtain ⟨m₀, hm₀⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 + Real.sqrt ε) (by linarith))
  refine ⟨m₀, fun m hm => ?_⟩
  have hc := BS5Line.cohRate_nonneg hq m
  have h1 : (1 + BS5Line.cohRate q m) ^ T ≤ (1 + q / 2 ^ m) ^ T :=
    pow_le_pow_left₀ (by linarith) (by linarith [BS5Line.cohRate_le hq hq' m]) _
  have h2 : 1 ≤ (1 + BS5Line.cohRate q m) ^ T := one_le_pow₀ (by linarith)
  calc ((1 + BS5Line.cohRate q m) ^ T - 1) ^ 2 ≤ Real.sqrt ε ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith [hm₀ m hm]) 2
    _ = ε := Real.sq_sqrt hε.le

variable [Fintype Out] [DecidableEq Out] {K : Type} [Fintype K] {N₀ : ℕ}

/-- **Universal circuits on a single line under independent noise in Kraus form, the bound at
one level** (Gottesman, Section 15.2.2 with eq. (15.33) and Theorem 15.5): at the level `m` of
the universal `[[25, 1, 5]]` line tower on the encoded pure input, every independent noise in
Kraus form with feed-forward of amplitude `q ≤ 10⁻⁶⁰` gives an outcome that the ideal circuit
never produces with probability at most `((1 + q_m) ^ T - 1) ^ 2`. -/
theorem wrongProb_uk_le (A : UCirc Out) (e₀ : A.C.Q ≃ Fin N₀) (h0 : LineNN e₀ A.C.prog)
    {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) (m : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hq' : q ≤ 1 / 10 ^ 60) (N : UKNoise (ultower A e₀ m).lv K q) :
    ∑ o with A.bornLaw o = 0, N.law (encU A e₀ m ψ) o ≤
      ((1 + BS5Line.cohRate q m) ^ Fintype.card A.C.L - 1) ^ 2 := by
  classical
  have hg := ugood_ultower e₀ m
  have h := wrongProbU_le (H := Bath K) A e₀ h0 hψ m hq hq' (N.toUNoiseOfUGood hq hg)
    (bathVac K)
  rw [norm_bathVac, mul_one] at h
  rw [← N.outDistQ_toUNoiseOfUGood hq hg _ (norm_bathVac K), sum_outDistQ_filter]
  exact h

/-- **The outcome law of independent noise in Kraus form on the encoded pure input is a
probability distribution.** -/
theorem isProbDist_law_uk (A : UCirc Out) (e₀ : A.C.Q ≃ Fin N₀) {ψ : (A.C.Q → F2) → ℂ}
    (hψ : A.ρ = vecMulVec ψ (star ψ)) (m : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (N : UKNoise (ultower A e₀ m).lv K q) : IsProbDist (N.law (encU A e₀ m ψ)) := by
  classical
  have hg := ugood_ultower e₀ m
  rw [← N.outDistQ_toUNoiseOfUGood hq hg _ (norm_bathVac K)]
  refine isProbDist_outDistQ _ ?_
  rw [UNoise.norm_evolution (N.toUNoiseOfUGood hq hg) hg
    (fun κ => (N.N κ).toQNoise_isIsometric hq) (QRead.vec_zero_clearOff _ _)]
  have h := QRead.norm_vec_zero (L := (ultower A e₀ m).lv.B.L) (encU A e₀ m ψ) (bathVac K)
  rw [sum_norm_encU, UCirc.sum_norm_of_pure hψ, norm_bathVac, one_pow, one_mul] at h
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (h.trans (one_pow 2).symm)

/-- **Universal circuits on a single line under independent noise in Kraus form** (Gottesman,
Section 15.2.2 with eq. (15.33)): for every amplitude `q ≤ 10⁻⁶⁰` and every `ε > 0`, from some
level on, the universal `[[25, 1, 5]]` line tower on the encoded pure input, with every
independent noise in Kraus form with feed-forward of amplitude `q`, gives an outcome that the
ideal circuit never produces with probability at most `ε`. -/
theorem exists_level_wrongProb_uk (A : UCirc Out) (e₀ : A.C.Q ≃ Fin N₀)
    (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ))
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UKNoise (ultower A e₀ m).lv K q,
      ∑ o with A.bornLaw o = 0, N.law (encU A e₀ m ψ) o ≤ ε := by
  obtain ⟨m₀, hm₀⟩ := exists_level_cohRate_le (Fintype.card A.C.L) hq hq' hε
  exact ⟨m₀, fun m hm N => (wrongProb_uk_le A e₀ h0 hψ m hq hq' N).trans (hm₀ m hm)⟩

/-- **The same as a statistical distance, for a deterministic outcome.** -/
theorem exists_level_statDist_uk_det (A : UCirc Out) (e₀ : A.C.Q ≃ Fin N₀)
    (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ))
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {o : Out}
    (hdet : ∀ o', o' ≠ o → A.bornLaw o' = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UKNoise (ultower A e₀ m).lv K q,
      statDist (N.law (encU A e₀ m ψ)) A.bornLaw ≤ ε := by
  obtain ⟨m₀, hm₀⟩ := exists_level_cohRate_le (Fintype.card A.C.L) hq hq' hε
  refine ⟨m₀, fun m hm N => ?_⟩
  rw [statDist_eq_sum_of_det (isProbDist_law_uk A e₀ hψ m hq N) A.isProbDist_bornLaw hdet]
  exact (wrongProb_uk_le A e₀ h0 hψ m hq hq' N).trans (hm₀ m hm)

end KrausThreshold

/-! ### Diamond norm -/

/-- **Independent noise close to ideal in diamond norm on a level of the universal tower, with
feed-forward** (eq. (15.31)): for every logical record `κ` a noise on the CSS branch of `κ`
whose locations are channels within `ε` of the ideal ones in diamond norm (`QCoh.DiamNoise`),
**causal**: the Kraus operators of the location `l` on the register depend only on the outcomes
decided before `l`. -/
structure UDiamNoise (lv : ULevel A) (ε : ℝ) where
  /-- The noise of the level on every logical record. -/
  N : (κ : A.C.L → Bool) → DiamNoise (lv.sliceS κ) ε
  /-- The noise at a location depends only on the outcomes decided before it. -/
  causal : ∀ κ κ' l, (∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) → (N κ).M l = (N κ').M l

namespace UDiamNoise

variable {lv : ULevel A} {ε : ℝ}

/-- **The outcome distribution of a level whose locations are channels chosen with
feed-forward, on the input `φ`** (the Born rule): the total weight of the runs with the
register `s` read out as `o`, with the Kraus operators of the channels of the branch that the
controller decodes from `s`. -/
noncomputable def law [DecidableEq Out] (N : UDiamNoise lv ε) (φ : (lv.B.Q → F2) → ℂ)
    (o : Out) : ℝ :=
  ∑ s : lv.B.L → Bool with A.C.readout (lv.dec (regRec lv.B.prog s)) = o,
    ∑ ι : (l : lv.B.L) → ((N.N (lv.dec (regRec lv.B.prog s))).T l).Index, ∑ y,
      Complex.normSq (((N.N (lv.dec (regRec lv.B.prog s))).kraus ι s *ᵥ φ) y)

-- SKEL unit=g15.lu5_chan size=M route=causal for M; amp of slices agree: opOf of slices, ctl_congr
theorem toKNoise_causal (N : UDiamNoise lv ε) (hε : 0 ≤ ε) (κ κ' : A.C.L → Bool) (l : lv.B.L)
    (h : ∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) :
    ((N.N κ).toKNoise hε).M l = ((N.N κ').toKNoise hε).M l ∧
      ((N.N κ).toKNoise hε).c l = ((N.N κ').toKNoise hε).c l := by
  sorry

/-- **Causality passes to the Kraus form on a level with causal bases**: the Kraus operators
and the amplitudes of the purification of the ideal instrument at `l` depend only on the
outcomes decided before `l`. -/
theorem toKNoise_causal_of_uGood (N : UDiamNoise lv ε) (hε : 0 ≤ ε) (hg : UGood A lv)
    (κ κ' : A.C.L → Bool) (l : lv.B.L) (h : ∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) :
    ((N.N κ).toKNoise hε).M l = ((N.N κ').toKNoise hε).M l ∧
      ((N.N κ).toKNoise hε).c l = ((N.N κ').toKNoise hε).c l := by
  refine ⟨N.causal κ κ' l h, ?_⟩
  have hI : idealLoc (lv.sliceS κ) l = idealLoc (lv.sliceS κ') l := by
    unfold idealLoc
    rw [idealK_sliceS lv (hg.bas κ κ' l h)]
    rfl
  change DiamNoise.amp (lv.sliceS κ) l = DiamNoise.amp (lv.sliceS κ') l
  unfold DiamNoise.amp
  rw [hI]
  rfl

/-- **The Kraus form of noise close to ideal in diamond norm with feed-forward on a level with
causal bases**, of amplitude `2 √ε`, with the noise of `BS5Tower.UDiamNoise.toUKNoise`. -/
noncomputable def toUKNoiseOfUGood (N : UDiamNoise lv ε) (hε : 0 ≤ ε) (hg : UGood A lv) :
    UKNoise lv (DLabel lv.B.Q) (2 * Real.sqrt ε) where
  N κ := (N.N κ).toKNoise hε
  causal κ κ' l := N.toKNoise_causal_of_uGood hε hg κ κ' l

/-- **The Kraus form has the outcome distribution of the channels**, on a level with causal
bases. -/
theorem law_toUKNoiseOfUGood [DecidableEq Out] (N : UDiamNoise lv ε) (hε : 0 ≤ ε)
    (hg : UGood A lv) (φ : (lv.B.Q → F2) → ℂ) : (N.toUKNoiseOfUGood hε hg).law φ = N.law φ := by
  funext o
  exact sum_congr rfl fun s _ => (N.N _).sum_kraus_toKNoise hε φ s

/-- **The Kraus form of noise close to ideal in diamond norm with feed-forward**, of amplitude
`2 √ε`. -/
noncomputable def toUKNoise (N : UDiamNoise lv ε) (hε : 0 ≤ ε) :
    UKNoise lv (DLabel lv.B.Q) (2 * Real.sqrt ε) where
  N κ := (N.N κ).toKNoise hε
  causal := N.toKNoise_causal hε

/-- **The Kraus form has the outcome distribution of the channels.** -/
theorem law_toUKNoise [DecidableEq Out] (N : UDiamNoise lv ε) (hε : 0 ≤ ε)
    (φ : (lv.B.Q → F2) → ℂ) : (N.toUKNoise hε).law φ = N.law φ := by
  funext o
  exact sum_congr rfl fun s _ => (N.N _).sum_kraus_toKNoise hε φ s

end UDiamNoise

section DiamondThreshold

variable [Fintype Out] [DecidableEq Out] {N₀ : ℕ}

/-- **Universal circuits on a single line under independent noise close to ideal in diamond
norm** (Gottesman, Section 15.2.2 with Section 15.8.2, eq. (15.31)). For every
`ε₀ ≤ 10⁻¹²⁰ / 4` and every `ε > 0`, from some level on, the universal `[[25, 1, 5]]` line
tower on the encoded pure input (CSS gadgets on neighbours of the line, bases chosen by a
classical controller), with every noise whose locations are channels within `ε₀` of the ideal
ones in diamond norm, gives an outcome that the ideal circuit never produces with probability
at most `ε`. -/
theorem exists_level_wrongProb_udiam (A : UCirc Out) (e₀ : A.C.Q ≃ Fin N₀)
    (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ))
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hε₀' : ε₀ ≤ 1 / (4 * 10 ^ 120)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UDiamNoise (ultower A e₀ m).lv ε₀,
      ∑ o with A.bornLaw o = 0, N.law (encU A e₀ m ψ) o ≤ ε := by
  have hq := BS5Line.two_mul_sqrt_le hε₀'
  obtain ⟨m₀, hm₀⟩ := exists_level_cohRate_le (Fintype.card A.C.L) (by positivity) hq hε
  refine ⟨m₀, fun m hm N => ?_⟩
  rw [← N.law_toUKNoiseOfUGood hε₀ (ugood_ultower e₀ m)]
  exact (wrongProb_uk_le A e₀ h0 hψ m (by positivity) hq _).trans (hm₀ m hm)

/-- **The same as a statistical distance, for a deterministic outcome.** -/
theorem exists_level_statDist_udiam_det (A : UCirc Out) (e₀ : A.C.Q ≃ Fin N₀)
    (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ))
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hε₀' : ε₀ ≤ 1 / (4 * 10 ^ 120)) {o : Out}
    (hdet : ∀ o', o' ≠ o → A.bornLaw o' = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UDiamNoise (ultower A e₀ m).lv ε₀,
      statDist (N.law (encU A e₀ m ψ)) A.bornLaw ≤ ε := by
  have hq := BS5Line.two_mul_sqrt_le hε₀'
  obtain ⟨m₀, hm₀⟩ := exists_level_cohRate_le (Fintype.card A.C.L) (by positivity) hq hε
  refine ⟨m₀, fun m hm N => ?_⟩
  rw [← N.law_toUKNoiseOfUGood hε₀ (ugood_ultower e₀ m),
    statDist_eq_sum_of_det (isProbDist_law_uk A e₀ hψ m (by positivity) _)
      A.isProbDist_bornLaw hdet]
  exact (wrongProb_uk_le A e₀ h0 hψ m (by positivity) hq _).trans (hm₀ m hm)

/-- **Fault tolerance on a single line for every universal circuit, noise close to ideal in
diamond norm** (Gottesman, Section 15.2.2 with eq. (15.31)): lay the universal circuit `A` on
the pure input `ψ` out on a line (any enumeration `e` of its qubits, `CNOT`s routed by SWAP
gates) and build the universal line tower on it. For every `ε₀ ≤ 10⁻¹²⁰ / 4` and every `ε > 0`,
all high enough levels, with every noise whose locations are channels within `ε₀` of the ideal
ones in diamond norm, give an outcome that `A` never produces with probability at most `ε`. -/
theorem exists_level_wrongProb_udiam_loc {N₁ : ℕ} (A : UCirc Out) (e : A.C.Q ≃ Fin N₁)
    {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hε₀' : ε₀ ≤ 1 / (4 * 10 ^ 120)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UDiamNoise (ultower (A.loc e) e m).lv ε₀,
      ∑ o with A.bornLaw o = 0, N.law (encU (A.loc e) e m ψ) o ≤ ε := by
  have h := exists_level_wrongProb_udiam (A.loc e) e (isNN_lineConv A.C e) (ψ := ψ) hψ hε₀ hε₀'
    hε
  rwa [UCirc.loc_bornLaw] at h

end DiamondThreshold

end BS5Tower
