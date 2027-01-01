/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Line.UnivThreshold
import FTQCLean.FT.NearestNeighbor.Line.DiamondLine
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
  feed-forward, a class of coherent noise with feed-forward (`BS5Tower.UNoise`), and its outcome
  distribution; `BS5Tower.UKNoise.ofKraus`: the noise with given Kraus operators.
* `BS5Tower.UDiamNoise`, `BS5Tower.UDiamNoise.law`, `BS5Tower.UDiamNoise.ofChannels`: the same with
  every location a channel within `ε` of the ideal one in diamond norm.

## Main statements

* `BS5Tower.UKNoise.law_eq`, `BS5Tower.UDiamNoise.law_eq`: the outcome distribution is the Born
  rule on the adaptive runs.
* `BS5Tower.wrongProb_uk_le`: the bound at one level for Kraus amplitudes `q ≤ 10⁻⁶⁰`.
* `BS5Tower.exists_level_wrongProb_uk`, `BS5Tower.exists_level_statDist_uk_det`: the threshold
  for Kraus amplitudes `q ≤ 10⁻⁶⁰`.
* `BS5Tower.exists_level_wrongProb_udiam`, `BS5Tower.exists_level_statDist_udiam_det`,
  `BS5Tower.exists_level_wrongProb_udiam_loc`: the threshold for diamond distances
  `ε₀ ≤ 10⁻¹²⁰ / 4`, and every universal circuit laid out on the line.

## Restrictions

As in `FTQCLean.FT.NearestNeighbor.Line.UnivThreshold`: the non-Clifford resources are a noiseless
pure input encoded once more per level; the general statement is on impossible outcomes, the
statistical distance for deterministic outcomes.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 15.8.2 (eqs. (15.31)-(15.38)), Theorem 15.5, Section 13.2.
-/

open Finset Matrix QCoh CoherentTower BS5Line CSSLine DiamondKraus
open scoped ComplexOrder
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

/-- **Independent noise in Kraus form on a level of the universal tower, with feed-forward**, as a
class of coherent noise with feed-forward (`BS5Tower.UNoise`): for every logical record `κ` the
noise of the CSS branch of `κ` is independent noise in Kraus form (`QCoh.QNoise.IsKraus`,
eq. (15.33)), **causal**: the location `l` depends only on the outcomes decided before `l`. The
physical location `l` is that of the branch decoded from the register. The noise with given
Kraus operators is `BS5Tower.UKNoise.ofKraus`. -/
abbrev UKNoise (lv : ULevel A) (K : Type) [Fintype K] (q : ℝ) : Type :=
  {N : UNoise lv (Bath K) q // ∀ κ, (N.N κ).IsKraus}

namespace UKNoise

variable {lv : ULevel A} {K : Type} [Fintype K] {q : ℝ}

/-- **The outcome distribution of a level with independent noise and feed-forward, on the
input `φ`**: the readout of the logical record that the controller decodes from the register, the
bath started in its vacuum and traced out at the end. It is the Born rule on the adaptive runs
(`BS5Tower.UKNoise.law_eq`). -/
noncomputable def law [DecidableEq Out] (N : UKNoise lv K q) (φ : (lv.B.Q → F2) → ℂ) : Out → ℝ :=
  outDistQ lv.readU (N.val.evolution (vec 0 φ (bathVac K)))

/-- **Independent noise in Kraus form with feed-forward from the Kraus operators of the
locations**, on a level with causal bases: the Kraus operators `M κ l` and the amplitudes `c κ l`
of the location `l` on the logical record `κ` depend only on the outcomes decided before `l`.
Causal bases are needed: without them the ideal operation at a location may depend on outcomes
decided after it. -/
noncomputable def ofKraus (hg : UGood A lv) (hq : 0 ≤ q)
    (M : (A.C.L → Bool) → lv.B.L → K → Bool → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ)
    (c : (A.C.L → Bool) → lv.B.L → K → Bool → ℂ)
    (hloc : ∀ κ, ∀ x ∈ (lv.sliceS κ).prog, ∀ k b, IsLocalMat (opSupp x.2) (M κ x.1 k b))
    (hsum : ∀ κ l, ∑ k, ∑ b, (M κ l k b)ᴴ * M κ l k b = 1)
    (hclose : ∀ κ, ∀ x ∈ (lv.sliceS κ).prog,
      (((q ^ 2 : ℝ) : ℂ) • (1 : Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ) -
        ∑ k, ∑ b, (M κ x.1 k b - c κ x.1 k b • idealK (lv.sliceS κ) x b)ᴴ *
          (M κ x.1 k b - c κ x.1 k b • idealK (lv.sliceS κ) x b)).PosSemidef)
    (hc : ∀ κ κ' l, (∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) →
      M κ l = M κ' l ∧ c κ l = c κ' l) : UKNoise lv K q :=
  ⟨{ N κ := .ofInstruments hq (M κ) (c κ) (hloc κ) (hsum κ) (hclose κ)
     causal κ κ' l h := by
      classical
      obtain ⟨hM, hc'⟩ := hc κ κ' l h
      refine ⟨?_, ?_⟩
      · rw [QNoise.ofInstruments_V, QNoise.ofInstruments_V, hM]
      · rw [QNoise.ofInstruments_G, QNoise.ofInstruments_G, hc',
          idealK_sliceS lv (hg.bas κ κ' l h)] },
    fun κ => ⟨hq, M κ, c κ, hloc κ, hsum κ, hclose κ, rfl⟩⟩

/-- **The outcome distribution of independent noise with feed-forward is the Born rule on the
adaptive runs**: the total weight `‖K_{k, s} φ‖²` of the runs with the Kraus labels `k` and the
register `s` read out as `o`, where `K_{k, s}` is the product of the Kraus operators of the branch
that the controller decodes from `s`. By causality every location of this product is the one the
controller has chosen from the outcomes before it. -/
theorem law_eq [DecidableEq Out] (N : UKNoise lv K q) (hg : UGood A lv)
    (φ : (lv.B.Q → F2) → ℂ)
    {M : (A.C.L → Bool) → lv.B.L → K → Bool → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ}
    (hM : ∀ κ, ∃ (c : lv.B.L → K → Bool → ℂ) (hq : _) (hloc : _) (hsum : _) (hclose : _),
      N.val.N κ = QNoise.ofInstruments (D := lv.sliceS κ) hq (M κ) c hloc hsum hclose) (o : Out) :
    N.law φ o = ∑ s : lv.B.L → Bool with A.C.readout (lv.dec (regRec lv.B.prog s)) = o,
      ∑ k : lv.B.L → K, ∑ y, Complex.normSq
        (((lv.B.prog.map fun x => M (lv.dec (regRec lv.B.prog s)) x.1 (k x.1) (s x.1)).reverse.prod
          *ᵥ φ) y) := by
  have e : ∀ p : Cfg lv.B.L lv.B.Q,
      ‖N.val.evolution (vec 0 φ (bathVac K)) p‖ ^ 2 = ∑ k : lv.B.L → K, Complex.normSq
        (((lv.B.prog.map fun x => M (lv.dec (regRec lv.B.prog p.1)) x.1 (k x.1)
          (p.1 x.1)).reverse.prod *ᵥ φ) p.2) := by
    intro p
    obtain ⟨c, hq, hloc, hsum, hclose, h⟩ := hM (lv.dec (regRec lv.B.prog p.1))
    rw [UNoise.evolution_apply _ hg, h]
    exact QNoise.norm_sq_ofInstruments_evolution_apply
      (D := lv.sliceS (lv.dec (regRec lv.B.prog p.1))) φ p
  rw [law, outDistQ]
  simp only [e]
  rw [sum_filter, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : A.C.readout (lv.dec (regRec lv.B.prog s)) = o
  · simp only [ULevel.readU, h, ite_true]
    rw [sum_comm]
  · simp only [ULevel.readU, h, ite_false, sum_const_zero]

/-- **Independent noise with feed-forward preserves the norm** of every input with a clear
register. -/
theorem norm_evolution (N : UKNoise lv K q) (hg : UGood A lv)
    {v : StateSp (Cfg lv.B.L lv.B.Q) (Bath K)} (hv : ClearOff (fun _ => False) v) :
    ‖N.val.evolution v‖ = ‖v‖ :=
  N.val.norm_evolution hg (fun κ => (N.property κ).isIsometric) hv

end UKNoise

section KrausThreshold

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
  have hpt : b = pointDistOn o := by
    funext o'
    unfold pointDistOn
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
  have h := wrongProbU_le (H := Bath K) A e₀ h0 hψ m hq hq' N.val (bathVac K)
  rw [norm_bathVac, mul_one] at h
  unfold UKNoise.law
  rw [sum_outDistQ_filter]
  exact h

/-- **The outcome law of independent noise in Kraus form on the encoded pure input is a
probability distribution.** -/
theorem isProbDist_law_uk (A : UCirc Out) (e₀ : A.C.Q ≃ Fin N₀) {ψ : (A.C.Q → F2) → ℂ}
    (hψ : A.ρ = vecMulVec ψ (star ψ)) (m : ℕ) {q : ℝ}
    (N : UKNoise (ultower A e₀ m).lv K q) : IsProbDist (N.law (encU A e₀ m ψ)) := by
  refine isProbDist_outDistQ _ ?_
  rw [N.norm_evolution (ugood_ultower e₀ m) (QRead.vec_zero_clearOff _ _)]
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
  rw [statDist_eq_sum_of_det (isProbDist_law_uk A e₀ hψ m N) A.isProbDist_bornLaw hdet]
  exact (wrongProb_uk_le A e₀ h0 hψ m hq hq' N).trans (hm₀ m hm)

end KrausThreshold

/-! ### Diamond norm -/

/-- **Independent noise close to ideal in diamond norm on a level of the universal tower, with
feed-forward** (eq. (15.31)), as a class of coherent noise with feed-forward
(`BS5Tower.UNoise`): for every logical record `κ` the noise of the CSS branch of `κ` comes from
channels of the locations within `ε` of the ideal ones in diamond norm (`QCoh.QNoise.IsChannels`),
**causal**: the location `l` depends only on the outcomes decided before `l`. The noise of given
channels is `BS5Tower.UDiamNoise.ofChannels`. -/
abbrev UDiamNoise (lv : ULevel A) (ε : ℝ) : Type :=
  {N : UNoise lv (Bath (DLabel lv.B.Q)) (2 * Real.sqrt ε) // ∀ κ, (N.N κ).IsChannels ε}

namespace UDiamNoise

variable {lv : ULevel A} {ε : ℝ}

/-- Noise close to ideal in diamond norm is independent noise in Kraus form, of amplitude
`2 √ε`. -/
def toUKNoise (N : UDiamNoise lv ε) : UKNoise lv (DLabel lv.B.Q) (2 * Real.sqrt ε) :=
  ⟨N.val, fun κ => (N.property κ).isKraus⟩

/-- **The outcome distribution of a level whose locations are channels chosen with
feed-forward, on the input `φ`.** It is the Born rule on the adaptive runs
(`BS5Tower.UDiamNoise.law_eq`). -/
noncomputable def law [DecidableEq Out] (N : UDiamNoise lv ε) (φ : (lv.B.Q → F2) → ℂ) :
    Out → ℝ :=
  N.toUKNoise.law φ

/-- **The noise of given channels with feed-forward** on a level with causal bases: the channels
`T κ l` of the locations on the logical record `κ` are within `ε` of the ideal ones, and the Kraus
form of the location `l` depends only on the outcomes decided before `l`. -/
noncomputable def ofChannels (hg : UGood A lv) (hε : 0 ≤ ε)
    (T : (κ : A.C.L → Bool) → LocChannels (lv.sliceS κ)) (hT : ∀ κ l, (T κ l).IsTP)
    (hclose : ∀ κ l, IndependentNoise.diamondNorm
      ((T κ l).map - (instrFamily (idealLoc (lv.sliceS κ) l)).map) ≤ ε)
    (hc : ∀ κ κ' l, (∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) → (T κ).M l = (T κ').M l) :
    UDiamNoise lv ε :=
  ⟨{ N κ := .ofChannels hε (T κ) (hT κ) (hclose κ)
     causal := (UKNoise.ofKraus (K := DLabel lv.B.Q) hg (by positivity) (fun κ => (T κ).M)
      (fun κ => LocChannels.amp (lv.sliceS κ)) (fun κ => (T κ).isLocal_M)
      (fun κ => (T κ).sum_conj_M (hT κ)) (fun κ => (T κ).close_M hε (hclose κ))
      fun κ κ' l h => ⟨hc κ κ' l h, by
        have hI : idealLoc (lv.sliceS κ) l = idealLoc (lv.sliceS κ') l := by
          unfold idealLoc
          rw [idealK_sliceS lv (hg.bas κ κ' l h)]
          rfl
        unfold LocChannels.amp
        rw [hI]
        rfl⟩).val.causal },
    fun κ => ⟨hε, T κ, hT κ, hclose κ, rfl⟩⟩

/-- **The outcome distribution of channels chosen with feed-forward is the Born rule on the adaptive
runs**: the total weight of the runs with the register `s` read out as `o`, with the Kraus
operators of the channels of the branch that the controller decodes from `s`. -/
theorem law_eq [DecidableEq Out] (N : UDiamNoise lv ε) (hg : UGood A lv)
    (φ : (lv.B.Q → F2) → ℂ) {T : (κ : A.C.L → Bool) → LocChannels (lv.sliceS κ)}
    (hT : ∀ κ, ∃ (hε : _) (h1 : _) (h2 : _), N.val.N κ = .ofChannels hε (T κ) h1 h2) (o : Out) :
    N.law φ o = ∑ s : lv.B.L → Bool with A.C.readout (lv.dec (regRec lv.B.prog s)) = o,
      ∑ ι : (l : lv.B.L) → (T (lv.dec (regRec lv.B.prog s)) l).Index, ∑ y,
        Complex.normSq (((T (lv.dec (regRec lv.B.prog s))).kraus ι s *ᵥ φ) y) := by
  rw [law, UKNoise.law_eq N.toUKNoise hg φ (M := fun κ => (T κ).M) fun κ => ?_]
  · exact sum_congr rfl fun s _ => (T _).sum_kraus_M φ s
  · obtain ⟨hε, h1, h2, h⟩ := hT κ
    exact ⟨_, _, _, _, _, h⟩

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
    {ε₀ : ℝ} (hε₀ : ε₀ ≤ 1 / (4 * 10 ^ 120)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UDiamNoise (ultower A e₀ m).lv ε₀,
      ∑ o with A.bornLaw o = 0, N.law (encU A e₀ m ψ) o ≤ ε := by
  have hq := BS5Line.two_mul_sqrt_le hε₀
  obtain ⟨m₀, hm₀⟩ := exists_level_cohRate_le (Fintype.card A.C.L) (by positivity) hq hε
  exact ⟨m₀, fun m hm N =>
    (wrongProb_uk_le A e₀ h0 hψ m (by positivity) hq N.toUKNoise).trans (hm₀ m hm)⟩

/-- **The same as a statistical distance, for a deterministic outcome.** -/
theorem exists_level_statDist_udiam_det (A : UCirc Out) (e₀ : A.C.Q ≃ Fin N₀)
    (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ))
    {ε₀ : ℝ} (hε₀ : ε₀ ≤ 1 / (4 * 10 ^ 120)) {o : Out}
    (hdet : ∀ o', o' ≠ o → A.bornLaw o' = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UDiamNoise (ultower A e₀ m).lv ε₀,
      statDist (N.law (encU A e₀ m ψ)) A.bornLaw ≤ ε := by
  have hq := BS5Line.two_mul_sqrt_le hε₀
  obtain ⟨m₀, hm₀⟩ := exists_level_cohRate_le (Fintype.card A.C.L) (by positivity) hq hε
  refine ⟨m₀, fun m hm N => ?_⟩
  rw [UDiamNoise.law, statDist_eq_sum_of_det (isProbDist_law_uk A e₀ hψ m N.toUKNoise)
    A.isProbDist_bornLaw hdet]
  exact (wrongProb_uk_le A e₀ h0 hψ m (by positivity) hq N.toUKNoise).trans (hm₀ m hm)

/-- **Fault tolerance on a single line for every universal circuit, noise close to ideal in
diamond norm** (Gottesman, Section 15.2.2 with eq. (15.31)): lay the universal circuit `A` on
the pure input `ψ` out on a line (any enumeration `e` of its qubits, `CNOT`s routed by SWAP
gates) and build the universal line tower on it. For every `ε₀ ≤ 10⁻¹²⁰ / 4` and every `ε > 0`,
all high enough levels, with every noise whose locations are channels within `ε₀` of the ideal
ones in diamond norm, give an outcome that `A` never produces with probability at most `ε`. -/
theorem exists_level_wrongProb_udiam_loc {N₁ : ℕ} (A : UCirc Out) (e : A.C.Q ≃ Fin N₁)
    {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) {ε₀ : ℝ}
    (hε₀ : ε₀ ≤ 1 / (4 * 10 ^ 120)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UDiamNoise (ultower (A.loc e) e m).lv ε₀,
      ∑ o with A.bornLaw o = 0, N.law (encU (A.loc e) e m ψ) o ≤ ε := by
  have h := exists_level_wrongProb_udiam (A.loc e) e (isNN_lineConv A.C e) (ψ := ψ) hψ hε₀ hε
  rwa [UCirc.loc_bornLaw] at h

end DiamondThreshold

end BS5Tower
