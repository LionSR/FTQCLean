/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RwThreshold
import FTQCLean.FT.Hamiltonian.Univ157Family
import FTQCLean.FT.Universal.GateSet

/-!
# The threshold theorem for families of fault-path operators of universal circuits

Theorem 15.5 (p. 309) in the form given by Lemma 15.7 (p. 312): the hypothesis is a locally
bounded family of fault-path operators (eqs. (15.59)-(15.61)), not a Hamiltonian. This file treats
universal circuits: words of Clifford gates and `T`, `T†` on the register `|0…0⟩`, and circuits
over an arbitrary finite set of unitary gates. The non-Clifford gates consume magic states, which
are injected at every level of the tower and distilled by factories inside the circuit, with
Clifford corrections that depend on the record. The simulation is `QHam.wlev`, the level `n` of
the tower of the word with `r` rounds of distillation; its schedule is constructed and its waiting
steps are locations. The families are those of `QHam.IsFFFaultFamily`.

`FTQCLean.FT.Hamiltonian.Levels157Threshold` is the same for Clifford circuits.

## Main statements

* `QHam.exists_ffFam_bad_le`: the operators with feed-forward on the fault paths that are not good
  have a small sum.
* `QHam.exists_qlawW_factor`: on good fault paths the law of every record factors through the ideal
  law of the consumer of the magic states.
* `QHam.exists_statDist_distillW_of_isFFFaultFamily`: the outcome distribution at every number of
  rounds and every level.
* `QHam.exists_level_statDist_word_of_isFFFaultFamily`: **the threshold theorem for words of
  Clifford and `T` gates.**
* `QHam.exists_level_statDist_gateSet_of_isFFFaultFamily`: **the threshold theorem for circuits over
  a finite gate set.**

Restricted relative to the book: the gadgets of the Steane code; the raw magic states are perfect
`|T⟩` on the input qubits of the encoders at the physical level, whose first locations are
locations of the circuit; the controller is noiseless and instantaneous; the threshold is not given
in closed form.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3: Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7 (p. 312), eqs. (15.91)-(15.104);
Sections 13.2, 13.4 and 13.5 for magic states; Section 15.1.1 for the compilation.
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded HilbertMB.MemTower

universe u

/-! ### The bad fault paths -/

/-- **The bad fault paths have a small sum** (Lemma 15.6 with the distillation bound). There are
constants `a, b ≥ 1` with the following property. Take a locally bounded family of fault-path
operators with the rate `p` of the level `n` of the scheduled tower of the composite circuit, with
`p ≤ 1`, `a p ≤ 1` and `N₀ (a p) ^ (2 ^ n) ≤ 1`. For every controller that reads the record through
a causal map, the sum of the operators with feed-forward over the fault paths that are not good has
norm at most `(1 + c) ^ N (1 + malCost r ω) ^ K - 1`, `c = N₀ (a p) ^ (2 ^ n)`,
`ω = b (2 p + c)`. -/
theorem exists_ffFam_bad_le : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {H₀ : Type u} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] {H : Type u}
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Rm : Type} [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ)
      {φ : ((lvn A M (Fac.depth r) n).B.Q → F2) → ℂ}
      {W : ((compW A M (Fac.depth r)).C.L → Bool) → Finset (lvn A M (Fac.depth r) n).B.L →
        H₀ →L[ℂ] StateSp (Cfg (lvn A M (Fac.depth r) n).B.L (lvn A M (Fac.depth r) n).B.Q) H}
      {p : ℝ}, IsFFFaultFamily (lvn A M (Fac.depth r) n) φ W (fun _ => p) → 0 ≤ p → p ≤ 1 →
      a * p ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) * (a * p) ^ 2 ^ n ≤ 1 →
      ∀ g, IsCausalMap (compW A M (Fac.depth r)) g →
        ‖∑ Ω with ¬ goodW A M (Fac.depth r) n Ω, ffFam (lvn A M (Fac.depth r) n) g W Ω‖ ≤
          (1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * p) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (2 * p +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * p) ^ 2 ^ n))) ^ Fintype.card Rm - 1 := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_rates_jpushW.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out H₀ _ _ H _ _ Rm _ _ A M r n φ W p hW hp hp1 ha2 hN g hc
  set N₀ : ℝ := (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ)
  have hW' : IsLocallyBounded (ffFam (lvn A M (Fac.depth r) n) g W)
      (rate2 (jlevelW (compMagic A M (Fac.depth r)) n) p p) := by
    refine isLocallyBounded_of_le (hW.bound g hc) (fun l => hp) fun l => ?_
    unfold rate2
    split_ifs <;> exact le_rfl
  have hP := hab (compMagic A M (Fac.depth r)) n _ hp hp hp1 ha2 hN hW'
  have hc0 : 0 ≤ N₀ * (a * p) ^ 2 ^ n := by positivity
  have hω : 0 ≤ b * (p + p + N₀ * (a * p) ^ 2 ^ n) := by positivity
  have hB := norm_sum_malSet_le A M r hc0 hω hP
  have e : p + p + N₀ * (a * p) ^ 2 ^ n = 2 * p + N₀ * (a * p) ^ 2 ^ n := by ring
  rw [e] at hB
  refine (congrArg norm ?_).trans_le hB
  let dec : DecidablePred fun Φ : Finset (compW A M (Fac.depth r)).C.L =>
      ∃ S ∈ malSet A M (Fac.depth r), S ⊆ Φ := fun Φ => inferInstance
  refine Eq.trans ?_ (@sum_jpushW _ _ _ _ _ _ _ (compMagic A M (Fac.depth r)) n
    (ffFam (lvn A M (Fac.depth r) n) g W)
    (fun Φ : Finset (compW A M (Fac.depth r)).C.L => ∃ S ∈ malSet A M (Fac.depth r), S ⊆ Φ)
    dec).symm
  exact sum_congr (@filter_congr _ (fun Ω => ¬ goodW A M (Fac.depth r) n Ω)
    (fun Φ => ∃ S ∈ malSet A M (Fac.depth r), S ⊆ jbadToW (compMagic A M (Fac.depth r)) n Φ) _
    (fun Φ => dec (jbadToW (compMagic A M (Fac.depth r)) n Φ)) _ fun Ω _ => not_not)
    fun _ _ => rfl

/-! ### The good fault paths -/

section Factor

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac) {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The Gram form of two good fault runs of a record** (Lemma 15.7 for the factories): from
perfect `|T⟩` states, on the logical records with the factory part of `κ'`, it is the consumer's
law under the flags of `κ'` times a constant. -/
theorem gram_good_runF (hF : F.OutputPair) (n : ℕ) (κ' : (compW A M F).C.L → Bool)
    {Ω Ω' : Finset (lvn A M F n).B.L} (hΩ : goodW A M F n Ω) (hΩ' : goodW A M F n Ω')
    {N N' : (lvn A M F n).B.L → Bool →
      Matrix ((lvn A M F n).B.Q → F2) ((lvn A M F n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Ω) (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Ω') :
    ∃ c : ℂ, ∀ κ ∈ {κ | fac A M F κ = fac A M F κ'}, gramQ (readQ ((lvn A M F n).slice κ'))
      (QRead.runF (QRead.cfgOf (isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT))
        (lvn A M F n).B.prog N)
      (QRead.runF (QRead.cfgOf (isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT))
        (lvn A M F n).B.prog N') κ =
          c * (pA A M (cons A M F κ') (cons A M F κ) : ℂ) := by
  classical
  by_cases hR : ∀ r, F.Reach (univ.filter fun x => (r, x) ∈ leafBad A M F n Ω)
      fun l => fac A M F κ' (.inr (r, l))
  · obtain ⟨m, X, Y, hX, hY, hg⟩ := gram_coarse_rw A M F κ' n
      (jbadToW_subset_leafW A M F hΩ) (jbadToW_subset_leafW A M F hΩ') hN hN'
    choose c hc using fun i => leaf_factor_pair A M F hF κ' (noMal_leafBad A M F hΩ)
      (noMal_leafBad A M F hΩ') (hX i) (hY i) hR
    refine ⟨∑ i, c i, fun κ hκ => ?_⟩
    rw [sum_mul]
    exact (hg tT tT κ).trans (sum_congr rfl fun i _ => hc i κ hκ)
  · refine ⟨0, fun κ hκ => ?_⟩
    rw [zero_mul]
    unfold gramQ
    refine sum_eq_zero fun p hp => ?_
    have h0 : QRead.runF (QRead.cfgOf (isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT))
        (lvn A M F n).B.prog N p = 0 := by
      by_contra hne
      exact hR fun r => reach_of_runW_ne_zero A M F κ' n (jbadToW_subset_leafW A M F hΩ) hN
        p hne (by rw [(mem_filter.mp hp).2]; exact hκ) r
    exact (congrArg (fun z : ℂ => star z * _) h0).trans (by rw [star_zero, zero_mul])

/-- **On the good fault paths the law of every record factors through the ideal law of the
consumer** (Lemma 15.7 for the factories), for every family of fault-path operators from perfect
`|T⟩` states: the law of the good part of the record `κ'`, on the logical records with the factory
part of `κ'`, is the consumer's law under the flags of `κ'` times a weight. -/
theorem exists_qlawW_factor (hF : F.OutputPair) (n : ℕ)
    {W : ((compW A M F).C.L → Bool) → Finset (lvn A M F n).B.L →
      H₀ →L[ℂ] StateSp (Cfg (lvn A M F n).B.L (lvn A M F n).B.Q) H}
    {p : (lvn A M F n).B.L → ℝ}
    (hW : IsFFFaultFamily (lvn A M F n) (isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT) W p)
    (h₀ : H₀) (κ' : (compW A M F).C.L → Bool) :
    ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlawW W (goodW A M F n) h₀ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a := by
  set D := (lvn A M F n).slice κ'
  set φ := isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT
  let S : Set (Cfg D.L D.Q → ℂ) := {ξ | ∃ Ω, goodW A M F n Ω ∧ ∃ N ∈ Frames D Ω,
    ξ = QRead.runF (QRead.cfgOf φ) D.prog N}
  have hv : (∑ Ω with goodW A M F n Ω, W κ' Ω) h₀ ∈
      Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h} := by
    rw [_root_.sum_apply]
    refine Submodule.sum_mem _ fun Ω hΩ => Submodule.span_mono ?_ (hW.mem κ' Ω h₀)
    rintro w ⟨ξ, ⟨N, hN, rfl⟩, h, rfl⟩
    exact ⟨_, ⟨Ω, (mem_filter.mp hΩ).2, N, hN, rfl⟩, h, rfl⟩
  have hS : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∃ c : ℂ, ∀ κ ∈ {κ | fac A M F κ = fac A M F κ'},
      gramQ (readQ D) ξ ξ' κ = c * (pA A M (cons A M F κ') (cons A M F κ) : ℂ) := by
    rintro ξ ⟨Ω, hΩ, N, hN, rfl⟩ ξ' ⟨Ω', hΩ', N', hN', rfl⟩
    exact gram_good_runF A M F hF n κ' hΩ hΩ' hN hN'
  obtain ⟨a, ha⟩ := factor_of_gram_on (readQ D) {κ | fac A M F κ = fac A M F κ'} hS hv
  exact ⟨a, fun κ hκ => (ha κ hκ).trans (mul_comm _ _)⟩

end Factor

/-! ### The outcome distribution -/

/-- **The outcome distribution at every number of rounds and every level.** There are constants
`a, b ≥ 1` with the following property. Take a circuit `A` consuming magic states, each fed by a
factory of `r` rounds, and a family of fault-path operators with the rate `p` of the level `n` of
its scheduled tower from perfect raw magic states, as in `QHam.exists_ffFam_bad_le`. If the total
operators with feed-forward have normalized values at an initial state `h₀` of the bath with
`‖h₀‖ ≤ 1`, then the outcome distribution is within statistical distance `e (2 + 2 e)` of the law
of `A` on perfect magic states, `e = (1 + c) ^ N (1 + malCost r ω) ^ K - 1`. -/
theorem exists_statDist_distillW_of_isFFFaultFamily : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} [Fintype Out] [DecidableEq Out] {H₀ : Type u} [NormedAddCommGroup H₀]
      [NormedSpace ℂ H₀] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Rm : Type}
      [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ)
      {W : ((compW A M (Fac.depth r)).C.L → Bool) → Finset (lvn A M (Fac.depth r) n).B.L →
        H₀ →L[ℂ] StateSp (Cfg (lvn A M (Fac.depth r) n).B.L (lvn A M (Fac.depth r) n).B.Q) H}
      {p : ℝ}, IsFFFaultFamily (lvn A M (Fac.depth r) n)
        (isoM (jlevelW (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) W (fun _ => p) →
      0 ≤ p → p ≤ 1 → a * p ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) * (a * p) ^ 2 ^ n ≤ 1 →
      ∀ h₀ : H₀, ‖h₀‖ ≤ 1 →
        (∀ g, IsCausalMap (compW A M (Fac.depth r)) g →
          ‖(∑ Φ, ffFam (lvn A M (Fac.depth r) n) g W Φ) h₀‖ = 1) →
        ∀ e : ℝ, e = (1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * p) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (2 * p +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * p) ^ 2 ^ n))) ^ Fintype.card Rm - 1 →
        statDist (outDistQ (fun q => (compW A M (Fac.depth r)).C.readout
            ((lvn A M (Fac.depth r) n).dec (regRec (lvn A M (Fac.depth r) n).B.prog q.1)))
            ((∑ Φ, ffFam (lvn A M (Fac.depth r) n) id W Φ) h₀))
          (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_ffFam_bad_le.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out _ _ H₀ _ _ H _ _ Rm _ _ A M r n W p hW hp hp1 ha2 hN h₀ h1 hn e he
  have hg : IGood (compW A M (Fac.depth r)) (lvn A M (Fac.depth r) n) :=
    (jgood_levelW _ n).igood isDensity_sigmaT
  refine statDist_ffFam_le_of_qlawW hg W (goodW A M (Fac.depth r) n) hn (fun g hc => ?_)
    fun κ' => exists_qlawW_factor A M (Fac.depth r) (Fac.outputPair_depth r) n hW h₀ κ'
  rw [he]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h1).trans (hab A M r n hW hp hp1 ha2 hN g hc))

/-- **The threshold theorem for families of fault-path operators, for words of Clifford and `T`
gates, with the schedule constructed** (Gottesman, Theorem 15.5, p. 309, in the form given by
Lemma 15.7, p. 312). There is a threshold `p_T > 0` with the following property. Take any word `gl`
of Clifford gates and `T`, `T†` on the register `|0…0⟩`, any rate `p < p_T` and any `ε > 0`. Then
there are a number `r` of rounds of distillation and a level `n₀` such that at every level
`n ≥ n₀` of the scheduled tower of the word with `r` rounds, for all spaces `H₀` and `H` of initial
and final states of the bath and every locally bounded family of fault-path operators with
feed-forward of the rate `p` from perfect raw `|T⟩` states, the outcome distribution is within
statistical distance `ε` of the output distribution of the word, from every initial state of the
bath at which the total operators are normalized. No Hamiltonian is assumed.

Restricted relative to the book: the gadgets of the Steane code; the raw magic states are perfect
at the physical level, their first locations (a wait and the encoders) being locations of the
circuit; the controller of the corrections is noiseless and instantaneous. -/
theorem exists_level_statDist_word_of_isFFFaultFamily : ∃ pT : ℝ, 0 < pT ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {p : ℝ}, 0 ≤ p → p < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n₀ : ℕ, ∀ n ≥ n₀,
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
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_distillW_of_isFFFaultFamily.{u}
  refine ⟨1 / (6720 * a * b), by positivity, fun {ι} _ _ gl p hp0 hpT δ hδ => ?_⟩
  have hpa : 2 * (a * p) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hpT
    nlinarith
  have hpb : 3360 * (b * (2 * p)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hpT
    nlinarith
  have hb0 : 0 < b := by linarith
  set ε : ℝ := min 1 δ / 9 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : 9 * ε ≤ 1 := by rw [hε]; linarith [min_le_left 1 δ]
  have hεδ : 9 * ε ≤ δ := by rw [hε]; linarith [min_le_right 1 δ]
  obtain ⟨r, hr⟩ := exists_one_add_pow_two_pow_le (x := 1 / 2) (a := 210) (by norm_num)
    (by norm_num) (Fintype.card (TIdx gl.get)) hε0
  set F := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)
  set N₀ : ℝ := (Fintype.card (jlevelW F 0).B.L : ℝ)
  set N := Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L
  have hx0 : 0 ≤ a * p := by positivity
  have hlim : Filter.Tendsto (fun n : ℕ => N₀ * (a * p) ^ 2 ^ n) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (a * p) ^ 2 ^ n) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 (by linarith)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
    simpa using h1.const_mul N₀
  have hpow : Filter.Tendsto (fun n : ℕ => (1 + N₀ * (a * p) ^ 2 ^ n) ^ N) Filter.atTop
      (nhds 1) := by
    simpa using (hlim.const_add 1).pow N
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    (((hpow.eventually (ge_mem_nhds (by linarith : 1 < 1 + ε))).and
    (hlim.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (840 * b))))).and
    (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))))
  refine ⟨r, n₀, fun n hnn => ⟨?_, ?_⟩⟩
  · refine (card_jlevelW_le F n).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
    have h : Fintype.card (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L ≤
        locB r gl.length (Fintype.card ι) := by
      have := card_compW_ccirc_le gl.get r
      omega
    exact Nat.pow_le_pow_left h 2
  intro H₀ _ _ H _ _ W hW h₀ hh₀ hn
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn₀ n hnn
  rw [← adaptLaw_ccirc_word]
  refine (hab (ccirc gl.get) (cmag gl.get) r n hW hp0 (by nlinarith) (by linarith) hn3
    h₀ hh₀ hn _ rfl).trans ?_
  set c := N₀ * (a * p) ^ 2 ^ n
  have hc0 : 0 ≤ c := by positivity
  have hbc : b * c ≤ 1 / 840 := by
    rw [le_div_iff₀ (by positivity)] at hn2
    linarith
  have hω0 : 0 ≤ b * (2 * p + c) := by positivity
  have hω : 210 * (b * (2 * p + c)) ≤ 1 / 2 := by nlinarith
  have hmal := malCost_le r hω0 (by linarith)
  have hmal0 := malCost_nonneg r hω0
  have hmal' : malCost r (b * (2 * p + c)) ≤ (1 / 2) ^ 2 ^ r / 210 :=
    hmal.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hω _)
      (by norm_num))
  have hQ : (1 + malCost r (b * (2 * p + c))) ^ Fintype.card (TIdx gl.get) ≤ 1 + ε :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans hr
  have hP1 : 1 ≤ (1 + c) ^ N := one_le_pow₀ (by linarith)
  have hQ1 : 1 ≤ (1 + malCost r (b * (2 * p + c))) ^ Fintype.card (TIdx gl.get) :=
    one_le_pow₀ (by linarith)
  have hPQ : (1 + c) ^ N * (1 + malCost r (b * (2 * p + c))) ^ Fintype.card (TIdx gl.get) - 1
      ≤ 3 * ε := by
    have := mul_le_mul hn1 hQ (by linarith) (by linarith)
    nlinarith
  have hPQ0 : 0 ≤ (1 + c) ^ N * (1 + malCost r (b * (2 * p + c))) ^
      Fintype.card (TIdx gl.get) - 1 := by nlinarith
  nlinarith

section GateSet

variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

/-- **The threshold theorem for families of fault-path operators, for circuits over a finite gate
set** (Gottesman, Theorem 15.5, p. 309, in the form given by Lemma 15.7, p. 312, with
Section 15.1.1). There is a threshold `p_T > 0`, and for every finite set `U` of unitary gates, each
on at least one qubit, a constant `K`, with the following property. Take any circuit `c` of gates of
the set on the register `|0…0⟩`, any rate `p < p_T` and any `ε > 0`. Then there are a Clifford + `T`
word `gl` of at most `K T log (2 + 2 T / ε) ^ 4` gates, `T` the number of gates of `c`, a number `r`
of rounds of distillation and a level `n₀` such that at every level `n ≥ n₀` of the scheduled tower
of the word every locally bounded family of fault-path operators with feed-forward of the rate `p`
gives an outcome distribution within statistical distance `ε` of the measurement distribution of
`c`, from every initial state of the bath at which the total operators are normalized. The gate set
need not be universal, and the threshold does not depend on it.

Restricted relative to the book as `QHam.exists_level_statDist_word_of_isFFFaultFamily`. -/
theorem exists_level_statDist_gateSet_of_isFFFaultFamily : ∃ pT : ℝ, 0 < pT ∧
    ∀ [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {p : ℝ}, 0 ≤ p → p < pT → ∀ {ε : ℝ}, 0 < ε → ∃ gl : List (RGate ι),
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
  obtain ⟨pT, hpT, h⟩ := exists_level_statDist_word_of_isFFFaultFamily.{u}
  refine ⟨pT, hpT, fun U => ?_⟩
  obtain ⟨K, hK, hw⟩ := FProg.exists_word_approx U
  refine ⟨K, hK, fun {ι} _ _ c p hp0 hp ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hε)
  obtain ⟨r, n₀, hS⟩ := h gl hp0 hp (half_pos hε)
  refine ⟨gl, hlen, r, n₀, fun n hn => ⟨(hS n hn).1, ?_⟩⟩
  intro H₀ _ _ H _ _ W hW h₀ hh₀ hnorm
  have h1 := (hS n hn).2 H₀ H W hW h₀ hh₀ hnorm
  exact (statDist_triangle _ _ _).trans ((add_le_add h1 hgl).trans (add_halves ε).le)

end GateSet

end QHam
