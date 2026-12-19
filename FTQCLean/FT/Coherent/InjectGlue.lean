/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.DistGlue

/-!
# Gluing the slices of a coherent noise with feed-forward

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.8.2 (2026 draft;
Section 15.4.1 of the earlier numbering), with Lemma 15.7 (p. 312). The statistical distance
of a composite circuit (a consumer fed by distillation factories) under coherent noise with
feed-forward (`QFF.FFNoise`) follows from three facts, as in the Hamiltonian model
(`QHam.statDist_le_of_qlaw`): a factorization of the good part of each slice, the bound on the
bad part of the noise and of the noises whose controller is frozen, and the isometry of these
noises on the states with a clear register.

## Main definitions

* `QFF.FFNoise.withCtrl`: the noise whose controller reads the logical record through a causal
  map.
* `QCohU.qlawF`: the decoded law of the good part of a slice.

## Main statements

* `QCohU.statDist_le_of_qlawF`: the statistical distance from the factorization of the slices
  and the bad bounds.
-/

open Matrix Finset

namespace QFF

open QCoh CSSTower HTower STower CoherentTower MTower QHam

variable {Out : Type} {A : FCircuit Out} {lv : ILevel A}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {q : ℝ}

/-- **The coherent noise whose controller reads the logical record through a causal map `g`**:
the noise of the record `κ` is that of `g κ`, on the level `lv.withCtrl g`. -/
def FFNoise.withCtrl (N : FFNoise lv H q) (g : (A.C.L → Bool) → A.C.L → Bool)
    (hc : IsCausalMap A g) : FFNoise (lv.withCtrl g) H q where
  N κ := N.N (g κ)
  causal κ κ' l h := N.causal (g κ) (g κ') l (hc _ κ κ' h)

/-- The slices of the noise read through `g` are the slices of the noise at `g κ`. -/
theorem FFNoise.withCtrl_N (N : FFNoise lv H q) {g : (A.C.L → Bool) → A.C.L → Bool}
    (hc : IsCausalMap A g) (κ : A.C.L → Bool) : (N.withCtrl g hc).N κ = N.N (g κ) := rfl

end QFF

namespace QCohU

open QCoh CSSTower HTower STower ATower CoherentTower NonMarkovianModel MTower QFF MInj
  DistillTower QHam

section Law

variable {Out : Type} {A : FCircuit Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {lv : ILevel A} {q : ℝ}

/-- **The decoded law of the good part of a slice** of a coherent noise with feed-forward: the
probability that the good part of the noise of the slice `κ'` gives the logical record `κ`,
decoded with the decoder of `κ'`. -/
noncomputable def qlawF (N : FFNoise lv H q) (good : Finset lv.B.L → Prop)
    [DecidablePred good] (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (κ' κ : A.C.L → Bool) : ℝ :=
  outDistQ (readQ (lv.slice κ')) ((∑ Ω with good Ω, (N.N κ').pathOp Ω) Ψ) κ

/-- The decoded law of a slice of a noise read through `g` is that of the slice at `g κ'`. -/
theorem qlawF_withCtrl (N : FFNoise lv H q) {g : (A.C.L → Bool) → A.C.L → Bool}
    (hc : IsCausalMap A g) (good : Finset lv.B.L → Prop) [DecidablePred good]
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (κ' κ : A.C.L → Bool) :
    qlawF (N.withCtrl g hc) good Ψ κ' κ = qlawF N good Ψ (g κ') κ := rfl

end Law

section Parts

variable {Out : Type} {A : FCircuit Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Nontrivial H] {lv : ILevel A} {q : ℝ}

omit [Nontrivial H] in
/-- **Causality of the good part**: the probability that the good part of the noise with
feed-forward decodes to `κ` is the probability that the good part of the slice `κ` gives `κ`. -/
theorem outDistQ_dec_goodF (hg : IGood A lv) (N : FFNoise lv H q)
    (good : Finset lv.B.L → Prop) [DecidablePred good] (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H)
    (κ : A.C.L → Bool) :
    outDistQ (fun p => lv.dec (regRec lv.B.prog p.1)) ((∑ Ω with good Ω, N.pathOp Ω) Ψ) κ =
      qlawF N good Ψ κ κ := by
  unfold outDistQ qlawF
  refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun p hp => ?_
  · change lv.dec _ = κ ↔ lv.roK κ (regRec lv.B.prog p.1) = κ
    rw [ILevel.roK_eq_iff hg, eq_comm]
  · have hp' : lv.dec (regRec lv.B.prog p.1) = κ :=
      ((ILevel.roK_eq_iff hg _ κ).mp (mem_filter.mp hp).2).symm
    rw [_root_.sum_apply, _root_.sum_apply, QCoh.sum_apply', QCoh.sum_apply']
    refine congrArg (‖·‖ ^ 2) (Finset.sum_congr rfl fun Ω _ => ?_)
    rw [N.pathOp_apply hg Ω Ψ p, hp']

omit [Nontrivial H] in
/-- **The squared norm of the good part** is the sum over the logical records of the decoded
law of the good part of their own slices. -/
theorem norm_sq_good_eq_sum_qlawF (hg : IGood A lv) (N : FFNoise lv H q)
    (good : Finset lv.B.L → Prop) [DecidablePred good] (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) :
    ‖(∑ Ω with good Ω, N.pathOp Ω) Ψ‖ ^ 2 = ∑ κ, qlawF N good Ψ κ κ := by
  rw [← sum_outDistQ (fun p => lv.dec (regRec lv.B.prog p.1))]
  exact sum_congr rfl fun κ _ => outDistQ_dec_goodF hg N good Ψ κ

omit [Nontrivial H] in
/-- **An isometric coherent noise with feed-forward preserves the norm** of a normalized state
with a clear register. -/
theorem norm_evolutionF_eq_one (hg : IGood A lv) (N : FFNoise lv H q)
    (hN : ∀ κ, (N.N κ).IsIsometric) {Ψ : StateSp (Cfg lv.B.L lv.B.Q) H}
    (hΨc : ClearOff (fun _ => False) Ψ) (hΨ : ‖Ψ‖ = 1) : ‖N.evolution Ψ‖ = 1 := by
  rw [N.norm_evolution hg hN hΨc, hΨ]

/-- **The evolution splits into the good part and the bad part.** -/
theorem evolutionF_apply_eq_good_add_bad (hg : IGood A lv) (N : FFNoise lv H q)
    (good : Finset lv.B.L → Prop) [DecidablePred good] (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) :
    N.evolution Ψ = (∑ Ω with good Ω, N.pathOp Ω) Ψ + (∑ Ω with ¬ good Ω, N.pathOp Ω) Ψ := by
  rw [← _root_.add_apply, sum_filter_add_sum_filter_not,
    (N.sum_pathOp_and_isLocallyBounded hg).1]

/-- **The good part of an isometric noise has norm within `e` of one**: from a normalized state,
if the bad part has operator norm at most `e`, then `‖G‖ ≤ 1 + e` and `1 ≤ ‖G‖ + e`. -/
theorem norm_goodF_bounds (hg : IGood A lv) (N : FFNoise lv H q)
    (hN : ∀ κ, (N.N κ).IsIsometric) (good : Finset lv.B.L → Prop) [DecidablePred good]
    {Ψ : StateSp (Cfg lv.B.L lv.B.Q) H} (hΨc : ClearOff (fun _ => False) Ψ) (hΨ : ‖Ψ‖ = 1)
    {e : ℝ} (hbad : ‖∑ Ω with ¬ good Ω, N.pathOp Ω‖ ≤ e) :
    ‖(∑ Ω with ¬ good Ω, N.pathOp Ω) Ψ‖ ≤ e ∧ ‖(∑ Ω with good Ω, N.pathOp Ω) Ψ‖ ≤ 1 + e ∧
      1 ≤ ‖(∑ Ω with good Ω, N.pathOp Ω) Ψ‖ + e := by
  have hev := norm_evolutionF_eq_one hg N hN hΨc hΨ
  rw [evolutionF_apply_eq_good_add_bad hg N good] at hev
  have hB : ‖(∑ Ω with ¬ good Ω, N.pathOp Ω) Ψ‖ ≤ e := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hΨ, mul_one]
    exact hbad
  have h1 := norm_add_le ((∑ Ω with good Ω, N.pathOp Ω) Ψ) ((∑ Ω with ¬ good Ω, N.pathOp Ω) Ψ)
  have h2 := norm_sub_le ((∑ Ω with good Ω, N.pathOp Ω) Ψ + (∑ Ω with ¬ good Ω, N.pathOp Ω) Ψ)
    ((∑ Ω with ¬ good Ω, N.pathOp Ω) Ψ)
  rw [add_sub_cancel_right, hev] at h2
  rw [hev] at h1
  exact ⟨hB, by linarith, by linarith⟩

/-- **The good part of an isometric noise has squared norm close to one**: from a normalized state,
if the bad part has operator norm at most `e`, then `|‖G‖² - 1| ≤ 2 e + e ^ 2`. -/
theorem abs_norm_sq_goodF_sub_one_le (hg : IGood A lv) (N : FFNoise lv H q)
    (hN : ∀ κ, (N.N κ).IsIsometric) (good : Finset lv.B.L → Prop) [DecidablePred good]
    {Ψ : StateSp (Cfg lv.B.L lv.B.Q) H} (hΨc : ClearOff (fun _ => False) Ψ) (hΨ : ‖Ψ‖ = 1)
    {e : ℝ} (hbad : ‖∑ Ω with ¬ good Ω, N.pathOp Ω‖ ≤ e) :
    |‖(∑ Ω with good Ω, N.pathOp Ω) Ψ‖ ^ 2 - 1| ≤ 2 * e + e ^ 2 := by
  obtain ⟨hB, h1, h2⟩ := norm_goodF_bounds hg N hN good hΨc hΨ hbad
  have h3 := norm_nonneg ((∑ Ω with good Ω, N.pathOp Ω) Ψ)
  have h4 := norm_nonneg ((∑ Ω with ¬ good Ω, N.pathOp Ω) Ψ)
  rw [abs_le]
  constructor <;> nlinarith

end Parts

section Glue

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  {A : FCircuit Out} {M : MagicIn A Rm} {F : Fac} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Nontrivial H] {lv : ILevel (compW A M F)} {q : ℝ}

omit [Fintype Out] [DecidableEq Out] [Nontrivial H] in
/-- **The mass of a frozen noise**: under the factorization of the slices, the squared norm of
the good part of the noise frozen at the consumer's branch `f` is the total weight of `f`, the
sum over the factory parts `x` of the weight of the slice with factory part `x` and consumer's
part `f`. -/
theorem norm_sq_goodF_freeze (hg : IGood (compW A M F) lv) (N : FFNoise lv H q)
    (good : Finset lv.B.L → Prop) [DecidablePred good] (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H)
    (a : ((compW A M F).C.L → Bool) → ℝ)
    (hfac : ∀ κ' κ, fac A M F κ = fac A M F κ' →
      qlawF N good Ψ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a κ')
    (f : A.C.L → Bool) :
    ‖(∑ Ω with good Ω,
        (N.withCtrl (freeze A M F f) (isCausalMap_freeze A M F f)).pathOp Ω) Ψ‖ ^ 2 =
      ∑ x, a ((recSplit A M F).symm (x, f)) := by
  rw [norm_sq_good_eq_sum_qlawF (igood_withCtrl hg (isCausalMap_freeze A M F f))]
  have e : ∀ κ, qlawF (N.withCtrl (freeze A M F f) (isCausalMap_freeze A M F f)) good Ψ κ κ =
      pA A M f (cons A M F κ) * a (freeze A M F f κ) := fun κ =>
    hfac (freeze A M F f κ) κ (fac_freeze A M F f κ).symm
  have hfr : ∀ x f', freeze A M F f ((recSplit A M F).symm (x, f')) =
      (recSplit A M F).symm (x, f) := fun x f' => by
    funext l
    rcases l with l | l | l <;> rfl
  rw [sum_congr rfl fun κ _ => e κ, ← (recSplit A M F).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [hfr]
  rw [← sum_mul]
  exact (congrArg (· * _) (sum_pA A M f)).trans (one_mul _)

/-- **The good part is the ideal law reweighted by branch**: under the factorization of the
slices and the bad bounds of the frozen noises, the outcome law of the good part is within
`2 e + e ^ 2` (in total variation, unnormalized) of the ideal law of the consumer. -/
theorem sum_abs_goodF_sub_adaptLaw_le (hg : IGood (compW A M F) lv) (N : FFNoise lv H q)
    (hN : ∀ κ, (N.N κ).IsIsometric) (good : Finset lv.B.L → Prop) [DecidablePred good]
    {Ψ : StateSp (Cfg lv.B.L lv.B.Q) H} (hΨc : ClearOff (fun _ => False) Ψ) (hΨ : ‖Ψ‖ = 1) {e : ℝ}
    (hbadF : ∀ f : A.C.L → Bool, ‖∑ Ω with ¬ good Ω,
      (N.withCtrl (freeze A M F f) (isCausalMap_freeze A M F f)).pathOp Ω‖ ≤ e)
    (hfac : ∀ κ', ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlawF N good Ψ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a) :
    ∑ x, |outDistQ (fun p => (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
        ((∑ Ω with good Ω, N.pathOp Ω) Ψ) x - A.adaptLaw (embed M.ι sigmaT) x| ≤
      2 * e + e ^ 2 := by
  choose a ha using hfac
  have hpA : ∑ f, pA A M f f = 1 := by
    have h := sum_adaptLaw A (isDensity_embed M.inj isDensity_sigmaT)
    simp only [adaptLaw_eq_sum_pA] at h
    rw [sum_comm] at h
    simpa only [sum_ite_eq, mem_univ, ite_true] using h
  have hmass : ∀ f, |∑ y, a ((recSplit A M F).symm (y, f)) - 1| ≤ 2 * e + e ^ 2 := fun f => by
    rw [← norm_sq_goodF_freeze hg N good Ψ a ha f]
    exact abs_norm_sq_goodF_sub_one_le (igood_withCtrl hg (isCausalMap_freeze A M F f))
      (N.withCtrl (freeze A M F f) (isCausalMap_freeze A M F f))
      (fun κ => hN (freeze A M F f κ)) good hΨc hΨ (hbadF f)
  have hout : ∀ x, outDistQ (fun p => (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
      ((∑ Ω with good Ω, N.pathOp Ω) Ψ) x = ∑ f, if A.C.readout f = x then
        pA A M f f * ∑ y, a ((recSplit A M F).symm (y, f)) else 0 := fun x => by
    have h1 := outDistQ_comp (fun p : Cfg lv.B.L lv.B.Q => lv.dec (regRec lv.B.prog p.1))
      (compW A M F).C.readout ((∑ Ω with good Ω, N.pathOp Ω) Ψ) x
    rw [h1]
    rw [sum_congr rfl fun κ _ => by rw [outDistQ_dec_goodF hg, ha κ κ rfl],
      ← (recSplit A M F).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun f _ => ?_
    change ∑ y, (if A.C.readout f = x then pA A M f f * a ((recSplit A M F).symm (y, f))
      else 0) = _
    split_ifs
    · exact (mul_sum _ _ _).symm
    · exact sum_const_zero
  calc ∑ x, |outDistQ (fun p => (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
        ((∑ Ω with good Ω, N.pathOp Ω) Ψ) x - A.adaptLaw (embed M.ι sigmaT) x|
      = ∑ x, |∑ f, if A.C.readout f = x then
          pA A M f f * (∑ y, a ((recSplit A M F).symm (y, f)) - 1) else 0| := by
        refine sum_congr rfl fun x _ => congrArg abs ?_
        rw [hout, adaptLaw_eq_sum_pA, ← sum_sub_distrib]
        refine sum_congr rfl fun f _ => ?_
        split_ifs
        · ring
        · exact sub_zero 0
    _ ≤ ∑ x, ∑ f, if A.C.readout f = x then pA A M f f * (2 * e + e ^ 2) else 0 := by
        refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f _ => ?_)
        split_ifs
        · rw [abs_mul, abs_of_nonneg (pA_nonneg A M f f)]
          exact mul_le_mul_of_nonneg_left (hmass f) (pA_nonneg A M f f)
        · exact abs_zero.le
    _ = 2 * e + e ^ 2 := by
        rw [sum_comm]
        simp only [sum_ite_eq, mem_univ, ite_true]
        rw [← sum_mul, hpA, one_mul]

/-- **The statistical distance under coherent noise with feed-forward, from the slices** (the
gluing of Lemma 15.7 under feed-forward). Let an isometric coherent noise with feed-forward of
a level of the composite circuit start in a normalized state with a clear register, and let
`good` be a property of fault paths such that:
* the bad part of the noise, and of each of its noises frozen at a consumer's branch, has
  operator norm at most `e`;
* on the records with the factory part of `κ'`, the decoded law of the good part of every slice
  `κ'` is the consumer's law of the flags of `κ'` times a weight.
Then the outcome law is within statistical distance `e (2 + 2 e)` of the ideal law of the
consumer on perfect `|T⟩` states. -/
theorem statDist_le_of_qlawF (hg : IGood (compW A M F) lv) (N : FFNoise lv H q)
    (hN : ∀ κ, (N.N κ).IsIsometric) (good : Finset lv.B.L → Prop) [DecidablePred good]
    {Ψ : StateSp (Cfg lv.B.L lv.B.Q) H} (hΨc : ClearOff (fun _ => False) Ψ) (hΨ : ‖Ψ‖ = 1)
    {e : ℝ} (hbad : ‖∑ Ω with ¬ good Ω, N.pathOp Ω‖ ≤ e)
    (hbadF : ∀ f : A.C.L → Bool, ‖∑ Ω with ¬ good Ω,
      (N.withCtrl (freeze A M F f) (isCausalMap_freeze A M F f)).pathOp Ω‖ ≤ e)
    (hfac : ∀ κ', ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlawF N good Ψ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a) :
    statDist (outDistQ (fun p => (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
        (N.evolution Ψ)) (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) := by
  obtain ⟨hB, hG1, -⟩ := norm_goodF_bounds hg N hN good hΨc hΨ hbad
  have he : 0 ≤ e := (norm_nonneg _).trans hB
  have hn := norm_evolutionF_eq_one hg N hN hΨc hΨ
  rw [evolutionF_apply_eq_good_add_bad hg N good] at hn ⊢
  have h1 := sum_abs_outDistQ_add_sub_le
    (fun p : Cfg lv.B.L lv.B.Q => (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
    ((∑ Ω with good Ω, N.pathOp Ω) Ψ) ((∑ Ω with ¬ good Ω, N.pathOp Ω) Ψ)
  have h2 := sum_abs_goodF_sub_adaptLaw_le hg N hN good hΨc hΨ hbadF hfac
  have hb : ‖(∑ Ω with ¬ good Ω, N.pathOp Ω) Ψ‖ * (2 * ‖(∑ Ω with good Ω, N.pathOp Ω) Ψ‖ +
      ‖(∑ Ω with ¬ good Ω, N.pathOp Ω) Ψ‖) ≤ e * (2 * (1 + e) + e) := by
    gcongr
  unfold statDist
  calc 1 / 2 * ∑ o, |outDistQ (fun p : Cfg lv.B.L lv.B.Q =>
          (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
          ((∑ Ω with good Ω, N.pathOp Ω) Ψ + (∑ Ω with ¬ good Ω, N.pathOp Ω) Ψ) o -
          A.adaptLaw (embed M.ι sigmaT) o|
        ≤ 1 / 2 * ∑ o, (|outDistQ (fun p : Cfg lv.B.L lv.B.Q =>
          (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
          ((∑ Ω with good Ω, N.pathOp Ω) Ψ + (∑ Ω with ¬ good Ω, N.pathOp Ω) Ψ) o -
            outDistQ (fun p : Cfg lv.B.L lv.B.Q =>
              (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
              ((∑ Ω with good Ω, N.pathOp Ω) Ψ) o| +
          |outDistQ (fun p : Cfg lv.B.L lv.B.Q =>
              (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
              ((∑ Ω with good Ω, N.pathOp Ω) Ψ) o - A.adaptLaw (embed M.ι sigmaT) o|) := by
        gcongr with o
        exact abs_sub_le _ _ _
    _ ≤ 1 / 2 * (e * (2 * (1 + e) + e) + (2 * e + e ^ 2)) := by
        rw [sum_add_distrib]
        gcongr
        exact h1.trans hb
    _ = e * (2 + 2 * e) := by ring

end Glue

end QCohU
