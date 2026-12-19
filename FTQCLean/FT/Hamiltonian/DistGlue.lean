/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.DistReflag
import FTQCLean.FT.Hamiltonian.MagicCausal
import FTQCLean.FT.Tower.CoherentFeedForwardTower

/-!
# Gluing the slices of a model with feed-forward

This file proves Theorem 15.5 (p. 309) with the statistical distance from three ingredients:
* a factorization of the good part of each slice;
* the bound on the bad part (Lemma 15.6);
* the unitarity of the models whose controller is frozen.

The good part of the model at the logical record `κ` is the good part of its slice at `κ`
(`outDistQ_dec_good`). Suppose that on the records with the factory part of `κ'`, the decoded
law of the good part of the slice `κ'` is the consumer's law `pA (cons κ') ·` times a weight.
The model frozen at the consumer's branch `f` is unitary. Its good part has squared norm equal
to the total weight of `f`, so that weight is within `2 e + e ^ 2` of `1`. The outcome law of
the good part is the ideal law with each branch `f` reweighted, and the bad part moves it by at
most `e (2 + 3 e)`.

## Main definitions

* `QHam.qlaw Mh good Ψ κ' κ`: the decoded law at `κ` of the good part of the slice `κ'`.

## Main statements

* `QHam.outDistQ_dec_good`: causality of the good part.
* `QHam.statDist_le_of_qlaw`: the statistical distance from the factorization of the slices and
  the bad bounds of the model and of its frozen models.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7
(p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit MTower
  QFF MInj DistillTower

section Law

variable {Out : Type} {A : FCircuit Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {lv : ILevel A} {r : ℕ}

/-- **The decoded law of the good part of a slice**: the probability that the good part of the
model of the slice `κ'` gives the logical record `κ`, decoded with the decoder of `κ'`. -/
noncomputable def qlaw (Mh : FFHamModel lv H r) (good : Finset lv.B.L → Prop)
    [DecidablePred good] (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (κ' κ : A.C.L → Bool) : ℝ :=
  outDistQ (readQ (lv.slice κ')) ((∑ Ω with good Ω, (Mh.slice κ').W Ω) Ψ) κ

/-- **The decoded law of a slice of a model read through `g`** is that of the slice at `g κ'`. -/
theorem qlaw_withCtrl (Mh : FFHamModel lv H r) {g : (A.C.L → Bool) → A.C.L → Bool}
    (hc : IsCausalMap A g) (good : Finset lv.B.L → Prop) [DecidablePred good]
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (κ' κ : A.C.L → Bool) :
    qlaw (Mh.withCtrl g hc) good Ψ κ' κ = qlaw Mh good Ψ (g κ') κ := rfl

/-- **Causality of the good part**: the probability that the good part of the model with
feed-forward decodes to `κ` is the probability that the good part of the slice `κ` gives `κ`. -/
theorem outDistQ_dec_good (hg : IGood A lv) (Mh : FFHamModel lv H r)
    (good : Finset lv.B.L → Prop) [DecidablePred good] (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H)
    (κ : A.C.L → Bool) :
    outDistQ (fun p => lv.dec (regRec lv.B.prog p.1)) ((∑ Ω with good Ω, Mh.W Ω) Ψ) κ =
      qlaw Mh good Ψ κ κ := by
  unfold outDistQ qlaw
  refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun p hp => ?_
  · change lv.dec _ = κ ↔ lv.roK κ (regRec lv.B.prog p.1) = κ
    rw [ILevel.roK_eq_iff hg, eq_comm]
  · have hp' : lv.dec (regRec lv.B.prog p.1) = κ :=
      ((ILevel.roK_eq_iff hg _ κ).mp (mem_filter.mp hp).2).symm
    rw [_root_.sum_apply, _root_.sum_apply, QCoh.sum_apply', QCoh.sum_apply']
    refine congrArg (‖·‖ ^ 2) (Finset.sum_congr rfl fun Ω _ => ?_)
    rw [Mh.W_apply hg Ω Ψ p, hp']

/-- **The squared norm of the good part** is the sum over the logical records of the decoded
law of the good part of their own slices. -/
theorem norm_sq_good_eq_sum_qlaw (hg : IGood A lv) (Mh : FFHamModel lv H r)
    (good : Finset lv.B.L → Prop) [DecidablePred good] (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) :
    ‖(∑ Ω with good Ω, Mh.W Ω) Ψ‖ ^ 2 = ∑ κ, qlaw Mh good Ψ κ κ := by
  rw [← sum_outDistQ (fun p => lv.dec (regRec lv.B.prog p.1))]
  exact sum_congr rfl fun κ _ => outDistQ_dec_good hg Mh good Ψ κ

/-- **The evolution of a model with feed-forward preserves the norm** of a normalized state. -/
theorem norm_evolution_eq_one (hg : IGood A lv) (Mh : FFHamModel lv H r)
    {Ψ : StateSp (Cfg lv.B.L lv.B.Q) H} (hΨ : ‖Ψ‖ = 1) : ‖Mh.evolution Ψ‖ = 1 := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · have h0 : Ψ = 0 := PiLp.ext fun _ => Subsingleton.elim _ _
    rw [h0, norm_zero] at hΨ
    exact absurd hΨ zero_ne_one
  · rw [ContinuousLinearMap.norm_map_of_mem_unitary (Mh.evolution_mem_unitary hg), hΨ]

/-- **The evolution splits into the good part and the bad part.** -/
theorem evolution_apply_eq_good_add_bad (Mh : FFHamModel lv H r) (good : Finset lv.B.L → Prop)
    [DecidablePred good] (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) :
    Mh.evolution Ψ = (∑ Ω with good Ω, Mh.W Ω) Ψ + (∑ Ω with ¬ good Ω, Mh.W Ω) Ψ := by
  rw [← _root_.add_apply, sum_filter_add_sum_filter_not, Mh.sum_W]

/-- **The good part of a unitary model has norm within `e` of one**: from a normalized state,
if the bad part has operator norm at most `e`, then `‖G‖ ≤ 1 + e` and `1 ≤ ‖G‖ + e`. -/
theorem norm_good_bounds (hg : IGood A lv) (Mh : FFHamModel lv H r)
    (good : Finset lv.B.L → Prop) [DecidablePred good] {Ψ : StateSp (Cfg lv.B.L lv.B.Q) H}
    (hΨ : ‖Ψ‖ = 1) {e : ℝ} (hbad : ‖∑ Ω with ¬ good Ω, Mh.W Ω‖ ≤ e) :
    ‖(∑ Ω with ¬ good Ω, Mh.W Ω) Ψ‖ ≤ e ∧ ‖(∑ Ω with good Ω, Mh.W Ω) Ψ‖ ≤ 1 + e ∧
      1 ≤ ‖(∑ Ω with good Ω, Mh.W Ω) Ψ‖ + e := by
  have hev := norm_evolution_eq_one hg Mh hΨ
  rw [evolution_apply_eq_good_add_bad Mh good] at hev
  have hB : ‖(∑ Ω with ¬ good Ω, Mh.W Ω) Ψ‖ ≤ e := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hΨ, mul_one]
    exact hbad
  have h1 := norm_add_le ((∑ Ω with good Ω, Mh.W Ω) Ψ) ((∑ Ω with ¬ good Ω, Mh.W Ω) Ψ)
  have h2 := norm_sub_le ((∑ Ω with good Ω, Mh.W Ω) Ψ + (∑ Ω with ¬ good Ω, Mh.W Ω) Ψ)
    ((∑ Ω with ¬ good Ω, Mh.W Ω) Ψ)
  rw [add_sub_cancel_right, hev] at h2
  rw [hev] at h1
  exact ⟨hB, by linarith, by linarith⟩

/-- **The good part of a unitary model has squared norm close to one**: from a normalized state,
if the bad part has operator norm at most `e`, then `|‖G‖² - 1| ≤ 2 e + e ^ 2`. -/
theorem abs_norm_sq_good_sub_one_le (hg : IGood A lv) (Mh : FFHamModel lv H r)
    (good : Finset lv.B.L → Prop) [DecidablePred good] {Ψ : StateSp (Cfg lv.B.L lv.B.Q) H}
    (hΨ : ‖Ψ‖ = 1) {e : ℝ} (hbad : ‖∑ Ω with ¬ good Ω, Mh.W Ω‖ ≤ e) :
    |‖(∑ Ω with good Ω, Mh.W Ω) Ψ‖ ^ 2 - 1| ≤ 2 * e + e ^ 2 := by
  obtain ⟨hB, h1, h2⟩ := norm_good_bounds hg Mh good hΨ hbad
  have h3 := norm_nonneg ((∑ Ω with good Ω, Mh.W Ω) Ψ)
  have h4 := norm_nonneg ((∑ Ω with ¬ good Ω, Mh.W Ω) Ψ)
  rw [abs_le]
  constructor <;> nlinarith

end Law

section Glue

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  {A : FCircuit Out} {M : MagicIn A Rm} {F : Fac} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {lv : ILevel (compW A M F)} {r : ℕ}

omit [Fintype Out] [DecidableEq Out] in
/-- The outcome of the composite circuit is the outcome of its consumer. -/
theorem readout_compW (κ : (compW A M F).C.L → Bool) :
    (compW A M F).C.readout κ = A.C.readout (cons A M F κ) := rfl

omit [Fintype Out] [DecidableEq Out] in
/-- **The mass of a frozen model**: under the factorization of the slices, the squared norm of
the good part of the model frozen at the consumer's branch `f` is the total weight of `f`, the
sum over the factory parts `x` of the weight of the slice with factory part `x` and consumer's
part `f`. -/
theorem norm_sq_good_freeze (hg : IGood (compW A M F) lv) (Mh : FFHamModel lv H r)
    (good : Finset lv.B.L → Prop) [DecidablePred good] (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H)
    (a : ((compW A M F).C.L → Bool) → ℝ)
    (hfac : ∀ κ' κ, fac A M F κ = fac A M F κ' →
      qlaw Mh good Ψ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a κ')
    (f : A.C.L → Bool) :
    ‖(∑ Ω with good Ω,
        (Mh.withCtrl (freeze A M F f) (isCausalMap_freeze A M F f)).W Ω) Ψ‖ ^ 2 =
      ∑ x, a ((recSplit A M F).symm (x, f)) := by
  rw [norm_sq_good_eq_sum_qlaw (igood_withCtrl hg (isCausalMap_freeze A M F f))]
  have e : ∀ κ, qlaw (Mh.withCtrl (freeze A M F f) (isCausalMap_freeze A M F f)) good Ψ κ κ =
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
slices and the bad bounds of the frozen models, the outcome law of the good part is within
`2 e + e ^ 2` (in total variation, unnormalized) of the ideal law of the consumer. -/
theorem sum_abs_good_sub_adaptLaw_le (hg : IGood (compW A M F) lv) (Mh : FFHamModel lv H r)
    (good : Finset lv.B.L → Prop) [DecidablePred good] {Ψ : StateSp (Cfg lv.B.L lv.B.Q) H}
    (hΨ : ‖Ψ‖ = 1) {e : ℝ}
    (hbadF : ∀ f : A.C.L → Bool, ‖∑ Ω with ¬ good Ω,
      (Mh.withCtrl (freeze A M F f) (isCausalMap_freeze A M F f)).W Ω‖ ≤ e)
    (hfac : ∀ κ', ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlaw Mh good Ψ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a) :
    ∑ x, |outDistQ (fun p => (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
        ((∑ Ω with good Ω, Mh.W Ω) Ψ) x - A.adaptLaw (embed M.ι sigmaT) x| ≤
      2 * e + e ^ 2 := by
  choose a ha using hfac
  have hpA : ∑ f, pA A M f f = 1 := by
    have h := sum_adaptLaw A (isDensity_embed M.inj isDensity_sigmaT)
    simp only [adaptLaw_eq_sum_pA] at h
    rw [sum_comm] at h
    simpa only [sum_ite_eq, mem_univ, ite_true] using h
  have hmass : ∀ f, |∑ y, a ((recSplit A M F).symm (y, f)) - 1| ≤ 2 * e + e ^ 2 := fun f => by
    rw [← norm_sq_good_freeze hg Mh good Ψ a ha f]
    exact abs_norm_sq_good_sub_one_le (igood_withCtrl hg (isCausalMap_freeze A M F f)) _ good hΨ
      (hbadF f)
  have hout : ∀ x, outDistQ (fun p => (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
      ((∑ Ω with good Ω, Mh.W Ω) Ψ) x = ∑ f, if A.C.readout f = x then
        pA A M f f * ∑ y, a ((recSplit A M F).symm (y, f)) else 0 := fun x => by
    have h1 := outDistQ_comp (fun p : Cfg lv.B.L lv.B.Q => lv.dec (regRec lv.B.prog p.1))
      (compW A M F).C.readout ((∑ Ω with good Ω, Mh.W Ω) Ψ) x
    rw [h1]
    rw [sum_congr rfl fun κ _ => by rw [outDistQ_dec_good hg, ha κ κ rfl],
      ← (recSplit A M F).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun f _ => ?_
    change ∑ y, (if A.C.readout f = x then pA A M f f * a ((recSplit A M F).symm (y, f))
      else 0) = _
    split_ifs
    · exact (mul_sum _ _ _).symm
    · exact sum_const_zero
  calc ∑ x, |outDistQ (fun p => (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
        ((∑ Ω with good Ω, Mh.W Ω) Ψ) x - A.adaptLaw (embed M.ι sigmaT) x|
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

/-- **Theorem 15.5 as a statistical distance, from the slices** (gluing under feed-forward).
Let a model with feed-forward of a level of the composite circuit start in a normalized state,
and let `good` be a property of fault paths such that:
* the bad part of the model, and of each of its models frozen at a consumer's branch, has
  operator norm at most `e`;
* on the records with the factory part of `κ'`, the decoded law of the good part of every slice
  `κ'` is the consumer's law of the flags of `κ'` times a weight.
Then the outcome law is within statistical distance `e (2 + 2 e)` of the ideal law of the
consumer on perfect `|T⟩` states. -/
theorem statDist_le_of_qlaw (hg : IGood (compW A M F) lv) (Mh : FFHamModel lv H r)
    (good : Finset lv.B.L → Prop) [DecidablePred good] {Ψ : StateSp (Cfg lv.B.L lv.B.Q) H}
    (hΨ : ‖Ψ‖ = 1) {e : ℝ} (hbad : ‖∑ Ω with ¬ good Ω, Mh.W Ω‖ ≤ e)
    (hbadF : ∀ f : A.C.L → Bool, ‖∑ Ω with ¬ good Ω,
      (Mh.withCtrl (freeze A M F f) (isCausalMap_freeze A M F f)).W Ω‖ ≤ e)
    (hfac : ∀ κ', ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlaw Mh good Ψ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a) :
    statDist (outDistQ (fun p => (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
        (Mh.evolution Ψ)) (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) := by
  obtain ⟨hB, hG1, -⟩ := norm_good_bounds hg Mh good hΨ hbad
  have he : 0 ≤ e := (norm_nonneg _).trans hB
  have hn := norm_evolution_eq_one hg Mh hΨ
  rw [evolution_apply_eq_good_add_bad Mh good] at hn ⊢
  have h1 := sum_abs_outDistQ_add_sub_le
    (fun p : Cfg lv.B.L lv.B.Q => (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
    ((∑ Ω with good Ω, Mh.W Ω) Ψ) ((∑ Ω with ¬ good Ω, Mh.W Ω) Ψ)
  have h2 := sum_abs_good_sub_adaptLaw_le hg Mh good hΨ hbadF hfac
  have hb : ‖(∑ Ω with ¬ good Ω, Mh.W Ω) Ψ‖ * (2 * ‖(∑ Ω with good Ω, Mh.W Ω) Ψ‖ +
      ‖(∑ Ω with ¬ good Ω, Mh.W Ω) Ψ‖) ≤ e * (2 * (1 + e) + e) := by
    gcongr
  unfold statDist
  calc 1 / 2 * ∑ o, |outDistQ (fun p : Cfg lv.B.L lv.B.Q =>
          (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
          ((∑ Ω with good Ω, Mh.W Ω) Ψ + (∑ Ω with ¬ good Ω, Mh.W Ω) Ψ) o -
          A.adaptLaw (embed M.ι sigmaT) o|
        ≤ 1 / 2 * ∑ o, (|outDistQ (fun p : Cfg lv.B.L lv.B.Q =>
          (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
          ((∑ Ω with good Ω, Mh.W Ω) Ψ + (∑ Ω with ¬ good Ω, Mh.W Ω) Ψ) o -
            outDistQ (fun p : Cfg lv.B.L lv.B.Q =>
              (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
              ((∑ Ω with good Ω, Mh.W Ω) Ψ) o| +
          |outDistQ (fun p : Cfg lv.B.L lv.B.Q =>
              (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
              ((∑ Ω with good Ω, Mh.W Ω) Ψ) o - A.adaptLaw (embed M.ι sigmaT) o|) := by
        gcongr with o
        exact abs_sub_le _ _ _
    _ ≤ 1 / 2 * (e * (2 * (1 + e) + e) + (2 * e + e ^ 2)) := by
        rw [sum_add_distrib]
        gcongr
        exact h1.trans hb
    _ = e * (2 + 2 * e) := by ring

end Glue

end QHam
