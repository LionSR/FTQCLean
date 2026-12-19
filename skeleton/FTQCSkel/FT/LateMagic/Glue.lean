/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.DistReflag
import FTQCLean.FT.Hamiltonian.DistGlue
import FTQCLean.FT.Coherent.InjectGlue
import FTQCSkel.FT.LateMagic.Composite

/-!
# Gluing the slices under feed-forward, for the composite along a schedule

Theorem 15.5 as a statistical distance from the slices of a model with feed-forward (Gottesman,
Section 15.4, eq. (15.108)), for levels of the composite `LateMagic.compW` listed along a
schedule: the statements of `QHam.statDist_le_of_qlaw` and `QCohU.statDist_le_of_qlawF`. The
ideal law is that of the consumer on perfect magic states.
-/

open Matrix Finset

namespace LateMagic

open Matrix Finset
open QCoh CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit MTower QFF MInj DistillTower
open QCoh CSSTower HTower STower CoherentTower MTower QHam
open QCoh CSSTower HTower STower ATower CoherentTower NonMarkovianModel MTower QFF MInj DistillTower QHam
open QHam QCohU MInj


section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **Freezing the consumer's part is causal.** -/
theorem isCausalMap_freeze (f : A.C.L → Bool) : IsCausalMap (compW A M F Ts) (freeze A M F f) := by
  intro n κ κ' h i hi
  rcases i with x | x | x
  · exact h _ hi
  · exact h _ hi
  · rfl

end

section

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  {A : FCircuit Out} {M : MInj.MagicIn A Rm} {F : Fac} {Ts : Sched (DistillTower.compW A M F)} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {lv : ILevel (compW A M F Ts)} {r : ℕ}

omit [Fintype Out] [DecidableEq Out] in
/-- **The mass of a frozen model**: under the factorization of the slices, the squared norm of
the good part of the model frozen at the consumer's branch `f` is the total weight of `f`, the
sum over the factory parts `x` of the weight of the slice with factory part `x` and consumer's
part `f`. -/
theorem norm_sq_good_freeze (hg : IGood (compW A M F Ts) lv) (Mh : FFHamModel lv H r)
    (good : Finset lv.B.L → Prop) [DecidablePred good] (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H)
    (a : ((compW A M F Ts).C.L → Bool) → ℝ)
    (hfac : ∀ κ' κ, fac A M F κ = fac A M F κ' →
      qlaw Mh good Ψ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a κ')
    (f : A.C.L → Bool) :
    ‖(∑ Ω with good Ω,
        (Mh.withCtrl (freeze A M F f) (isCausalMap_freeze A M F Ts f)).W Ω) Ψ‖ ^ 2 =
      ∑ x, a ((recSplit A M F).symm (x, f)) := by
  rw [norm_sq_good_eq_sum_qlaw (igood_withCtrl hg (isCausalMap_freeze A M F Ts f))]
  have e : ∀ κ, qlaw (Mh.withCtrl (freeze A M F f) (isCausalMap_freeze A M F Ts f)) good Ψ κ κ =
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

end

section

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  {A : FCircuit Out} {M : MInj.MagicIn A Rm} {F : Fac} {Ts : Sched (DistillTower.compW A M F)} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {lv : ILevel (compW A M F Ts)} {r : ℕ}

/-- **The good part is the ideal law reweighted by branch**: under the factorization of the
slices and the bad bounds of the frozen models, the outcome law of the good part is within
`2 e + e ^ 2` (in total variation, unnormalized) of the ideal law of the consumer. -/
theorem sum_abs_good_sub_adaptLaw_le (hg : IGood (compW A M F Ts) lv) (Mh : FFHamModel lv H r)
    (good : Finset lv.B.L → Prop) [DecidablePred good] {Ψ : StateSp (Cfg lv.B.L lv.B.Q) H}
    (hΨ : ‖Ψ‖ = 1) {e : ℝ}
    (hbadF : ∀ f : A.C.L → Bool, ‖∑ Ω with ¬ good Ω,
      (Mh.withCtrl (freeze A M F f) (isCausalMap_freeze A M F Ts f)).W Ω‖ ≤ e)
    (hfac : ∀ κ', ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlaw Mh good Ψ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a) :
    ∑ x, |outDistQ (fun p => (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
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
    exact abs_norm_sq_good_sub_one_le (igood_withCtrl hg (isCausalMap_freeze A M F Ts f)) _ good hΨ
      (hbadF f)
  have hout : ∀ x, outDistQ (fun p => (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
      ((∑ Ω with good Ω, Mh.W Ω) Ψ) x = ∑ f, if A.C.readout f = x then
        pA A M f f * ∑ y, a ((recSplit A M F).symm (y, f)) else 0 := fun x => by
    have h1 := outDistQ_comp (fun p : Cfg lv.B.L lv.B.Q => lv.dec (regRec lv.B.prog p.1))
      (compW A M F Ts).C.readout ((∑ Ω with good Ω, Mh.W Ω) Ψ) x
    rw [h1]
    rw [sum_congr rfl fun κ _ => by rw [outDistQ_dec_good hg, ha κ κ rfl],
      ← (recSplit A M F).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun f _ => ?_
    change ∑ y, (if A.C.readout f = x then pA A M f f * a ((recSplit A M F).symm (y, f))
      else 0) = _
    split_ifs
    · exact (mul_sum _ _ _).symm
    · exact sum_const_zero
  calc ∑ x, |outDistQ (fun p => (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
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

end

section

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  {A : FCircuit Out} {M : MInj.MagicIn A Rm} {F : Fac} {Ts : Sched (DistillTower.compW A M F)} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {lv : ILevel (compW A M F Ts)} {r : ℕ}

/-- **Theorem 15.5 as a statistical distance, from the slices** (gluing under feed-forward).
Let a model with feed-forward of a level of the composite circuit start in a normalized state,
and let `good` be a property of fault paths such that:
* the bad part of the model, and of each of its models frozen at a consumer's branch, has
  operator norm at most `e`;
* on the records with the factory part of `κ'`, the decoded law of the good part of every slice
  `κ'` is the consumer's law of the flags of `κ'` times a weight.
Then the outcome law is within statistical distance `e (2 + 2 e)` of the ideal law of the
consumer on perfect `|T⟩` states. -/
theorem statDist_le_of_qlaw (hg : IGood (compW A M F Ts) lv) (Mh : FFHamModel lv H r)
    (good : Finset lv.B.L → Prop) [DecidablePred good] {Ψ : StateSp (Cfg lv.B.L lv.B.Q) H}
    (hΨ : ‖Ψ‖ = 1) {e : ℝ} (hbad : ‖∑ Ω with ¬ good Ω, Mh.W Ω‖ ≤ e)
    (hbadF : ∀ f : A.C.L → Bool, ‖∑ Ω with ¬ good Ω,
      (Mh.withCtrl (freeze A M F f) (isCausalMap_freeze A M F Ts f)).W Ω‖ ≤ e)
    (hfac : ∀ κ', ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlaw Mh good Ψ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a) :
    statDist (outDistQ (fun p => (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
        (Mh.evolution Ψ)) (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) := by
  obtain ⟨hB, hG1, -⟩ := norm_good_bounds hg Mh good hΨ hbad
  have he : 0 ≤ e := (norm_nonneg _).trans hB
  have hn := norm_evolution_eq_one hg Mh hΨ
  rw [evolution_apply_eq_good_add_bad Mh good] at hn ⊢
  have h1 := sum_abs_outDistQ_add_sub_le
    (fun p : Cfg lv.B.L lv.B.Q => (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
    ((∑ Ω with good Ω, Mh.W Ω) Ψ) ((∑ Ω with ¬ good Ω, Mh.W Ω) Ψ)
  have h2 := sum_abs_good_sub_adaptLaw_le hg Mh good hΨ hbadF hfac
  have hb : ‖(∑ Ω with ¬ good Ω, Mh.W Ω) Ψ‖ * (2 * ‖(∑ Ω with good Ω, Mh.W Ω) Ψ‖ +
      ‖(∑ Ω with ¬ good Ω, Mh.W Ω) Ψ‖) ≤ e * (2 * (1 + e) + e) := by
    gcongr
  unfold statDist
  calc 1 / 2 * ∑ o, |outDistQ (fun p : Cfg lv.B.L lv.B.Q =>
          (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
          ((∑ Ω with good Ω, Mh.W Ω) Ψ + (∑ Ω with ¬ good Ω, Mh.W Ω) Ψ) o -
          A.adaptLaw (embed M.ι sigmaT) o|
        ≤ 1 / 2 * ∑ o, (|outDistQ (fun p : Cfg lv.B.L lv.B.Q =>
          (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
          ((∑ Ω with good Ω, Mh.W Ω) Ψ + (∑ Ω with ¬ good Ω, Mh.W Ω) Ψ) o -
            outDistQ (fun p : Cfg lv.B.L lv.B.Q =>
              (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
              ((∑ Ω with good Ω, Mh.W Ω) Ψ) o| +
          |outDistQ (fun p : Cfg lv.B.L lv.B.Q =>
              (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
              ((∑ Ω with good Ω, Mh.W Ω) Ψ) o - A.adaptLaw (embed M.ι sigmaT) o|) := by
        gcongr with o
        exact abs_sub_le _ _ _
    _ ≤ 1 / 2 * (e * (2 * (1 + e) + e) + (2 * e + e ^ 2)) := by
        rw [sum_add_distrib]
        gcongr
        exact h1.trans hb
    _ = e * (2 + 2 * e) := by ring

end

section

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  {A : FCircuit Out} {M : MInj.MagicIn A Rm} {F : Fac} {Ts : Sched (DistillTower.compW A M F)} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Nontrivial H] {lv : ILevel (compW A M F Ts)} {q : ℝ}

omit [Fintype Out] [DecidableEq Out] [Nontrivial H] in
/-- **The mass of a frozen noise**: under the factorization of the slices, the squared norm of
the good part of the noise frozen at the consumer's branch `f` is the total weight of `f`, the
sum over the factory parts `x` of the weight of the slice with factory part `x` and consumer's
part `f`. -/
theorem norm_sq_goodF_freeze (hg : IGood (compW A M F Ts) lv) (N : FFNoise lv H q)
    (good : Finset lv.B.L → Prop) [DecidablePred good] (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H)
    (a : ((compW A M F Ts).C.L → Bool) → ℝ)
    (hfac : ∀ κ' κ, fac A M F κ = fac A M F κ' →
      qlawF N good Ψ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a κ')
    (f : A.C.L → Bool) :
    ‖(∑ Ω with good Ω,
        (N.withCtrl (freeze A M F f) (isCausalMap_freeze A M F Ts f)).pathOp Ω) Ψ‖ ^ 2 =
      ∑ x, a ((recSplit A M F).symm (x, f)) := by
  rw [norm_sq_good_eq_sum_qlawF (igood_withCtrl hg (isCausalMap_freeze A M F Ts f))]
  have e : ∀ κ, qlawF (N.withCtrl (freeze A M F f) (isCausalMap_freeze A M F Ts f)) good Ψ κ κ =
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

end

section

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  {A : FCircuit Out} {M : MInj.MagicIn A Rm} {F : Fac} {Ts : Sched (DistillTower.compW A M F)} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Nontrivial H] {lv : ILevel (compW A M F Ts)} {q : ℝ}

/-- **The good part is the ideal law reweighted by branch**: under the factorization of the
slices and the bad bounds of the frozen noises, the outcome law of the good part is within
`2 e + e ^ 2` (in total variation, unnormalized) of the ideal law of the consumer. -/
theorem sum_abs_goodF_sub_adaptLaw_le (hg : IGood (compW A M F Ts) lv) (N : FFNoise lv H q)
    (hN : ∀ κ, (N.N κ).IsIsometric) (good : Finset lv.B.L → Prop) [DecidablePred good]
    {Ψ : StateSp (Cfg lv.B.L lv.B.Q) H} (hΨc : ClearOff (fun _ => False) Ψ) (hΨ : ‖Ψ‖ = 1) {e : ℝ}
    (hbadF : ∀ f : A.C.L → Bool, ‖∑ Ω with ¬ good Ω,
      (N.withCtrl (freeze A M F f) (isCausalMap_freeze A M F Ts f)).pathOp Ω‖ ≤ e)
    (hfac : ∀ κ', ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlawF N good Ψ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a) :
    ∑ x, |outDistQ (fun p => (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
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
    exact abs_norm_sq_goodF_sub_one_le (igood_withCtrl hg (isCausalMap_freeze A M F Ts f))
      (N.withCtrl (freeze A M F f) (isCausalMap_freeze A M F Ts f))
      (fun κ => hN (freeze A M F f κ)) good hΨc hΨ (hbadF f)
  have hout : ∀ x, outDistQ (fun p => (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
      ((∑ Ω with good Ω, N.pathOp Ω) Ψ) x = ∑ f, if A.C.readout f = x then
        pA A M f f * ∑ y, a ((recSplit A M F).symm (y, f)) else 0 := fun x => by
    have h1 := outDistQ_comp (fun p : Cfg lv.B.L lv.B.Q => lv.dec (regRec lv.B.prog p.1))
      (compW A M F Ts).C.readout ((∑ Ω with good Ω, N.pathOp Ω) Ψ) x
    rw [h1]
    rw [sum_congr rfl fun κ _ => by rw [outDistQ_dec_goodF hg, ha κ κ rfl],
      ← (recSplit A M F).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun f _ => ?_
    change ∑ y, (if A.C.readout f = x then pA A M f f * a ((recSplit A M F).symm (y, f))
      else 0) = _
    split_ifs
    · exact (mul_sum _ _ _).symm
    · exact sum_const_zero
  calc ∑ x, |outDistQ (fun p => (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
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

end

section

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  {A : FCircuit Out} {M : MInj.MagicIn A Rm} {F : Fac} {Ts : Sched (DistillTower.compW A M F)} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Nontrivial H] {lv : ILevel (compW A M F Ts)} {q : ℝ}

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
theorem statDist_le_of_qlawF (hg : IGood (compW A M F Ts) lv) (N : FFNoise lv H q)
    (hN : ∀ κ, (N.N κ).IsIsometric) (good : Finset lv.B.L → Prop) [DecidablePred good]
    {Ψ : StateSp (Cfg lv.B.L lv.B.Q) H} (hΨc : ClearOff (fun _ => False) Ψ) (hΨ : ‖Ψ‖ = 1)
    {e : ℝ} (hbad : ‖∑ Ω with ¬ good Ω, N.pathOp Ω‖ ≤ e)
    (hbadF : ∀ f : A.C.L → Bool, ‖∑ Ω with ¬ good Ω,
      (N.withCtrl (freeze A M F f) (isCausalMap_freeze A M F Ts f)).pathOp Ω‖ ≤ e)
    (hfac : ∀ κ', ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlawF N good Ψ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a) :
    statDist (outDistQ (fun p => (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
        (N.evolution Ψ)) (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) := by
  obtain ⟨hB, hG1, -⟩ := norm_goodF_bounds hg N hN good hΨc hΨ hbad
  have he : 0 ≤ e := (norm_nonneg _).trans hB
  have hn := norm_evolutionF_eq_one hg N hN hΨc hΨ
  rw [evolutionF_apply_eq_good_add_bad hg N good] at hn ⊢
  have h1 := sum_abs_outDistQ_add_sub_le
    (fun p : Cfg lv.B.L lv.B.Q => (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
    ((∑ Ω with good Ω, N.pathOp Ω) Ψ) ((∑ Ω with ¬ good Ω, N.pathOp Ω) Ψ)
  have h2 := sum_abs_goodF_sub_adaptLaw_le hg N hN good hΨc hΨ hbadF hfac
  have hb : ‖(∑ Ω with ¬ good Ω, N.pathOp Ω) Ψ‖ * (2 * ‖(∑ Ω with good Ω, N.pathOp Ω) Ψ‖ +
      ‖(∑ Ω with ¬ good Ω, N.pathOp Ω) Ψ‖) ≤ e * (2 * (1 + e) + e) := by
    gcongr
  unfold statDist
  calc 1 / 2 * ∑ o, |outDistQ (fun p : Cfg lv.B.L lv.B.Q =>
          (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
          ((∑ Ω with good Ω, N.pathOp Ω) Ψ + (∑ Ω with ¬ good Ω, N.pathOp Ω) Ψ) o -
          A.adaptLaw (embed M.ι sigmaT) o|
        ≤ 1 / 2 * ∑ o, (|outDistQ (fun p : Cfg lv.B.L lv.B.Q =>
          (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
          ((∑ Ω with good Ω, N.pathOp Ω) Ψ + (∑ Ω with ¬ good Ω, N.pathOp Ω) Ψ) o -
            outDistQ (fun p : Cfg lv.B.L lv.B.Q =>
              (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
              ((∑ Ω with good Ω, N.pathOp Ω) Ψ) o| +
          |outDistQ (fun p : Cfg lv.B.L lv.B.Q =>
              (compW A M F Ts).C.readout (lv.dec (regRec lv.B.prog p.1)))
              ((∑ Ω with good Ω, N.pathOp Ω) Ψ) o - A.adaptLaw (embed M.ι sigmaT) o|) := by
        gcongr with o
        exact abs_sub_le _ _ _
    _ ≤ 1 / 2 * (e * (2 * (1 + e) + e) + (2 * e + e ^ 2)) := by
        rw [sum_add_distrib]
        gcongr
        exact h1.trans hb
    _ = e * (2 + 2 * e) := by ring

end

end LateMagic
