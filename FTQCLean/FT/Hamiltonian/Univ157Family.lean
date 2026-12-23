/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.DistGlue
import FTQCLean.FT.Hamiltonian.DistFactor

/-!
# Families of fault-path operators of a circuit with classical feed-forward

Lemma 15.7 (p. 312) is about fault-path operators `W Φ` that perform the ideal circuit outside `Φ`
(eqs. (15.59) and (15.60)) and are locally bounded (eq. (15.61)). A universal circuit consumes
magic states and applies Clifford corrections that depend on earlier outcomes, so its ideal
circuit depends on the record: a level `lv : MTower.ILevel A` has one Clifford circuit
`lv.slice κ` for every logical record `κ`. A family for such a level consists of operators
`W κ Φ`, one family for every record; the operator with feed-forward is, at a configuration, the
one of the record decoded from the configuration (`QHam.ffFam`).

The family with feed-forward does not determine by itself the operators of the records that are
not decoded, and the good part of one record is normalized only together with the other records.
The hypotheses are therefore asked for every controller that reads the record through a causal map
`g` (`QHam.IsCausalMap`), the identity for the circuit itself; the map that freezes a part of the
record is another example. The Hamiltonian models of Definition 15.2 with feed-forward satisfy
them (`QHam.FFHamModel.isFFFaultFamily_fam`).

## Main definitions

* `QHam.glueL`: a family of operators glued along a function of the configuration.
* `QHam.ffFam`: the fault-path operator with feed-forward of a family.
* `QHam.IsFFFaultFamily`: locally bounded families of fault-path operators of a level.
* `QHam.FFHamModel.fam`: the family of a Hamiltonian model with feed-forward.

## Main statements

* `QHam.FFHamModel.isFFFaultFamily_fam`: **Lemma 15.6 with feed-forward**: a Hamiltonian model
  gives such a family.
* `QHam.outDistQ_dec_ffFam`: causality of the decoded record.
* `QHam.statDist_ffFam_le_of_qlawW`: the outcome distribution from the laws of the records.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7 (p. 312), eqs. (15.59)-(15.61);
Section 13.2 for corrections that depend on measurement outcomes.
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit MTower
  QFF MInj DistillTower

/-! ### Gluing -/

section Glue

variable {X K : Type} {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **A family of operators glued along a function `f` of the configuration**: the component at
`p` is that of the operator with the label `f p`. -/
noncomputable def glueL (f : X → K) (W : K → H₀ →L[ℂ] StateSp X H) : H₀ →L[ℂ] StateSp X H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : X => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun p : X => PiLp.proj (𝕜 := ℂ) 2 (fun _ : X => H) p ∘L W (f p)

theorem glueL_apply (f : X → K) (W : K → H₀ →L[ℂ] StateSp X H) (h₀ : H₀) (p : X) :
    glueL f W h₀ p = W (f p) h₀ p := by
  simp [glueL]

end Glue

/-! ### Families with feed-forward -/

variable {Out : Type} {A : FCircuit Out} {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The fault-path operators with feed-forward of a family of operators for every record**, with
a controller that reads the record through `g`: at a configuration, the operator of the record
`g κ`, where `κ` is the logical record decoded from the configuration. For `g = id` it is the
operator of the level itself. -/
noncomputable def ffFam (lv : ILevel A) (g : (A.C.L → Bool) → A.C.L → Bool)
    (W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (Φ : Finset lv.B.L) : H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H :=
  glueL (fun p => (lv.withCtrl g).dec (regRec lv.B.prog p.1)) fun κ => W (g κ) Φ

theorem ffFam_apply (lv : ILevel A) (g : (A.C.L → Bool) → A.C.L → Bool)
    (W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (Φ : Finset lv.B.L) (h₀ : H₀) (p : Cfg lv.B.L lv.B.Q) :
    ffFam lv g W Φ h₀ p = W (g ((lv.withCtrl g).dec (regRec lv.B.prog p.1))) Φ h₀ p :=
  glueL_apply _ _ _ _

/-- A sum of fault-path operators with feed-forward, at a configuration. -/
theorem sum_ffFam_apply (lv : ILevel A) (g : (A.C.L → Bool) → A.C.L → Bool)
    (W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (s : Finset (Finset lv.B.L)) (h₀ : H₀) (p : Cfg lv.B.L lv.B.Q) :
    (∑ Φ ∈ s, ffFam lv g W Φ) h₀ p =
      (∑ Φ ∈ s, W (g ((lv.withCtrl g).dec (regRec lv.B.prog p.1))) Φ) h₀ p := by
  rw [_root_.sum_apply, _root_.sum_apply, sum_apply_X, sum_apply_X]
  exact sum_congr rfl fun Φ _ => ffFam_apply lv g W Φ h₀ p

/-- **A locally bounded family of fault-path operators of a level with feed-forward**, from the
register `φ` on the qubits, with the rate `p` (Gottesman, the hypotheses of Lemma 15.7,
eqs. (15.59)-(15.61), for a circuit whose gates depend on the record): for every record `κ` the
operator `W κ Φ` performs the circuit of the record ideally outside `Φ`, and for every controller
that reads the record through a causal map the sums of the operators with feed-forward over the
fault paths through a set `S` have norm at most the product of the rates over `S`. No Hamiltonian
is involved. -/
structure IsFFFaultFamily (lv : ILevel A) (φ : (lv.B.Q → F2) → ℂ)
    (W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (p : lv.B.L → ℝ) : Prop where
  mem : ∀ (κ : A.C.L → Bool) (Φ : Finset lv.B.L) (h₀ : H₀),
    W κ Φ h₀ ∈ QRead.runSpanF (H := H) (lv.slice κ) Φ (QRead.cfgOf φ) lv.B.prog
  bound : ∀ g, IsCausalMap A g → IsLocallyBounded (ffFam lv g W) p

/-! ### The families of Hamiltonian models -/

section Ham

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The register `φ` with a state of the bath**, the record clear, as an operator from the
states of the bath. -/
noncomputable def regI (L : Type) {Q : Type} [Fintype L] [DecidableEq L] [Fintype Q]
    [DecidableEq Q] (φ : (Q → F2) → ℂ) : H →L[ℂ] StateSp (Cfg L Q) H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Cfg L Q => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun p : Cfg L Q => QRead.cfgOf φ p • ContinuousLinearMap.id ℂ H

omit [CompleteSpace H] in
theorem regI_apply (L : Type) {Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    (φ : (Q → F2) → ℂ) (h : H) : regI L φ h = vec 0 φ h := by
  rw [QRead.vec_eq_tensV]
  ext p
  simp [regI, tensV_apply]

/-- **The fault-path operators of a Hamiltonian model with feed-forward**, one family for every
record, on the initial states of the bath and with the register `φ`. -/
noncomputable def FFHamModel.fam {lv : ILevel A} {r : ℕ} (M : FFHamModel lv H r)
    (φ : (lv.B.Q → F2) → ℂ) (κ : A.C.L → Bool) (Φ : Finset lv.B.L) :
    H →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H :=
  (M.slice κ).W Φ ∘L regI lv.B.L φ

/-- **The fault-path operators with feed-forward of the family of a model** are those of the
model with the controller reading the record through `g`. -/
theorem FFHamModel.ffFam_fam {lv : ILevel A} (hg : IGood A lv) {r : ℕ} (M : FFHamModel lv H r)
    (φ : (lv.B.Q → F2) → ℂ) {g : (A.C.L → Bool) → A.C.L → Bool} (hc : IsCausalMap A g)
    (Φ : Finset lv.B.L) : ffFam lv g (M.fam φ) Φ = (M.withCtrl g hc).W Φ ∘L regI lv.B.L φ := by
  ext h₀ p
  rw [ffFam_apply, ContinuousLinearMap.comp_apply,
    (M.withCtrl g hc).W_apply (igood_withCtrl hg hc)]
  rfl

/-- The total operator with feed-forward of the family of a model is its evolution. -/
theorem FFHamModel.sum_ffFam_fam {lv : ILevel A} (hg : IGood A lv) {r : ℕ} (M : FFHamModel lv H r)
    (φ : (lv.B.Q → F2) → ℂ) {g : (A.C.L → Bool) → A.C.L → Bool} (hc : IsCausalMap A g) (h₀ : H) :
    (∑ Φ, ffFam lv g (M.fam φ) Φ) h₀ = (M.withCtrl g hc).evolution (vec 0 φ h₀) := by
  rw [← (M.withCtrl g hc).sum_W, _root_.sum_apply, _root_.sum_apply]
  refine sum_congr rfl fun Φ _ => ?_
  rw [M.ffFam_fam hg φ hc, ContinuousLinearMap.comp_apply, regI_apply]

/-- **A Hamiltonian model with feed-forward gives a locally bounded family** (Lemma 15.6): with
coupling terms of norm at most `η`, at most `m` of them at each location, and a normalized
register `φ`, the rate is `m η`. -/
theorem FFHamModel.isFFFaultFamily_fam {lv : ILevel A} (hg : IGood A lv) {r : ℕ}
    (M : FFHamModel lv H r) {φ : (lv.B.Q → F2) → ℂ} (hφ : ∑ y, ‖φ y‖ ^ 2 = 1) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m) :
    IsFFFaultFamily lv φ (M.fam φ) fun _ => m * η := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  refine ⟨fun κ Φ h₀ => ?_, fun g hc S => ?_⟩
  · rw [FFHamModel.fam, ContinuousLinearMap.comp_apply, regI_apply]
    exact HamModel.W_mem_runSpanF (M.slice κ) Φ φ h₀
  · have hI : ‖(regI lv.B.L φ : H →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h₀ => ?_
      have h1 := QRead.norm_vec_zero (L := lv.B.L) φ h₀
      rw [hφ, one_mul] at h1
      rw [regI_apply, one_mul]
      exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1).le
    have e : ∑ Φ with S ⊆ Φ, ffFam lv g (M.fam φ) Φ =
        (∑ Φ with S ⊆ Φ, (M.withCtrl g hc).W Φ) ∘L regI lv.B.L φ := by
      ext1 h₀
      rw [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.sum_apply]
      exact sum_congr rfl fun Φ _ => by rw [M.ffFam_fam hg φ hc, ContinuousLinearMap.comp_apply]
    rw [e]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hI).trans ?_)
    refine ((M.withCtrl g hc).isLocallyBounded_W (igood_withCtrl hg hc) hη S).trans
      (prod_le_prod₀ (fun _ _ => by positivity) fun l _ => ?_)
    have : (locCount (M.withCtrl g hc).cloc (M.withCtrl g hc).steps (some l) : ℝ) ≤ m := by
      exact_mod_cast hm l
    exact mul_le_mul_of_nonneg_right this hη0

end Ham

/-! ### The laws of the records -/

section Law

variable {lv : ILevel A}

/-- **The decoded law of the good part of a record**: the probability that the good part of the
family of the record `κ'` gives the logical record `κ`, decoded with the decoder of `κ'`. -/
noncomputable def qlawW
    (W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (good : Finset lv.B.L → Prop) [DecidablePred good] (h₀ : H₀) (κ' κ : A.C.L → Bool) : ℝ :=
  outDistQ (readQ (lv.slice κ')) ((∑ Φ with good Φ, W κ' Φ) h₀) κ

/-- **Causality of the good part**: the probability that the good part with feed-forward decodes
to `κ` is the probability that the good part of the record `g κ` gives `κ`. -/
theorem outDistQ_dec_ffFam (hg : IGood A lv) {g : (A.C.L → Bool) → A.C.L → Bool}
    (hc : IsCausalMap A g)
    (W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (good : Finset lv.B.L → Prop) [DecidablePred good] (h₀ : H₀) (κ : A.C.L → Bool) :
    outDistQ (fun p => (lv.withCtrl g).dec (regRec lv.B.prog p.1))
        ((∑ Φ with good Φ, ffFam lv g W Φ) h₀) κ = qlawW W good h₀ (g κ) κ := by
  have hiff := fun p : Cfg lv.B.L lv.B.Q =>
    ILevel.roK_eq_iff (igood_withCtrl hg hc) (regRec lv.B.prog p.1) κ
  unfold outDistQ qlawW
  refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun p hp => ?_
  · change _ = κ ↔ lv.roK (g κ) (regRec lv.B.prog p.1) = κ
    exact eq_comm.trans (hiff p).symm
  · have hp' : (lv.withCtrl g).dec (regRec lv.B.prog p.1) = κ :=
      ((hiff p).mp (mem_filter.mp hp).2).symm
    rw [sum_ffFam_apply, hp']

/-- **The squared norm of the good part with feed-forward** is the sum over the logical records of
the decoded laws of the good parts of the records. -/
theorem norm_sq_ffFam_eq_sum_qlawW (hg : IGood A lv) {g : (A.C.L → Bool) → A.C.L → Bool}
    (hc : IsCausalMap A g)
    (W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (good : Finset lv.B.L → Prop) [DecidablePred good] (h₀ : H₀) :
    ‖(∑ Φ with good Φ, ffFam lv g W Φ) h₀‖ ^ 2 = ∑ κ, qlawW W good h₀ (g κ) κ := by
  rw [← sum_outDistQ (fun p => (lv.withCtrl g).dec (regRec lv.B.prog p.1))]
  exact sum_congr rfl fun κ _ => outDistQ_dec_ffFam hg hc W good h₀ κ

/-- **A normalized sum splits into a good part of norm close to one and a small bad part.** -/
theorem norm_filter_bounds {Loc : Type*} [Fintype Loc] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (W : Loc → H₀ →L[ℂ] E) (good : Loc → Prop) [DecidablePred good] {h₀ : H₀}
    (hn : ‖(∑ Φ, W Φ) h₀‖ = 1) {e : ℝ} (hbad : ‖(∑ Φ with ¬ good Φ, W Φ) h₀‖ ≤ e) :
    ‖(∑ Φ with good Φ, W Φ) h₀‖ ≤ 1 + e ∧ |‖(∑ Φ with good Φ, W Φ) h₀‖ ^ 2 - 1| ≤
      2 * e + e ^ 2 := by
  have hs : (∑ Φ, W Φ) h₀ =
      (∑ Φ with good Φ, W Φ) h₀ + (∑ Φ with ¬ good Φ, W Φ) h₀ := by
    rw [← _root_.add_apply, sum_filter_add_sum_filter_not]
  rw [hs] at hn
  have h1 := norm_add_le ((∑ Φ with good Φ, W Φ) h₀) ((∑ Φ with ¬ good Φ, W Φ) h₀)
  have h2 := norm_sub_le ((∑ Φ with good Φ, W Φ) h₀ + (∑ Φ with ¬ good Φ, W Φ) h₀)
    ((∑ Φ with ¬ good Φ, W Φ) h₀)
  rw [add_sub_cancel_right, hn] at h2
  rw [hn] at h1
  have h3 := norm_nonneg ((∑ Φ with good Φ, W Φ) h₀)
  have h4 := norm_nonneg ((∑ Φ with ¬ good Φ, W Φ) h₀)
  refine ⟨by linarith, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

end Law

/-! ### Gluing the laws of the records -/

section Dist

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  {A : FCircuit Out} {M : MagicIn A Rm} {F : Fac} {lv : ILevel (compW A M F)}

omit [Fintype Out] [DecidableEq Out] in
/-- **The mass of a frozen family**: if the laws of the records factor, the squared norm of the
good part of the family frozen at the consumer's branch `f` is the total weight of `f`. -/
theorem norm_sq_ffFam_freeze (hg : IGood (compW A M F) lv)
    (W : ((compW A M F).C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (good : Finset lv.B.L → Prop) [DecidablePred good] (h₀ : H₀)
    (a : ((compW A M F).C.L → Bool) → ℝ)
    (hfac : ∀ κ' κ, fac A M F κ = fac A M F κ' →
      qlawW W good h₀ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a κ') (f : A.C.L → Bool) :
    ‖(∑ Φ with good Φ, ffFam lv (freeze A M F f) W Φ) h₀‖ ^ 2 =
      ∑ x, a ((recSplit A M F).symm (x, f)) := by
  rw [norm_sq_ffFam_eq_sum_qlawW hg (isCausalMap_freeze A M F f)]
  have e : ∀ κ, qlawW W good h₀ (freeze A M F f κ) κ =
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

/-- **The outcome distribution from the laws of the records.** Let `W` be a family of fault-path
operators for the records of a level of the composite circuit (a consumer of magic states with its
factories) and `good` a property of the fault paths such that, for the controller of the level and
for every controller with the consumer's part of the record frozen,
* the total operator with feed-forward has a normalized value at `h₀`;
* the bad part has norm at most `e` there;

and such that on the records with the factory part of `κ'` the law of the good part of every
record `κ'` is the consumer's law of the flags of `κ'` times a weight. Then the outcome
distribution is within statistical distance `e (2 + 2 e)` of the ideal distribution of the
consumer on perfect `|T⟩` states. -/
theorem statDist_ffFam_le_of_qlawW (hg : IGood (compW A M F) lv)
    (W : ((compW A M F).C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (good : Finset lv.B.L → Prop) [DecidablePred good] {h₀ : H₀} {e : ℝ}
    (hn : ∀ g, IsCausalMap (compW A M F) g → ‖(∑ Φ, ffFam lv g W Φ) h₀‖ = 1)
    (hbad : ∀ g, IsCausalMap (compW A M F) g → ‖(∑ Φ with ¬ good Φ, ffFam lv g W Φ) h₀‖ ≤ e)
    (hfac : ∀ κ', ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlawW W good h₀ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a) :
    statDist (outDistQ (fun p => (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
        ((∑ Φ, ffFam lv id W Φ) h₀)) (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) := by
  choose a ha using hfac
  set rd : Cfg lv.B.L lv.B.Q → Out :=
    fun p => (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)) with hrd
  have hpA : ∑ f, pA A M f f = 1 := by
    have h := sum_adaptLaw A (isDensity_embed M.inj isDensity_sigmaT)
    simp only [adaptLaw_eq_sum_pA] at h
    rw [sum_comm] at h
    simpa only [sum_ite_eq, mem_univ, ite_true] using h
  have hmass : ∀ f, |∑ y, a ((recSplit A M F).symm (y, f)) - 1| ≤ 2 * e + e ^ 2 := fun f => by
    have hf := isCausalMap_freeze A M F f
    rw [← norm_sq_ffFam_freeze hg W good h₀ a ha f]
    exact (norm_filter_bounds _ good (hn _ hf) (hbad _ hf)).2
  set G := (∑ Φ with good Φ, ffFam lv id W Φ) h₀ with hGdef
  set B := (∑ Φ with ¬ good Φ, ffFam lv id W Φ) h₀ with hBdef
  have hout : ∀ x, outDistQ rd G x = ∑ f, if A.C.readout f = x then
        pA A M f f * ∑ y, a ((recSplit A M F).symm (y, f)) else 0 := fun x => by
    have h1 := outDistQ_comp (fun p : Cfg lv.B.L lv.B.Q => lv.dec (regRec lv.B.prog p.1))
      (compW A M F).C.readout G x
    have h2 : ∀ κ, outDistQ (fun p : Cfg lv.B.L lv.B.Q => lv.dec (regRec lv.B.prog p.1)) G κ =
        qlawW W good h₀ κ κ := fun κ => outDistQ_dec_ffFam hg isCausalMap_id W good h₀ κ
    rw [hrd, h1]
    rw [sum_congr rfl fun κ _ => by rw [h2, ha κ κ rfl],
      ← (recSplit A M F).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun f _ => ?_
    change ∑ y, (if A.C.readout f = x then pA A M f f * a ((recSplit A M F).symm (y, f))
      else 0) = _
    split_ifs
    · exact (mul_sum _ _ _).symm
    · exact sum_const_zero
  have h2 : ∑ x, |outDistQ rd G x - A.adaptLaw (embed M.ι sigmaT) x| ≤ 2 * e + e ^ 2 :=
    calc ∑ x, |outDistQ rd G x - A.adaptLaw (embed M.ι sigmaT) x|
        = ∑ x, |∑ f, if A.C.readout f = x then
            pA A M f f * (∑ y, a ((recSplit A M F).symm (y, f)) - 1) else 0| := by
          refine sum_congr rfl fun x _ => congrArg abs ?_
          rw [hout, adaptLaw_eq_sum_pA, ← sum_sub_distrib]
          refine sum_congr rfl fun f _ => ?_
          split_ifs
          · ring
          · exact sub_zero 0
      _ ≤ ∑ x, ∑ f, if A.C.readout f = x then pA A M f f * (2 * e + e ^ 2) else 0 := by
          refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun f _ => ?_)
          split_ifs
          · rw [abs_mul, abs_of_nonneg (pA_nonneg A M f f)]
            exact mul_le_mul_of_nonneg_left (hmass f) (pA_nonneg A M f f)
          · exact abs_zero.le
      _ = 2 * e + e ^ 2 := by
          rw [sum_comm]
          simp only [sum_ite_eq, mem_univ, ite_true]
          rw [← sum_mul, hpA, one_mul]
  have hB : ‖B‖ ≤ e := hbad id isCausalMap_id
  have hG : ‖G‖ ≤ 1 + e := (norm_filter_bounds _ good (hn id isCausalMap_id) hB).1
  have he : 0 ≤ e := (norm_nonneg _).trans hB
  have hs : (∑ Φ, ffFam lv id W Φ) h₀ = G + B := by
    rw [hGdef, hBdef, ← _root_.add_apply, sum_filter_add_sum_filter_not]
  rw [hs]
  have h1 := sum_abs_outDistQ_add_sub_le rd G B
  have hb : ‖B‖ * (2 * ‖G‖ + ‖B‖) ≤ e * (2 * (1 + e) + e) := by gcongr
  unfold statDist
  calc 1 / 2 * ∑ o, |outDistQ rd (G + B) o - A.adaptLaw (embed M.ι sigmaT) o|
      ≤ 1 / 2 * ∑ o, (|outDistQ rd (G + B) o - outDistQ rd G o| +
          |outDistQ rd G o - A.adaptLaw (embed M.ι sigmaT) o|) := by
        gcongr with o
        exact abs_sub_le _ _ _
    _ ≤ 1 / 2 * (e * (2 * (1 + e) + e) + (2 * e + e ^ 2)) := by
        rw [sum_add_distrib]
        gcongr
        exact h1.trans hb
    _ = e * (2 + 2 * e) := by ring

end Dist

end QHam
