/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Model.Level
import FTQCLean.FT.Hamiltonian.Model.Runs

/-!
# The Hamiltonian noise model with classical feed-forward

A model of a level of a tower with feed-forward (`HamNoise.HamModel` on `HamNoise.levelData`)
contains one model for every logical record (`HamNoise.HamModel.slice`). This file proves that it
acts by the decoded record: at a configuration, its evolution and its fault-path operators are
those of the model of the record decoded from the configuration. There are two forms:

* for integrable terms, the condition under which the evolution exists as a Dyson series
  (`HamNoise.HamModel.IsRegular.W_apply`);
* for any dynamics of the bath and a coupling integrable in its interaction picture
  (`HamNoise.HamModel.bathW_apply`), so that nothing is assumed on the Hamiltonian of the bath.

The proof follows the time steps. The projection onto the configurations whose cells of the steps
before `j` are those of a register `c` (`HamNoise.HamModel.pastMat`) commutes with the generator
of the step `j` of the model of a record, since that generator writes cells of the step `j` only.
After this projection the terms of the step `j` are those of the record decoded from `c`, since the
control of a location reads cells of earlier steps only.

## Main statements

* `NonMarkovianModel.mul_dysonExp_eq_of_agree`: generators that agree after a projection commuting
  with one of them have the same evolution after it.
* `NonMarkovianModel.mul_dysonExp_eq_of_agree_steps`: the same over many time steps.
* `HamNoise.HamModel.IsRegular.evolution_apply`, `HamNoise.HamModel.IsRegular.W_apply`,
  `HamNoise.HamModel.bathW_apply`: the evolution and the fault-path operators act by the decoded
  record.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Lemma 15.6 (p. 309), eqs. (15.59)-(15.61); Section 13.2
for corrections that depend on measurement outcomes.
-/

open Matrix Finset MeasureTheory

namespace NonMarkovianModel

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

/-- **Generators that agree after a projection have the same evolution after it**, when the
projection commutes with one of them. -/
theorem mul_dysonExp_eq_of_agree {X Y : ℝ → A} {P : A} {T : ℝ} (hT : 0 ≤ T)
    (hX : IntervalIntegrable X volume 0 T) (hY : IntervalIntegrable Y volume 0 T)
    (hc : ∀ s ∈ Set.Ico 0 T, Commute P (Y s)) (h : ∀ s ∈ Set.Ico 0 T, P * X s = P * Y s) :
    P * dysonExp X T = P * dysonExp Y T := by
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ T := by simp [ae_iff, measure_singleton]
  have hint : ∀ {Z : ℝ → A}, IntervalIntegrable Z volume 0 T → ∀ n, ∀ t ∈ Set.Icc 0 T,
      P * dysonTerm Z (n + 1) t =
        ∫ s in (0 : ℝ)..t, P * ((-Complex.I) • (Z s * dysonTerm Z n s)) := by
    intro Z hZ n t ht
    rw [dysonTerm_succ]
    refine ((ContinuousLinearMap.mul ℂ A P).intervalIntegral_comp_comm
      (((intervalIntegrable_mul_dysonTerm hZ n).smul (-Complex.I)).mono_set ?_)).symm
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]
    exact Set.Icc_subset_Icc_right ht.2
  have key : ∀ n, ∀ t ∈ Set.Icc 0 T, P * dysonTerm X n t = P * dysonTerm Y n t := by
    intro n
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro t ht
      rw [hint hX n t ht, hint hY n t ht]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with s hsT hs
      rw [Set.uIoc_of_le ht.1] at hs
      have hs' : s ∈ Set.Ico 0 T := ⟨hs.1.le, lt_of_le_of_ne (hs.2.trans ht.2) hsT⟩
      rw [mul_smul_comm, mul_smul_comm, ← mul_assoc, h s hs', (hc s hs').eq, mul_assoc,
        ih s ⟨hs'.1, hs'.2.le⟩, ← mul_assoc, ← (hc s hs').eq, mul_assoc]
  rw [dysonExp, dysonExp, ← (summable_dysonTerm hX ⟨hT, le_rfl⟩).of_norm.tsum_mul_left,
    ← (summable_dysonTerm hY ⟨hT, le_rfl⟩).of_norm.tsum_mul_left]
  exact tsum_congr fun n => key n T ⟨hT, le_rfl⟩

/-- An element commuting with an integrable generator commutes with its evolution. -/
theorem commute_dysonExp {X : ℝ → A} {P : A} {T : ℝ} (hT : 0 ≤ T)
    (hX : IntervalIntegrable X volume 0 T) (hc : ∀ s ∈ Set.Ico 0 T, Commute P (X s)) :
    Commute P (dysonExp X T) := by
  have h := dysonExp_mem (S := Subalgebra.centralizer ℂ {P})
    (Subalgebra.coe_centralizer ℂ {P} ▸ Set.isClosed_centralizer _) hT hX
    fun s hs => (Subalgebra.mem_centralizer_iff ℂ).2 fun g hg => by
      rw [Set.mem_singleton_iff.1 hg]
      exact (hc s hs).eq
  exact (Subalgebra.mem_centralizer_iff ℂ).1 h P (Set.mem_singleton P)

/-- **Generators that agree step by step after finer and finer projections have the same evolution
after the last one**: during the step `j` they agree after `P j`, which commutes with one of them,
and `P (j + 1)` contains `P j`. -/
theorem mul_dysonExp_eq_of_agree_steps {X Y : ℝ → A} {P : ℕ → A} {T : ℕ}
    (hX : IntervalIntegrable X volume 0 T) (hY : IntervalIntegrable Y volume 0 T)
    (hP : ∀ j, P (j + 1) * P j = P (j + 1))
    (hc : ∀ j < T, ∀ s ∈ Set.Ico (0 : ℝ) 1, Commute (P j) (Y (j + s)))
    (h : ∀ j < T, ∀ s ∈ Set.Ico (0 : ℝ) 1, P j * X (j + s) = P j * Y (j + s)) :
    P T * dysonExp X T = P T * dysonExp Y T := by
  rw [dysonExp_eq_tprod T hX, dysonExp_eq_tprod T hY]
  set U : ℕ → A := fun j => dysonExp (fun s => X (j + s)) 1
  set V : ℕ → A := fun j => dysonExp (fun s => Y (j + s)) 1
  have hUV : ∀ n < T, P n * U n = P n * V n := fun n hn =>
    mul_dysonExp_eq_of_agree zero_le_one (intervalIntegrable_comp_natCast_add hX hn)
      (intervalIntegrable_comp_natCast_add hY hn) (hc n hn) (h n hn)
  have hV : ∀ n < T, Commute (P n) (V n) := fun n hn =>
    commute_dysonExp zero_le_one (intervalIntegrable_comp_natCast_add hY hn) (hc n hn)
  have hP' : ∀ n a, P (n + 1) * (P n * a) = P (n + 1) * a := fun n a => by rw [← mul_assoc, hP]
  have key : ∀ n ≤ T, P n * tprod U n = P n * tprod V n := by
    intro n
    induction n with
    | zero => exact fun _ => by rw [tprod_zero, tprod_zero]
    | succ n ih =>
      intro hn
      rw [tprod_succ, tprod_succ, ← hP' n (U n * _), ← mul_assoc (P n), hUV n hn, (hV n hn).eq,
        mul_assoc, ih (Nat.le_of_succ_le hn), ← mul_assoc (V n), ← (hV n hn).eq, mul_assoc, hP']
  exact key T le_rfl

end NonMarkovianModel

/-- An operator of the bath acts on the state of the bath at every configuration. -/
theorem QHam.matB_one_left_apply {X : Type} [Fintype X] [DecidableEq X] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (E : H →L[ℂ] H) (Ψ : CoherentTower.StateSp X H)
    (p : X) : matB 1 E Ψ p = E (Ψ p) := by
  simp [matB_apply, Matrix.one_apply]

namespace HamNoise.HamModel

open QHam QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit
  FaultPathExpansion MTower QFF

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
  {Out : Type} {A : FCircuit Out} {lv : ILevel A} {M : HamModel (levelData lv) H r}

/-- The models of the logical records of a model with integrable terms have integrable terms. -/
theorem IsRegular.slice (hM : M.IsRegular) (κ : A.C.L → Bool) : (M.slice κ).IsRegular where
  k_integrable l _ := hM.k_integrable l _
  HB_integrable := hM.HB_integrable
  hSB_integrable := hM.hSB_integrable

/-! ### The projection onto a past of the register -/

variable (M) in
/-- **The projection onto a past of the register**: the configurations whose cells of the locations
performed before the time step `j` have the values of the register `c`. -/
def pastMat (j : ℕ) (c : lv.B.L → Bool) : Matrix (Cfg lv.B.L lv.B.Q) (Cfg lv.B.L lv.B.Q) ℂ :=
  Matrix.diagonal fun p => if ∀ l, M.time l < j → p.1 l = c l then 1 else 0

/-- The projection commutes with the matrices that do not change the cells of earlier steps. -/
theorem commute_pastMat {j : ℕ} (c : lv.B.L → Bool)
    {T : Matrix (Cfg lv.B.L lv.B.Q) (Cfg lv.B.L lv.B.Q) ℂ}
    (hT : ∀ p p', T p p' ≠ 0 → ∀ l, M.time l < j → p'.1 l = p.1 l) :
    Commute (M.pastMat j c) T := by
  ext p p'
  rw [pastMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : T p p' = 0
  · rw [h, mul_zero, zero_mul]
  · have e : (∀ l, M.time l < j → p'.1 l = c l) ↔ ∀ l, M.time l < j → p.1 l = c l :=
      forall_congr' fun l => imp_congr_right fun hl => by rw [hT p p' h l hl]
    rw [mul_comm, if_congr e rfl rfl]

/-- The past before `j + 1` determines the past before `j`. -/
theorem pastMat_succ_mul (j : ℕ) (c : lv.B.L → Bool) :
    M.pastMat (j + 1) c * M.pastMat j c = M.pastMat (j + 1) c := by
  rw [pastMat, pastMat, Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  by_cases h : ∀ l, M.time l < j + 1 → p.1 l = c l
  · rw [ite_eq_left h, ite_eq_left fun l hl => h l (hl.trans j.lt_succ_self), one_mul]
  · rw [ite_eq_right h, zero_mul]

/-- The projection onto a past of the register, on a state. -/
theorem matB_pastMat_apply (j : ℕ) (c : lv.B.L → Bool) (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H)
    (p : Cfg lv.B.L lv.B.Q) (hp : ∀ l, M.time l < j → p.1 l = c l) :
    matB (M.pastMat j c) 1 Ψ p = Ψ p := by
  rw [matB_apply, sum_eq_single p (fun y _ hy => by
    rw [pastMat, Matrix.diagonal_apply_ne _ hy.symm, zero_smul]) (by simp), pastMat,
    Matrix.diagonal_apply_eq, ite_eq_left hp, one_smul]
  rfl

/-- The term of a location of the step `j` in the model of a record commutes with the projection
onto a past before `j`. -/
theorem commute_pastMat_term {j : ℕ} (c : lv.B.L → Bool) (κ : A.C.L → Bool) {l : lv.B.L}
    (hl : M.time l = j) (s : ℝ) : Commute (M.pastMat j c) ((M.slice κ).term l s) := by
  refine commute_pastMat c fun p p' h l' hl' => ?_
  have hp : (Function.update p.1 l (p'.1 l), p'.2) = p' := by
    by_contra hne
    exact h ((Cell.op_apply _ _ p p').trans (ite_eq_right hne))
  rw [← hp]
  exact Function.update_of_ne (fun e => hl'.ne ((congrArg M.time e).trans hl)) _ _

/-- The operators on the qubits commute with the projection onto a past of the register. -/
theorem commute_pastMat_of_mem_qubitAlg {j : ℕ} (c : lv.B.L → Bool) {S : Finset lv.B.Q}
    {T : Matrix (Cfg lv.B.L lv.B.Q) (Cfg lv.B.L lv.B.Q) ℂ} (hT : T ∈ qubitAlg lv.B.L S) :
    Commute (M.pastMat j c) T := by
  obtain ⟨N, -, rfl⟩ := hT
  refine commute_pastMat c fun p p' h l' _ => ?_
  have hp : (p.1, p'.2) = p' := by
    by_contra hne
    exact h ((Cell.op_apply _ _ p p').trans (ite_eq_right hne))
  rw [← hp]

/-- **On a past of the register the controlled term at a location of the step `j` is the term of
the decoded record**: the control reads cells of earlier steps only. -/
theorem pastMat_mul_term (hg : IGood A lv) {j : ℕ} (c : lv.B.L → Bool) {l : lv.B.L}
    (hl : M.time l = j) (s : ℝ) :
    M.pastMat j c * M.term l s =
      M.pastMat j c * (M.slice (lv.dec (regRec lv.B.prog c))).term l s := by
  ext p p'
  rw [pastMat, Matrix.diagonal_mul, Matrix.diagonal_mul]
  by_cases h : ∀ l, M.time l < j → p.1 l = c l
  · have e : pastSel l p.1 = fun i => lv.dec (regRec lv.B.prog c) i.val := by
      funext i
      rw [pastSel, selClear_eq hg, sel_congr hg l fun t ht => h t (((M.causal l).2 t ht).trans_eq
        hl), sel, trunc_apply_of_lt lv l _ i.property]
    refine congrArg _ ((Cell.op_apply _ _ p p').trans (Eq.trans ?_ (Cell.op_apply _ _ p p').symm))
    change (if _ then M.k l (pastSel l p.1) s _ _ else 0) = _
    rw [e]
    rfl
  · rw [ite_eq_right h, zero_mul, zero_mul]

/-- **On a past of the register the system Hamiltonian during the step `j` is that of the decoded
record.** -/
theorem pastMat_mul_HS (hg : IGood A lv) (j : ℕ) (c : lv.B.L → Bool) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    matB (M.pastMat j c) 1 * M.HS (j + s) =
      matB (M.pastMat j c) 1 * (M.slice (lv.dec (regRec lv.B.prog c))).HS (j + s) := by
  rw [M.HS_add j hs, HS_add _ j hs, mul_sum, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  exact (matB_mul _ _ _ _).trans ((congrArg (matB · _)
    (pastMat_mul_term hg c (mem_filter.1 hl).2 s)).trans (matB_mul _ _ _ _).symm)

/-- The generator of a time step of the model of a record commutes with the projection onto a past
of the register before this step. -/
theorem commute_pastMat_generator {j : ℕ} (hj : j < M.steps) (c : lv.B.L → Bool)
    (κ : A.C.L → Bool) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    Commute (matB (M.pastMat j c) 1)
      ((M.slice κ).HS (j + s) + matB 1 (M.HB (j + s)) + ∑ a, M.hSB a (j + s)) := by
  refine (Commute.add_right ?_ (commute_matB (Commute.one_right _) _)).add_right
    (Commute.sum_right _ _ _ fun a _ => ?_)
  · rw [HS_add _ j hs]
    exact Commute.sum_right _ _ _ fun l hl =>
      commute_matB (commute_pastMat_term c κ (mem_filter.1 hl).2 s) _
  · cases ha : M.cloc j a with
    | none =>
      rw [M.cloc_none j hj a ha s hs]
      exact Commute.zero_right _
    | some l =>
      exact commute_matB_tensAlg (fun _ hT => commute_pastMat_of_mem_qubitAlg c hT)
        ((M.cloc_some j hj a l ha).2 s hs)

/-! ### The evolution and the fault-path operators -/

/-- **The evolution with feed-forward acts by the decoded record**, for integrable terms: at a
configuration `p` it is the evolution of the model of the record decoded from the register
of `p`. -/
theorem IsRegular.evolution_apply (hM : M.IsRegular) (hg : IGood A lv)
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (p : Cfg lv.B.L lv.B.Q) :
    M.evolution Ψ p = (M.slice (lv.dec (regRec lv.B.prog p.1))).evolution Ψ p := by
  rcases subsingleton_or_nontrivial (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H) with hH | hH
  · exact congrArg (fun T : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H => T Ψ p) (Subsingleton.elim _ _)
  have h : matB (M.pastMat M.steps p.1) 1 * M.evolution = matB (M.pastMat M.steps p.1) 1 *
      (M.slice (lv.dec (regRec lv.B.prog p.1))).evolution :=
    mul_dysonExp_eq_of_agree_steps (P := fun j => matB (M.pastMat j p.1) 1)
      hM.intervalIntegrable_generator (hM.slice _).intervalIntegrable_generator
      (fun j => by rw [matB_mul, pastMat_succ_mul, mul_one])
      (fun j hj s hs => commute_pastMat_generator hj p.1 _ hs) fun j _ s hs => by
        rw [mul_add, mul_add, pastMat_mul_HS hg j p.1 hs, ← mul_add, ← mul_add]
        rfl
  have hp : ∀ T : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H,
      ((matB (M.pastMat M.steps p.1) 1 : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H) * T) Ψ p =
        T Ψ p :=
    fun T => matB_pastMat_apply _ p.1 (T Ψ) p fun _ _ => rfl
  rw [← hp, h, hp]

/-- **The fault-path operators with feed-forward act by the decoded record**, for integrable terms:
at a configuration `p`, the fault-path operator of `Φ` is that of the model of the record decoded
from the register of `p`. -/
theorem IsRegular.W_apply (hM : M.IsRegular) (hg : IGood A lv) (Φ : Finset lv.B.L)
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (p : Cfg lv.B.L lv.B.Q) :
    M.W Φ Ψ p = (M.slice (lv.dec (regRec lv.B.prog p.1))).W Φ Ψ p := by
  simp only [W, regW, FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, FunLike.coe_smul,
    Pi.smul_apply, WithLp.ofLp_smul]
  exact sum_congr rfl fun Ξ _ => congrArg _ ((hM.switched Ξ).evolution_apply hg Ψ p)

/-- **The same for any dynamics of the bath**, for operators `U s` as its evolution by itself,
whatever its Hamiltonian, and a coupling integrable in its interaction picture. -/
theorem bathW_apply {U : ℝ → H →L[ℂ] H} (hM : (M.interactionPicture U).IsRegular)
    (hg : IGood A lv) (Φ : Finset lv.B.L) (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H)
    (p : Cfg lv.B.L lv.B.Q) :
    M.bathW U Φ Ψ p = (M.slice (lv.dec (regRec lv.B.prog p.1))).bathW U Φ Ψ p := by
  refine (matB_one_left_apply _ _ p).trans (Eq.trans ?_ (matB_one_left_apply _ _ p).symm)
  exact congrArg (U M.steps) (hM.W_apply hg Φ Ψ p)

end HamNoise.HamModel
