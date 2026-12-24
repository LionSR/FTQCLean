/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RegAllFFModel
import FTQCLean.FT.Noise.HamiltonianClifford

/-!
# The Hamiltonian noise model on circuits with classical feed-forward

The models `QHam.FFHamModel lv H r` and `QHam.FFHamModelReg lv H r` of a level `lv` of a tower
with classically controlled gates are the general model `HamNoise.HamModel` of Definition 15.2 on
the data of the level: the first with terms continuous during each time step, the second with
integrable terms. Both statements are equivalences that keep the evolution of computer and bath.

The parameter of a location is the record of the logical outcomes of smaller rank than its owner,
which the noiseless classical computer decodes from the register; a term that depends causally on
the full logical record is a function of this parameter.

## Main definitions

* `HamNoise.Past lv l`: the logical outcomes on which the control of the location `l` depends.
* `HamNoise.levelData hg`: the data of a level.
* `HamNoise.ofILevel hg`: **the equivalence** of `QHam.FFHamModel lv H r` with the models on these
  data continuous during each time step.
* `HamNoise.ofILevelReg hg`: **the equivalence** of `QHam.FFHamModelReg lv H r` with the models on
  these data with integrable terms.

## Main statements

* `HamNoise.evolution_ofILevel`, `HamNoise.evolution_ofILevelReg`: the evolutions agree.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308); Section 13.2 for gates with corrections that depend on
measurement outcomes.
-/

open Matrix Finset MeasureTheory

namespace HamNoise

open QHam QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MTower QFF

variable {Out : Type} {A : FCircuit Out} {lv : ILevel A}

/-! ### The parameters of the control -/

section Control

variable (lv) in
/-- **The logical outcomes on which the control of a location depends**: those of smaller rank than
the owner of the location. -/
abbrev Past (l : lv.B.L) : Type :=
  {i : A.C.L // A.rk i < A.rk (lv.own l)} → Bool

/-- The logical record with given outcomes before a location, and zero elsewhere. -/
def pastExt (l : lv.B.L) (p : Past lv l) : A.C.L → Bool :=
  fun i => if h : A.rk i < A.rk (lv.own l) then p ⟨i, h⟩ else false

/-- The decision of the controller at a location, as a parameter. -/
noncomputable def pastSel (l : lv.B.L) (s : lv.B.L → Bool) : Past lv l :=
  fun i => sel lv l s i.val

/-- The outcomes before the location of the extended record are the given ones. -/
theorem pastExt_of_lt {l : lv.B.L} (p : Past lv l) {i : A.C.L} (h : A.rk i < A.rk (lv.own l)) :
    pastExt l p i = p ⟨i, h⟩ :=
  dite_eq_left h

/-- The extended record of the decision of the controller is the decision. -/
theorem pastExt_pastSel (l : lv.B.L) (s : lv.B.L → Bool) :
    pastExt l (pastSel l s) = sel lv l s := by
  funext i
  by_cases h : A.rk i < A.rk (lv.own l)
  · rw [pastExt_of_lt _ h, pastSel]
  · rw [pastExt, dite_eq_right h, sel, trunc, ite_eq_right h]

/-- The parameter of a location does not see its cell. -/
theorem cellInv_pastSel (hg : IGood A lv) (l : lv.B.L) : CellInv (pastSel (lv := lv) l) l :=
  fun s b => funext fun i => congrFun (cellInv_sel hg l s b) i.val

/-- The ideal instrument of a location depends only on the outcomes before the location. -/
theorem idealK_pastExt (hg : IGood A lv) (κ : A.C.L → Bool) (l : lv.B.L)
    (op : CSSTower.Op lv.B.Q) :
    idealK (lv.slice (pastExt l fun i => κ i.val)) (l, op) = idealK (lv.slice κ) (l, op) := by
  obtain ⟨h1, h2⟩ := hg.flags (pastExt l fun i => κ i.val) κ l fun i hi => pastExt_of_lt _ hi
  exact funext fun b => idealK_slice lv h1 h2 op b

/-- **The data of a level of a tower with feed-forward**: a location applies the ideal instrument
of the circuit of the logical record decoded from the register, and its control reads the outcomes
of the locations of smaller rank. -/
noncomputable abbrev levelData (hg : IGood A lv) : Interface :=
  cfgData lv.B (Past lv) (cellInv_pastSel hg)
    (fun l p => idealK (lv.slice (pastExt l p)) (l, opOf lv.B l))
    fun l S => ∀ l', A.rk (lv.own l') < A.rk (lv.own l) → l' ∈ S

end Control

/-! ### The equivalences -/

section Equivalence

attribute [ext] QHam.FFHamModelReg QHam.FFHamModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] {r : ℕ}

/-- **A model with integrable terms of a level as a model on the data of the level.** -/
noncomputable def levelModel (hg : IGood A lv) (M : FFHamModelReg lv H r) :
    HamModel (levelData hg) H r where
  steps := M.steps
  one_le_steps := M.one_le_steps
  time := M.time
  time_lt := M.time_lt
  time_sorted := List.pairwise_map.2 M.time_sorted
  disjoint := pairwise_disjoint_iff.1 M.disjoint
  causal l l' h := M.time_rank l' l h
  k l p := M.k (pastExt l p) l
  k_isHermitian l _ := M.k_isHermitian _ l
  k_isTerm l p := forall_prog_iff.1 (M.k_local (pastExt l p)) l
  k_ideal l p := (ideal_iff l (M.k_integrable _ l) _).1
    (forall_prog_iff.1 (M.k_ideal (pastExt l p)) l)
  HB s := entW lv.B.L (M.HB s) 0 0
  HB_isSelfAdjoint s := isSelfAdjoint_entW (M.HB_isSelfAdjoint s) 0
  hSB := M.hSB
  hSB_isSelfAdjoint := M.hSB_isSelfAdjoint
  cloc := M.cloc
  cloc_some j hj a l h := coupling_iff.1 (M.cloc_some j hj a l h)
  cloc_none := M.cloc_none

/-- **A model with integrable terms on the data of a level as a model of the level.** -/
noncomputable def levelReg (hg : IGood A lv) (M : HamModel (levelData hg) H r)
    (hM : M.IsRegular) : FFHamModelReg lv H r where
  steps := M.steps
  one_le_steps := M.one_le_steps
  time := M.time
  time_lt := M.time_lt
  time_sorted := (List.pairwise_map (f := Prod.fst)).1 M.time_sorted
  disjoint := pairwise_disjoint_iff.2 M.disjoint
  time_rank l l' h := M.causal l' l h
  k κ l := M.k l fun i => κ i.val
  k_isHermitian _ l := M.k_isHermitian l _
  k_integrable _ l := hM.k_integrable l _
  k_local _ := forall_prog_iff.2 fun l => M.k_isTerm l _
  k_ideal κ := forall_prog_iff.2 fun l => (ideal_iff l (hM.k_integrable l _) _).2
    fun a x y => (M.k_ideal l _ a x y).trans
      (congrFun₂ (congrFun (idealK_pastExt hg κ l (opOf lv.B l)) a) x y)
  k_causal _ _ l h := congrArg (M.k l) (funext fun i => h i.val i.property)
  HB s := matB 1 (M.HB s)
  HB_isSelfAdjoint s := isSelfAdjoint_matB isHermitian_one (M.HB_isSelfAdjoint s)
  HB_mem s := matB_one_mem_qloc (M.HB s)
  HB_integrable := integrableOn_matB_one hM.HB_integrable
  hSB := M.hSB
  hSB_isSelfAdjoint := M.hSB_isSelfAdjoint
  hSB_integrable := hM.hSB_integrable
  cloc := M.cloc
  cloc_some j hj a l h := coupling_iff.2 (M.cloc_some j hj a l h)
  cloc_none := M.cloc_none

variable (H r) in
/-- **The models with feed-forward and integrable terms of a level** (`QHam.FFHamModelReg`) are the
models with integrable terms on the data of the level. -/
noncomputable def ofILevelReg (hg : IGood A lv) :
    FFHamModelReg lv H r ≃ {M : HamModel (levelData hg) H r // M.IsRegular} where
  toFun M := ⟨levelModel hg M,
    { k_integrable := fun l _ => M.k_integrable _ l
      HB_integrable := integrableOn_entW M.HB_integrable 0
      hSB_integrable := M.hSB_integrable }⟩
  invFun M := levelReg hg M.val M.property
  left_inv M := FFHamModelReg.ext rfl rfl
    (funext fun _ => funext fun l => M.k_causal _ _ l fun _ hi => pastExt_of_lt _ hi)
    (funext fun s => matB_one_entW (M.HB_mem s)) rfl rfl
  right_inv M := Subtype.ext (HamModel.ext rfl rfl
    (funext fun l => funext fun p => congrArg (M.val.k l)
      (funext fun i => pastExt_of_lt p i.property))
    (funext fun s => entW_matB_one (M.val.HB s) 0) rfl rfl)

/-- The system Hamiltonian is the same. -/
theorem HS_levelModel (hg : IGood A lv) (M : FFHamModelReg lv H r) (s : ℝ) :
    (levelModel hg M).HS s = M.HS s := by
  rw [HamModel.HS, FFHamModelReg.HS]
  refine sum_congr rfl fun l _ => ?_
  refine (selOp_cellMat (cellInv_pastSel hg l)
    fun p => M.k (pastExt l p) l (Int.fract s)).symm.trans ?_
  ext Ψ p
  rw [selOp_apply, selOp_apply, pastExt_pastSel]

/-- **The evolution of computer and bath is the same.** -/
theorem evolution_ofILevelReg (hg : IGood A lv) (M : FFHamModelReg lv H r) :
    (ofILevelReg H r hg M).val.evolution = M.evolution := by
  change (levelModel hg M).evolution = M.evolution
  have hB : ∀ s, matB 1 ((levelModel hg M).HB s) = M.HB s := fun s => matB_one_entW (M.HB_mem s)
  rw [HamModel.evolution, FFHamModelReg.evolution]
  simp only [HS_levelModel, hB]
  rfl

variable (H r) in
/-- **The Hamiltonian models with feed-forward of a level** (`QHam.FFHamModel`) are the models
continuous during each time step on the data of the level. -/
noncomputable def ofILevel (hg : IGood A lv) :
    FFHamModel lv H r ≃ {M : HamModel (levelData hg) H r // M.IsStepwise} where
  toFun M := ⟨levelModel hg M.toReg,
    { k_continuousOn := fun l _ => M.k_continuousOn _ l
      HB_stepwise := isStepwiseContinuous_comp (X := M.toReg.HB) (n := M.steps)
        (φ := fun O => entW lv.B.L O 0 0) M.HB_stepwise (continuous_entW 0 0)
      hSB_stepwise := M.hSB_stepwise }⟩
  invFun M :=
    { levelReg hg M.val M.property.isRegular with
      k_continuousOn := fun _ l => M.property.k_continuousOn l _
      k_ideal := fun κ x hx Ψ hΨ =>
        (congrArg (fun O : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H => O Ψ)
          (timeOrderedExp_cellMat x.1 (M.property.k_continuousOn x.1 _))).trans
            ((levelReg hg M.val M.property.isRegular).k_ideal κ x hx Ψ hΨ)
      HB_stepwise := isStepwiseContinuous_comp (X := M.val.HB) (n := M.val.steps) (φ := matB 1)
        M.property.HB_stepwise (continuous_matB_right 1)
      hSB_stepwise := M.property.hSB_stepwise }
  left_inv M := FFHamModel.ext rfl rfl
    (funext fun _ => funext fun l => M.k_causal _ _ l fun _ hi => pastExt_of_lt _ hi)
    (funext fun s => matB_one_entW (M.HB_mem s)) rfl rfl
  right_inv M := Subtype.ext (HamModel.ext rfl rfl
    (funext fun l => funext fun p => congrArg (M.val.k l)
      (funext fun i => pastExt_of_lt p i.property))
    (funext fun s => entW_matB_one (M.val.HB s) 0) rfl rfl)

/-- **The evolution of computer and bath is the same.** -/
theorem evolution_ofILevel (hg : IGood A lv) (M : FFHamModel lv H r) :
    (ofILevel H r hg M).val.evolution = M.evolution :=
  (evolution_ofILevelReg hg M.toReg).trans M.evolution_toReg

end Equivalence

end HamNoise
