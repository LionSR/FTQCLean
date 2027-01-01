/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Model.Clifford
import FTQCLean.FT.Tower.Coherent.FeedForwardTower

/-!
# The data of the Hamiltonian noise model for circuits with classical feed-forward

This file gives the data of the Hamiltonian noise model of Definition 15.2
(`HamNoise.HamModel`) for a level of a tower with classically controlled gates. The parameter of a
location is the record of the logical outcomes of smaller rank than its owner, which the noiseless
classical computer decodes from the register.

## Main definitions

* `HamNoise.Past lv l`: the logical outcomes on which the control of the location `l` depends.
* `HamNoise.selClear lv l`: the decision of the controller at a location, read from the other
  cells.
* `HamNoise.CausalAt lv l`: the gate of a location depends on earlier outcomes only.
* `HamNoise.levelData lv`: the data of a level.
* `HamNoise.HamModel.slice`: the model of the circuit of one logical record.

## Main statements

* `HamNoise.idealK_pastExt`: the ideal location depends on the outcomes before it only.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308); Section 13.2 for gates with corrections that depend on
measurement outcomes.
-/

open Matrix Finset

namespace HamNoise

open QHam QCoh CSSTower HTower STower CoherentTower MTower QFF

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

variable (lv) in
/-- **The decision of the controller at a location, read from the other cells**: the cell of the
location itself is read as blank. For a good level this is the decision `QFF.sel`. -/
noncomputable def selClear (l : lv.B.L) (s : lv.B.L → Bool) : A.C.L → Bool :=
  sel lv l (Function.update s l false)

/-- For a good level the decision at a location does not see the cell of the location. -/
theorem selClear_eq (hg : IGood A lv) (l : lv.B.L) : selClear lv l = sel lv l :=
  funext fun s => cellInv_sel hg l s false

/-- The decision of the controller at a location, as a parameter. -/
noncomputable def pastSel (l : lv.B.L) (s : lv.B.L → Bool) : Past lv l :=
  fun i => selClear lv l s i.val

/-- The outcomes before the location of the extended record are the given ones. -/
theorem pastExt_of_lt {l : lv.B.L} (p : Past lv l) {i : A.C.L} (h : A.rk i < A.rk (lv.own l)) :
    pastExt l p i = p ⟨i, h⟩ :=
  dite_eq_left h

/-- The extended record of the decision of the controller is the decision. -/
theorem pastExt_pastSel (l : lv.B.L) (s : lv.B.L → Bool) :
    pastExt l (pastSel l s) = selClear lv l s := by
  funext i
  by_cases h : A.rk i < A.rk (lv.own l)
  · rw [pastExt_of_lt _ h, pastSel]
  · rw [pastExt, dite_eq_right h, selClear, sel, trunc, ite_eq_right h]

/-- The parameter of a location does not see its cell. -/
theorem cellInv_pastSel (l : lv.B.L) : CellInv (pastSel (lv := lv) l) l := fun s b => by
  unfold pastSel selClear
  rw [Function.update_idem]

variable (lv) in
/-- **The gate of a location is causal**: it depends only on the logical outcomes of smaller rank
than the owner of the location. This holds at every location of a good level
(`MTower.IGood.flags`). -/
def CausalAt (l : lv.B.L) : Prop :=
  ∀ κ κ' : A.C.L → Bool, (∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) →
    lv.hadK κ l = lv.hadK κ' l ∧ lv.phK κ l = lv.phK κ' l

/-- The ideal instrument of a location with a causal gate depends only on the outcomes before the
location. -/
theorem idealK_pastExt {l : lv.B.L} (hl : CausalAt lv l) (κ : A.C.L → Bool)
    (op : CSSTower.Op lv.B.Q) :
    idealK (lv.slice (pastExt l fun i => κ i.val)) (l, op) = idealK (lv.slice κ) (l, op) := by
  obtain ⟨h1, h2⟩ := hl (pastExt l fun i => κ i.val) κ fun i hi => pastExt_of_lt _ hi
  exact funext fun b => idealK_slice lv h1 h2 op b

variable (lv) in
/-- **The data of a level of a tower with feed-forward**: a location applies the ideal instrument
of the circuit of the logical record decoded from the register; its gate is causal, and its control
reads the outcomes of the locations of smaller rank. -/
noncomputable abbrev levelData : Interface :=
  cfgData lv.B (Past lv) cellInv_pastSel
    (fun l p => idealK (lv.slice (pastExt l p)) (l, opOf lv.B l))
    fun l S => CausalAt lv l ∧ ∀ l', A.rk (lv.own l') < A.rk (lv.own l) → l' ∈ S

end Control

/-! ### Models on these data -/

namespace HamModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
  (M : HamModel (levelData lv) H r)

/-- **The model of one logical record**: the model of the circuit of the record `κ`, with the same
schedule, bath and coupling. -/
def slice (κ : A.C.L → Bool) : HamModel (cliffordData (lv.slice κ)) H r where
  steps := M.steps
  one_le_steps := M.one_le_steps
  time := M.time
  time_lt := M.time_lt
  time_sorted := M.time_sorted
  disjoint := M.disjoint
  causal _ := trivial
  k l _ := M.k l fun i => κ i.val
  k_isHermitian l _ := M.k_isHermitian l _
  k_isTerm l _ := M.k_isTerm l _
  k_ideal l _ a x y :=
    (M.k_ideal l _ a x y).trans (congrFun (congrFun (congrFun
      (idealK_pastExt (M.causal l).1 κ (opOf lv.B l)) a) x) y)
  HB := M.HB
  HB_isSelfAdjoint := M.HB_isSelfAdjoint
  hSB := M.hSB
  hSB_isSelfAdjoint := M.hSB_isSelfAdjoint
  cloc := M.cloc
  cloc_some := M.cloc_some
  cloc_none := M.cloc_none

end HamModel

end HamNoise
