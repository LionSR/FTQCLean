/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ElementarySwap

/-!
# Elementary implementation of the factory's weighted coupling

In the factory the gain in the rotated basis is one. A SUM, a data
negation, a multiply-add and a second data negation give the exact
three-port permutation on every field-valued flag. Each coordinate
uses its own live flag and two active dits, with no scratch.
-/

open Matrix ManyBody QuantumCircuit FTQCLean.AddressedFaultSupport

namespace FTQCLean.AharonovBenOr.ElementaryCoupling

open FlaggedCoupling (Port Grid System)
open ElementarySwap (GateSpec schedulePerm)

variable (p : ℕ) [Fact p.Prime]

abbrev Local (p : ℕ) := Port → ZMod p
abbrev LocalMatrix (p : ℕ) := Matrix (Local p) (Local p) ℂ

/-- The physical chronological locations at one coordinate. -/
def cellSteps : List (GateSpec Port p) :=
  [.arithmetic (.sum .data .target (by decide)),
    .negate .data,
    .arithmetic (.multiplyAdd .reject .data .target (by decide) (by decide) (by decide)),
    .negate .data]

omit [Fact p.Prime] in
theorem cellSteps_length : (cellSteps p).length = 4 := rfl

/-- The negative contribution has coefficient `-flag`, even for a
nonbinary flag. No restriction on the input basis or scratch is used. -/
theorem cellSteps_perm : schedulePerm p (cellSteps p) = FlaggedCoupling.localPerm p 1 := by
  ext x s
  cases s <;> simp [cellSteps, schedulePerm, GateSpec.perm, QuditClifford.mulEquiv,
    FeedbackGate.offset, FeedbackGate.target, FlaggedCoupling.localPerm,
    FlaggedCoupling.increment]
  ring

/-- A cut in the four-gate schedule and an arbitrary linear replacement
on just the original gate's ports. Repeated negations remain separate
locations because their cuts differ. -/
structure CellFault where
  before : List (GateSpec Port p)
  gate : GateSpec Port p
  after : List (GateSpec Port p)
  cut : cellSteps p = before ++ gate :: after
  replacement : LocalMatrix p
  support : replacement ∈ ManyBody.supportedOperators (fun _ : Port => ZMod p)
    (gate.addressed p).ports

private noncomputable def gateOps (gs : List (GateSpec Port p)) : List (LocalMatrix p) :=
  gs.map fun g => (g.addressed p).op

private theorem gateOps_reverse_prod (gs : List (GateSpec Port p)) :
    (gateOps p gs).reverse.prod = eval (gs.map (GateSpec.addressed p)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [gateOps, List.reverse_cons, List.prod_append, eval, ← ih]

/-- List of addressed matrices for one real faulty cell. The prefix and
suffix are kept as physical native gates. -/
noncomputable def CellFault.operators (fault : CellFault p) : List (LocalMatrix p) :=
  gateOps p fault.before ++ fault.replacement :: gateOps p fault.after

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Address a local three-port matrix in the cell's indexed basis. -/
noncomputable def install (i : I) (A : LocalMatrix p) : FlaggedCoupling.CellMatrix p i :=
  A.submatrix (FlaggedCoupling.cellBasis p i) (FlaggedCoupling.cellBasis p i)

omit [Fintype I] in
private theorem install_mul (i : I) (A B : LocalMatrix p) :
    install p i (A * B) = install p i A * install p i B := by
  rw [install, install, install, Matrix.submatrix_mul_equiv]

omit [Fact p.Prime] [Fintype I] in
private theorem install_one (i : I) : install p i 1 = 1 :=
  Matrix.submatrix_one_equiv (FlaggedCoupling.cellBasis p i)

omit [Fintype I] in
private theorem ideal_local_matrix (i : I) :
    install p i (gateOps p (cellSteps p)).reverse.prod = FlaggedCoupling.cellMatrix p i 1 := by
  rw [gateOps_reverse_prod, ElementarySwap.eval_schedule, cellSteps_perm]
  ext y x
  simp only [install, Matrix.submatrix_apply, FlaggedCoupling.cellMatrix, Qudit.permMatrix_apply,
    FlaggedCoupling.cellPerm, Equiv.trans_apply]
  exact ite_congr (propext ((FlaggedCoupling.cellBasis p i).eq_symm_apply.symm))
    (fun _ => rfl) (fun _ => rfl)

omit [Fintype I] in
/-- Ideal evaluation in the same cell basis used for faulty operators. -/
theorem install_cellSteps (i : I) :
    install p i (eval ((cellSteps p).map (GateSpec.addressed p))) =
      FlaggedCoupling.cellMatrix p i 1 := by
  rw [← gateOps_reverse_prod, ideal_local_matrix]

/-- Exact identification of the placed grid with the lane product
basis, including arbitrary nonunitary local matrices. -/
def laneGrid : Grid I p ≃ (I → Local p) where
  toFun x i s := x (i, s)
  invFun x s := x s.1 s.2
  left_inv _ := funext fun ⟨_, _⟩ => rfl
  right_inv _ := rfl

theorem evalLayer_eq_lanes (A : I → LocalMatrix p) :
    FlaggedCoupling.evalLayer p (fun i => install p i (A i)) =
      (Matrix.piKronecker A).submatrix (laneGrid p) (laneGrid p) := by
  ext y x
  let L := FlaggedCoupling.layer p (fun i => install p i (A i))
  let ind : L.Index := (fun _ => (), fun _ => ())
  let : IsEmpty L.Free := ⟨fun s => s.property (Finset.mem_biUnion.mpr
    ⟨s.val.1, Finset.mem_univ _, (FlaggedCoupling.mem_cell s.val.1 s.val).mpr rfl⟩)⟩
  change L.kraus KrausGate.ev ind y x = _
  rw [Layer.kraus_apply, Matrix.submatrix_apply, Matrix.piKronecker_apply]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  let e : I ≃ L.cells := ⟨fun i => ⟨i, Finset.mem_univ i⟩, Subtype.val,
    fun _ => rfl, fun i => Subtype.ext rfl⟩
  apply (Fintype.prod_equiv e _ _ ?_).symm
  intro i
  rfl

/-- The exact cell matrix at this physical cut, with the clean prefix
and suffix on their original addressed ports. -/
noncomputable def CellFault.cellMatrix (fault : CellFault p) (i : I) :
    FlaggedCoupling.CellMatrix p i :=
  install p i (fault.operators p).reverse.prod

omit [Fintype I] in
/-- The matrix of that one elementary replacement in application order. -/
theorem CellFault.cellMatrix_eq (fault : CellFault p) (i : I) :
    fault.cellMatrix p i = install p i
      (eval (fault.after.map (GateSpec.addressed p)) * fault.replacement *
        eval (fault.before.map (GateSpec.addressed p))) := by
  simp only [CellFault.cellMatrix, CellFault.operators, List.reverse_append, List.reverse_cons,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one, gateOps_reverse_prod]

private noncomputable def placedOp (i : I) (A : LocalMatrix p) :
    Matrix (Grid I p) (Grid I p) ℂ :=
  ManyBody.place (X := System I p) ((FlaggedCoupling.geometry I).cell i) (install p i A)

private theorem placed_prod (i : I) (gs : List (LocalMatrix p)) :
    (gs.map (placedOp p i)).prod = placedOp p i gs.prod := by
  induction gs with
  | nil => simp only [List.map_nil, List.prod_nil, placedOp, install_one, ManyBody.place_one]
  | cons g gs ih =>
    simp only [List.map_cons, List.prod_cons, ih, placedOp, install_mul, ManyBody.place_mul]

/-- The full list of placed native matrices. In each cell the order is
chronological. Cells themselves are applied in the given order and
operate on disjoint registers when the coordinates are distinct. -/
noncomputable def scheduleOperators (coords : List I) (gs : I → List (LocalMatrix p)) :
    List (Matrix (Grid I p) (Grid I p) ℂ) :=
  coords.flatMap fun i => (gs i).map (placedOp p i)

private theorem schedule_eval_eq_prod (coords : List I) (gs : I → List (LocalMatrix p)) :
    (scheduleOperators p coords gs).reverse.prod =
      (coords.reverse.map fun i => placedOp p i (gs i).reverse.prod).prod := by
  induction coords with
  | nil => rfl
  | cons i coords ih =>
    simp only [scheduleOperators, List.flatMap_cons, List.reverse_append, List.reverse_cons,
      List.prod_append, List.map_append, List.map_singleton, List.prod_cons, List.prod_nil,
      mul_one, ← List.map_reverse, placed_prod] at ih ⊢
    rw [ih]

/-- Every elementary location is evaluated in the full placed circuit.
Grouping the chronological product by coordinate gives the same
operator as the actual layer of composed three-port cells. -/
theorem schedule_eval_eq_layer (coords : List I) (hn : coords.Nodup) (hall : ∀ i, i ∈ coords)
    (gs : I → List (LocalMatrix p)) :
    (scheduleOperators p coords gs).reverse.prod =
      FlaggedCoupling.evalLayer p (fun i => install p i (gs i).reverse.prod) := by
  rw [schedule_eval_eq_prod,
    FlaggedCoupling.evalLayer_prod p _ coords.reverse (List.nodup_reverse.mpr hn)
      (fun i => by simpa using hall i)]
  rfl

/-- The expanded, scratch-free native schedule realizes the exact
factory coupling at its physical unit gain. -/
theorem ideal_schedule_eq (coords : List I) (hn : coords.Nodup) (hall : ∀ i, i ∈ coords) :
    (scheduleOperators p coords (fun _ => gateOps p (cellSteps p))).reverse.prod =
      (FlaggedCoupling.circuit p (1 : FlaggedCoupling.Word I p)).op := by
  rw [schedule_eval_eq_layer p coords hn hall, ← FlaggedCoupling.evalLayer_ideal]
  congr 1
  funext i
  exact ideal_local_matrix p i

/-- Leave every other coordinate and every other gate ideal. -/
noncomputable def operatorsWithFault (j : I) (fault : CellFault p) (coords : List I) :
    List (Matrix (Grid I p) (Grid I p) ℂ) :=
  scheduleOperators p coords fun i =>
    if i = j then fault.operators p else gateOps p (cellSteps p)

/-- The physical one-location fault, evaluated in the expanded schedule,
is precisely the composed replacement cell used by the factory theorem. -/
theorem fault_schedule_eq (coords : List I) (hn : coords.Nodup) (hall : ∀ i, i ∈ coords)
    (j : I) (fault : CellFault p) :
    (operatorsWithFault p j fault coords).reverse.prod =
      FlaggedCoupling.evalLayer p (FlaggedCoupling.replaceAt p
        (fun i => FlaggedCoupling.cellMatrix p i 1) j (fault.cellMatrix p j)) := by
  rw [operatorsWithFault, schedule_eval_eq_layer p coords hn hall]
  congr 1
  funext i
  by_cases h : i = j
  · subst i
    simp [FlaggedCoupling.replaceAt, CellFault.cellMatrix]
  · rw [ite_eq_right h]
    simpa only [FlaggedCoupling.replaceAt, dite_eq_right (Ne.symm h)] using ideal_local_matrix p i

end FTQCLean.AharonovBenOr.ElementaryCoupling
