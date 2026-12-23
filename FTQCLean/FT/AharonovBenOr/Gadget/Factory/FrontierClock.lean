/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.HeldRegister
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.CopyAllocationClock
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.WorkspaceClock

/-!
# Held data and addressed coupling idles at the inverse frontier

The first and third words are held during preparation of the private
preliminary bank. At the native weighted coupling the actual flag
dit of each lane joins those two data dits. This clock uses the four
elementary gates in each cell, ending before the first inverse rotation.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryFrontierClock

open PreparedFactory
open FlaggedCoupling (Port Grid)
open ElementaryCoupling (cellSteps laneGrid)
open PrivateRejectionFlags (LiveData Raw laneSchedule predicateBank)
open AddressedFaultSupport (eval eval_append)

variable {I R : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "address" => ElementarySwap.GateSpec.addressed p
local notation "Local" => ElementaryCoupling.Local p

/-- A live first- or third-word wire, used before the preliminary
flag lanes enter the coupling. -/
inductive DataPort where
  | first
  | third

/-- The unchanged physical dit on the coupling side of the boundary. -/
def DataPort.port : DataPort → Port
  | .first => .data
  | .third => .target

/-- Only the three physically addressed ports are part of the cell clock. -/
abbrev CouplingSlot := AddressedLaneClock.Slot (I := I) (cellSteps p) p address

/-- A data port at entry, a disjoint idle at a literal coupling tick,
or a port at the cut immediately before inverse rotations. -/
inductive CouplingCut (I : Type) [Fintype I] [DecidableEq I] where
  | entry (lane : I) (wire : DataPort)
  | idle (slot : CouplingSlot (I := I) p)
  | exit (lane : I) (wire : Port)

private theorem touches (s : Port) : ∃ g ∈ cellSteps p, s ∈ (address g).ports := by
  let g : ElementarySwap.GateSpec Port p :=
    .arithmetic (.multiplyAdd .reject .data .target (by decide) (by decide) (by decide))
  refine ⟨g, by simp [g, cellSteps], ?_⟩
  cases s <;> simp [g, ElementarySwap.GateSpec.addressed, FeedbackGate.addressed,
    FeedbackGate.ports]

private noncomputable abbrev program : List (I × ElementarySwap.GateSpec Port p) :=
  AddressedLaneClock.schedule (cellSteps p)

/-- These are the actual coupling labels in the native factory
chronology, with a separate occurrence for each of the two negations. -/
theorem coupling_schedule_labels :
    (program (I := I) p).map (fun x => Schedule.Step.coupling x.1 x.2) =
      (ElementaryReplacement.coordinates I).flatMap
        (fun j => (cellSteps p).map (Schedule.Step.coupling j)) :=
  AddressedLaneClock.schedule_labels (cellSteps p) Schedule.Step.coupling

/-- Coordinate of the faulted wire, even when another lane is active. -/
def CouplingCut.lane : CouplingCut p I → I
  | .entry j _ | .exit j _ => j
  | .idle z => z.lane

private noncomputable def idlePort (j : I) (s : Port) (K : DitOp) :
    Matrix (I → Local) (I → Local) ℂ :=
  AddressedLaneClock.onLane p j (ManyBody.placeAt (X := fun _ : Port => ZMod p) s K)

/-- The exact coupling basis is shared by the input, all active ticks
and the output before the inverse layer. -/
noncomputable def CouplingCut.run (z : CouplingCut p I) (K : DitOp) :
    Matrix (I → Local) (I → Local) ℂ :=
  match z with
  | .entry j s => AddressedLaneClock.run p address (program p) * idlePort p j s.port K
  | .idle z => z.run (cellSteps p) p address K
  | .exit j s => idlePort p j s K * AddressedLaneClock.run p address (program p)

private theorem CouplingCut.resolve_lane (z : CouplingCut p I) (K : DitOp) :
    ∃ f : AddressedIdle.Replacement address (cellSteps p),
      z.run p K = AddressedLaneClock.bankWithLane (gates := cellSteps p) (p := p)
        address (z.lane p) f.run := by
  cases z with
  | entry j s =>
    obtain ⟨f, hf⟩ := AddressedLaneClock.resolve_at_cut (cellSteps p) p address
      [] (program p) j s.port rfl K (touches p s.port)
    refine ⟨f, ?_⟩
    simpa [CouplingCut.run, CouplingCut.lane, idlePort, AddressedLaneClock.run] using hf
  | idle z =>
    obtain ⟨f, hf⟩ := z.resolve (cellSteps p) p address K (touches p z.wire)
    exact ⟨f, hf⟩
  | exit j s =>
    obtain ⟨f, hf⟩ := AddressedLaneClock.resolve_at_cut (cellSteps p) p address
      (program p) [] j s (List.append_nil _) K (touches p s)
    refine ⟨f, ?_⟩
    simpa [CouplingCut.run, CouplingCut.lane, idlePort, AddressedLaneClock.run] using hf

private noncomputable def gridOp (A : Matrix (I → Local) (I → Local) ℂ) :
    Matrix (Grid I p) (Grid I p) ℂ :=
  A.submatrix (laneGrid p) (laneGrid p)

omit [Fact p.Prime] in
private theorem gridOp_idlePort (j : I) (s : Port) (K : DitOp) :
    gridOp p (idlePort p j s K) =
      ManyBody.placeAt (X := FlaggedCoupling.System I p) (j, s) K := by
  ext y x
  classical
  rw [gridOp, Matrix.submatrix_apply, idlePort, AddressedLaneClock.onLane,
    Matrix.piKronecker_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  simp only [ManyBody.placeAt_apply]
  rw [show (∏ k ∈ Finset.univ.erase j, (if k = j then ManyBody.placeAt
        (X := fun _ : Port => ZMod p) s K else 1) (laneGrid p y k) (laneGrid p x k)) =
      ∏ k ∈ Finset.univ.erase j,
        if laneGrid p y k = laneGrid p x k then (1 : ℂ) else 0 from by
    apply Finset.prod_congr rfl
    intro k hk
    rw [ite_eq_right (Finset.mem_erase.mp hk).1, Matrix.one_apply], Finset.prod_boole]
  have h : (∀ u : I × Port, u ≠ (j, s) → y u = x u) ↔
      (∀ k ≠ j, laneGrid p y k = laneGrid p x k) ∧ (∀ t ≠ s, y (j, t) = x (j, t)) := by
    constructor
    · intro h
      exact ⟨fun k hk => funext fun t => h (k, t) (fun e => hk (congrArg Prod.fst e)),
        fun t ht => h (j, t) (fun e => ht (congrArg Prod.snd e))⟩
    · rintro ⟨h, hh⟩ ⟨k, t⟩ hn
      by_cases hk : k = j
      · subst k
        exact hh t (fun e => hn (congrArg (j, ·) e))
      · exact congrFun (h k hk) t
  simp only [h, Finset.mem_erase, Finset.mem_univ, and_true, ite_true, ManyBody.placeAt_apply]
  let A := ∀ k ≠ j, laneGrid p y k = laneGrid p x k
  let B := ∀ t ≠ s, y (j, t) = x (j, t)
  let m := K (y (j, s)) (x (j, s))
  change (if A then 1 else 0) * (if B then m else 0) = if A ∧ B then m else 0
  by_cases ha : A <;> by_cases hb : B <;> simp [ha, hb]

variable [DecidableEq R] [Fintype R]

/-- The full physical matrix, in the original allocated preliminary
bank basis. The flag qudits and their compiler workspace remain live. -/
noncomputable def CouplingCut.operator (z : CouplingCut p I) (K : DitOp) :
    Matrix (WithPreBank R I p) (WithPreBank R I p) ℂ :=
  couplingOp p (gridOp p (z.run p K))

omit [Fintype R] in
/-- Each declared cut resolves into one real elementary gate in the
original four-gate list, on exactly that gate's ports. -/
theorem CouplingCut.resolve (z : CouplingCut p I) (K : DitOp) :
    ∃ f : ElementaryCoupling.CellFault p,
      z.operator (R := R) p K = nativeControlWithElementary p (z.lane p) f := by
  obtain ⟨r, hr⟩ := z.resolve_lane p K
  let j := z.lane p
  let f : ElementaryCoupling.CellFault p :=
    ⟨r.before, r.gate, r.after, r.cut, r.op, r.supported⟩
  refine ⟨f, ?_⟩
  rw [CouplingCut.operator, hr, nativeControlWithElementary_eq, nativeControlWithCell]
  change couplingOp p (gridOp p (AddressedLaneClock.bankWithLane
    (gates := cellSteps p) (p := p) address j r.run)) =
    couplingOp p (FlaggedCoupling.evalLayer p
      (FlaggedCoupling.replaceAt p (fun i => FlaggedCoupling.cellMatrix p i ((1 : W) i))
        j (f.cellMatrix p j)))
  generalize j = lane
  congr 1
  rw [gridOp, AddressedLaneClock.bankWithLane, ← ElementaryCoupling.evalLayer_eq_lanes]
  congr 1
  funext i
  by_cases h : i = lane
  · subst i
    rw [ite_eq_left rfl]
    simp only [FlaggedCoupling.replaceAt, dite_true, ElementaryCoupling.CellFault.cellMatrix_eq]
    rfl
  · rw [ite_eq_right h, ElementaryCoupling.install_cellSteps]
    simp [FlaggedCoupling.replaceAt, Ne.symm h]

omit [Fact p.Prime] in
private theorem idlePort_one (j : I) (s : Port) : idlePort p j s 1 = 1 := by
  simp [idlePort, AddressedLaneClock.onLane, ManyBody.placeAt_one, Matrix.piKronecker_one]

omit [Fintype R] in
/-- An identity slot agrees exactly with the established native unitary. -/
theorem CouplingCut.operator_one (z : CouplingCut p I) :
    z.operator (R := R) p 1 = PrivateRejectionFlags.nativeControl p (Spectators R I p) 1 := by
  have h : z.run p 1 = AddressedLaneClock.idealBank (I := I) (gates := cellSteps p)
      (p := p) address := by
    cases z with
    | entry | exit =>
      simp only [CouplingCut.run, idlePort_one, Matrix.mul_one, Matrix.one_mul,
        AddressedLaneClock.run_schedule]
    | idle z => exact z.run_one (cellSteps p) p address
  rw [CouplingCut.operator, h, gridOp, AddressedLaneClock.idealBank,
    ← ElementaryCoupling.evalLayer_eq_lanes]
  simp only [ElementaryCoupling.install_cellSteps]
  change couplingOp p (FlaggedCoupling.evalLayer p
    (fun i => FlaggedCoupling.cellMatrix p i ((1 : W) i))) = _
  rw [FlaggedCoupling.evalLayer_ideal, couplingOp_ideal]

open FactoryProbes (lift)
open RepeatedExtraction (addressedExtraction wordBasis)

local notation "Held" => LiveData (Spectators R I p) I p
local notation "Copied" => W × Raw I p
local notation "Compiled" => W × PreBank I p

local instance : DecidableEq Copied := inferInstance
local instance : DecidableEq Compiled := inferInstance
local instance : DecidableEq (Spectators R I p) := inferInstance
local instance : DecidableEq Held := inferInstance
local instance : Fintype Copied := inferInstance
local instance : Fintype Compiled := inferInstance
local instance : Fintype Held := inferInstance
local instance : Fintype (Head R I p) := inferInstance
local instance : Fintype (WithPreBank R I p) := inferInstance

private def inputLayout : Head R I p ≃ W × Held := Equiv.prodComm _ _

private def outputLayout : WithPreBank R I p ≃ Compiled × Held where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun x := ((x.2, x.1.1), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable abbrev copyGates :=
  addressedExtraction (p := p) (PrivateRejectionFlags.visits I)

/-- Copy ticks are counted on the native source-to-private-copy SUM
list. Compiler ticks start only after allocating the workspace. -/
inductive HeldCut (C : Set W)
  | copyAllocation (tick : Fin (FactoryCopyAllocationClock.targets
      (PrivateRejectionFlags.visits I)).length)
  | workspaceAllocation
      (tick : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := I) p).length)
  | copying (tick : Fin (copyGates (I := I) p).length)
  | compiling (tick : FactoryLaneClock.Tick (I := I) p (laneSchedule p C))

private noncomputable def copyEval (gs : List (AddressedFaultSupport.Gate
    (fun _ : RepeatedExtraction.Site I I => ZMod p))) : Matrix Copied Copied ℂ :=
  (eval gs).submatrix wordBasis.symm wordBasis.symm

private noncomputable def blank : Matrix Copied W ℂ :=
  Matrix.basisInclusion ⟨fun w => (w, 0), fun _ _ h => congrArg Prod.fst h⟩

private def allocate : Copied ↪ Compiled :=
  ⟨fun x => (x.1, fun j => PrivateRejectionFlags.cleanLane p (x.2 j)), by
    intro x y h
    exact Prod.ext (congrArg (fun t : Compiled => t.1) h) (funext fun j => funext fun i =>
      congrFun (congrFun (congrArg (fun t : Compiled => t.2) h) j) (.raw (some i)))⟩

private noncomputable def withBank (B : Matrix (PreBank I p) (PreBank I p) ℂ) :
    Matrix Compiled Compiled ℂ :=
  (1 : Matrix W W ℂ) ⊗ₖ B

private noncomputable def prepareProbe (C : Set W) : Matrix Compiled W ℂ :=
  withBank p (predicateBank p C) * Matrix.basisInclusion (allocate p) *
    (copyEval p (copyGates (I := I) p) * blank p)

private def dataWord (s : DataPort) (h : Held) : W :=
  match s with
  | .first => h.1.2
  | .third => h.2

private def otherWord (s : DataPort) (h : Held) : W :=
  match s with
  | .first => h.2
  | .third => h.1.2

-- The first and third words, the other blocks and reference are
-- grouped into the same held factor on either side of each cut.
private noncomputable def heldOp (s : DataPort) (j : I) (K : DitOp) : Matrix Held Held ℂ :=
  Matrix.of fun y x =>
    ManyBody.placeAt (X := fun _ : I => ZMod p) j K (dataWord p s y) (dataWord p s x) *
      (1 : Matrix (Spectators R I p × W) (Spectators R I p × W) ℂ)
        (y.1.1, otherWord p s y) (x.1.1, otherWord p s x)

/-- Extend the same held matrix after the physical allocation. -/
noncomputable def onHeldOutput (E : Matrix Held Held ℂ) :
    Matrix (WithPreBank R I p) (WithPreBank R I p) ℂ :=
  ((1 : Matrix Compiled Compiled ℂ) ⊗ₖ E).submatrix (outputLayout p) (outputLayout p)

/-- Extend the held matrix before the physical allocation. -/
noncomputable def onHeldInput (E : Matrix Held Held ℂ) : Matrix (Head R I p) (Head R I p) ℂ :=
  ((1 : Matrix W W ℂ) ⊗ₖ E).submatrix (inputLayout p) (inputLayout p)

/-- Exact rectangular program at the selected cut. Raw copies are
already present at the copy ticks. Compiler workspace first appears
after all copy SUMs. The held map is allowed to be nonunitary. -/
noncomputable def HeldCut.columnsWithHeld (C : Set W) (cut : HeldCut p C)
    (E : Matrix Held Held ℂ) : Matrix (WithPreBank R I p) (Head R I p) ℂ :=
  let B := Matrix.basisInclusion (allocate (I := I) p)
  let J : Matrix Held Held ℂ := 1
  match cut with
  | .copyAllocation t =>
    let M := withBank p (predicateBank p C) * B *
      (eval (copyGates (I := I) p)).submatrix RepeatedExtraction.wordBasis.symm id
    (FactoryCopyAllocationClock.heldColumns p (PrivateRejectionFlags.visits I) t M E).submatrix
      (outputLayout p) (inputLayout p)
  | .workspaceAllocation t => FactoryWorkspaceClock.heldPreliminary p C t (onHeldInput p E)
  | .copying t =>
    let pre := copyEval p ((copyGates (I := I) p).take (t.val + 1)) * blank p
    let post := withBank p (predicateBank p C) * B *
      copyEval p ((copyGates (I := I) p).drop (t.val + 1))
    ((post ⊗ₖ J) * ((1 : Matrix Copied Copied ℂ) ⊗ₖ E) * (pre ⊗ₖ J)).submatrix
      (outputLayout p) (inputLayout p)
  | .compiling t =>
    let gs := laneSchedule p C
    let pre := withBank p (FactoryLaneClock.run p (t.before p gs)) * B *
      (copyEval p (copyGates (I := I) p) * blank p)
    let post := withBank p (FactoryLaneClock.run p (t.after p gs))
    ((post ⊗ₖ J) * ((1 : Matrix Compiled Compiled ℂ) ⊗ₖ E) * (pre ⊗ₖ J)).submatrix
      (outputLayout p) (inputLayout p)

/-- An idle on the first or third data word is one instance of a
replacement on the register held over the copy and compiler. -/
noncomputable def HeldCut.columns (C : Set W) (cut : HeldCut p C)
    (s : DataPort) (j : I) (K : DitOp) : Matrix (WithPreBank R I p) (Head R I p) ℂ :=
  cut.columnsWithHeld p C (heldOp (R := R) p s j K)

private theorem copyEval_comp (pre post : List (AddressedFaultSupport.Gate
    (fun _ : RepeatedExtraction.Site I I => ZMod p))) :
    copyEval p post * copyEval p pre = copyEval p (pre ++ post) := by
  rw [copyEval, copyEval, copyEval, Matrix.submatrix_mul_equiv, eval_append]

private theorem withBank_comp (A B : Matrix (PreBank I p) (PreBank I p) ℂ) :
    withBank p A * withBank p B = withBank p (A * B) := by
  simp [withBank, ← Matrix.mul_kronecker_mul]

private theorem prepareProbe_entry (C : Set W) (w : W) (b : PreBank I p) (v : W) :
    prepareProbe p C (w, b) v = if w = v ∧ b = (fun _ => PrivateRejectionFlags.finishedLane
        p C v) then 1 else 0 := by
  let copy : W ↪ Copied := ⟨fun x => (x, fun _ => x), fun _ _ h => congrArg Prod.fst h⟩
  have hc : copyEval p (copyGates (I := I) p) * blank p = Matrix.basisInclusion copy := by
    ext ⟨w, ys⟩ v
    rw [blank, Matrix.mul_basisInclusion_apply, copyEval, Matrix.submatrix_apply,
      RepeatedExtraction.extraction_eval _ PrivateRejectionFlags.visits_nodup
        PrivateRejectionFlags.visits_all, Qudit.permMatrix_apply]
    change (if wordBasis (wordBasis.symm (w, ys)) =
      RepeatedExtraction.repeatedSUM (wordBasis (wordBasis.symm (v, (0 : Raw I p))))
      then 1 else 0) = _
    simp only [Equiv.apply_symm_apply, RepeatedExtraction.repeatedSUM,
      ReversibleArithmetic.controlledAdd_apply, zero_add]
    rfl
  rw [prepareProbe, hc, Matrix.mul_basisInclusion_apply,
    Matrix.mul_basisInclusion_apply, withBank, Matrix.kronecker_apply]
  change (1 : Matrix W W ℂ) w v *
    predicateBank p C b (fun _ => PrivateRejectionFlags.cleanLane p v) = _
  rw [PrivateRejectionFlags.predicateBank_entry, Matrix.one_apply]
  by_cases h : w = v <;> simp [h]

private theorem prepareProbe_physical (C : Set W) :
    (lift (prepareProbe p C) (inputLayout p) (outputLayout p) : Matrix (WithPreBank R I p) _ ℂ) =
      PrivateRejectionFlags.prepare p Held C := by
  rw [PrivateRejectionFlags.prepare_eq]
  ext ⟨⟨h, w⟩, b⟩ ⟨k, v⟩
  rw [lift, Matrix.submatrix_apply, Matrix.kronecker_apply]
  change prepareProbe p C (w, b) v * (1 : Matrix Held Held ℂ) h k = _
  rw [prepareProbe_entry, Matrix.one_apply]
  change _ = if ((h, w), b) = ((k, v), fun _ => PrivateRejectionFlags.finishedLane p C v)
    then 1 else 0
  by_cases hh : h = k <;> simp [hh]

omit [Fintype R] [DecidableEq I] [DecidableEq R] in
private theorem onHeldOutput_tensor (E : Matrix Held Held ℂ) :
    onHeldOutput p E = onHeldInput p E ⊗ₖ (1 : Matrix (PreBank I p) (PreBank I p) ℂ) := by
  classical
  ext ⟨⟨h, w⟩, b⟩ ⟨⟨k, v⟩, a⟩
  change (1 : Matrix Compiled Compiled ℂ) (w, b) (v, a) * E h k =
    ((1 : Matrix W W ℂ) w v * E h k) * (1 : Matrix (PreBank I p) (PreBank I p) ℂ) b a
  rw [← Matrix.one_kronecker_one, Matrix.kronecker_apply]
  ring

private theorem HeldCut.columnsWithHeld_eq (C : Set W) (cut : HeldCut p C)
    (E : Matrix Held Held ℂ) :
    cut.columnsWithHeld p C E =
      (prepareProbe p C ⊗ₖ E).submatrix (outputLayout p) (inputLayout p) := by
  cases cut with
  | copyAllocation t =>
    simp only [HeldCut.columnsWithHeld, FactoryCopyAllocationClock.heldColumns_split]
    apply congrArg (fun M => (M ⊗ₖ E).submatrix (outputLayout p) (inputLayout p))
    rw [prepareProbe, Matrix.mul_assoc]
    congr 1
    ext y x
    rw [Matrix.mul_basisInclusion_apply, blank, Matrix.mul_basisInclusion_apply,
      copyEval, Matrix.submatrix_apply, Matrix.submatrix_apply]
    rfl
  | workspaceAllocation t =>
    rw [HeldCut.columnsWithHeld, FactoryWorkspaceClock.heldPreliminary_push,
      ← onHeldOutput_tensor, ← prepareProbe_physical, onHeldOutput, lift,
      Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  | copying t =>
    simp only [HeldCut.columnsWithHeld, HeldRegister.idle_at_cut]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (copyEval (I := I) p _) (copyEval p _) (blank p),
      copyEval_comp, List.take_append_drop]
    rfl
  | compiling t =>
    simp only [HeldCut.columnsWithHeld, HeldRegister.idle_at_cut]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, withBank_comp, t.ideal]
    simp only [prepareProbe, ← Matrix.mul_assoc]
    rfl

theorem HeldCut.columns_eq (C : Set W) (cut : HeldCut p C)
    (s : DataPort) (j : I) (K : DitOp) :
    cut.columns (R := R) p C s j K =
      (prepareProbe p C ⊗ₖ heldOp (R := R) p s j K).submatrix
        (outputLayout p) (inputLayout p) :=
  cut.columnsWithHeld_eq p C _

theorem HeldCut.push (C : Set W) (z : HeldCut p C) (E : Matrix Held Held ℂ) :
    z.columnsWithHeld p C E =
      onHeldOutput p E * PrivateRejectionFlags.prepare p Held C := by
  rw [z.columnsWithHeld_eq, ← prepareProbe_physical, onHeldOutput, lift,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem prepare_transport (C : Set W) (E : Matrix Held Held ℂ) :
    PrivateRejectionFlags.prepare p Held C * onHeldInput p E =
      onHeldOutput p E * PrivateRejectionFlags.prepare p Held C := by
  rw [← prepareProbe_physical]
  simp only [onHeldInput, onHeldOutput, lift, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

omit [Fintype I] [DecidableEq I] [Fact p.Prime] [DecidableEq R] [Fintype R] in
private theorem pack_off (s : DataPort) (j : I)
    (h k : Held) (a b : W) :
    (∀ q : I × Port, q ≠ (j, s.port) →
        FlaggedCoupling.pack p a h.1.2 h.2 q = FlaggedCoupling.pack p b k.1.2 k.2 q) ↔
      a = b ∧ otherWord p s h = otherWord p s k ∧
        ∀ i ≠ j, dataWord p s h i = dataWord p s k i := by
  constructor
  · intro H
    refine ⟨funext fun i => H (i, .reject) (by cases s <;> simp [DataPort.port]), ?_, ?_⟩
    · cases s
      · exact funext fun i => H (i, .target) (by simp [DataPort.port])
      · exact funext fun i => H (i, .data) (by simp [DataPort.port])
    · intro i hi
      have ht := H (i, s.port) (fun e => hi (congrArg Prod.fst e))
      cases s <;> exact ht
  · rintro ⟨hf, ho, hd⟩ ⟨i, q⟩ hn
    cases s <;> cases q
    all_goals first
      | exact congrFun hf i
      | exact congrFun ho i
      | exact hd i (fun e => hn (by simp [DataPort.port, e]))

omit [Fintype R] in
private theorem heldOp_coupling (s : DataPort) (j : I) (K : DitOp) :
    ((1 : Matrix Compiled Compiled ℂ) ⊗ₖ heldOp (R := R) p s j K).submatrix
        (outputLayout p) (outputLayout p) =
      couplingOp p (gridOp p (idlePort p j s.port K)) := by
  ext ⟨⟨⟨⟨r, u⟩, v⟩, w⟩, a⟩ ⟨⟨⟨⟨t, x⟩, y⟩, z⟩, b⟩
  rw [gridOp_idlePort, couplingOp_apply, Matrix.submatrix_apply, Matrix.kronecker_apply]
  simp only [heldOp, Matrix.of_apply, ManyBody.placeAt_apply, Matrix.one_apply]
  let h : Held := ((r, u), v)
  let k : Held := ((t, x), y)
  let fb := PrivateRejectionFlags.flags p a = PrivateRejectionFlags.flags p b
  let ws := (PrivateRejectionFlags.splitFlags p a).1 = (PrivateRejectionFlags.splitFlags p b).1
  let Q := ∀ i ≠ j, dataWord p s h i = dataWord p s k i
  let L := otherWord p s h = otherWord p s k
  let M := K (dataWord p s h j) (dataWord p s k j)
  have hport (f : W) (l : Held) :
      FlaggedCoupling.pack p f l.1.2 l.2 (j, s.port) = dataWord p s l j := by
    cases s <;> rfl
  let f := PrivateRejectionFlags.flags p a
  let g := PrivateRejectionFlags.flags p b
  change (if (w, a) = (z, b) then 1 else 0) *
    ((if Q then M else 0) * (if (r, otherWord p s h) = (t, otherWord p s k) then 1 else 0)) =
    (if ∀ q : I × Port, q ≠ (j, s.port) →
      FlaggedCoupling.pack p f h.1.2 h.2 q = FlaggedCoupling.pack p g k.1.2 k.2 q
      then K (FlaggedCoupling.pack p f h.1.2 h.2 (j, s.port))
        (FlaggedCoupling.pack p g k.1.2 k.2 (j, s.port)) else 0) *
      (if ((r, w), (PrivateRejectionFlags.splitFlags p a).1) =
        ((t, z), (PrivateRejectionFlags.splitFlags p b).1) then 1 else 0)
  simp only [pack_off p s j h k f g, hport f h, hport g k]
  simp only [Prod.mk.injEq]
  have hb : a = b ↔ ws ∧ fb := by
    rw [← (PrivateRejectionFlags.splitFlags p).apply_eq_iff_eq]
    exact Iff.of_eq (Prod.mk.injEq _ _ _ _)
  simp only [hb]
  let P := w = z ∧ ws ∧ fb
  let U := r = t ∧ L
  let V := fb ∧ L ∧ Q
  let A := (r = t ∧ w = z) ∧ ws
  change (if P then 1 else 0) * ((if Q then M else 0) * (if U then 1 else 0)) =
    (if V then M else 0) * (if A then 1 else 0)
  have he : (P ∧ Q ∧ U) ↔ (V ∧ A) := by
    simp only [P, U, V, A]
    tauto
  calc
    _ = (if P ∧ Q ∧ U then M else 0) := by
      by_cases hp : P <;> by_cases hq : Q <;> by_cases hu : U <;> simp [hp, hq, hu]
    _ = (if V ∧ A then M else 0) := if_congr he rfl rfl
    _ = _ := by by_cases hv : V <;> by_cases ha : A <;> simp [hv, ha]

private theorem gridOp_mul (A B : Matrix (I → Local) (I → Local) ℂ) :
    gridOp p (A * B) = gridOp p A * gridOp p B := by
  simp only [gridOp, Matrix.submatrix_mul_equiv]

/-- The indexed occurrence of a native coupling gate, irrespective of
which spectator wire is idle alongside it. -/
abbrev CouplingTick := AddressedLaneClock.Tick (I := I) (cellSteps p)

/-- Each factor is the actual prefix or suffix on the allocated grid,
including its coherent private controls. -/
noncomputable def CouplingTick.part (t : CouplingTick (I := I) p) (before : Bool) :
    Matrix (WithPreBank R I p) (WithPreBank R I p) ℂ :=
  couplingOp p (gridOp p (AddressedLaneClock.run p address
    (if before then t.before (cellSteps p) else t.after (cellSteps p))))

theorem CouplingTick.compose (t : CouplingTick (I := I) p) :
    t.part (R := R) p false * t.part p true =
      PrivateRejectionFlags.nativeControl p (Spectators R I p) 1 := by
  simp only [CouplingTick.part, Bool.false_eq_true, ite_false, ite_true]
  rw [← couplingOp_mul, ← gridOp_mul, AddressedLaneClock.Tick.ideal]
  have he := (CouplingCut.exit (p := p) (t.activeLane (cellSteps p)) .data).operator_one
    (R := R) p
  rw [CouplingCut.operator, CouplingCut.run, idlePort_one, Matrix.one_mul,
    AddressedLaneClock.run_schedule] at he
  exact he

/-- Cross the actual preliminary allocation into the elementary
coupling. The wait becomes a physical entry cut without measuring
or resetting the preliminary flag. The equality is rectangular,
so it holds on any head input entangled with its reference. -/
theorem HeldCut.through_coupling (C : Set W) (cut : HeldCut p C)
    (s : DataPort) (j : I) (K : DitOp) :
    PrivateRejectionFlags.nativeControl p (Spectators R I p) 1 *
      cut.columns p C s j K =
      (CouplingCut.entry j s).operator (R := R) p K * PrivateRejectionFlags.prepare p Held C := by
  rw [HeldCut.columns_eq, ← prepareProbe_physical, CouplingCut.operator, CouplingCut.run,
    gridOp_mul, couplingOp_mul, ← heldOp_coupling]
  have hideal := (CouplingCut.entry j s).operator_one (R := R) p
  rw [CouplingCut.operator, CouplingCut.run, idlePort_one, Matrix.mul_one] at hideal
  rw [hideal, Matrix.mul_assoc]
  congr 1
  simp only [lift, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- Complete native branch after a wait in the allocated coupling
grid or at its exit. The original final paired report is fixed here. -/
noncomputable def CouplingCut.branch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : CouplingCut p I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (undoFirst p (polynomialFourierWeights p α ha h₀) *
    (z.operator p K * (PrivateRejectionFlags.prepare p Held (zeroLabelCode α h₀ d) *
      nativeHead p R α ha h₀ e 0)))

/-- The physically inserted held idle runs before the same actual
weighted coupling and inverse rotation. -/
noncomputable def HeldCut.branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (z : HeldCut p (zeroLabelCode α h₀ d : Set W))
    (s : DataPort) (j : I) (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  FactoryPreliminaryChronology.finish p α ha h₀ e (z.columns p _ s j K) f

/-- The same real elementary replacement works simultaneously for
all final reports, without discarding any live data or reference. -/
theorem CouplingCut.resolve_branch [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : CouplingCut p I) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e, ∀ f : W,
      z.branch (R := R) p α ha h₀ e K f = r.branch p f := by
  obtain ⟨c, hc⟩ := z.resolve (R := R) p K
  exact ⟨.lateGate (.couplingGate (z.lane p) c), fun f => by rw [CouplingCut.branch, hc]; rfl⟩

theorem HeldCut.branch_eq_entry (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (z : HeldCut p (zeroLabelCode α h₀ d : Set W)) (s : DataPort) (j : I)
    (K : DitOp) (f : W) :
    z.branch (R := R) p α ha h₀ e s j K f =
      (CouplingCut.entry j s).branch p α ha h₀ e K f := by
  rw [HeldCut.branch, FactoryPreliminaryChronology.finish, CouplingCut.branch,
    ← Matrix.mul_assoc (PrivateRejectionFlags.nativeControl p (Spectators R I p) 1),
    z.through_coupling, Matrix.mul_assoc]

/-- The verified serial clock on the preliminary and coupling stages.
The bank grows at the compiler boundary. Only the named held data and
addressed cell ports have waits in this clock. -/
inductive Idle (C : Set W)
  | bank (cut : FactoryPreliminaryChronology.Idle p C)
  | held (cut : HeldCut p C) (lane : I) (wire : DataPort)
  | coupling (cut : CouplingCut p I)

/-- Actual final-report branch for a single replacement of a declared
idle. The two report banks use their original physical bases. -/
noncomputable def Idle.branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (z : Idle p (zeroLabelCode α h₀ d : Set W)) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  match z with
  | .bank cut => cut.factoryBranch p α ha h₀ e K f
  | .held cut j s => cut.branch p α ha h₀ e s j K f
  | .coupling cut => cut.branch p α ha h₀ e K f

theorem Idle.resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (z : Idle p (zeroLabelCode α h₀ d : Set W)) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e, ∀ f : W,
      z.branch (R := R) p α ha h₀ e K f = r.branch p f := by
  cases z with
  | bank cut => exact cut.factoryBranch_resolve p α ha h₀ e K
  | held cut j s =>
    obtain ⟨r, hr⟩ := (CouplingCut.entry j s).resolve_branch (R := R) p α ha h₀ e K
    exact ⟨r, fun f => (cut.branch_eq_entry p α ha h₀ e s j K f).trans (hr f)⟩
  | coupling cut => exact cut.resolve_branch p α ha h₀ e K

theorem Idle.branch_one (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (z : Idle p (zeroLabelCode α h₀ d : Set W)) (f : W) :
    z.branch (R := R) p α ha h₀ e 1 f = nativeFactoryBranch p R α ha h₀ e 0 f := by
  cases z with
  | bank cut => exact cut.factoryBranch_one p α ha h₀ e f
  | held cut j s =>
    simp only [Idle.branch, cut.branch_eq_entry, CouplingCut.branch, CouplingCut.operator_one]
    rw [nativeFactoryBranch, nativeBeforeTail, beforeTail, PrivateRejectionFlags.prepareAndControl]
    dsimp only
    rw [Matrix.mul_assoc]
    rfl
  | coupling cut =>
    simp only [Idle.branch, CouplingCut.branch, CouplingCut.operator_one]
    rw [nativeFactoryBranch, nativeBeforeTail, beforeTail, PrivateRejectionFlags.prepareAndControl]
    dsimp only
    rw [Matrix.mul_assoc]
    rfl

/-- For one declared idle and ideal supplied correction, the selected
logical factor is zero even on a live reference. The full joint
residual still contains the original coherent records. -/
theorem Idle.logicalZero [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (z : Idle p (zeroLabelCode α h₀ d : Set W)) (K : DitOp) (ψ : R → ℂ) :
    ∃ junk : FactoryOutputRecord R I p → W × W → ℂ,
      ∀ t x v y, correctSlice p α ha h₀ d
        (fun a => (z.branch p α ha h₀ e K t.report *ᵥ ψ)
          (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch a)) ((x, v), y) =
        polynomialLabelKet α h₀ d 0 x * junk t (v, y) := by
  obtain ⟨r, hr⟩ := z.resolve (R := R) p α ha h₀ e K
  simpa only [hr] using locatedFault_logicalZero p α ha h₀ e hm hd r ψ

end FTQCLean.AharonovBenOr.FactoryFrontierClock
