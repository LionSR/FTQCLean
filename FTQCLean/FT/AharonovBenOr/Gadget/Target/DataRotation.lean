/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Accuracy
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.ChildRectangles

/-!
# Rectangles with Fourier gates on the data

Fourier locations at the boundaries of a native rectangle, their cost, and the measured accuracy of
the schedule.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets.PhysicalFrame

open AddressedFaultSupport RecoveryFaultLocations JointExtractionFault JointPhaseExtractionFault
open RecoveryLaneFault ManyBody

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "Site" => PrivateReports.Site I p
local notation "Reg" => (fun _ : Site => ZMod p)
local notation "Steps" => List (Step Reg)
local notation "Op" => Matrix W W ℂ

variable (d : FourierDirection) (c : I → (ZMod p)ˣ)

/-!
## Physical Fourier locations at the two native data boundaries

Reserve one final position per data wire in each private tail. At this
position the real gate is the weighted Fourier or its inverse. Its
ideal-relative replacement is an addressed single-site matrix on a
wait slot in the error analysis. This is a bijection on arbitrary
complete local Kraus replacements, with the same labels and ports.
-/

section

def site (i : I) : PrivateReports.Site I p := (i, .inr 0)

def turn (i : I) : Gate Reg where
  ports := {site i}
  op := placeAt (site i) (d.factor (c i))
  unitary := placeAt_mem_unitaryGroup (d.factor_unitary (c i))
  supported := placeAt_mem_supportedOperators _ _

def compensate (i : I) (K : KrausFamily Out Out) : KrausFamily Out Out :=
  ⟨K.Index, fun a => (turn d c i).opᴴ * K.op a⟩

theorem compensate_tp (i : I) (K : KrausFamily Out Out) (h : K.IsTP) :
    (compensate d c i K).IsTP := by
  let U := (turn d c i).op
  have hu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (turn d c i).unitary
  change ∑ a, (Uᴴ * K.op a)ᴴ * (Uᴴ * K.op a) = 1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hu, Matrix.one_mul]
  exact h

theorem compensate_ports (i : I) (K : KrausFamily Out Out)
    (h : ∀ a, K.op a ∈ ManyBody.supportedOperators Reg {site i}) (a : K.Index) :
    (compensate d c i K).op a ∈ ManyBody.supportedOperators Reg (waitGate (site i)).ports :=
  mul_mem (star_mem (turn d c i).supported) (h a)

theorem compensate_exact (i : I) (K : KrausFamily Out Out) (a : K.Index) :
    (turn d c i).op * (compensate d c i K).op a = K.op a := by
  change (turn d c i).op * ((turn d c i).opᴴ * K.op a) = _
  have hu : (turn d c i).op * (turn d c i).opᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (turn d c i).unitary
  rw [← Matrix.mul_assoc, hu, Matrix.one_mul]

/-- Joint interpretation of the same location in the proof and in the
physical schedule. Both the clean/faulty choice and the ports coincide. -/
inductive Match : List I → Steps → Steps → Prop
  | nil : Match [] [] []
  | ideal (i : I) {l : List I} {x y : Steps} (h : Match l x y) :
    Match (i :: l) (.ideal (waitGate (site i)) :: x) (.ideal (turn d c i) :: y)
  | marked (i : I) (E : Matrix Out Out ℂ)
      (hE : E ∈ ManyBody.supportedOperators Reg {site i}) {l : List I} {x y : Steps}
      (h : Match l x y) :
    Match (i :: l) (.replaced (waitGate (site i)) E hE :: x)
      (.replaced (turn d c i) ((turn d c i).op * E)
        (mul_mem (turn d c i).supported hE) :: y)

theorem realize (l : List I) (x : Steps)
    (h : x.map Step.gate = l.map (fun i => waitGate (site i))) :
    ∃ y, Match d c l x y := by
  induction l generalizing x with
  | nil =>
    have hx : x = [] := by simpa using h
    exact hx.symm ▸ ⟨_, .nil⟩
  | cons i l ih =>
    cases x with
    | nil => simp at h
    | cons a x =>
      obtain ⟨ha, hx⟩ := List.cons.inj h
      obtain ⟨y, hy⟩ := ih x hx
      cases a with
      | ideal g =>
        change g = _ at ha
        subst g
        exact ⟨_, .ideal i hy⟩
      | replaced g E hE =>
        change g = _ at ha
        subst g
        exact ⟨_, .marked i E hE hy⟩

variable {d c} {l : List I} {x y : List (Step (fun _ : PrivateReports.Site I p => ZMod p))}

theorem Match.schedule (h : Match d c l x y) :
    x.map Step.gate = l.map (fun i => waitGate (site (p := p) i)) ∧
      y.map Step.gate = l.map (turn d c) := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | ideal _ _ ih | marked _ _ _ _ ih =>
    exact ⟨congrArg (List.cons _) ih.1, congrArg (List.cons _) ih.2⟩

theorem Match.ports (h : Match d c l x y) :
    faultPorts (X := Reg) y = faultPorts (X := Reg) x := by
  induction h with
  | nil => rfl
  | ideal _ _ ih => exact ih
  | marked i _ _ _ ih => exact congrArg ({site i} ∪ ·) ih

theorem Match.avoids (h : Match d c l x y) (i : I) (hi : i ∉ l) :
    Commute (evalHistory x) (turn d c i).op := by
  induction h with
  | nil => exact Commute.one_left _
  | ideal j _ ih =>
    simp only [evalHistory, Step.op, waitGate, Matrix.mul_one]
    exact ih (fun h => hi (List.mem_cons_of_mem _ h))
  | marked j E hE _ ih =>
    have hij : site (p := p) j ≠ site i := fun h =>
      hi (List.mem_cons.mpr (.inl (congrArg Prod.fst h).symm))
    exact (ih (fun h => hi (List.mem_cons_of_mem _ h))).mul_left
      (commute_of_mem_supportedOperators_of_disjoint hE (turn d c i).supported
        (Finset.disjoint_singleton.mpr hij))

theorem Match.eval (h : Match d c l x y) (hn : l.Nodup) :
    evalHistory y = AddressedFaultSupport.eval (l.map (turn d c)) * evalHistory x := by
  induction h with
  | nil => exact (Matrix.one_mul _).symm
  | ideal i h ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hn
    simp only [evalHistory, Step.op, List.map_cons, AddressedFaultSupport.eval,
      waitGate, Matrix.mul_one, ih hl, Matrix.mul_assoc, (h.avoids i hi).eq]
  | marked i _ _ h ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hn
    simp only [evalHistory, Step.op, List.map_cons, AddressedFaultSupport.eval, ih hl,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (evalHistory _) (turn d c i).op, (h.avoids i hi).eq,
      Matrix.mul_assoc]

end

/-!
## Execution at the data boundary

The scheduled gate list ends with one location for every data site.
Reinterpreting those locations as Fourier gates leaves the chronological
prefix and every marked port unchanged. The identity holds on every
individual retained workspace label, with arbitrary earlier amplitudes.
-/

section

attribute [-instance] CompiledRecoveryAttachment.otherPortsFintype

local instance frameEnv : Fintype Env := inferInstance

def partialLayer (l : List I) : Op :=
  Matrix.piKronecker (fun i => if i ∈ l then d.factor (c i) else 1)

theorem partial_cons (i : I) (l : List I) (hi : i ∉ l) :
    partialLayer d c (i :: l) = partialLayer d c l * placeAt i (d.factor (c i)) := by
  rw [partialLayer, partialLayer, placeAt_eq_piKronecker, Matrix.piKronecker_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp [hi]
  · simp [hj]

theorem slice_site (i : I) (k : Env) (M : Matrix Out W ℂ) :
    slice k ((turn d c i).op * M) = placeAt i (d.factor (c i)) * slice k M := by
  ext y t
  let ψ : Unit × Out → ℂ := fun z => M z.2 t
  have he := congrFun (onData_placeAt i (d.factor (c i)) ψ)
    ((), outputSplit.symm (y, k))
  have hd : readData (outputSplit.symm (y, k)) = y :=
    congrArg Prod.fst (outputSplit.apply_symm_apply (y, k))
  have hs (x : W) : setData (outputSplit.symm (y, k)) x = outputSplit.symm (x, k) := by
    funext ⟨j, r⟩
    by_cases h : r = .inr 0 <;> simp [setData, outputSplit, h]
  change ((placeAt i (d.factor (c i)) : Op) *ᵥ
    (fun x => M (setData (outputSplit.symm (y, k)) x) t))
      (readData (outputSplit.symm (y, k))) = _ at he
  simp only [hs, hd] at he
  exact he.symm

theorem slice_turns (l : List I) (hn : l.Nodup) (k : Env) (M : Matrix Out W ℂ) :
    slice k (AddressedFaultSupport.eval (l.map (turn d c)) * M) =
      partialLayer d c l * slice k M := by
  induction l generalizing M with
  | nil => simp [partialLayer, AddressedFaultSupport.eval, Matrix.piKronecker_one]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, AddressedFaultSupport.eval, Matrix.mul_assoc, ih hl, slice_site,
      partial_cons _ _ i l hi, Matrix.mul_assoc]

theorem slice_all (l : List I) (hn : l.Nodup) (ha : ∀ i, i ∈ l)
    (k : Env) (M : Matrix Out W ℂ) :
    slice k (AddressedFaultSupport.eval (l.map (turn d c)) * M) =
      fourierLayer d c * slice k M := by
  rw [slice_turns _ _ _ hn]
  simp [partialLayer, ha, fourierLayer]

theorem eval_append (u v : Steps) :
    evalHistory (u ++ v) = evalHistory v * evalHistory u := by
  induction u with
  | nil => simp [evalHistory]
  | cons a u ih => simp only [List.cons_append, evalHistory, ih, Matrix.mul_assoc]

theorem fault_append (u v : Steps) :
    faultPorts (u ++ v) = faultPorts u ∪ faultPorts v := by
  induction u with
  | nil => simp [faultPorts]
  | cons a u ih => cases a <;> simp only [List.cons_append, faultPorts, ih, union_assoc]

variable {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I}

/-- Exactly one position for each of the data rotations. The original
wait list, including any repeated waits, is left in the prefix. -/
def positions (w : List Site) := w ++ (univ.toList.map (site (p := p)))

def turned (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I) (w : List Site) :=
  tailWithWaits C q order w ++ univ.toList.map (turn d c)

theorem interpret {ws : List (PrivateReports.Site I p)} (H : TailHistory C q order (positions ws)) :
    ∃ (u x y : Steps), H.steps = u ++ x ∧ Match d c univ.toList x y ∧
      (u ++ y).map Step.gate = turned d c C q order ws ∧
      faultPorts (u ++ y) = faultPorts H.steps ∧
      ∀ (k : Env) (M : Matrix Out W ℂ),
        slice k (evalHistory (u ++ y) * M) =
          fourierLayer d c * slice k (evalHistory H.steps * M) := by
  have hs : H.steps.map Step.gate =
      tailWithWaits C q order ws ++ univ.toList.map (fun i => waitGate (site (p := p) i)) := by
    rw [H.schedule_eq]
    simp only [tailWithWaits, positions, List.map_append, List.map_map,
      Function.comp_def, List.append_assoc]
  obtain ⟨u, x, hu, hg, hx⟩ := List.map_eq_append_iff.mp hs
  obtain ⟨y, hy⟩ := realize d c _ x hx
  refine ⟨u, x, y, hu, hy, ?_, ?_, ?_⟩
  · rw [List.map_append, hg, hy.schedule.2]
    rfl
  · rw [hu, fault_append, fault_append, hy.ports]
  · intro k M
    rw [hu, eval_append, eval_append, hy.eval (nodup_toList _), Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc, slice_all _ _ _ (nodup_toList _) (by simp)]

end

end

end FTQCLean.AharonovBenOr.RecoveryFaultSets.PhysicalFrame

/-!
## Native rectangles with physically marked data Fourier gates

Compile rotations at the two sets of terminal data slots. All earlier
waits are still present. Both work slices are retained and the original
clock tags and Kraus indices are unchanged.
-/

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets.PhysicalFrame

open AddressedFaultSupport RecoveryFaultLocations JointExtractionFault JointPhaseExtractionFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (d : FourierDirection) (c : I → (ZMod p)ˣ)
  {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I} {w : List (PrivateReports.Site I p)}

local notation "W" => JointExtractionFault.Word I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "Steps" => List (Step (fun _ : PrivateReports.Site I p => ZMod p))

variable (H : TailHistory C q order (positions w))

def physical : Steps :=
  (interpret d c H).choose ++ (interpret d c H).choose_spec.choose_spec.choose

theorem physical_schedule : (physical d c H).map Step.gate = turned d c C q order w :=
  (interpret d c H).choose_spec.choose_spec.choose_spec.2.2.1

theorem physical_ports : faultPorts (physical d c H) = faultPorts H.steps :=
  (interpret d c H).choose_spec.choose_spec.choose_spec.2.2.2.1

theorem physical_slice (k : Env) (M : Matrix Out W ℂ) :
    slice k (evalHistory (physical d c H) * M) =
      fourierLayer d c * slice k (evalHistory H.steps * M) :=
  (interpret d c H).choose_spec.choose_spec.choose_spec.2.2.2.2 k M

local notation "In" => JointExtractionFault.Input I p

theorem couple {D : LinearCode (ZMod p) I} {a : ℕ} {u : List I}
    {v : List (PrivateReports.Site I p)} (V : TailHistory D a u (positions v))
    (l k : Env) (P Q : Matrix Out In ℂ) (A B : Matrix In W ℂ) :
    slice l (evalHistory (physical .inverse c V) * (Q * B)) *
      slice k (evalHistory (physical .forward c H) * (P * A)) =
    (weightedFourierCircuit p c).adjoint.op * slice l (evalHistory V.steps * Q * B) *
      (weightedFourierCircuit p c).op * slice k (evalHistory H.steps * P * A) := by
  rw [physical_slice, physical_slice, fourierLayer_inverse, fourierLayer_forward,
    Matrix.mul_assoc (evalHistory V.steps), Matrix.mul_assoc (evalHistory H.steps),
    Matrix.mul_assoc _ (weightedFourierCircuit p c).op]

end

end FTQCLean.AharonovBenOr.RecoveryFaultSets.PhysicalFrame

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open AddressedFaultSupport RecoveryFaultSets RecoveryFaultLocations JointExtractionFault
open PhysicalFrame

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {j : Bool} {M : RecoveryMasks I}

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => WordPair I p

def withTurns (w : Waits I p) : Waits I p := fun j b => positions (w j b)

variable (d : DrawFront (f.schedule (withTurns w) j) M) (x z : I → Source I p)
  (rx rz : Source I p)

def realFront : KrausFamily W W :=
  ⟨(d.supplied x z rx rz f.weights).Index, fun a =>
    let i := d.stage x rx a.1
    let H := d.physical.ditExtract (∅, ()) i.1
    let T := d.physical.ditTail (∅, ()) i.2
    let J := d.physical.phaseExtract (∅, ()) i a.2.1.1.1
    let V := d.physical.phaseTail (∅, ()) i a.2.1.2.1
    let A := evalHistory H.steps * (prepare x).op a.1.1.1.2
    let B := evalHistory J.steps * (prepare z).op a.2.1.1.2
    slice a.2.2 (evalHistory (physical .inverse f.weights V) *
      ((attach rz).op a.2.1.2.2 * B)) *
    slice a.1.2 (evalHistory (physical .forward f.weights T) *
      ((attach rx).op a.1.1.2.2 * A))⟩

set_option maxHeartbeats 800000 in
-- Instantiate both data suffixes at the supplied source and native Kraus labels.
theorem realFront_op (a : (d.supplied x z rx rz f.weights).Index) :
    (f.realFront d x z rx rz).op a = (d.supplied x z rx rz f.weights).op a := by
  let i := d.stage x rx a.1
  let H := d.physical.ditExtract (∅, ()) i.1
  let T := d.physical.ditTail (∅, ()) i.2
  let J := d.physical.phaseExtract (∅, ()) i a.2.1.1.1
  let V := d.physical.phaseTail (∅, ()) i a.2.1.2.1
  let A := evalHistory H.steps * (prepare x).op a.1.1.1.2
  let B := evalHistory J.steps * (prepare z).op a.2.1.1.2
  exact couple f.weights T V a.2.2 a.1.2 ((attach rx).op a.1.1.2.2)
    ((attach rz).op a.2.1.2.2) A B

theorem realFront_eq : f.realFront d x z rx rz = d.supplied x z rx rz f.weights := by
  let L := d.supplied x z rx rz f.weights
  exact congrArg (fun op => @KrausFamily.mk W W L.Index L.fintype op)
    (funext (f.realFront_op d x z rx rz))

variable {A : Type} [DecidableEq A] {G : Bool → Type} [∀ b, Fintype (G b)]
  (c : f.SuppliedClock (withTurns w) G ↪ A) (F : Finset A) (a : f.Workshop (withTurns w) G)

def realGate : KrausFamily Q Q :=
  let P := f.transversal (bodyPart c) F a.rest
  let B := fun j => f.realFront (f.front (bodyPart c) F a.rest j)
    (f.ready c F a j false) (f.ready c F a j true) (a.reserves j false) (a.reserves j true)
  (KrausFamily.mk P.Outcome P.operator).comp (together (B false) (B true))

theorem realGate_eq : f.realGate c F a = f.issued c F a := by
  simp only [realGate, realFront_eq, issued, preparedFront]

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

/-!
## Measured accuracy for the native data-rotation schedule

This version of the measured circuit executes the single-site data
rotations as physical marked gates. The two directions have their own
locations in each block. There is no assumption of independence across
these locations, the source clocks, arithmetic or readout.
-/

section

open scoped ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeSource RecoveryFaultSets

noncomputable section

/-- Transport the subsequent controller to an equal first instrument,
retaining its entire outcome alphabet. -/
def continueAt {X : Type} [Fintype X] (K L : KrausFamily X X) (h : K = L)
    (g : L.Index → KrausFamily X X) : KrausFamily X X :=
  follow K fun i => g (cast (congrArg KrausFamily.Index h) i)

theorem continueAt_eq {X : Type} [Fintype X] (K L : KrausFamily X X) (h : K = L)
    (g : L.Index → KrausFamily X X) : continueAt K L h g = follow L g := by
  subst L
  rfl

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  {w : Waits I p} {A : Type} [DecidableEq A] {R : Type} {t : ℕ}

local notation "Q" => (ZMod p × ZMod p)
local notation "W" => WordPair I p

variable {G : Bool → Type} [∀ b, Fintype (G b)]

def realSequence : {t : ℕ} → (c : Fin t → f.SuppliedClock (withTurns w) G ↪ A) →
    (F : Finset A) → f.Program t c F → KrausFamily W W
  | 0, _, _, _ => KrausFamily.single 1
  | _ + 1, c, F, a =>
    continueAt (f.realGate (c 0) F a.1) (f.issued (c 0) F a.1) (f.realGate_eq (c 0) F a.1)
      (fun i => realSequence (fun j => c j.succ) F (a.2 i))

variable (c : Fin t → f.SuppliedClock (withTurns w) G ↪ A)
  (s : ReadClock I p A)

theorem realSequence_eq (F : Finset A) (a : f.Program t c F) :
    f.realSequence c F a = f.execute c F a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [realSequence, continueAt_eq, execute]
    exact congrArg (follow _) (funext fun i => ih _ (a.2 i))

def observedCircuit (F : Finset A) (l : ReadDevices s F) (K : KrausFamily W W)
    (ψ : R × Q → ℂ) : Q → Matrix R R ℂ :=
  decodedReferenceBlock f.points f.degree l.transfer
    (applyReadoutResponse (fun a : K.Index × (terminal s F l).Outcome =>
      (terminal s F l).operator a.2 * (K.op a.1 * readoutCode f.points f.nz f.degree)) ψ)

theorem observedCircuit_eq (F : Finset A) (l : ReadDevices s F) (a : f.Program t c F)
    (ψ : R × Q → ℂ) :
    f.observedCircuit s F l (f.realSequence c F a) ψ = f.outputBlocks s F l c a ψ := by
  rw [realSequence_eq]
  rfl

variable {Ω : Type} [Fintype A] [Fintype Ω] [Fintype R] {n : ℕ}

/-- The data gates on both sides of the phase extraction are among
the paid locations. Only the initial encoding, indicated fresh
resources and operations outside this clock remain ideal. -/
theorem frame_accuracy (c : Fin t → f.PhysicalClock (withTurns w) ↪ A)
    (s : ReadClock I p A) (hp : 0 < f.degree) (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (η : ℝ) (hr : ∀ a, law.rates a ≤ η) (d : ∀ x : Finset A × Ω, f.Machine c s hp x.1)
    (ψ : R × Q → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    let actual (x : Finset A × Ω) :=
      readoutCQ i (f.observedCircuit s x.1 (d x).read (f.realSequence c x.1
        (f.compileControl hp c x.1 (d x).control)) ψ)
    let ideal := readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))
    traceNorm ((∑ x, (law.pairWeight x : ℂ) • actual x) - ideal) ≤ 2 * f.loss c s η := by
  simp only [observedCircuit_eq]
  exact f.factory_accuracy c s hp i law η hr d ψ hψ

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

end

/-!
## Accounting for the weighted data rotations

Each of the two blocks gets two sets of onsite rotations. These are
additional locations, even when the previous private tail ends in a
wait on the very same wire. The probability estimate counts them.
-/

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeSource RecoveryFaultSets RecoveryFaultLocations PhysicalFrame

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

private theorem four_lengths (a b c d : ℕ) :
    Fintype.card (RecoveryClock.Location (Fin a) (Fin b) (Fin c) (Fin d)) =
      a + (b + (c + d)) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
  simp only [Fintype.card_fin]

theorem block_turns (w : Waits I p) (j : Bool) :
    Fintype.card (f.schedule (withTurns w) j).Clock =
      Fintype.card (f.schedule w j).Clock + 2 * Fintype.card I := by
  rw [four_lengths, four_lengths]
  simp only [schedule, withTurns, tailWithWaits, positions,
    List.length_append, List.length_map, length_toList, card_univ]
  omega

theorem pair_turns (w : Waits I p) :
    Fintype.card (f.Clock (withTurns w)) = Fintype.card (f.Clock w) + 4 * Fintype.card I := by
  have h (v : Waits I p) : Fintype.card (f.Clock v) =
      Fintype.card (f.schedule v true).Clock + Fintype.card (f.schedule v false).Clock +
        Fintype.card (SUMClock I p (fullSchedule I).order) := by
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.sum_bool]
  rw [h, h w, block_turns, block_turns]
  omega

theorem source_turns (w : Waits I p) (G : Bool → Type) [∀ b, Fintype (G b)] :
    Fintype.card (f.SuppliedClock (withTurns w) G) =
      Fintype.card (f.SuppliedClock w G) + 4 * Fintype.card I := by
  have h (v : Waits I p) : Fintype.card (f.SuppliedClock v G) =
      Fintype.card (Bool × (Σ b, I × G b)) + Fintype.card (f.Clock v) := Fintype.card_sum
  rw [h, h w, pair_turns, add_assoc]

theorem ledger_turns (w : Waits I p) (G : Bool → Type) [∀ b, Fintype (G b)] (t : ℕ) :
    Fintype.card (f.SuppliedLedger (withTurns w) G t) =
      Fintype.card (f.SuppliedLedger w G t) + t * (4 * Fintype.card I) := by
  rw [work_card, work_card, source_turns]
  ring

namespace Thirteen

attribute [local instance] prime

abbrev Live (t : ℕ) := frame.PhysicalLedger (withTurns waits) t

theorem live_count (t : ℕ) :
    Fintype.card (Live t) = Fintype.card (Occurrences t) + t * 52 := by
  simpa only [Fintype.card_fin] using frame.ledger_turns waits (fun _ => Port (Fin 13) 17) t

open scoped _root_.Classical in
def apparatus (t : ℕ) (F : Finset (Live t)) :
    frame.Machine (frame.workClock (withTurns waits) _ t)
      (frame.workRead (withTurns waits) _ t) positive F :=
  frame.omissionsMachine positive _ _ F

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

/-!
## Measured native recovery controlled by physical child flags

This is a use of the counting theorem on the actual native ledger.
The physical model here installs a local replacement **only** at a
nonsparse child. It does not assert that a concatenated polynomial
implementation of that child has been reduced to such a replacement.
-/

section

open scoped ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeSource RecoveryFaultSets PhysicalClock ChildClock

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  {w : Waits I p} {A B Ω R : Type} [DecidableEq B] [Fintype B] [Fintype A] [DecidableEq A]
  [Fintype Ω] [Fintype R] {t n m r : ℕ}

local notation "Q" => (ZMod p × ZMod p)

variable (c : Fin t → f.PhysicalClock w ↪ B) (s : ReadClock I p B) (hp : 0 < f.degree)

/-- An arbitrary controller defined only on actual microscopic input
pairs. The default instrument is used only on inconsistent zero-mass
rows of the extended law. -/
def fillRows (mark : Finset A → Finset B)
    (d : ∀ x : Finset A × Ω, f.Machine c s hp (mark x.1))
    (y : Finset B × (Finset A × Ω)) : f.Machine c s hp y.1 :=
  if h : mark y.2.1 = y.1 then h ▸ d y.2 else f.omissionsMachine hp c s y.1

omit [Fintype B] [Fintype A] [DecidableEq A] [Fintype Ω] in
theorem fillRows_eq (mark : Finset A → Finset B)
    (d : ∀ x : Finset A × Ω, f.Machine c s hp (mark x.1)) (x : Finset A × Ω) :
    f.fillRows c s hp mark d (mark x.1, x) = d x := by
  simp [fillRows]

theorem factory_from_clocks (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (trees : B → ChildClock m A r) (k : ℕ) {μ : ℕ}
    (hm : ReuseLE (forest trees) μ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : ∀ a, law.rates a ≤ q ^ μ)
    (d : ∀ x : Finset A × Ω, f.Machine c s hp (coarse (forest trees) k x.1))
    (ψ : R × Q → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    let actual (x : Finset A × Ω) :=
      let F := coarse (forest trees) k x.1
      readoutCQ i (f.outputBlocks s F (d x).read c
        (f.compileControl hp c F (d x).control) ψ)
    let ideal := readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))
    traceNorm ((∑ x, (law.pairWeight x : ℂ) • actual x) - ideal) ≤
      2 * f.loss c s (bound m k q r) := by
  let mark := coarse (forest trees) k
  let g := f.fillRows c s hp mark d
  let obs (y : Finset B × (Finset A × Ω)) :=
    readoutCQ i (f.outputBlocks s y.1 (g y).read c
      (f.compileControl hp c y.1 (g y).control) ψ)
  have he := joint_sum law trees k hm hq hq1 hr obs
  have hh := f.factory_accuracy c s hp i (joint law trees k hm hq hq1 hr)
    (bound m k q r) (fun _ => le_rfl) g ψ hψ
  dsimp only at hh ⊢
  rw [he] at hh
  simpa only [obs, g, mark, fillRows_eq] using hh

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

end
