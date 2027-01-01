/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.EchoArray
import FTQCLean.Machine.Transport.Array.ReturnProcess

/-!
# Exact noisy evolution for echoed extraction

The physical circuit includes all travel phases, two noisy refocusing
pulses on every trip, an explicit projector for the recorded result,
and a noisy return that can depend on that result. We use a product
frame to remove the transport phases. It is an algebraic change of
variables and requires no estimate of the field.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome
  AmplitudeMasks
open PermutationCat.Quantum (evolve)
open PersistentEnv (Joint Couplings)
open scoped Kronecker MatrixOrder

namespace AtomArray.Transport.Echo

noncomputable section

set_option synthInstance.maxSize 1024

open Cat
open Cat.Cells (locations)
open Cat.Contacts (Register Tips)
open Cat.Timeline (Device Result shot)
open Cat.Perturbations (Raw)

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Refocusing also preserves unrestricted dynamics on the measured
ancillas and bath. -/
def Frame.tail {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {w : A → ℝ} (G : Frame (A ⊕ B)) (P : Timeline.Return.Pulse B E w) :
    Timeline.Return.Pulse B E w where
  live := G.transform P.live
  free := G.adapt P.free
  ancilla := G.adapt_support P.ancilla
  unitary := G.adapt_gram P.unitary

theorem Frame.tail_eval {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {w : A → ℝ}
    (G : Frame (A ⊕ B)) (P : Timeline.Return.Pulse B E w) :
    (G.tail P).eval (fun _ => .actual) = G.adapt (P.eval fun _ => .actual) := by
  rw [Timeline.Return.Pulse.eval, Timeline.Return.Pulse.eval, G.adapt_mul, Frame.tail]
  exact congrArg (G.adapt P.free * ·) (G.actual P.live)

/-- Index a list of beats by any definitionally convenient size. -/
private theorem index_list {A : Type} (b : List A) {n : ℕ} (h : b.length = n) :
    ∃ g : Fin n → A, List.ofFn g = b := by
  subst n
  exact ⟨b.get, List.ofFn_get b⟩

namespace Compiled

variable {J K Q V : Type} [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  {params : Params} {u t : ℕ} {F clock : ℕ → ℕ} {Z : Finset Point}
  {C : CSSCode Q} {s nx nz : ℕ} {D : Quantum.Design C J K V (s + 1)}
  {τ : Perm (Fin s)} {cx : Ports D.Aᵀ (Fin nx)} {cz : Ports D.Bᵀ (Fin nz)}
  {pos : Register J K Q V s → Point} (R : Compiled D τ cx cz params u F Z pos)

local notation "A" => Register J K Q V s
local notation "B" => W (Tips J K V) s

/-- The outbound travel phase followed by the detector perturbation.
The ideal projection itself will be applied separately. -/
def detector : Beat A :=
  ⟨[],[],fun f => f.phase R.readout.trip.out,
    fun f => Frame.rotations (f.phase R.readout.trip.out)⟩

def display (i : Fin (s + 3)) :=
  (R.piece i).beats ++ if i = Fin.last (s + 2) then [R.detector] else []

/-- The trajectory up to, and excluding, projection. -/
def plan : Timeline.Plan D τ cx cz where
  step i := (R.display i).map Beat.ideal
  emits i := by
    rw [display, List.map_append, List.flatten_append, Program.original, R.plain]
    split <;> simp [detector]

theorem pulse_account : R.plan.ticks + 2 = R.pulses := by
  rw [pulses, R.beats_eq, Timeline.Plan.ticks]
  have he (i) : (R.plan.step i).length =
      (R.piece i).beats.length + if i = Fin.last (s + 2) then 1 else 0 := by
    simp [plan, display, apply_ite List.length]
  simp only [he, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

theorem indexing (i : Fin (s + 3)) :
    ∃ g : Fin (R.plan.step i).length → Beat A, List.ofFn g = R.display i :=
  index_list _ (by simp only [plan, List.length_map])

def signal (i : Fin (s + 3)) := (R.indexing i).choose

theorem signal_eq (i : Fin (s + 3)) : List.ofFn (R.signal i) = R.display i :=
  (R.indexing i).choose_spec

theorem ideal (i : Fin (s + 3)) :
    (fun j => (R.signal i j).ideal) = (R.plan.step i).get := by
  apply List.ofFn_injective
  rw [List.ofFn_get]
  change List.ofFn (Beat.ideal ∘ R.signal i) = _
  rw [← List.map_ofFn, R.signal_eq]
  rfl

/-- The detector projection is separate. The other pulse instructions
come from precisely the programs checked by the scheduler. -/
theorem pulses_before (i : Fin (s + 3)) :
    (List.ofFn fun j => (R.signal i j).pulse).flatten = (R.piece i).emits := by
  change (List.ofFn (Beat.pulse ∘ R.signal i)).flatten = _
  rw [← List.map_ofFn, signal_eq, display, List.map_append, List.flatten_append,
    Program.physical]
  split <;> simp [detector]

/-- Each stage includes every move of the corresponding machine
program and, in the last stage, the trip to the detector. -/
theorem movement_before (hp : ∀ i, pos i ∈ Z) (i : Fin (s + 3)) (f : Field A) :
    (∑ j, (R.signal i j).phase f) = f.angle params (layout params pos) (R.piece i).ops +
      if i = Fin.last (s + 2) then f.phase R.readout.trip.out else 0 := by
  rw [← List.sum_ofFn]
  change (List.ofFn ((fun g : Beat A => g.phase f) ∘ R.signal i)).sum = _
  rw [← List.map_ofFn, signal_eq, display, List.map_append, List.sum_append,
    (R.piece i).movement hp]
  split <;> simp [detector]

/-- If the field is fixed throughout the round, the sum through the
return from readout accounts for every move of the single checked run. -/
theorem movement_all (hp : ∀ i, pos i ∈ Z) (f : Field A) :
    f.angle params (layout params pos) R.ops = (∑ i, ∑ j, (R.signal i j).phase f) +
      f.phase R.readout.trip.back := by
  obtain ⟨x,hx,_⟩ := R.body.checked hp
  rw [ops, ← hx, f.angle_append x.run, x.final, hx, R.body.movement hp]
  have he : (R.body.beats.map fun g => g.phase f).sum =
      ∑ i, f.angle params (layout params pos) (R.piece i).ops := by
    simp_rw [Program.movement _ hp]
    simp only [Program.beats, body, List.flatMap_def, List.map_flatten, List.map_ofFn,
      Function.comp_def, List.sum_flatten, List.sum_ofFn, List.map_map]
  simp only [movement_before R hp, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, he,
    add_assoc]
  exact congrArg (_ + ·) (Echo.movement R.readout f)

/-- Residual product frame after a stage. Only the readout trip
leaves an open frame, until the two final pulses. -/
def pending (i : Fin (s + 3)) (f : Field A) :=
  if i = Fin.last (s + 2) then R.detector.after f else Frame.identity A

theorem chain (i : Fin (s + 3)) (f : Field A) :
    Beat.Chain f (Frame.identity A) (List.ofFn (R.signal i)) (R.pending i f) := by
  rw [R.signal_eq, display]
  refine ((R.piece i).chain f).append ?_
  unfold pending
  split
  · refine .cons ?_ (.nil _)
    simp only [Beat.Relates, Beat.applied, detector, Frame.matrix_identity, zeroOp_nil,
      Frame.matrix_rotations, Matrix.mul_one, Matrix.one_mul]
  · exact .nil _

variable (f : Fin (s + 3) → Field (Register J K Q V s)) (P : Device R.plan E 2)

/-- Frame at the instant of measurement. -/
def outbound := R.detector.after (f (Fin.last (s + 2)))

/-- Frame immediately after the first post-readout refocusing pulse. -/
def midway := (Frame.invert A).compose (R.outbound f)

/-- Physical rotation on the return path. -/
def inbound := Frame.rotations ((f (Fin.last (s + 2))).phase R.readout.trip.back)

/-- Apply only local changes of basis to the perturbations. -/
def transformed : Device R.plan E 2 where
  w := P.w
  w' := P.w'
  before d := ((R.signal d.1 d.2).after (f d.1)).transform (P.before d)
  after y k := if k = 0 then (R.midway f).tail (P.after y k) else P.after y k

/-- Travel phases, actual gates and residual interactions, up to
the measurement. No change of frame in this definition. -/
def stage (i : Fin (s + 3)) : Joint A E :=
  evolve fun j => (P.before ⟨i,j⟩).eval (fun _ => .actual) *
    ((R.signal i j).applied (f i) ⊗ₖ (1 : Matrix E E ℂ))

def before := evolve (R.stage f P)

theorem stage_eq (i : Fin (s + 3)) :
    R.stage f P i = (R.pending i (f i)).joint E *
      R.plan.factor (R.transformed f P).before (fun _ => .actual) i := by
  have hu := (R.chain i (f i)).execute (R.signal i)
    (fun j => (P.before ⟨i,j⟩).eval (fun _ => .actual))
  rw [Frame.joint_identity, Matrix.mul_one] at hu
  rw [stage, hu, Timeline.Plan.factor, Bath.execute, ← R.ideal]
  simp only [transformed, Frame.actual]

theorem before_eq :
    R.before f P = (R.outbound f).joint E *
      R.plan.unitary (R.transformed f P).before (fun _ => .actual) := by
  have he : (fun i : Fin (s + 2) => R.stage f P i.castSucc) =
      fun i => R.plan.factor (R.transformed f P).before (fun _ => .actual) i.castSucc := by
    funext i
    rw [R.stage_eq, pending, ite_eq_right (Fin.castSucc_ne_last _), Frame.joint_identity,
      Matrix.one_mul]
  rw [before, Spectators.evolve_last, he, R.stage_eq, pending, ite_eq_left rfl,
    Timeline.Plan.unitary, Spectators.evolve_last (R.plan.factor _ _), Matrix.mul_assoc,
    outbound]

theorem turnaround :
    (Frame.invert A).joint E * (R.inbound f).joint E = ((R.midway f).joint E)ᴴ := by
  have hg := (R.midway f).joint_gram' (E := E)
  have he : (Frame.invert A).joint E * (R.inbound f).joint E * (R.midway f).joint E = 1 := by
    rw [Frame.joint, Frame.joint, Frame.joint, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul, midway, Frame.matrix_compose, Frame.matrix_invert,
      inbound, outbound, detector]
    simp only [Frame.matrix_rotations]
    rw [← (f _).paired R.readout.trip.paired, ← Matrix.mul_assoc, reverse_phase,
      ← rotation_add, neg_add_cancel, rotation_zero, one_kronecker_one]
  calc
    _ = (Frame.invert A).joint E * (R.inbound f).joint E * 1 := (Matrix.mul_one _).symm
    _ = _ := by rw [← hg, ← Matrix.mul_assoc, he, Matrix.one_mul]

/-- Readout is followed by two noisy global Raman pulses with the
return motion in between. -/
def after (y : Raw J K V s) :=
  (P.after y 1).eval (fun _ => .actual) * (Frame.invert A).joint E *
    (R.inbound f).joint E * (P.after y 0).eval (fun _ => .actual) * (Frame.invert A).joint E

private theorem two {q b : Type} [Fintype q] [DecidableEq q]
    [Fintype b] [DecidableEq b] {w : Fin 2 → q → ℝ}
    (U : ∀ k, Timeline.Return.Pulse b E (w k)) :
    Timeline.Return.execute U (fun _ => .actual) =
      (U 1).eval (fun _ => .actual) * (U 0).eval (fun _ => .actual) := by
  rw [Timeline.Return.execute, Quantum.evolve_succ, Quantum.evolve_succ]
  change (1 : Joint (q ⊕ b) E) * (U 1).eval (fun _ => .actual) *
    (U 0).eval (fun _ => .actual) = _
  rw [Matrix.one_mul]

theorem after_eq (y : Raw J K V s) :
    R.after f P y * (R.outbound f).joint E =
      Timeline.Return.execute ((R.transformed f P).after y) (fun _ => .actual) := by
  have hx : (Frame.invert A).joint E * (R.outbound f).joint E = (R.midway f).joint E := by
    rw [Frame.joint, Frame.joint, Frame.joint, ← mul_kronecker_mul, Matrix.one_mul,
      midway, Frame.matrix_compose]
  rw [after, Matrix.mul_assoc _ ((Frame.invert A).joint E) ((R.outbound f).joint E), hx,
    Matrix.mul_assoc _ ((Frame.invert A).joint E) ((R.inbound f).joint E), R.turnaround]
  rw [two]
  change _ = (P.after y 1).eval (fun _ => .actual) *
    ((R.midway f).tail (P.after y 0)).eval (fun _ => .actual)
  rw [Frame.tail_eval, Frame.adapt]
  simp only [Matrix.mul_assoc]

/-- Direct expression for a physical branch. The first index is the
detector record. The second is traced out after both Raman pulses. -/
def measure (y : Raw J K V s) :=
  (readoutLayer (auxiliary Q B)).branchOp (bits _ (Sum.elim 0 y))

def physical (x : Result J K V s) : Joint Q E :=
  shot x.2 (R.after f P x.1 * (measure (Q := Q) x.1 ⊗ₖ 1) * R.before f P)

theorem commute (y : Raw J K V s) :
    (measure (Q := Q) y ⊗ₖ (1 : Matrix E E ℂ)) * (R.outbound f).joint E =
      (R.outbound f).joint E * (measure (Q := Q) y ⊗ₖ 1) := by
  rw [Frame.joint, ← mul_kronecker_mul, ← mul_kronecker_mul]
  exact congrArg (fun M => M ⊗ₖ ((1 : Matrix E E ℂ) * 1)) (Echo.readout _ _ _).eq

/-- The two complete physical histories agree, including the exact
projection time and the final unobserved indices. -/
theorem physical_eq (x : Result J K V s) :
    R.physical f P x = (R.transformed f P).row (fun _ => .actual) x := by
  rcases x with ⟨y,z⟩
  rw [physical, Device.row, Timeline.projected, R.before_eq]
  simp only [Function.comp_def]
  rw [Matrix.mul_assoc (R.after f P y), ← Matrix.mul_assoc _ ((R.outbound f).joint E),
    R.commute, Matrix.mul_assoc _ (measure (Q := Q) y ⊗ₖ 1),
    ← Matrix.mul_assoc (R.after f P y), R.after_eq, Matrix.mul_assoc]
  rfl

/-- Integrated noise budget, unchanged by the basis transformation. -/
theorem budget (v₀ : V) {η : ℝ} (h : P.Budget v₀ η) :
    (R.transformed f P).Budget v₀ η := h

/-- A uniform residual strength per physical pulse suffices. The
integrated bound has no movement-time factor. -/
theorem budget_of_pulses (v₀ : V) {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ∀ d i, P.w d i ≤ ε)
    (h₀ : ∀ d i, locations D d.1 i = ∅ → P.w d i = 0)
    (hw' : ∀ k q, P.w' k q ≤ ε) :
    P.Budget v₀ (R.pulses * ε) := by
  have h := P.budget_of_profile v₀ (fun _ => ε) (fun _ => ε)
    (fun _ => hε) (fun _ => hε) hw h₀ hw'
  rw [← R.pulse_account, Nat.cast_add, add_mul]
  simpa only [sum_const, card_univ, R.plan.card_tick, Fintype.card_fin,
    nsmul_eq_mul] using h

section Memory

variable {T : ℕ} {η : ℝ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
  (fields : Fin T → Fin (s + 3) → Field (Register J K Q V s))
  (noise : Fin T → Device R.plan E 2) (ξ : E → ℂ)

/-- The bath is initialized just once. The detector bits are the
first component of every pair of words. -/
def run (y : (Fin T → Result J K V s) × E) :=
  PersistentEnv.exit ξ y.2 (evolve fun t => R.physical (fields t) (noise t) (y.1 t))

def corrected (y : Quantum.Process.Outcome J K ((Fin T → Result J K V s) × E)) :=
  D.recovery (Timeline.reports y.1.1) y.2 * R.run fields noise ξ y.1

/-- Output including the virtual ideal terminal quantum recovery. -/
def output (ψ : (Q → F2) × Ref → ℂ) :=
  ∑ y, vecMulVec (ClusterChannels.act (R.corrected fields noise ξ y) ψ)
    (star (ClusterChannels.act (R.corrected fields noise ξ y) ψ))

/-- Destructive logical Z readout lacks a terminal quantum recovery. -/
def destructive (ψ : (Q → F2) × Ref → ℂ) :=
  ∑ y : (Fin T → Result J K V s) × E, Quantum.observe (D.readZ (Timeline.reports y.1))
    (ClusterChannels.act (R.run fields noise ξ y) ψ)

variable (hξ : star ξ ⬝ᵥ ξ = 1) (hτ : ∀ j, τ j ≠ j) (v₀ : V)
  (hη : 0 ≤ η) (hw : ∀ t, (noise t).Budget v₀ η)

def process : Quantum.Process D T (Fin T × Timeline.Tag J K Q V s)
    ((Fin T → Result J K V s) × E) η :=
  Device.process (fun t => R.transformed (fields t) (noise t)) ξ hξ hτ v₀ hη hw

theorem actual (y : (Fin T → Result J K V s) × E) :
    (R.process fields noise ξ hξ hτ v₀ hη hw).branch (fun _ => .actual) y =
      R.run fields noise ξ y := by
  simp only [run, physical_eq]
  exact Device.branch (fun t => R.transformed (fields t) (noise t)) ξ hξ hτ v₀ hη hw y

theorem output_eq (ψ : (Q → F2) × Ref → ℂ) :
    (R.process fields noise ξ hξ hτ v₀ hη hw).output ψ = R.output fields noise ξ ψ := by
  simp only [Quantum.Process.output, Quantum.Process.vectors, Quantum.Process.corrected,
    actual, output, corrected]
  rfl

theorem destructive_eq (ψ : (Q → F2) × Ref → ℂ) :
    (R.process fields noise ξ hξ hτ v₀ hη hw).destructive ψ =
      R.destructive fields noise ξ ψ := by
  simp only [Quantum.Process.destructive, Quantum.Process.raw, actual, destructive]
  rfl

include hξ hτ hη hw in
/-- Echoed memory under arbitrarily large reversible transport phases.
Only the residual perturbation budget enters the bound. -/
theorem traceDistance_le_sectors
    {ψ : (Q → F2) × Ref → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hc : ClusterChannels.act C.toStabCode.projector ψ = ψ)
    {r c d : ℕ} {a z b : ℝ} (hd : C.toStabCode.DistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ r) (hwB : ∀ j, hammingNorm (D.B j) ≤ r)
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c)
    (hu : 0 ≤ a) (hu' : a ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (ha : η ≤ SyndromeTransfer.budget (degree r r c c) ((s + 2) * Fintype.card V)
      1 a b * z) :
    traceDistance (vecMulVec ψ (star ψ)) (R.output fields noise ξ ψ) ≤
      3 * (Real.exp (z ^ d * (Fintype.card (Node J K Q T) * a)) - 1) := by
  rw [← R.output_eq fields noise ξ hξ hτ v₀ hη hw]
  exact (R.process fields noise ξ hξ hτ v₀ hη hw).traceDistance_le_sectors
    hd hwA hwB hcA hcB Timeline.label_size hψ hc hu hu' hb hz hz' hη ha

include hξ hτ hη hw in
/-- The decoded Z word and arbitrary reference, with noisy return
dynamics even *after* the ancilla detector results have been saved. -/
theorem destructive_distance
    {ψ : (Q → F2) × Ref → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hc : ClusterChannels.act C.toStabCode.projector ψ = ψ)
    {r r' c c' d : ℕ} {a z b : ℝ} (hd : C.XDistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ r) (hwB : ∀ j, hammingNorm (D.B j) ≤ r')
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c')
    (hu : 0 ≤ a) (hu' : a ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (ha : η ≤ SyndromeTransfer.budget (degree r r' c c') ((s + 2) * Fintype.card V)
      1 a b * z) :
    traceDistance (R.destructive fields noise ξ ψ) (Quantum.observe (Quantum.label C) ψ) ≤
      Real.exp (z ^ d * (Fintype.card (Node J K Q T) * a)) - 1 := by
  rw [← R.destructive_eq fields noise ξ hξ hτ v₀ hη hw]
  exact (R.process fields noise ξ hξ hτ v₀ hη hw).destructive_distance
    hd hwA hwB hcA hcB Timeline.label_size hψ hc hu hu' hb hz hz' hη ha

end Memory

end Compiled

end

end AtomArray.Transport.Echo
