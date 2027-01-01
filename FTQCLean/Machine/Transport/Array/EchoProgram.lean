/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.EchoFrame
import FTQCLean.Machine.Transport.Cat.Contacts

/-!
# Compiling matching layers with spin echoes

Direct Hadamards take one pulse. For a controlled-Z, make one visit,
pulse the pairs and perform two global bit flips separated by a retraced
journey. An echoed CNOT matching thus takes five pulses. Each pulse is
a separate opportunity for local perturbations. We retain both the list
of physical operations and the order of the product rotations.
-/

open Finset Matrix

namespace AtomArray.Transport.Echo

noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params}
  {u D D' T T' B B' t : ℕ} {F ticks : ℕ → ℕ} {W : Finset Point}
  {p : A → Point} {m n : FlatCircuit A}

/-- One instruction of the echoed matching compiler. -/
inductive Instruction (params : Params) (u : ℕ) (F : ℕ → ℕ) (W : Finset Point)
    (p : A → Point) where
  | h (qs : List A) (distinct : qs.Nodup)
  | cz (ps : List (A × A)) (v : Visit params u F W p (emitRydberg ps))

namespace Instruction

local notation "Inst" => Instruction params u F W p

def ideal : Inst → FlatCircuit A
  | .h qs _ => hadamards qs
  | .cz ps _ => emitRydberg ps

def emits : Inst → FlatCircuit A
  | .h qs _ => hadamards qs
  | .cz ps _ => Echo.circuit (emitRydberg ps)

/-- Physical substeps, with the movement-induced phases on the pulses
at the end of each trip. -/
def beats : Inst → List (Beat A)
  | .h qs _ => [Beat.home (hadamards qs)]
  | .cz ps v => Beat.excursion v (emitRydberg ps)

theorem chain (f : Field A) (a : Inst) :
    Beat.Chain f (Frame.identity A) a.beats (Frame.identity A) := by
  cases a with
  | h => exact Beat.home_chain _ _
  | cz ps v => exact Beat.excursion_chain v f _ (rydberg ps _)

theorem original (a : Inst) : (a.beats.map Beat.ideal).flatten = a.ideal := by
  cases a <;> simp [beats, Beat.excursion, Beat.home, ideal]

theorem physical (a : Inst) : (a.beats.map Beat.pulse).flatten = a.emits := by
  cases a <;> simp [beats, Beat.excursion, Beat.home, emits, Echo.circuit]

theorem no_measure (a : Inst) : a.emits.numMeas = 0 := by
  cases a with
  | h => exact numMeas_hadamards _
  | cz ps =>
    rw [emits, count_meas]
    exact Cat.Contacts.numMeas_rydberg ps

theorem matrix (a : Inst) : zeroOp a.emits = zeroOp a.ideal := by
  cases a with
  | h => rfl
  | cz => exact zeroOp_circuit _

def operations : Inst → List (Op A)
  | .h qs _ => [.raman (qs.map CliffordGate.H)]
  | .cz _ v => (implement v).ops

def duration : Inst → ℕ
  | .h _ _ => params.tRaman
  | .cz _ v => (implement v).trace.totalDur

theorem checked (hp : ∀ i, p i ∈ W) (a : Inst) :
    ∃ x : Implementation params u F W p p a.emits,
      x.ops = a.operations ∧ x.trace.totalDur = a.duration := by
  cases a with
  | h qs hd =>
    have hv : (Machine params A).valid (layout params p) (.raman (qs.map CliffordGate.H)) =
        true := by
      change (_ && isDisjointB _) = true
      rw [Bool.and_eq_true, isDisjointB_iff]
      constructor
      · simp [isSingleQubitRaman]
      · simp only [Moment.IsDisjoint, List.pairwise_map, CircuitInstr.support_gate,
          CliffordGate.support, disjoint_singleton]
        exact hd
    have he : (Instruction.h (params := params) (u := u) (F := F) (W := W) (p := p)
        qs hd).emits = (Machine params A).emit (layout params p)
          (.raman (qs.map CliffordGate.H)) := by
      simp [emits, hadamards, Machine, Function.comp_def]
    rw [he]
    exact ⟨Implementation.single hp hp hv rfl trivial trivial,rfl,rfl⟩
  | cz ps v => exact ⟨implement v,rfl,rfl⟩

theorem movement (f : Field A) (a : Inst) :
    f.angle params (layout params p) a.operations =
      (a.beats.map fun g => g.phase f).sum := by
  cases a with
  | h =>
    change (0 : A → ℝ) + 0 = 0 + 0
    rfl
  | cz ps v =>
    change f.phase (implement v) = f.phase v.trip.out + (0 + (f.phase v.trip.back + 0))
    rw [Echo.movement, add_zero, zero_add]

end Instruction

/-- A program at a fixed home placement. -/
abbrev Program (params : Params) (u : ℕ) (F : ℕ → ℕ) (W : Finset Point)
    (p : A → Point) := List (Instruction params u F W p)

namespace Program

variable (a : Program params u F W p)

def gates : FlatCircuit A := a.flatMap Instruction.ideal

def emits : FlatCircuit A := a.flatMap Instruction.emits

def ops := a.flatMap Instruction.operations

def time := (a.map Instruction.duration).sum

def beats := a.flatMap Instruction.beats

theorem chain (f : Field A) :
    Beat.Chain f (Frame.identity A) a.beats (Frame.identity A) := by
  induction a with
  | nil => exact .nil _
  | cons a l ih => exact (a.chain f).append ih

theorem original : (a.beats.map Beat.ideal).flatten = a.gates := by
  induction a with
  | nil => rfl
  | cons a l ih =>
    change ((a.beats ++ beats l).map Beat.ideal).flatten = a.ideal ++ gates l
    rw [List.map_append, List.flatten_append, ih, a.original]

theorem physical : (a.beats.map Beat.pulse).flatten = a.emits := by
  induction a with
  | nil => rfl
  | cons a l ih =>
    change ((a.beats ++ beats l).map Beat.pulse).flatten = a.emits ++ emits l
    rw [List.map_append, List.flatten_append, ih, a.physical]

theorem no_measure : a.emits.numMeas = 0 := by
  induction a with
  | nil => rfl
  | cons a l ih =>
    change FlatCircuit.numMeas (a.emits ++ emits l) = 0
    rw [FlatCircuit.numMeas_append, a.no_measure, ih]

theorem matrix : zeroOp a.emits = zeroOp a.gates := by
  induction a with
  | nil => rfl
  | cons a l ih =>
    change zeroOp (a.emits ++ emits l) = zeroOp (a.ideal ++ gates l)
    rw [zeroOp_append, zeroOp_append, ih, a.matrix]

theorem checked (hp : ∀ i, p i ∈ W) :
    ∃ x : Implementation params u F W p p a.emits,
      x.ops = a.ops ∧ x.trace.totalDur = a.time := by
  induction a with
  | nil => exact ⟨Implementation.nil hp,rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨x,hx,hx'⟩ := a.checked hp
    obtain ⟨y,hy,hy'⟩ := ih
    refine ⟨x.append y, ?_, ?_⟩
    · exact congrArg₂ List.append hx hy
    · exact congrArg₂ Nat.add hx' hy'

/-- Every physical move contributes to the angles in the beat list. -/
theorem movement (hp : ∀ i, p i ∈ W) (f : Field A) :
    f.angle params (layout params p) a.ops =
      (a.beats.map fun g => g.phase f).sum := by
  induction a with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨x,hx,_⟩ := a.checked hp
    change f.angle params (layout params p) (a.operations ++ ops l) =
      ((a.beats ++ beats l).map fun g => g.phase f).sum
    rw [← hx, f.angle_append x.run, x.final, hx, ih, a.movement, List.map_append, List.sum_append]

end Program

/-- A certified source program, with separate bounds for machine steps,
time and the number of opportunities for residual pulse noise. -/
def Fits (params : Params) (u : ℕ) (F : ℕ → ℕ) (W : Finset Point)
    (p : A → Point) (m : FlatCircuit A) (D T B : ℕ) : Prop :=
  ∃ a : Program params u F W p, a.gates = m ∧
    a.ops.length ≤ D ∧ a.time ≤ T ∧ a.beats.length ≤ B

namespace Fits

theorem nil : Fits params u F W p [] 0 0 0 :=
  ⟨[],rfl,le_rfl,le_rfl,le_rfl⟩

theorem mono (h : Fits params u F W p m D T B) (hd : D ≤ D') (ht : T ≤ T') (hb : B ≤ B') :
    Fits params u F W p m D' T' B' := by
  obtain ⟨a,he,h₁,h₂,h₃⟩ := h
  exact ⟨a,he,h₁.trans hd,h₂.trans ht,h₃.trans hb⟩

theorem append (h : Fits params u F W p m D T B) (h' : Fits params u F W p n D' T' B') :
    Fits params u F W p (m ++ n) (D + D') (T + T') (B + B') := by
  obtain ⟨a,rfl,ha,ht,hb⟩ := h
  obtain ⟨a',rfl,ha',ht',hb'⟩ := h'
  refine ⟨a ++ a',?_,?_,?_,?_⟩
  · exact List.flatMap_append
  · rw [Program.ops,List.flatMap_append,List.length_append]
    exact Nat.add_le_add ha ha'
  · rw [Program.time,List.map_append,List.sum_append]
    exact Nat.add_le_add ht ht'
  · rw [Program.beats,List.flatMap_append,List.length_append]
    exact Nat.add_le_add hb hb'

theorem h {qs : List A} (hd : qs.Nodup) :
    Fits params u F W p (hadamards qs) 1 params.tRaman 1 := by
  refine ⟨[.h qs hd],?_,le_rfl,?_,le_rfl⟩
  · exact List.append_nil _
  · exact (Nat.add_zero _).le

theorem cz {ps : List (A × A)} (h : Pulsed params u F W p p (emitRydberg ps) D T 1) :
    Fits params u F W p (emitRydberg ps) (2 * D + 2) (T + 2 * params.tRaman) 3 := by
  obtain ⟨v,hD,hT⟩ := h.visit
  refine ⟨[.cz ps v],List.append_nil _,?_,?_,le_rfl⟩
  · change ((implement v).ops ++ []).length ≤ _
    rw [List.append_nil, steps]
    omega
  · change (implement v).trace.totalDur + 0 ≤ _
    rw [Nat.add_zero, time]
    omega

/-- Sequentially compose matching layers. -/
theorem layers {k : ℕ} (L : Fin k → FlatCircuit A)
    (h : ∀ i, Fits params u F W p (L i) D T B) :
    Fits params u F W p (Cat.layers L) (k * D) (k * T) (k * B) := by
  induction k with
  | zero =>
    rw [zero_mul, zero_mul, zero_mul]
    exact nil
  | succ k ih =>
    rw [Cat.layers_succ, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul,
      add_comm _ D, add_comm _ T, add_comm _ B]
    exact (h 0).append (ih _ (fun j => h j.succ))

end Fits

def stepLimit (t : ℕ) := 2 * (48 * (t + 1) + 5)

def timeLimit (params : Params) (t : ℕ) (ticks : ℕ → ℕ) :=
  layerTime params t ticks + 2 * params.tRaman

section Compile

variable (g : GridSpec params t u F ticks) (hw : square 0 (3 * 2 ^ (t + 1)) ⊆ W)
  (layout : A ↪ Slot (t + 1)) (hN : Fintype.card A ≤ 4 ^ t)
  {ps : List (A × A)} (hd : (ps.flatMap fun e => [e.1, e.2]).Nodup)

include g hw hN hd in
theorem cz : Fits params u F W (centre layout) (emitRydberg ps)
    (stepLimit t) (timeLimit params t ticks) 3 :=
  (Fits.cz (g.pulsed_matching hw layout hN hd)).mono (by unfold stepLimit; omega)
    (by unfold timeLimit layerTime; omega) le_rfl

include g hw hN hd in
/-- A matching of CNOTs uses five physical pulses, counting both
refocusing operations. -/
theorem cnot : Fits params u F W (centre layout) (controlled ps)
    (stepLimit t) (timeLimit params t ticks) 5 := by
  have hs : (ps.map Prod.snd).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine (flatMap_pairs_nodup_props hd).2.imp fun {e f} h he => ?_
    exact disjoint_left.mp h (show e.2 ∈ ({e.1, e.2} : Finset A) by simp) (by rw [he]; simp)
  have hh := Fits.h (params := params) (u := u) (F := F) (W := W) (p := centre layout) hs
  have hc := Fits.cz (g.pulsed_matching hw layout hN hd)
  exact ((hh.append hc).append hh).mono (by unfold stepLimit; omega)
    (by unfold timeLimit layerTime; omega) le_rfl

end Compile

open ConstantOverheadCSS PermutationCat.Syndrome

section Banks

variable {J K Q V U R : Type} {nx nz : ℕ} {X : Matrix J Q F2} {Z : Matrix K Q F2}
  [Fintype J] [Fintype K] [Fintype Q] [Fintype V] [Fintype U] [Fintype R]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V] [DecidableEq U]
  [DecidableEq R]

open Cat.Contacts

omit [Fintype V] [DecidableEq J] [DecidableEq V] in
/-- Bank with independent opportunity counts for X and Z contacts. -/
theorem bank (a : Ports X V) (c : Ports Xᵀ (Fin nx)) (e : J × V ↪ U)
    (g : GridSpec params t u F ticks) (layout : Wire Q U R ↪ Slot (t + 1))
    (hN : Fintype.card (Wire Q U R) ≤ 4 ^ t) (z : Bool) :
    Fits params u F (footprint t) (centre layout) (schedule a c e z R)
      (nx * stepLimit t) (nx * timeLimit params t ticks) (nx * if z then 3 else 5) := by
  refine Fits.layers _ (fun i => ?_)
  cases z
  · exact cnot g (square_subset_footprint t) layout hN (matching a c e i)
  · exact cz g (square_subset_footprint t) layout hN (matching a c e i)

theorem contacts (a : Ports X V) (b : Ports Z V) (cx : Ports Xᵀ (Fin nx))
    (cz : Ports Zᵀ (Fin nz)) (g : GridSpec params t u F ticks)
    (layout : Wire Q (Tips J K V) R ↪ Slot (t + 1))
    (hN : Fintype.card (Wire Q (Tips J K V) R) ≤ 4 ^ t) :
    Fits params u F (footprint t) (centre layout) (Cat.Contacts.circuit a b cx cz R)
      ((nx + nz) * stepLimit t) ((nx + nz) * timeLimit params t ticks) (nx * 5 + nz * 3) := by
  rw [Nat.add_mul, Nat.add_mul]
  exact (bank a cx xArm g layout hN false).append (bank b cz zArm g layout hN true)

end Banks

end

end AtomArray.Transport.Echo
