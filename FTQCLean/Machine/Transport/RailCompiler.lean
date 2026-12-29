/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CatLayers
import FTQCLean.Machine.Transport.EchoProgram
import FTQCLean.Machine.Transport.RailMatching

/-!
# Dual-rail compilation of matching layers

The same instruction supplies the machine schedule and the chronological
controls for the noisy evolution. The long synchronized intervals have
arbitrary common phases. Any mismatches on the final local approach
and errors in pairing are charged in full.
-/

open Finset Matrix ConstantOverheadCSS PermutationCat

namespace AtomArray.Transport.Rail

noncomputable section

open Cat (GateLayer Source)
open Cat.Contacts (Closed)

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {params : Params} {u : ℕ} {F : ℕ → ℕ} {W : Finset Point} {R : A ⊕ B → A ⊕ B → Prop}
  {p : A ⊕ B → Point} {e : A ↪ B}

section Slots

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def Cycle.emit : Cycle A B → FlatCircuit (A ⊕ B)
  | .pulse m => m
  | .wait => []
  | .flight => []

/-- Local slots include Raman and Rydberg gates, alignment,
preparation and both sides of measurement. -/
def Cycle.localCost : Cycle A B → ℕ
  | .flight => 0
  | _ => 1

namespace Code

def emits (L : Code A B) := L.flatMap Cycle.emit

def localTicks (L : Code A B) := (L.map Cycle.localCost).sum

theorem emits_append (L M : Code A B) :
    emits (L ++ M) = emits L ++ emits M := List.flatMap_append

theorem local_append (L M : Code A B) :
    localTicks (L ++ M) = localTicks L + localTicks M := by simp [localTicks]

theorem emits_travel (n : ℕ) : emits (travel n : Code A B) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [travel, List.replicate_succ, emits, List.flatMap_cons, Cycle.emit, List.nil_append]
    exact ih

theorem emits_wait (n : ℕ) : emits (wait n : Code A B) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wait, List.replicate_succ, emits, List.flatMap_cons, Cycle.emit, List.nil_append]
    exact ih

theorem emits_pulse (m : FlatCircuit (A ⊕ B)) : emits (pulse m) = m :=
  List.append_nil _

theorem local_travel (n : ℕ) : localTicks (travel n : Code A B) = 0 := by
  simp [localTicks, travel, Cycle.localCost]

theorem local_wait (n : ℕ) : localTicks (wait n : Code A B) = n := by
  simp [localTicks, wait, Cycle.localCost]

theorem local_pulse (m : FlatCircuit (A ⊕ B)) : localTicks (pulse m) = 1 := rfl

theorem pulses_travel (n : ℕ) : pulses (travel n : Code A B) = 0 := by
  simp [pulses, travel, Cycle.pulseCost]

theorem pulses_wait (n : ℕ) : pulses (wait n : Code A B) = 0 := by
  simp [pulses, wait, Cycle.pulseCost]

theorem pulses_pulse (m : FlatCircuit (A ⊕ B)) : pulses (pulse m) = 1 := rfl

end Code

end Slots

namespace Code

omit [Fintype B]

theorem emits_link (e : A ↪ B) (n : ℕ) : (link e n).emits = controlled (links e) := by
  simp only [link, emits_append, emits_pulse, emits_wait, List.append_nil, controlled]

theorem emits_outbound (e : A ↪ B) (n a b : ℕ) :
    (outbound e n a b).emits = controlled (links e) := by
  simp only [outbound, emits_append, emits_link, emits_wait, emits_travel, List.append_nil]

theorem emits_inbound (e : A ↪ B) (n a b : ℕ) :
    (inbound e n a b).emits = controlled (links e) := by
  simp only [inbound, emits_append, emits_link, emits_wait, emits_travel, List.nil_append]

theorem counts (e : A ↪ B) (n a b : ℕ) :
    (outbound e n a b).length = 2 * n + 3 + a + b ∧
    (inbound e n a b).length = 2 * n + 3 + a + b ∧
    (outbound e n a b).localTicks = 2 * n + 3 + b ∧
    (inbound e n a b).localTicks = 2 * n + 3 + b ∧
    (outbound e n a b).pulses = 3 ∧ (inbound e n a b).pulses = 3 := by
  simp only [outbound, inbound, link, List.length_append, local_append, local_wait, local_travel,
    local_pulse, pulses_append, pulses_wait, pulses_travel, pulses_pulse]
  simp only [travel, wait, pulse, List.length_replicate, List.length_singleton]
  exact ⟨by omega, by omega, by omega, by omega, trivial, trivial⟩

end Code

/-- Hardware data at a single stage. The same local visit works for
the encoder and decoder of every remote matching at this stage. -/
structure Compiler (params : Params) (u : ℕ) (F : ℕ → ℕ) (W : Finset Point)
    (R : A ⊕ B → A ⊕ B → Prop) (p : A ⊕ B → Point) (e : A ↪ B) where
  nearby : Visit params u F W p (emitRydberg (links e))
  far : ∀ ps : List (A × A), (ps.flatMap fun g => [g.1, g.2]).Nodup →
    Excursion params u F W R p (emitRydberg (edges B ps))
  paired : ∀ i, R (.inl i) (.inr (e i))

namespace Compiler

variable (C : Compiler params u F W R p e)

def aligned := C.nearby.trip.out.ops.length + C.nearby.trip.out.trace.totalDur

def raman (qs : List (A ⊕ B)) (hd : qs.Nodup) :
    Implementation params u F W p p (hadamards qs) :=
  (Echo.Instruction.checked (params := params) (u := u) (F := F)
    C.nearby.trip.out.start (.h qs hd)).choose

theorem raman_spec (qs : List (A ⊕ B)) (hd : qs.Nodup) :
    (C.raman qs hd).ops.length = 1 ∧ (C.raman qs hd).trace.totalDur = params.tRaman := by
  have he := (Echo.Instruction.checked (params := params) (u := u) (F := F)
    C.nearby.trip.out.start (.h qs hd)).choose_spec
  exact ⟨congrArg List.length he.1, he.2⟩

def pair : Implementation params u F W p p (controlled (links e)) :=
  let H := C.raman _ (GateLayer.targets (matching e))
  (H.append C.nearby.bare).append H

theorem pair_spec :
    C.pair.ops.length = C.nearby.steps + 2 ∧
    C.pair.trace.totalDur = C.nearby.time + 2 * params.tRaman ∧
    2 * C.aligned + 2 ≤ C.pair.ops.length + C.pair.trace.totalDur := by
  obtain ⟨hl,ht⟩ := C.raman_spec _ (GateLayer.targets (matching e))
  obtain ⟨_,hx,hy⟩ := C.nearby.bare_cost
  simp only [pair, Implementation.append, List.length_append, hl, ht, hx, hy,
    aligned, Visit.steps, Visit.time]
  omega

def layer : GateLayer A → Code A B
  | .h qs _ => Code.h B qs
  | .cz ps hd =>
    let v := C.far ps hd
    Code.cz e C.aligned v.long v.short ps

def act (a : GateLayer A) : Implementation params u F W p p (C.layer a).emits :=
  match a with
  | .h qs hd =>
    (C.raman _ (hd.map Sum.inl_injective)).relabel (Code.emits_pulse _).symm
  | .cz ps hd =>
    ((C.pair.append (C.far ps hd).implement).append C.pair).relabel (by
      simp only [layer, Code.cz, Code.emits_append, Code.emits_outbound, Code.emits_pulse,
        Code.emits_inbound])

theorem valid_layer (a : GateLayer A) : (C.layer a).Valid := by
  cases a with
  | h => exact Code.valid_h
  | cz => exact Code.valid_cz _ _ _ _

theorem stable_layer (a : GateLayer A) {S : Finset A} {Z : Finset B}
    (hc : Closed S a.gates) (he : ∀ i, e i ∈ Z ↔ i ∈ S) :
    Code.Stable (S.disjSum Z) (C.layer a) := by
  cases a with
  | h => exact Code.stable_h
  | cz => exact Code.stable_cz _ _ _ _ he hc

theorem carries_layer (a : GateLayer A) (f : ℕ → Field A B) :
    Carries (zeroOp a.gates) (Code.run e f (C.layer a)) := by
  cases a with
  | h qs hd => exact Code.carries_h _ _ hd
  | cz ps hd => exact Code.carries_cz _ _ _ _ _ hd

def controls (l : Source A) : Code A B := l.flatMap C.layer

def execute : (l : Source A) → Implementation params u F W p p (C.controls l).emits
  | [] => Implementation.nil C.nearby.trip.out.start
  | a :: l => ((C.act a).append (execute l)).relabel (Code.emits_append _ _).symm

theorem valid (l : Source A) : (C.controls l).Valid := by
  induction l with
  | nil => simp [controls, Code.Valid]
  | cons a l ih => exact (C.valid_layer a).append ih

theorem stable (l : Source A) {S : Finset A} {Z : Finset B}
    (hc : Closed S l.gates) (he : ∀ i, e i ∈ Z ↔ i ∈ S) :
    Code.Stable (S.disjSum Z) (C.controls l) := by
  induction l with
  | nil => simp [controls, Code.Stable]
  | cons a l ih =>
    change Closed S (a.gates ++ Source.gates l) at hc
    exact (C.stable_layer a (fun i hi => hc i (List.mem_append_left _ hi)) he).append
      (ih fun i hi => hc i (List.mem_append_right _ hi))

theorem carries (l : Source A) (f : ℕ → Field A B) :
    Carries (zeroOp l.gates) (Code.run e f (C.controls l)) := by
  induction l generalizing f with
  | nil =>
    change Carries (1 : Quantum.Op A) ([] : List (Quantum.Op (A ⊕ B)))
    simp [Carries, total]
  | cons a l ih =>
    change Carries (zeroOp (a.gates ++ Source.gates l)) (Code.run e f (C.layer a ++ C.controls l))
    rw [zeroOp_append, Code.run_append]
    exact (C.carries_layer a f).append (ih _)

theorem steps_cz {ps : List (A × A)} (hd : (ps.flatMap fun e => [e.1, e.2]).Nodup) :
    (C.act (.cz ps hd)).ops.length = 2 * C.pair.ops.length + (C.far ps hd).steps ∧
    (C.act (.cz ps hd)).trace.totalDur =
      2 * C.pair.trace.totalDur + (C.far ps hd).time := by
  change (C.pair.ops ++ (C.far ps hd).implement.ops ++ C.pair.ops).length = _ ∧
    C.pair.trace.totalDur + (C.far ps hd).implement.trace.totalDur + C.pair.trace.totalDur = _
  rw [List.length_append, List.length_append, Excursion.length, Excursion.duration]
  omega

structure Limit (D T B₀ : ℕ) : Prop where
  steps : ∀ ps hd, 2 * C.pair.ops.length + (C.far ps hd).steps ≤ D
  time : ∀ ps hd, 2 * C.pair.trace.totalDur + (C.far ps hd).time ≤ T
  localTicks : ∀ ps hd, 4 * C.aligned + 7 + 2 * (C.far ps hd).short ≤ B₀

variable {D T B₀ : ℕ}

theorem layer_bound (h : C.Limit D T B₀) (a : GateLayer A) :
    (C.act a).ops.length ≤ a.cost 1 D ∧
    (C.act a).trace.totalDur ≤ a.cost params.tRaman T ∧
    (C.layer a).localTicks ≤ a.cost 1 B₀ ∧ (C.layer a).pulses = a.cost 1 7 ∧
    (C.layer a).length ≤ (C.act a).ops.length + (C.act a).trace.totalDur + a.cost 0 2 := by
  cases a with
  | h qs hd =>
    obtain ⟨hl,ht⟩ := C.raman_spec _ (hd.map Sum.inl_injective)
    refine ⟨hl.le,ht.le,le_rfl,rfl,?_⟩
    exact Nat.le_trans hl.ge (Nat.le_add_right _ _)
  | cz ps hd =>
    obtain ⟨hl,ht⟩ := C.steps_cz hd
    refine ⟨hl.trans_le (h.steps ps hd),ht.trans_le (h.time ps hd),?_⟩
    have hb := h.localTicks ps hd
    have hp := C.pair_spec.2.2
    have hf := (C.far ps hd).charge
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
      Code.counts e C.aligned (C.far ps hd).long (C.far ps hd).short
    simp only [layer, Code.cz, Code.local_append, Code.local_pulse,
      Code.pulses_append, Code.pulses_pulse, List.length_append, h₁, h₂, h₃, h₄, h₅, h₆,
      hl, ht, GateLayer.cost]
    simp only [Code.pulse, List.length_singleton]
    exact ⟨by omega, trivial, by omega⟩

theorem bound (h : C.Limit D T B₀) (l : Source A) :
    (C.execute l).ops.length ≤ l.cost 1 D ∧
    (C.execute l).trace.totalDur ≤ l.cost params.tRaman T ∧
    (C.controls l).localTicks ≤ l.cost 1 B₀ ∧ (C.controls l).pulses = l.cost 1 7 ∧
    (C.controls l).length ≤ (C.execute l).ops.length + (C.execute l).trace.totalDur +
      l.cost 0 2 := by
  induction l with
  | nil => exact ⟨le_rfl,le_rfl,le_rfl,rfl,le_rfl⟩
  | cons a l ih =>
    have ha := C.layer_bound h a
    have h₁ : (C.execute (a :: l)).ops = (C.act a).ops ++ (C.execute l).ops := rfl
    have h₂ : (C.execute (a :: l)).trace.totalDur =
        (C.act a).trace.totalDur + (C.execute l).trace.totalDur := rfl
    have h₃ : C.controls (a :: l) = C.layer a ++ C.controls l := rfl
    have h₄ (x y : ℕ) : Source.cost x y (a :: l) = a.cost x y + Source.cost x y l := rfl
    simp only [h₁, h₂, h₃, h₄, List.length_append, Code.local_append, Code.pulses_append]
    omega

include C in
/-- During every long leg the scheduled positions of an active pair
differ by a constant vector. This is a condition on the machine's
actual intermediate configurations. -/
theorem fixed_separation (i : A) {m : FlatCircuit (A ⊕ B)}
    (v : Excursion params u F W R p m) (k : ℕ) :
    let a := Schedule.confAt (Machine params (A ⊕ B)) (layout params p) v.path.out.ops k
    let b := Schedule.confAt (Machine params (A ⊕ B)) (layout params v.bay) v.path.back.ops k
    a.pos (.inl i) - a.pos (.inr (e i)) = p (.inl i) - p (.inr (e i)) ∧
      b.pos (.inl i) - b.pos (.inr (e i)) = v.bay (.inl i) - v.bay (.inr (e i)) :=
  ⟨v.outward.offset (C.paired i) k, v.inward.offset (C.paired i) k⟩

end Compiler

def pairSteps (d : ℕ) := 2 * (2 * d + 3) + 2

def pairTime (params : Params) (clock : ℕ → ℕ) (d : ℕ) :=
  Rows.localTime params clock d + 2 * params.tRaman

def pairTicks (params : Params) (clock : ℕ → ℕ) (d : ℕ) :=
  2 * (2 * d + 3) + Rows.localTime params clock d + 3

def visitSteps (t d : ℕ) := 2 * pairSteps d + Rows.remoteSteps t d

def visitTime (params : Params) (clock : ℕ → ℕ) (t d : ℕ) :=
  2 * pairTime params clock d + Rows.remoteTime params clock t d

/-- Local exposure is independent of the array size. -/
def visitLocal (params : Params) (clock : ℕ → ℕ) (d : ℕ) :=
  2 * pairTicks params clock d + 1 + 2 * (1 + clock 0)

variable {d t : ℕ} {clock : ℕ → ℕ}

structure Sized (C : Compiler params u F W R p e) (clock : ℕ → ℕ) (t d : ℕ) : Prop where
  layers : C.Limit (visitSteps t d) (visitTime params clock t d) (visitLocal params clock d)
  steps : C.pair.ops.length ≤ pairSteps d
  time : C.pair.trace.totalDur ≤ pairTime params clock d
  ticks : 2 * C.aligned + 3 ≤ pairTicks params clock d

theorem Rows.compiler (P : Rows A B t d) (e : A ↪ B)
    (hs : ∀ i, P.house (e i) = i) (h : GridSpec params t u F clock)
    (hw : square 0 (3 * 2 ^ (t + 1)) ⊆ W) (hd : d ≤ t + 1) :
    ∃ C : Compiler params u F W P.bundle.peers (centre P.layout) e, Sized C clock t d := by
  obtain ⟨v,hl,ht⟩ := (P.pulse e hs h hw hd).visit
  choose r hr hr' hc using fun (ps : List (A × A)) (hm : (ps.flatMap fun g => [g.1, g.2]).Nodup) =>
    P.remote h hw hd hm
  let C : Compiler params u F W P.bundle.peers (centre P.layout) e :=
    ⟨v,r,fun i => (hs i).symm⟩
  have hl' : C.pair.ops.length ≤ pairSteps d := by
    rw [C.pair_spec.1]
    exact Nat.add_le_add_right hl 2
  have ht' : C.pair.trace.totalDur ≤ pairTime params clock d := by
    rw [C.pair_spec.2.1]
    exact Nat.add_le_add_right ht _
  have hh : 2 * C.aligned + 3 ≤ pairTicks params clock d := by
    change 2 * (v.trip.out.ops.length + v.trip.out.trace.totalDur) + 3 ≤ _
    unfold pairTicks
    unfold Visit.steps at hl
    unfold Visit.time at ht
    omega
  refine ⟨C,⟨?_,?_,?_⟩,hl',ht',hh⟩
  · intro ps hm
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hl') (hr ps hm)
  · intro ps hm
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ht') (hr' ps hm)
  · intro ps hm
    change 4 * C.aligned + 7 + 2 * (r ps hm).short ≤ _
    rw [hc ps hm]
    unfold visitLocal
    omega

end

end AtomArray.Transport.Rail
