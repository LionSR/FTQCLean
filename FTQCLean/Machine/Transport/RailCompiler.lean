/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CatLayers
import FTQCLean.Machine.Transport.EchoProgram
import FTQCLean.Machine.Transport.RailMatching
import FTQCLean.Machine.Transport.RailDrift

/-!
# Compilation of matching layers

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
  {p : A ⊕ B → Point} {e : A ↪ B} {Φ : Type} {G : Shield A B Φ}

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

theorem local_bank (l : List (A ↪ B)) (n : (A ↪ B) → ℕ) :
    (bank l n).localTicks = (bank l n).length ∧ (bank l n).pulses = l.length * 3 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    rw [show bank (a :: l) n = link a (n a) ++ bank l n from rfl,
      local_append, List.length_append, pulses_append, ih.1, ih.2]
    simp only [link, List.length_append, local_append, local_wait, local_pulse,
      pulses_append, pulses_wait, pulses_pulse, List.length_cons]
    simp only [wait, pulse, List.length_replicate, List.length_singleton]
    exact ⟨trivial, by omega⟩

end Code

namespace Code

variable (G : Shield A B Φ) (n : (A ↪ B) → ℕ)

theorem emits_outbound (a b : ℕ) :
    (outbound G n a b).emits = (bank G.tracks n).emits := by
  simp only [outbound, emits_append, emits_wait, emits_travel, List.append_nil]

theorem emits_inbound (a b : ℕ) :
    (inbound G n a b).emits = (bank G.tracks n).emits := by
  simp only [inbound, emits_append, emits_wait, emits_travel, List.nil_append]

theorem counts (a b : ℕ) :
    (outbound G n a b).length = (bank G.tracks n).length + a + b ∧
    (inbound G n a b).length = (bank G.tracks n).length + a + b ∧
    (outbound G n a b).localTicks = (bank G.tracks n).length + b ∧
    (inbound G n a b).localTicks = (bank G.tracks n).length + b ∧
    (outbound G n a b).pulses = G.tracks.length * 3 ∧
    (inbound G n a b).pulses = G.tracks.length * 3 := by
  obtain ⟨hl,hp⟩ := local_bank G.tracks n
  simp only [outbound, inbound, List.length_append, local_append, local_wait, local_travel,
    pulses_append, pulses_wait, pulses_travel, hl, hp]
  simp only [travel, wait, List.length_replicate]
  exact ⟨trivial, by omega, by omega, by omega, by omega, by omega⟩

end Code

/-- Hardware data at a single stage. The local alignment steps
and gates are reused for every remote matching at this stage. -/
structure Compiler (params : Params) (u : ℕ) (F : ℕ → ℕ) (W : Finset Point)
    (R : A ⊕ B → A ⊕ B → Prop) (p : A ⊕ B → Point) (G : Shield A B Φ) where
  aligned : (A ↪ B) → ℕ
  pair : Implementation params u F W p p (Code.bank G.tracks aligned).emits
  charge : (Code.bank G.tracks aligned).length ≤
    pair.ops.length + pair.trace.totalDur + G.tracks.length
  far : ∀ ps : List (A × A), (ps.flatMap fun g => [g.1, g.2]).Nodup →
    Excursion params u F W R p (emitRydberg (edges B ps))
  paired : ∀ a ∈ G.tracks, ∀ i, R (.inl i) (.inr (a i))

namespace Compiler

variable (C : Compiler params u F W R p G)

def raman (qs : List (A ⊕ B)) (hd : qs.Nodup) :
    Implementation params u F W p p (hadamards qs) :=
  (Echo.Instruction.checked (params := params) (u := u) (F := F)
    C.pair.start (.h qs hd)).choose

theorem raman_spec (qs : List (A ⊕ B)) (hd : qs.Nodup) :
    (C.raman qs hd).ops.length = 1 ∧ (C.raman qs hd).trace.totalDur = params.tRaman := by
  have he := (Echo.Instruction.checked (params := params) (u := u) (F := F)
    C.pair.start (.h qs hd)).choose_spec
  exact ⟨congrArg List.length he.1, he.2⟩

def layer : GateLayer A → Code A B
  | .h qs _ => Code.h B qs
  | .cz ps hd =>
    let v := C.far ps hd
    Code.cz G C.aligned v.long v.short ps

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
    (hc : Closed S a.gates) (he : ∀ a ∈ G.tracks, ∀ i, a i ∈ Z ↔ i ∈ S) :
    Code.Stable (S.disjSum Z) (C.layer a) := by
  cases a with
  | h => exact Code.stable_h
  | cz => exact Code.stable_cz _ _ _ _ he hc

theorem carries_layer (a : GateLayer A) (f : ℕ → Φ) :
    Carries (zeroOp a.gates) (Code.run G f (C.layer a)) G.word := by
  cases a with
  | h qs hd => exact Code.carries_h _ _ hd
  | cz ps hd => exact Code.carries_cz _ _ _ _ _ hd

def controls (l : Source A) : Code A B := l.flatMap C.layer

def execute : (l : Source A) → Implementation params u F W p p (C.controls l).emits
  | [] => Implementation.nil C.pair.start
  | a :: l => ((C.act a).append (execute l)).relabel (Code.emits_append _ _).symm

theorem valid (l : Source A) : (C.controls l).Valid := by
  induction l with
  | nil => simp [controls, Code.Valid]
  | cons a l ih => exact (C.valid_layer a).append ih

theorem stable (l : Source A) {S : Finset A} {Z : Finset B}
    (hc : Closed S l.gates) (he : ∀ a ∈ G.tracks, ∀ i, a i ∈ Z ↔ i ∈ S) :
    Code.Stable (S.disjSum Z) (C.controls l) := by
  induction l with
  | nil => simp [controls, Code.Stable]
  | cons a l ih =>
    change Closed S (a.gates ++ Source.gates l) at hc
    exact (C.stable_layer a (fun i hi => hc i (List.mem_append_left _ hi)) he).append
      (ih fun i hi => hc i (List.mem_append_right _ hi))

theorem carries (l : Source A) (f : ℕ → Φ) :
    Carries (zeroOp l.gates) (Code.run G f (C.controls l)) G.word := by
  induction l generalizing f with
  | nil =>
    change Carries (1 : Quantum.Op A) ([] : List (Quantum.Op (A ⊕ B))) G.word
    simp [Carries, total]
  | cons a l ih =>
    change Carries (zeroOp (a.gates ++ Source.gates l)) (Code.run G f (C.layer a ++ C.controls l))
      G.word
    rw [zeroOp_append, Code.run_append]
    exact (C.carries_layer a f).append (ih _)

/-- Only the primary layers need to commute with the extra phase.
In a CNOT this tests the Hadamards on its targets. -/
theorem commutes_at {S : Finset A} {l : Source A}
    (hc : ∀ a ∈ l, CommutesAt S (zeroOp a.gates)) :
    CommutesAt S (zeroOp l.gates) := by
  induction l with
  | nil =>
    change CommutesAt S 1
    intro _ _
    simp
  | cons a l ih =>
    change CommutesAt S (zeroOp (a.gates ++ Source.gates l))
    rw [zeroOp_append]
    exact (ih fun b hb => hc b (List.mem_cons_of_mem _ hb)).mul (hc a (by simp))

theorem drift {S : Finset A} {x : B → F2} (hx : G.Shifts x S) (l : Source A)
    (hc : ∀ a ∈ l, CommutesAt S (zeroOp a.gates)) (f : ℕ → Φ) :
    Drift S (zeroOp l.gates) (Code.run G f (C.controls l)) x := by
  induction l generalizing f with
  | nil =>
    change Drift S (1 : Quantum.Op A) ([] : List (Quantum.Op (A ⊕ B))) x
    exact Drift.of_carries _ (by simp [Carries, total])
  | cons a l ih =>
    change Drift S (zeroOp (a.gates ++ Source.gates l))
      (Code.run G f (C.layer a ++ C.controls l)) x
    rw [zeroOp_append, Code.run_append]
    refine Drift.append ?_ (ih (fun b hb => hc b (List.mem_cons_of_mem _ hb)) _)
      (hc a (by simp))
    cases a with
    | h qs hd => exact Drift.hadamards G f x hd
    | cz ps hd => exact hx.cz _ _ _ _ hd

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
  localTicks : ∀ ps hd, 2 * (Code.bank G.tracks C.aligned).length + 1 +
    2 * (C.far ps hd).short ≤ B₀

variable {D T B₀ : ℕ}

theorem layer_bound (h : C.Limit D T B₀) (a : GateLayer A) :
    (C.act a).ops.length ≤ a.cost 1 D ∧
    (C.act a).trace.totalDur ≤ a.cost params.tRaman T ∧
    (C.layer a).localTicks ≤ a.cost 1 B₀ ∧
    (C.layer a).pulses = a.cost 1 (6 * G.tracks.length + 1) ∧
    (C.layer a).length ≤ (C.act a).ops.length + (C.act a).trace.totalDur +
      a.cost 0 (2 * G.tracks.length) := by
  cases a with
  | h qs hd =>
    obtain ⟨hl,ht⟩ := C.raman_spec _ (hd.map Sum.inl_injective)
    refine ⟨hl.le,ht.le,le_rfl,rfl,?_⟩
    exact Nat.le_trans hl.ge (Nat.le_add_right _ _)
  | cz ps hd =>
    obtain ⟨hl,ht⟩ := C.steps_cz hd
    refine ⟨hl.trans_le (h.steps ps hd),ht.trans_le (h.time ps hd),?_⟩
    have hb := h.localTicks ps hd
    have hp := C.charge
    have hf := (C.far ps hd).charge
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
      Code.counts G C.aligned (C.far ps hd).long (C.far ps hd).short
    simp only [layer, Code.cz, Code.local_append, Code.local_pulse,
      Code.pulses_append, Code.pulses_pulse, List.length_append, h₁, h₂, h₃, h₄, h₅, h₆,
      hl, ht, GateLayer.cost]
    simp only [Code.pulse, List.length_singleton]
    omega

theorem bound (h : C.Limit D T B₀) (l : Source A) :
    (C.execute l).ops.length ≤ l.cost 1 D ∧
    (C.execute l).trace.totalDur ≤ l.cost params.tRaman T ∧
    (C.controls l).localTicks ≤ l.cost 1 B₀ ∧
    (C.controls l).pulses = l.cost 1 (6 * G.tracks.length + 1) ∧
    (C.controls l).length ≤ (C.execute l).ops.length + (C.execute l).trace.totalDur +
      l.cost 0 (2 * G.tracks.length) := by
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
theorem fixed_separation (he : e ∈ G.tracks) (i : A) {m : FlatCircuit (A ⊕ B)}
    (v : Excursion params u F W R p m) (k : ℕ) :
    let a := Schedule.confAt (Machine params (A ⊕ B)) (layout params p) v.path.out.ops k
    let b := Schedule.confAt (Machine params (A ⊕ B)) (layout params v.bay) v.path.back.ops k
    a.pos (.inl i) - a.pos (.inr (e i)) = p (.inl i) - p (.inr (e i)) ∧
      b.pos (.inl i) - b.pos (.inr (e i)) = v.bay (.inl i) - v.bay (.inr (e i)) :=
  ⟨v.outward.offset (C.paired e he i) k, v.inward.offset (C.paired e he i) k⟩

end Compiler

def pairSteps (d : ℕ) := 2 * (2 * d + 3) + 2

def pairTime (params : Params) (clock : ℕ → ℕ) (d : ℕ) :=
  Rows.localTime params clock d + 2 * params.tRaman

def pairTicks (params : Params) (clock : ℕ → ℕ) (d : ℕ) :=
  2 * (2 * d + 3) + Rows.localTime params clock d + 3

def visitSteps (t d : ℕ) (m : ℕ := 1) := 2 * (m * pairSteps d) + Rows.remoteSteps t d

def visitTime (params : Params) (clock : ℕ → ℕ) (t d : ℕ) (m : ℕ := 1) :=
  2 * (m * pairTime params clock d) + Rows.remoteTime params clock t d

/-- Local exposure is independent of the array size. -/
def visitLocal (params : Params) (clock : ℕ → ℕ) (d : ℕ) (m : ℕ := 1) :=
  2 * (m * pairTicks params clock d) + 1 + 2 * (1 + clock 0)

variable {d t : ℕ} {clock : ℕ → ℕ}

structure Sized (C : Compiler params u F W R p G) (clock : ℕ → ℕ) (t d : ℕ) : Prop where
  layers : C.Limit (visitSteps t d G.tracks.length) (visitTime params clock t d G.tracks.length)
    (visitLocal params clock d G.tracks.length)
  steps : C.pair.ops.length ≤ G.tracks.length * pairSteps d
  time : C.pair.trace.totalDur ≤ G.tracks.length * pairTime params clock d
  ticks : (Code.bank G.tracks C.aligned).length ≤ G.tracks.length * pairTicks params clock d

private theorem single (P : Rows A B t d) (e : A ↪ B)
    (hs : ∀ i, P.house (e i) = i) (h : GridSpec params t u F clock)
    (hw : square 0 (3 * 2 ^ (t + 1)) ⊆ W) (hd : d ≤ t + 1) :
    ∃ n, ∃ x : Implementation params u F W (centre P.layout) (centre P.layout)
        (Code.link e n).emits,
      x.ops.length ≤ pairSteps d ∧ x.trace.totalDur ≤ pairTime params clock d ∧
      (Code.link e n).length ≤ pairTicks params clock d ∧
      (Code.link e n).length ≤ x.ops.length + x.trace.totalDur + 1 := by
  obtain ⟨v,hl,ht⟩ := (P.pulse e hs h hw hd).visit
  obtain ⟨H,hH,hH'⟩ := Echo.Instruction.checked (params := params) (u := u) (F := F)
    v.trip.out.start (.h _ (GateLayer.targets (matching e)))
  obtain ⟨_,hx,hy⟩ := v.bare_cost
  let n := v.trip.out.ops.length + v.trip.out.trace.totalDur
  refine ⟨n, ((H.append v.bare).append H).relabel (Code.emits_link e n).symm,?_⟩
  have h₁ : H.ops.length = 1 := congrArg List.length hH
  change H.trace.totalDur = params.tRaman at hH'
  simp only [Implementation.relabel, Implementation.append, List.length_append, h₁, hH', hx, hy,
    pairSteps, pairTime, pairTicks, Code.link, Code.pulse, Code.wait, List.length_singleton,
    List.length_replicate, Visit.steps, Visit.time, n]
  unfold Visit.steps at hl
  unfold Visit.time at ht
  omega

private theorem joinBank (hp : ∀ i, p i ∈ W) (l : List (A ↪ B)) (n : (A ↪ B) → ℕ)
    (h : ∀ e ∈ l, ∃ x : Implementation params u F W p p (Code.link e (n e)).emits,
      x.ops.length ≤ pairSteps d ∧ x.trace.totalDur ≤ pairTime params clock d ∧
      (Code.link e (n e)).length ≤ pairTicks params clock d ∧
      (Code.link e (n e)).length ≤ x.ops.length + x.trace.totalDur + 1) :
    ∃ x : Implementation params u F W p p (Code.bank l n).emits,
      x.ops.length ≤ l.length * pairSteps d ∧
      x.trace.totalDur ≤ l.length * pairTime params clock d ∧
      (Code.bank l n).length ≤ l.length * pairTicks params clock d ∧
      (Code.bank l n).length ≤ x.ops.length + x.trace.totalDur + l.length := by
  induction l with
  | nil => exact ⟨Implementation.nil hp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl⟩
  | cons e l ih =>
    obtain ⟨x,hx,ht,hb,hl⟩ := h e List.mem_cons_self
    obtain ⟨y,hy,hu,hc,hk⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [show Code.bank (e :: l) n = Code.link e (n e) ++ Code.bank l n from rfl,
      Code.emits_append]
    refine ⟨x.append y,?_⟩
    simp only [Implementation.append, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem Rows.compiler (P : Rows A B t d) (G : Shield A B Φ)
    (hs : ∀ e ∈ G.tracks, ∀ i, P.house (e i) = i) (h : GridSpec params t u F clock)
    (hw : square 0 (3 * 2 ^ (t + 1)) ⊆ W) (hd : d ≤ t + 1) :
    ∃ C : Compiler params u F W P.bundle.peers (centre P.layout) G, Sized C clock t d := by
  classical
  choose r hr hr' hc using fun (ps : List (A × A)) (hm : (ps.flatMap fun g => [g.1, g.2]).Nodup) =>
    P.remote h hw hd hm
  choose n hn using fun a ha => single P a (hs a ha) h hw hd
  let w := fun a => if ha : a ∈ G.tracks then n a ha else 0
  obtain ⟨x,hx,ht,hb,hl⟩ := joinBank (params := params) (u := u) (F := F) (d := d)
    (clock := clock) (r [] (by simp)).path.out.start G.tracks w
    (fun a ha => by rw [show w a = n a ha by simp only [w, dite_eq_left ha]]; exact hn a ha)
  let C : Compiler params u F W P.bundle.peers (centre P.layout) G :=
    ⟨w,x,hl,r,fun a ha i => (hs a ha i).symm⟩
  refine ⟨C,⟨?_,?_,?_⟩,hx,ht,hb⟩
  · intro ps hm
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hx) (hr ps hm)
  · intro ps hm
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ht) (hr' ps hm)
  · intro ps hm
    change 2 * (Code.bank G.tracks w).length + 1 + 2 * (r ps hm).short ≤ _
    rw [hc ps hm]
    unfold visitLocal
    omega

end

end AtomArray.Transport.Rail
