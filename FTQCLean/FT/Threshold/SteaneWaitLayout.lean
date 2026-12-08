/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneWaitVertex
import FTQCLean.FT.Threshold.SteaneWaitReadout

/-!
# Physical labels and retained columns of a resident schedule

The good-rectangle budget is the number of physical addresses in the existing
successor-dependent region. Mapping those addresses to data columns bounds both
banks together, including a pair Pauli at a single transversal CNOT address.
-/

open Matrix Finset ExRecWiring Steane713.Ancilla Steane713.Syndrome.Wiring
open Steane713.Syndrome.PauliHistory

namespace Steane713.Syndrome.WaitHistory

variable {E : Type*} [DecidableEq E] {n : ℕ}

structure History (E : Type*) (n : ℕ) where
  gates : Fin n → Bool → Label
  ec : E → EC

def waitSite (e : E) (p : Layout.ThreeRound.Position) (a : Axis) (k : Clock) (j : Wire) :
    Wiring.Site E n := .inl (e,p,a,k.site j)

structure History.Confined (h : History E n) (Φ : Finset (Wiring.Site E n)) : Prop where
  gate : ∀ i b j, j ∈ (pauli (h.gates i b)).support → .inr (i,j) ∈ Φ
  detector : ∀ e p a b j, j ∈ (pauli ((h.ec e p a).detector b)).support →
    readSite e p a b j ∈ Φ
  wait : ∀ e p a k j, j ∈ (pauli ((h.ec e p a).waits k)).support → waitSite e p a k j ∈ Φ
  extraction : ∀ e p a t b j, j ∈ (pauli ((h.ec e p a).labels t b)).support →
    .inl (e,p,a,t.site b j) ∈ Φ
  phase : ∀ e p a t b j, (h.ec e p a).labels.phase t b j ≠ 0 → .inl (e,p,a,t.site b j) ∈ Φ

/-- Support assumptions used by the data invariant. Physical confinement also
charges detector and central-phase insertions at their actual addresses. -/
structure History.DataConfined (h : History E n) (Φ : Finset (Wiring.Site E n)) : Prop where
  gate : ∀ i b j, j ∈ (pauli (h.gates i b)).support → .inr (i,j) ∈ Φ
  wait : ∀ e p a k j, j ∈ (pauli ((h.ec e p a).waits k)).support → waitSite e p a k j ∈ Φ
  extraction : ∀ e p a t b j, j ∈ (pauli ((h.ec e p a).labels t b)).support →
    .inl (e,p,a,t.site b j) ∈ Φ

omit [DecidableEq E] in
theorem History.Confined.data {h : History E n} {Φ : Finset (Wiring.Site E n)}
    (hc : h.Confined Φ) : h.DataConfined Φ := ⟨hc.gate,hc.wait,hc.extraction⟩

def siteColumn : Wiring.Site E n → Wire
  | .inr (_,j) => j
  | .inl (_,_,_,.factoryWait _ j) | .inl (_,_,_,.convert _ j)
  | .inl (_,_,_,.disabledWait _ j) | .inl (_,_,_,.read _ j)
  | .inl (_,_,_,.enabled j) | .inl (_,_,_,.enabledSpareWait j) => j
  | _ => 0

omit [DecidableEq E] in
theorem wait_column (e : E) (p : Layout.ThreeRound.Position) (a : Axis) (k : Clock) (j : Wire) :
    siteColumn (n := n) (waitSite e p a k j) = j := by cases k <;> rfl

variable (s : Schedule E n) (l : Resident s)

def whichGate (i : Fin n) : Gate := match s.ports i with
  | .hadamard a _ => .hadamard (l.bank a)
  | .cnot .. => .cnot

/-- The incoming or outgoing edge at a physical bank, with no edge on an H spectator. -/
def edgeAt (output : Bool) (i : Fin n) (b : Bool) : Option E := match s.ports i with
  | .hadamard a c => if l.bank a = b then some (if output then c else a) else none
  | .cnot a t c d _ _ => some (if output then (if b then d else c) else (if b then t else a))

theorem edge_bank {output i b e} (he : edgeAt s l output i b = some e) :
    l.bank e = b ∧ (if output then (s.wire e).source else (s.wire e).target) = some i := by
  have place := l.placement i
  cases hp : s.ports i with
  | hadamard a c =>
    simp only [edgeAt, hp] at he
    split at he <;> simp_all only [reduceCtorEq]
    cases output <;> simp_all [← s.input_iff, ← s.output_iff, Ports.inputs, Ports.outputs]
  | cnot a t c d ac cd =>
    rw [hp] at place
    obtain ⟨ha,ht,hc,hd⟩ := place
    cases output <;> cases b <;>
      simp_all [edgeAt, ← s.input_iff, ← s.output_iff, Ports.inputs, Ports.outputs]

theorem edge_of_endpoint {e i} (output : Bool)
    (he : (if output then (s.wire e).source else (s.wire e).target) = some i) :
    edgeAt s l output i (l.bank e) = some e := by
  have place := l.placement i
  cases output <;> simp only [Bool.false_eq_true, ite_false, ite_true] at he ⊢
  · have mem := (s.input_iff i e).mpr he
    cases hp : s.ports i <;> simp only [hp] at mem place <;>
      simp_all [Ports.inputs, edgeAt]
    aesop
  · have mem := (s.output_iff i e).mpr he
    cases hp : s.ports i <;> simp only [hp] at mem place <;>
      simp_all [Ports.outputs, edgeAt]
    aesop

theorem edge_active (output : Bool) (i : Fin n) (b : Bool) :
    (edgeAt s l output i b).isSome = (whichGate s l i).active b := by
  cases h : s.ports i with
  | hadamard a c => by_cases q : l.bank a = b <;> simp [edgeAt, whichGate, h, Gate.active, q]
  | cnot a t c d ac cd => simp [edgeAt, whichGate, h, Gate.active]

def assembly (h : History E n) (i : Fin n) : Vertex where
  start b := (edgeAt s l false i b).bind fun e =>
    if (s.wire e).source.isNone then some (h.ec e) else none
  gate := whichGate s l i
  labels := h.gates i
  trail b := (edgeAt s l true i b).map h.ec

variable [Fintype E] (Φ : Finset (Wiring.Site E n))

def budget (i : Fin n) := (Φ ∩ region s.wire (bad s.wire Φ) i).image siteColumn

theorem budget_one {i : Fin n} (good : i ∉ bad s.wire Φ) : (budget s Φ i).card ≤ 1 := by
  have small := mt (flag_rule s.wire Φ i).mpr good
  exact card_image_le.trans (by omega)

theorem wait_budget_data {h : History E n} (conf : h.DataConfined Φ) {i : Fin n} {e : E}
    (here : (s.wire e).retained (bad s.wire Φ) i) : (h.ec e).columns ⊆ budget s Φ i := by
  intro j hj
  obtain ⟨p,a,hit⟩ := ((h.ec e).mem_columns j).mp hj
  apply mem_image.mpr
  rcases hit with ⟨k,mem⟩ | ⟨t,b,mem⟩
  · exact ⟨waitSite e p a k j, mem_inter.mpr ⟨conf.wait e p a k j mem,
      (mem_region s.wire _ _ _).mpr here⟩,wait_column ..⟩
  · exact ⟨.inl (e,p,a,t.site b j), mem_inter.mpr ⟨conf.extraction e p a t b j mem,
      (mem_region s.wire _ _ _).mpr here⟩,by cases t <;> rfl⟩

theorem gate_budget_data {h : History E n} (conf : h.DataConfined Φ) (i : Fin n) (b : Bool) :
    (pauli (h.gates i b)).support ⊆ budget s Φ i := by
  intro j hj
  exact mem_image.mpr ⟨.inr (i,j),mem_inter.mpr ⟨conf.gate i b j hj,by simp [retained]⟩,rfl⟩

theorem wait_budget {h : History E n} (conf : h.Confined Φ) {i : Fin n} {e : E}
    (here : (s.wire e).retained (bad s.wire Φ) i) : (h.ec e).columns ⊆ budget s Φ i :=
  wait_budget_data s Φ conf.data here

theorem gate_budget {h : History E n} (conf : h.Confined Φ) (i : Fin n) (b : Bool) :
    (pauli (h.gates i b)).support ⊆ budget s Φ i := gate_budget_data s Φ conf.data i b

/-- Column bounds at an unflagged rectangle. An encoder fault may change
a column different from its physical address. The stochastic flags are
calculated before any column representative is chosen. -/
structure ColumnCover (h : History E n) where
  edge : E → Finset Wire
  localCols : Fin n → Finset Wire
  small : ∀ i, i ∉ bad s.wire Φ → (localCols i).card ≤ 1
  retained : ∀ i, i ∉ bad s.wire Φ → ∀ e, (s.wire e).retained (bad s.wire Φ) i →
    edge e ⊆ localCols i
  gate : ∀ i, i ∉ bad s.wire Φ → ∀ b, (pauli (h.gates i b)).support ⊆ localCols i
  canon : ∀ e P, (edge e).card ≤ 1 → (WaitHistory.canon ((h.ec e).out P)).support ⊆ edge e
  exit : ∀ e P, (P.support ∪ edge e).card ≤ 1 → ((h.ec e).out P).support ⊆ edge e

def History.DataConfined.cover {h : History E n} (c : h.DataConfined Φ) : ColumnCover s Φ h where
  edge e := (h.ec e).columns
  localCols := budget s Φ
  small _ := budget_one s Φ
  retained _ _ _ := wait_budget_data s Φ c
  gate i _ := gate_budget_data s Φ c i
  canon e := (h.ec e).canon_support
  exit e := (h.ec e).out_support

def future (e : E) : Prop := ∃ j ∈ (s.wire e).target, j ∈ bad s.wire Φ

def ownsOutput (i : Fin n) (b : Bool) : Bool :=
  decide (i ∈ bad s.wire Φ) && (edgeAt s l true i b).any
    (fun e => !((s.wire e).target.any (· ∈ bad s.wire Φ)))

omit [Fintype E] in
theorem owns_at {i b e} (he : edgeAt s l true i b = some e) :
    ownsOutput s l Φ i b = true ↔ i ∈ bad s.wire Φ ∧ ¬future s Φ e := by
  cases w : (s.wire e).target <;> simp [ownsOutput, he, future, w]

omit [Fintype E] in
theorem good_owns {i} (g : i ∉ bad s.wire Φ) (b : Bool) : ownsOutput s l Φ i b = false := by
  simp [ownsOutput, g]

end Steane713.Syndrome.WaitHistory
