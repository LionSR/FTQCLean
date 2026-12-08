/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteanePauliProgram

/-!
# A fixed-layout noisy H/CNOT program and its coarse logical gates

The first EC on a bank executes at its initial input. Every subsequent EC
executes once, immediately after its producer. At a shared edge the consumer
uses this corrected resident block. Per-history labels can be correlated over
the full schedule. The support tests use the original physical address type.
-/

open Matrix Finset ExRecWiring Steane713.Ancilla
open Steane713.Syndrome.Wiring
open Steane713.Syndrome.Layout.ThreeRound (Address)

namespace Steane713.Syndrome.PauliHistory

variable {E : Type*} [DecidableEq E] {n : ℕ}

structure Labels (E : Type*) (n : ℕ) where
  columns : Fin n → Bool → Label
  detectors : E → ECLabel

/-- Actual final verifier Z-read location, including its absolute primary/backup bank. -/
def readSite (e : E) (p : Layout.ThreeRound.Position) (a : Axis) (b : Bool) (j : Wire) :
    Wiring.Site E n := .inl (e, p, a, .factory b (.check (.readOrWait j true)))

structure Labels.Confined (h : Labels E n) (Φ : Finset (Wiring.Site E n)) : Prop where
  gate : ∀ i b j, j ∈ (pauli (h.columns i b)).support → .inr (i,j) ∈ Φ
  detector : ∀ e p a b j, j ∈ (pauli (h.detectors e p a b)).support → readSite e p a b j ∈ Φ

variable (s : Schedule E n) (l : Resident s)

def Labels.normal (h : Labels E n) (i : Fin n) (b : Bool) : Normal :=
  ⟨residual (h.columns i b), residual_code _⟩

/-- A nontrivial residual on either bank requires two distinct faulty physical columns.
Both columns lie inside the vertex's retained #36 region for every successor mask. -/
theorem good_normal [Finite E] {Φ : Finset (Wiring.Site E n)} {h : Labels E n} (hc : h.Confined Φ)
    {i : Fin n} (good : i ∉ bad s.wire Φ) (b : Bool) : h.normal i b = 1 := by
  let _ := Fintype.ofFinite E
  apply Subtype.ext
  apply residual_one
  let put (j : Wire) : Wiring.Site E n := .inr (i,j)
  have inj : Function.Injective put := fun _ _ eq => congrArg Prod.snd (Sum.inr.inj eq)
  have inc : ((pauli (h.columns i b)).support.image put) ⊆ Φ ∩ region s.wire (bad s.wire Φ) i := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_inter.mpr ⟨hc.gate i b j hj, by simp [put, retained]⟩
  have cnt := card_le_card inc
  rw [card_image_of_injective _ inj] at cnt
  have safe := mt (flag_rule s.wire Φ i).mpr good
  rw [GenPauli.weight_eq_card_support]
  omega

def incoming (wire : Link n) (b : Bool) (f : ECLabel) : List Stage :=
  match wire with
  | .initial _ => [.initial b f]
  | _ => []

def vertex (h : Labels E n) (i : Fin n) : List Stage :=
  let start (e : E) := incoming (s.wire e) (l.bank e) (h.detectors e)
  match s.ports i with
  | .hadamard a c => start a ++ [.hadamard (l.bank a) (h.columns i (l.bank a)) (h.detectors c)]
  | .cnot a b c d _ _ => start a ++ start b ++
      [.cnot (h.columns i false) (h.columns i true) (h.detectors c) (h.detectors d)]

def program (h : Labels E n) : List Stage := (List.finRange n).flatMap (vertex s l h)

def coarseGate (N : Fin n → Bool → Normal) (i : Fin n) : Logical :=
  match s.ports i with
  | .hadamard a _ => .h (l.bank a) (N i (l.bank a))
  | .cnot .. => .cx (N i false) (N i true)

def coarse (N : Fin n → Bool → Normal) : List Logical := (List.finRange n).map (coarseGate s l N)

@[simp] private theorem initial_logical (e : Link n) (b : Bool) (f : ECLabel) :
    (incoming e b f).filterMap Stage.logical = [] := by cases e <;> rfl

theorem program_logical (h : Labels E n) :
    (program s l h).filterMap Stage.logical = coarse s l h.normal := by
  have step (i : Fin n) : (vertex s l h i).filterMap Stage.logical =
      [coarseGate s l h.normal i] := by
    cases hg : s.ports i <;> simp [vertex, coarseGate, hg, List.filterMap_append,
      Stage.logical, Labels.normal]
  unfold program coarse
  induction List.finRange n with
  | nil => rfl
  | cons i rest ih => simp only [List.flatMap_cons, List.filterMap_append, step, ih,
      List.singleton_append, List.map_cons]

/-- EC incidences of this execution order: input ECs only on initial edges, and
one EC for every output. This relation is independent of labels and flags. -/
def executesEC (i : Fin n) (e : E) : Prop :=
  e ∈ (s.ports i).inputs ∧ (s.wire e).source = none ∨ e ∈ (s.ports i).outputs

theorem unique_ec (e : E) : ∃! i, executesEC s i e := by
  simp only [executesEC, s.input_iff, s.output_iff]
  cases he : s.wire e with
  | initial i => exact ⟨i, Or.inl ⟨rfl,rfl⟩, fun j h => by
      symm; simpa [Link.target, Link.source] using h⟩
  | terminal i => exact ⟨i, Or.inr rfl, fun j h => by
      symm; simpa [Link.target, Link.source] using h⟩
  | shared i j lt => exact ⟨i, Or.inr rfl, fun k h => by
      symm; simpa [Link.target, Link.source] using h⟩

/-- Bank and detector labels of the EC instruments in an executed stage. -/
def Stage.banks : Stage → List (Bool × ECLabel)
  | .initial b f | .hadamard b _ f => [(b,f)]
  | .cnot _ _ f g => [(false,f),(true,g)]

private def initialEdge (s : Schedule E n) (e : E) : List E :=
  if (s.wire e).source = none then [e] else []

/-- Edge order in the physical raw transcript. CNOT records are control, then target. -/
def edgesAt (i : Fin n) : List E :=
  match s.ports i with
  | .hadamard a c => initialEdge s a ++ [c]
  | .cnot a b c d _ _ => initialEdge s a ++ initialEdge s b ++ [c,d]

theorem vertex_banks (h : Labels E n) (i : Fin n) :
    (vertex s l h i).flatMap Stage.banks =
      (edgesAt s i).map (fun e => (l.bank e,h.detectors e)) := by
  have init (e : E) :
      (incoming (s.wire e) (l.bank e) (h.detectors e)).flatMap Stage.banks =
        (initialEdge s e).map fun c => (l.bank c,h.detectors c) := by
    cases he : s.wire e <;> simp [incoming, initialEdge, he, Link.source, Stage.banks]
  have place := l.placement i
  cases hg : s.ports i <;> simp only [hg] at place
  · simp [vertex, edgesAt, hg, init, Stage.banks, place]
  · obtain ⟨_,_,hc,hd⟩ := place
    simp [vertex, edgesAt, hg, init, Stage.banks, hc, hd]

private theorem mem_initialEdge (e a : E) :
    e ∈ initialEdge s a ↔ e = a ∧ (s.wire e).source = none := by
  by_cases h : (s.wire a).source = none <;> simp_all [initialEdge]

theorem mem_edgesAt (e : E) (i : Fin n) : e ∈ edgesAt s i ↔ executesEC s i e := by
  cases h : s.ports i <;>
    simp [edgesAt, executesEC, h, mem_initialEdge, Ports.inputs, Ports.outputs]; tauto

theorem edgesAt_nodup (i : Fin n) : (edgesAt s i).Nodup := by
  have disj := disjoint_left.mp (s.ports_disjoint i)
  cases h : s.ports i with
  | hadamard a c =>
    have ac : a ≠ c := fun eq => disj (a := a) (by simp [h, Ports.inputs])
      (by simp [h, Ports.outputs, eq])
    simp only [edgesAt, h, initialEdge]
    split <;> simp [ac]
  | cnot a b c d hab hcd =>
    have ne (x y : E) (hx : x = a ∨ x = b) (hy : y = c ∨ y = d) : x ≠ y :=
      fun eq => disj (a := x) (by simpa [h, Ports.inputs] using hx)
        (by simpa [h, Ports.outputs, eq] using hy)
    simp only [edgesAt, h, initialEdge]
    split <;> split <;> simp [hab,hcd, ne a c (Or.inl rfl) (Or.inl rfl),
      ne a d (Or.inl rfl) (Or.inr rfl), ne b c (Or.inr rfl) (Or.inl rfl),
      ne b d (Or.inr rfl) (Or.inr rfl)]

/-- The count includes initial and terminal ECs as well as ECs shared at a fork or join. -/
theorem count_ec (e : E) : ((List.finRange n).flatMap (edgesAt s)).count e = 1 := by
  obtain ⟨i,hi,only⟩ := unique_ec s e
  rw [List.count_flatMap, ← List.sum_toFinset _ (List.nodup_finRange n)]
  change ∑ j ∈ (List.finRange n).toFinset, (edgesAt s j).count e = 1
  rw [Finset.sum_eq_single i]
  · exact List.count_eq_one_of_mem (edgesAt_nodup s i) ((mem_edgesAt s e i).mpr hi)
  · intro j _ ne
    apply List.count_eq_zero.mpr
    exact fun h => ne (only j ((mem_edgesAt s e j).mp h))
  · simp

end Steane713.Syndrome.PauliHistory
