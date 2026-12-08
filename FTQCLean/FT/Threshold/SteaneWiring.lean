/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.ExRecWiringContraction
import FTQCLean.FT.Threshold.SteaneCNOTRectangle
import FTQCLean.FT.Threshold.SteaneThreeRoundStrip

/-!
# Scheduled H/CNOT layouts with shared three-round Steane EC

The ordered ports of a CNOT name its control and target. At an incidence of
two gates, each block-wire EC has one global edge label. Every edge carries the
same 4,152 resident EC addresses used by the physical rectangles. The seven
gate addresses index one-wire Hadamards or two-wire CNOTs according to the gate.
-/

open Finset ExRecWiring Steane713.Ancilla
open Steane713.Syndrome.Layout.ThreeRound (Address)

namespace Steane713.Syndrome.Wiring

inductive Ports (Edge : Type*)
  | hadamard (input output : Edge)
  | cnot (controlIn targetIn controlOut targetOut : Edge)
      (inputs_distinct : controlIn ≠ targetIn) (outputs_distinct : controlOut ≠ targetOut)

variable {Edge : Type*} [DecidableEq Edge] {n : ℕ}

def Ports.inputs : Ports Edge → Finset Edge
  | .hadamard a _ => {a}
  | .cnot a b _ _ _ _ => {a, b}

def Ports.outputs : Ports Edge → Finset Edge
  | .hadamard _ a => {a}
  | .cnot _ _ a b _ _ => {a, b}

def Ports.arity : Ports Edge → ℕ
  | .hadamard .. => 1
  | .cnot .. => 2

@[simp] theorem Ports.input_count (p : Ports Edge) : p.inputs.card = p.arity := by
  cases p <;> simp_all [inputs, arity]

@[simp] theorem Ports.output_count (p : Ports Edge) : p.outputs.card = p.arity := by
  cases p <;> simp_all [outputs, arity]

/-- A finite scheduled netlist. The incidence equations enforce a unique consumer
and producer wherever both exist and identify each endpoint with a concrete port. -/
structure Schedule (Edge : Type*) [DecidableEq Edge] (n : ℕ) where
  wire : Edge → Link n
  ports : Fin n → Ports Edge
  input_iff : ∀ i e, e ∈ (ports i).inputs ↔ (wire e).target = some i
  output_iff : ∀ i e, e ∈ (ports i).outputs ↔ (wire e).source = some i

abbrev Site (Edge : Type*) (n : ℕ) := ExRecWiring.Site Edge Address Wire n

instance : DecidableEq (Site Edge n) := by
  letI : DecidableEq (Edge × Address) := inferInstance
  exact inferInstanceAs (DecidableEq ((Edge × Address) ⊕ (Fin n × Wire)))

/-- One physical EC per edge, including initial and terminal edges, and seven gates per vertex. -/
theorem site_count (Edge : Type*) [Fintype Edge] (n : ℕ) :
    Fintype.card (Site Edge n) = Fintype.card Edge * 4152 + n * 7 := by
  simp [Site, ExRecWiring.Site, Fintype.card_sum, Fintype.card_prod,
    Layout.ThreeRound.location_count.1]

/-- Pair count for each gate in a mixed layout. -/
def Ports.pairs : Ports Edge → ℕ
  | .hadamard .. => 34532205
  | .cnot .. => 138020805

namespace Schedule

variable (s : Schedule Edge n)

def kept (B : Finset (Fin n)) (i : Fin n) : Finset Edge :=
  (s.ports i).outputs.filter fun e => ∀ j ∈ (s.wire e).target, j ∉ B

theorem ports_disjoint (i : Fin n) : Disjoint (s.ports i).inputs (s.ports i).outputs := by
  apply disjoint_left.mpr
  intro e hin hout
  have ht := (s.input_iff i e).mp hin
  have hs := (s.output_iff i e).mp hout
  cases he : s.wire e <;> simp_all [Link.source, Link.target]
  omega

theorem kept_disjoint (B : Finset (Fin n)) (i : Fin n) : Disjoint (s.ports i).inputs (s.kept B i) :=
  (s.ports_disjoint i).mono_right (filter_subset ..)

@[simp] theorem kept_empty (i : Fin n) : s.kept ∅ i = (s.ports i).outputs := by simp [kept]

variable [Fintype Edge]

/-- Equality of sets of physical addresses, for every independent choice to cut an output. -/
theorem region_sites (B : Finset (Fin n)) (i : Fin n) :
    region (EC := Address) (Gate := Wire) s.wire B i =
      (((s.ports i).inputs ∪ s.kept B i) ×ˢ univ).disjSum ({i} ×ˢ univ) := by
  ext x
  rcases x with ⟨e, a⟩ | ⟨j, g⟩
  · simp [retained, Link.retained_iff, kept, s.input_iff, s.output_iff]
  · simp [retained, eq_comm]

theorem region_count (B : Finset (Fin n)) (i : Fin n) :
    (region (EC := Address) (Gate := Wire) s.wire B i).card =
      4152 * ((s.ports i).arity + (s.kept B i).card) + 7 := by
  rw [s.region_sites, card_disjSum, card_product, card_union_of_disjoint (s.kept_disjoint B i)]
  simp [Layout.ThreeRound.location_count.1, Nat.mul_comm]

omit [Fintype Edge] [DecidableEq Edge] in
private theorem address_count (p : Ports Edge) :
    4152 * (p.arity + p.arity) + 7 = match p with
      | .hadamard .. => Fintype.card Layout.ThreeRound.Hadamard.RightSite
      | .cnot .. => Fintype.card CNOT.Site := by
  cases p with
  | hadamard => simp [Ports.arity, Layout.ThreeRound.Hadamard.RightSite,
      Layout.ThreeRound.Hadamard.ArmSite, Fintype.card_sum, Layout.ThreeRound.location_count.1]
  | cnot => rw [CNOT.location_count]; norm_num [Ports.arity]

/-- Full rectangles have exactly the sizes of the established physical H and CNOT gadgets. -/
theorem full_count (i : Fin n) :
    (region (EC := Address) (Gate := Wire) s.wire ∅ i).card =
      match s.ports i with
      | .hadamard .. => Fintype.card Layout.ThreeRound.Hadamard.RightSite
      | .cnot .. => Fintype.card CNOT.Site := by
  rw [s.region_count, kept_empty, Ports.output_count]
  exact address_count _

omit [Fintype Edge] [DecidableEq Edge] in
private theorem pair_count (p : Ports Edge) :
    (4152 * (p.arity + p.arity) + 7).choose 2 = p.pairs := by
  cases p <;> simp only [Ports.arity, Ports.pairs, Nat.reduceAdd, Nat.reduceMul] <;>
    norm_num [Nat.choose_two_right]

theorem full_pairs (i : Fin n) :
    (region (EC := Address) (Gate := Wire) s.wire ∅ i).card.choose 2 = (s.ports i).pairs := by
  rw [s.region_count, kept_empty, Ports.output_count]
  exact pair_count _

theorem selected_rate {w : Finset (Site Edge n) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w (fun _ => q)) (T : Finset (Fin n)) :
    ∑ Φ with T ⊆ bad s.wire Φ, w Φ ≤ ∏ i ∈ T,
      ((4152 * ((s.ports i).arity + (s.kept T i).card) + 7).choose 2 : ℝ) * q ^ 2 := by
  simpa only [s.region_count] using uniform_selected s.wire h T

theorem gate_rates {w : Finset (Site Edge n) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w (fun _ => q)) :
    IsLocalStochastic (ExRecCounting.pushWeight (bad s.wire) w)
      (fun i => ((s.ports i).pairs : ℝ) * q ^ 2) := by
  simpa only [s.full_pairs] using uniform_flag_noise s.wire h

theorem uniform_rate {w : Finset (Site Edge n) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w (fun _ => q)) :
    IsLocalStochastic (ExRecCounting.pushWeight (bad s.wire) w) (fun _ => 138020805 * q ^ 2) := by
  apply (s.gate_rates h).mono
  intro i
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg q)
  cases s.ports i <;> norm_num [Ports.pairs]

theorem rate_contracts {q : ℝ} (hq : 0 < q) (small : q < 1 / 138020805) :
    138020805 * q ^ 2 < q := by
  have h := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 138020805)).mp small
  nlinarith [mul_lt_mul_of_pos_right h hq]

theorem adversarial_rate {Out I : Type*} [Fintype Out] [Fintype I]
    {N : NoisyCircuit (Site Edge n) Out} (ν : AdvNoise N I) {q : ℝ} (hq : ∀ a, ν.rate a ≤ q) :
    IsLocalStochastic (ExRecCounting.pushWeight (bad s.wire) ν.pathWeight)
      (fun _ => 138020805 * q ^ 2) :=
  s.uniform_rate (ν.isLocalStochastic_pathWeight.mono hq)

end Schedule

end Steane713.Syndrome.Wiring
