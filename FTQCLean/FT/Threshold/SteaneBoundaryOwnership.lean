/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneDecodedSuccessor
import FTQCLean.FT.Threshold.SteaneWiringCNOT

/-!
# Charging an absorbed shared-EC disturbance at its flagged producer

A shared input EC is tested by a good consumer and retained by its producer.
When it contains a fault, the good consumer's entire retained physical support
is that singleton. Moving the syndrome-dependent logical map into the producer
is possible at an already flagged location. The physical flags and witnesses
are defined before inspecting any raw output or auxiliary syndrome.
-/

open Matrix Finset ExRecWiring Steane713.Ancilla
open Steane713.Syndrome.Layout.ThreeRound (Address)

namespace Steane713.Syndrome.Wiring.Schedule

variable {Edge : Type*} [DecidableEq Edge] [Fintype Edge] {n : ℕ} (s : Schedule Edge n)

private theorem good_support {Φ : Finset (Site Edge n)} {j : Fin n} (good : j ∉ bad s.wire Φ)
    {x : Site Edge n} (mem : x ∈ Φ ∩ region s.wire (bad s.wire Φ) j) :
    Φ ∩ region s.wire (bad s.wire Φ) j = {x} := by
  have safe := mt (flag_rule s.wire Φ j).mpr good
  have h : (Φ ∩ region s.wire (bad s.wire Φ) j).card ≤ 1 := by omega
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr mem) (by simpa using h)).symm

/-- Flagged producers at which a faulty input EC of a good successor can be absorbed. -/
noncomputable def absorptionSources (Φ : Finset (Site Edge n)) : Finset (Fin n) := by
  classical
  exact (bad s.wire Φ).filter fun p => ∃ (j : Fin n) (e : Edge) (a : Address) (later : p < j),
    s.wire e = .shared p j later ∧ j ∉ bad s.wire Φ ∧ (.inl (e, a) : Site Edge n) ∈ Φ

theorem absorption_subset (Φ : Finset (Site Edge n)) :
    s.absorptionSources Φ ⊆ bad s.wire Φ := filter_subset _ _

/-- At two adjacent good vertices this same single physical fault exhausts the
retained fault budget of both. The gate and leading ECs of the producer are ideal. -/
theorem shared_support {Φ : Finset (Site Edge n)} {p j : Fin n} {e : Edge} {a : Address}
    {later : p < j} (edge : s.wire e = .shared p j later) (good : j ∉ bad s.wire Φ)
    (fault : (.inl (e, a) : Site Edge n) ∈ Φ) :
    let x : Site Edge n := .inl (e, a)
    Φ ∩ region s.wire (bad s.wire Φ) j = {x} ∧
      owner s.wire (bad s.wire Φ) x = p ∧
      (p ∈ bad s.wire Φ → p ∈ s.absorptionSources Φ) ∧
      (p ∉ bad s.wire Φ → Φ ∩ region s.wire (bad s.wire Φ) p = {x}) := by
  let B := bad s.wire Φ
  let x : Site Edge n := .inl (e, a)
  have input : x ∈ region s.wire B j := by simp [x, retained, edge, Link.retained]
  have output : x ∈ region s.wire B p := by simp [x, B, retained, edge, Link.retained, good]
  refine ⟨s.good_support good (mem_inter.mpr ⟨fault,input⟩), ?_, ?_, fun hp =>
    s.good_support hp (mem_inter.mpr ⟨fault,output⟩)⟩
  · simp [owner, edge, Link.owner, good]
  · exact fun hp => mem_filter.mpr ⟨hp, j, e, a, later, edge, good, fault⟩

/-- For a faulty shared CNOT input at a bad-to-good boundary, identify both
the unique physical support and its flagged owner while producing the exact
correlated transfer. The output mask is the independently selected layout mask. -/
theorem shared_cnot_transfer {I O V : Type*} [Fintype I] [AddCommGroup V] [Module ℂ V]
    {Φ : Finset (Site Edge n)} {p j : Fin n} {e f g h : Edge} {hef : e ≠ f} {hgh : g ≠ h}
    (ports : s.ports j = .cnot e f g h hef hgh) (b : Bool) (a : Address) {later : p < j}
    (edge : s.wire (if b then f else e) = .shared p j later) (flagged : p ∈ bad s.wire Φ)
    (good : j ∉ bad s.wire Φ) (fault : placeCNOT j e f g h (.inl (b, a)) ∈ Φ)
    (logs : CNOT.Boundary) :
    let x := placeCNOT j e f g h (.inl (b, a))
    let tail := CNOT.Suffix.select (s.outputMask (bad s.wire Φ) j g h) logs
    p ∈ s.absorptionSources Φ ∧ owner s.wire (bad s.wire Φ) x = p ∧
      Φ ∩ region s.wire (bad s.wire Φ) j = {x} ∧
      (∀ l, placeCNOT j e f g h l ∈ Φ ∩ region s.wire (bad s.wire Φ) j ↔ l = .inl (b, a)) ∧
      ∃ coeff : CNOT.OutputSector → CNOT.Coeff, ∀ (r : CNOT.Boundary) (F : O → I → a.2.2.Error)
        (d : I → State) (next : (O → HadamardRect.Sector × HadamardRect.Sector → State) →ₗ[ℂ] V),
        next (fun o z => CNOT.decodePair z (∑ i, tail.branch r (tail.leadingPath b a (F o i))
          (d i))) = next (fun o z => CNOT.U *ᵥ (∑ u : CNOT.OutputSector,
            CNOT.syndromeCoeff (coeff u) z • r.partner b
              (∑ i, r.absorbed b (.fault a.1 a.2.1 a.2.2 (F o i)) u (d i)))) := by
  obtain ⟨active, unique, where_, _⟩ := s.shared_support edge good fault
  let tail := CNOT.Suffix.select (s.outputMask (bad s.wire Φ) j g h) logs
  obtain ⟨coeff, transfer⟩ := tail.decoded_successor (I := I) (O := O) (V := V) b
  refine ⟨where_ flagged, unique, active, ?_, coeff, fun r => transfer r a⟩
  intro l
  rw [active, mem_singleton]
  exact (s.placeCNOT_injective ports).eq_iff (a := l) (b := .inl (b, a))

/-- The original pair witnesses still work simultaneously for any selected
subset of the producers that absorb a disturbance. -/
theorem absorption_witness (Φ : Finset (Site Edge n)) {T : Finset (Fin n)}
    (req : T ⊆ s.absorptionSources Φ) :
    ∃ g : Fin n → Finset (Site Edge n),
      (∀ i ∈ T, g i ∈ (region s.wire T i).powersetCard 2 ∧ g i ⊆ Φ) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (g i) (g j) :=
  disjoint_witness s.wire Φ (req.trans (s.absorption_subset Φ)) (req.trans (s.absorption_subset Φ))

/-- Absorption adds no simulated fault locations. This is the original
adversarial subset-domination law on the original path distribution. -/
theorem absorption_rates {w : Finset (Site Edge n) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w (fun _ => q)) :
    IsLocalStochastic (ExRecCounting.pushWeight (fun Φ => bad s.wire Φ ∪ s.absorptionSources Φ) w)
      (fun i => ((s.ports i).pairs : ℝ) * q ^ 2) := by
  simpa only [union_eq_left.mpr (s.absorption_subset _)] using s.gate_rates h

end Steane713.Syndrome.Wiring.Schedule
