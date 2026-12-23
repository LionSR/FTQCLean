/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualityReserve

/-!
# Misreported decisions with retained raw records

The raw comparison record has already been copied at the readout cut.
The classical controller can route using a different reported value.
Keeping both records prevents the classical control path from spuriously
recombining quantum branches with different raw measurement histories.
-/

open Matrix ManyBody QuantumCircuit
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable (p : ℕ) [Fact p.Prime]

def reportAccepted (S : Finset (Record K p)) (f : Record K p → Record K p) :
    Finset (Record K p) :=
  Finset.univ.filter fun r => f r ∈ S

omit [Fintype I] [DecidableEq I] in
theorem mem_reportAccepted (S : Finset (Record K p)) (f : Record K p → Record K p)
    (r : Record K p) : r ∈ reportAccepted p S f ↔ f r ∈ S := by
  simp [reportAccepted]

/-- At fixed original record, attach the controller's report and route according
to that report. A deterministic controller need not be injective. -/
noncomputable def reportedReserveKet {R : Type} (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (f : Record K p → Record K p) (ψ : Candidate I p → Candidate I p → R → ℂ)
    (d e : Candidate I p) (r q : Record K p) (u : R) : ℂ :=
  if q = f r then reserveRawKet p edges xs (reportAccepted p S f) ψ d e r u else 0

/-- Tracing the controller report at a fixed raw record imposes equality of
the two reports; it does not erase the raw record. -/
theorem sum_reportedReserveKet_cross {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (f g : Record K p → Record K p) (ψ φ : Candidate I p → Candidate I p → R → ℂ)
    (d e d' e' : Candidate I p) (r : Record K p) (u v : R) :
    (∑ q, reportedReserveKet p edges xs S f ψ d e r q u *
      star (reportedReserveKet p edges zs S g φ d' e' r q v)) =
    if f r = g r then reserveRawKet p edges xs (reportAccepted p S f) ψ d e r u *
      star (reserveRawKet p edges zs (reportAccepted p S g) φ d' e' r v)
    else 0 := by
  let A := reserveRawKet p edges xs (reportAccepted p S f) ψ d e r u
  let B := reserveRawKet p edges zs (reportAccepted p S g) φ d' e' r v
  change (∑ q, (if q = f r then A else 0) * star (if q = g r then B else 0)) = _
  calc
    _ = ∑ q, if q = f r then A * star (if f r = g r then B else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : q = f r
      · subst q
        simp
      · simp [h]
    _ = _ := by
      rw [Finset.sum_ite_eq']
      by_cases h : f r = g r <;> simp [h, A, B]

/-- If the recorded controller outputs agree, the pullback of acceptance
also agrees at this raw record. Report faults cannot create an
accept/reject interference term. -/
theorem reportedReserveKet_cross_decision_zero {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (f g : Record K p → Record K p) (ψ φ : Candidate I p → Candidate I p → R → ℂ)
    (d e d' e' : Candidate I p) (r : Record K p) (u v : R)
    (hf : f r ∈ S) (hg : g r ∉ S) :
    (∑ q, reportedReserveKet p edges xs S f ψ d e r q u *
      star (reportedReserveKet p edges zs S g φ d' e' r q v)) = 0 := by
  rw [sum_reportedReserveKet_cross, ite_eq_right (show f r ≠ g r from fun h => hg (h ▸ hf))]

/-- The matching-report selector is applied to raw records, not to
histories. Tests of both acceptance and rejection can use the two selectors
separately without identifying raw measurements with the same report. -/
theorem sum_reportedReserveKet_cross_selected {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (f g : Record K p → Record K p) (ψ φ : Candidate I p → Candidate I p → R → ℂ)
    (d e d' e' : Candidate I p) (u v : R) :
    (∑ r, ∑ q, reportedReserveKet p edges xs S f ψ d e r q u *
      star (reportedReserveKet p edges zs S g φ d' e' r q v)) =
    (∑ r ∈ Finset.univ.filter (fun r => f r = g r ∧ f r ∈ S),
      compareRawKet p edges xs (freshPacketKet p (fun c w => ψ c e w)) d r u *
        star (compareRawKet p edges zs (freshPacketKet p (fun c w => φ c e' w)) d' r v)) +
    (∑ r ∈ Finset.univ.filter (fun r => f r = g r ∧ f r ∉ S),
      compareRawKet p edges xs (freshPacketKet p (fun c w => ψ c d w)) e r u *
        star (compareRawKet p edges zs (freshPacketKet p (fun c w => φ c d' w)) e' r v)) := by
  simp only [sum_reportedReserveKet_cross, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : f r = g r
  · by_cases hr : f r ∈ S
    · have hq : g r ∈ S := h ▸ hr
      simp [h, hq, reserveRawKet, mem_reportAccepted]
    · have hq : g r ∉ S := h ▸ hr
      simp [h, hq, reserveRawKet, mem_reportAccepted]
  · simp [h]

/-- With one common reporting rule the final raw-record sum has exactly
the old form with the acceptance set pulled back, even for a constant rule.
This step would not be valid if the circuit needed the raw record later. -/
theorem sum_reportedReserveKet_cross_same {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (f : Record K p → Record K p) (ψ φ : Candidate I p → Candidate I p → R → ℂ)
    (d e d' e' : Candidate I p) (u v : R) :
    (∑ r, ∑ q, reportedReserveKet p edges xs S f ψ d e r q u *
      star (reportedReserveKet p edges zs S f φ d' e' r q v)) =
    ∑ r, reserveRawKet p edges xs (reportAccepted p S f) ψ d e r u *
      star (reserveRawKet p edges zs (reportAccepted p S f) φ d' e' r v) := by
  simp only [sum_reportedReserveKet_cross, ite_true]

end FTQCLean.AharonovBenOr.Cat.Equality
