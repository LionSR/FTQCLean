/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Factory.Consumption

/-!
# Two Steane EC rounds with scheduled first-success factories

Each of the four extractions runs both attempts and measures both candidates. The raw
transcript contains all sixteen register measurements. No acceptance condition appears
in either correctness contract. The single possible faulty location is indexed by round,
axis, and physical site. Perfect classical control chooses the coupling slot and updates
the data frame only when both complete syndrome reports match.
-/

open Matrix Steane713.Ancilla

namespace Steane713.Syndrome.Layout

structure Log where
  bit : Record
  phase : Record

def Log.selected (r : Log) : RoundRecord :=
  ⟨r.bit.used, r.bit.raw, r.phase.used, r.phase.raw⟩

/-- The raw records certify the output ports of both half-rounds. -/
def Log.hasPorts (r : Log) : Prop :=
  firstAccepted (r.bit.verifier false) (r.bit.verifier true) = some r.bit.port ∧
  firstAccepted (r.phase.verifier false) (r.phase.verifier true) = some r.phase.port

inductive RoundFault
  | ideal
  | bit (l : Site) (F : l.Error)
  | phase (l : Site) (F : l.Error)

noncomputable def RoundFault.bitEvent : RoundFault → Record → Event
  | .bit l F, r => l.event r.port F
  | _, _ => .ideal

noncomputable def RoundFault.phaseEvent : RoundFault → Record → Event
  | .phase l F, r => l.event r.port F
  | _, _ => .ideal

noncomputable def RoundFault.run (p : RoundFault) (r : Log) (d : Ket) : Ket :=
  (p.phaseEvent r.phase).consume .phase r.phase ((p.bitEvent r.bit).consume .bit r.bit d)

/-- Translate the single active-bank event to the existing syndrome proof. A fault
on the unused candidate instead contributes to its measured complex amplitude. -/
noncomputable def RoundFault.lower : RoundFault → Log → Round
  | .ideal, _ => .ideal
  | .bit l F, r => match (l.event r.bit.port F).used with
    | .ideal => .ideal
    | .fault k M => .bitFault k M
  | .phase l F, r => match (l.event r.phase.port F).used with
    | .ideal => .ideal
    | .fault k M => .phaseFault k M

noncomputable def RoundFault.coeff (p : RoundFault) (r : Log) : ℂ :=
  (p.phaseEvent r.phase).coeff r.phase * (p.bitEvent r.bit).coeff r.bit

theorem RoundFault.refines (p : RoundFault) (r : Log) (d : Ket) :
    p.run r d = p.coeff r • (p.lower r).run r.selected d := by
  rw [RoundFault.run, Event.refines, Event.refines, Used.run_smul, smul_smul]
  congr 1
  cases p with
  | ideal => rfl
  | bit l F =>
    change Used.ideal.run _ _ _ (((l.event r.bit.port F).used).run _ _ _ d) = _
    cases h : (l.event r.bit.port F).used <;> simp only [RoundFault.lower, h] <;> rfl
  | phase l F =>
    change ((l.event r.phase.port F).used).run _ _ _ (Used.ideal.run _ _ _ d) = _
    cases h : (l.event r.phase.port F).used <;> simp only [RoundFault.lower, h] <;> rfl

theorem RoundFault.run_zero (p : RoundFault) (r : Log) : p.run r 0 = 0 := by
  simp only [RoundFault.run, Event.consume_zero]

theorem RoundFault.accepted_of_nonzero (p : RoundFault) (r : Log) {d : Ket} (h : p.run r d ≠ 0) :
    r.selected.Accepted := by
  constructor
  · cases hb : accepts r.bit.used
    · exact False.elim (h (by rw [RoundFault.run, Event.exhausted _ _ hb, Event.consume_zero]))
    · exact hb
  · cases hz : accepts r.phase.used
    · exact False.elim (h (by rw [RoundFault.run, Event.exhausted _ _ hz]))
    · exact hz

/-- Global budget by construction. A single physical operator can enter exactly one of
the four checks. Its bank and role are determined at the actual clock. -/
inductive Circuit
  | ideal
  | fault (second : Bool) (axis : Axis) (site : Site) (F : site.Error)

noncomputable def Circuit.atRound : Circuit → Bool → RoundFault
  | .ideal, _ => .ideal
  | .fault k a l F, j =>
    if j = k then match a with | .bit => .bit l F | .phase => .phase l F else .ideal

theorem Circuit.one_round_ideal (c : Circuit) :
    c.atRound false = .ideal ∨ c.atRound true = .ideal := by
  cases c with
  | ideal => exact Or.inl rfl
  | fault k a l F => cases k <;> simp [Circuit.atRound]

/-- Full data branch including the raw Z records of all four unused candidates. -/
noncomputable def Circuit.run (c : Circuit) (r s : Log) (d : Ket) : Ket :=
  feedback r.selected.reports s.selected.reports
    ((c.atRound true).run s ((c.atRound false).run r d))

/-- Exact compositional refinement, also for zero-amplitude and rejected transcripts. -/
theorem Circuit.refines (c : Circuit) (r s : Log) (d : Ket) :
    c.run r s d = ((c.atRound true).coeff s * (c.atRound false).coeff r) •
      twice ((c.atRound false).lower r) ((c.atRound true).lower s) r.selected s.selected d := by
  rw [Circuit.run, RoundFault.refines, RoundFault.refines, Round.run_smul, smul_smul, map_smul]
  rfl

private theorem Circuit.accepted_of_nonzero (c : Circuit) (r s : Log) {d : Ket}
    (hne : c.run r s d ≠ 0) : r.selected.Accepted ∧ s.selected.Accepted := by
  have hs : (c.atRound true).run s ((c.atRound false).run r d) ≠ 0 := fun h =>
    hne (by rw [Circuit.run, h, map_zero])
  have hr : (c.atRound false).run r d ≠ 0 := fun h => hs (by rw [h, RoundFault.run_zero])
  exact ⟨RoundFault.accepted_of_nonzero _ _ hr, RoundFault.accepted_of_nonzero _ _ hs⟩

/-- Every nonzero transcript actually used four accepted resident candidates, with
priority for the primary. This follows from the hardware run, without postselection. -/
theorem Circuit.first_success (c : Circuit) (r s : Log) {d : Ket} (h : c.run r s d ≠ 0) :
    r.hasPorts ∧ s.hasPorts := by
  obtain ⟨⟨rb, rz⟩, ⟨sb, sz⟩⟩ := c.accepted_of_nonzero r s h
  exact ⟨⟨r.bit.first_success rb, r.phase.first_success rz⟩,
    ⟨s.bit.first_success sb, s.phase.first_success sz⟩⟩

open scoped Classical in
/-- Restricting any finite collection of physical records to four successful selections
leaves its total Born weight unchanged. This also applies to a subnormalized Kraus path. -/
theorem Circuit.success_mass (c : Circuit) (T : Finset (Log × Log)) (d : Ket) :
    let weight (rs : Log × Log) := star (c.run rs.1 rs.2 d) ⬝ᵥ c.run rs.1 rs.2 d
    (∑ rs ∈ T.filter (fun rs => rs.1.hasPorts ∧ rs.2.hasPorts), weight rs) =
      ∑ rs ∈ T, weight rs := by
  dsimp only
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro rs _
  by_cases h : rs.1.hasPorts ∧ rs.2.hasPorts
  · simp [h]
  · have hz : c.run rs.1 rs.2 d = 0 := by
      by_contra hn
      exact h (c.first_success _ _ hn)
    simp [h, hz]

/-- Clean encoded data and one total internal fault. The claim holds on every raw branch. -/
theorem scheduled_one_fault (c : Circuit) (r s : Log) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    c.run r s ψ ∈ errorSpan ψ := by
  by_cases h : c.run r s ψ = 0
  · rw [h]; exact (errorSpan ψ).zero_mem
  obtain ⟨hr, hs⟩ := c.accepted_of_nonzero r s h
  have budget : (c.atRound false).lower r = .ideal ∨ (c.atRound true).lower s = .ideal := by
    rcases c.one_round_ideal with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr (by rw [h]; rfl)
  rw [c.refines]
  exact (errorSpan ψ).smul_mem _ (twice_one_fault _ _ budget hr hs hψ)

/-- With ideal hardware, the same fixed circuit corrects any coherent one-site input
error. Its eight extra verifier/discard records contribute their full scalar. -/
theorem scheduled_ideal_corrects (r s : Log) {ψ d : Ket} (hψ : ψ ∈ code.codeSpace)
    (hd : d ∈ errorSpan ψ) : Circuit.ideal.run r s d ∈ ℂ ∙ ψ := by
  rw [Circuit.refines]
  exact (ℂ ∙ ψ).smul_mem _ (twice_ideal_corrects r.selected s.selected hψ hd)

/-- Matrix blocks of a finite environment at the same physical fault location may
interfere within a branch. The environment summation keeps that branch in the span. -/
theorem scheduled_with_environment {I O : Type*} [Fintype I] (k : Bool) (a : Axis) (l : Site)
    (F : O → I → l.Error) (η : I → ℂ) (o : O) (r s : Log) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    (∑ t, η t • (Circuit.fault k a l (F o t)).run r s ψ) ∈ errorSpan ψ :=
  (errorSpan ψ).sum_mem fun _ _ => (errorSpan ψ).smul_mem _ (scheduled_one_fault _ r s hψ)

end Steane713.Syndrome.Layout
