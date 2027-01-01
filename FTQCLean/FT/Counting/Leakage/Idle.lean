/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Percolation.ErasureRisk
import FTQCLean.FT.Counting.Leakage.Ambiguity

/-!
# Uniform Pauli faults at the last data idle

For the leakage model in `LeakageThresholdDefs`, a data wire still
leaked in the last round can carry an arbitrary Pauli at its final
idle. We use independent uniform labels on these sites. The entire
circuit record, with the perfect closing measurement, is equivalent
to the syndrome of the masked word. The logical erasure packing theorem
therefore applies to actual circuit histories.
-/

open Finset

namespace Toric.Extraction.Leakage.Idle

variable {L T : ℕ}

/-- The maskable sites are the final data idle locations. -/
def loc (hT : 1 ≤ T) (e : Edge L) : ChargedLocation L T :=
  ⟨(⟨T - 1, by omega⟩, .finalIdle e), by simp only [Slot.available]; omega⟩

theorem loc_injective (hT : 1 ≤ T) : Function.Injective (loc (L := L) hT) := by
  intro a b h
  exact Slot.finalIdle.inj (congrArg (fun i : ChargedLocation L T => i.val.2) h)

private def fault (u : Symp (Edge L) F2) (e : Edge L) : Fault L :=
  .finalIdle e ⟨fun _ => u (.inl e), fun _ => u (.inr e), 0⟩

/-- Draw a whole Pauli word, use its local X and Z bits on `E` only.
The draw `00` installs the identity. -/
noncomputable def history (hT : 1 ≤ T) (E : Finset (Edge L)) (u : Symp (Edge L) F2) :
    FaultAssignment L T := fun x =>
  if h : x ∈ E.image (loc hT) then
    let ex := mem_image.mp h
    some ⟨fault u ex.choose,
      congrArg (fun i : ChargedLocation L T => i.val.2) ex.choose_spec.2⟩
  else none

variable (hT : 1 ≤ T) (E : Finset (Edge L)) (u : Symp (Edge L) F2)

theorem occupied_history : occupiedSites (history hT E u) = E.image (loc hT) := by
  ext x
  by_cases h : x ∈ E.image (loc hT) <;> simp [occupiedSites, history, h, -mem_image]

private theorem sum_history {B : Type*} [AddCommMonoid B]
    (φ : ChargedLocation L T → Fault L → B) :
    ∑ x, fromLabel (history hT E u x) (φ x) = ∑ e ∈ E, φ (loc hT e) (fault u e) := by
  rw [← sum_subset (subset_univ (E.image (loc hT))) (by
    intro x _ hx
    simp [history, hx, fromLabel]), sum_image (loc_injective hT).injOn]
  refine sum_congr rfl fun e he => ?_
  have h := mem_image_of_mem (loc hT) he
  have eq := loc_injective hT (mem_image.mp h).choose_spec.2
  simp [history, h, fromLabel, eq]

/-- Data Pauli at the output of the charged rounds. -/
noncomputable def output := evolved (assignedRounds (history hT E u)) 1

private theorem sum_output :
    (output hT E u).toSymp = ∑ e ∈ E, (fault u e).insert.output.toSymp := by
  funext j
  cases j with
  | inl i =>
    change Sector.x.component (evolved _ _) i = _
    rw [assigned_evolved, sum_history, Finset.sum_apply, Finset.sum_apply]
    rfl
  | inr i =>
    change Sector.z.component (evolved _ _) i = _
    rw [assigned_evolved, sum_history, Finset.sum_apply, Finset.sum_apply]
    rfl

/-- Exactly the requested mask is applied to the data. -/
theorem output_symp :
    (output hT E u).toSymp = Symp.restrict (E : Set (Edge L)) u := by
  rw [sum_output]
  funext j
  cases j with
  | inl i =>
    rw [Finset.sum_apply]
    change (∑ e ∈ E, Sector.x.component (fault u e).insert.output i) = _
    simp only [fault, finalIdle_component]
    simp [Sector.component, Pi.single_apply]
  | inr i =>
    rw [Finset.sum_apply]
    change (∑ e ∈ E, Sector.z.component (fault u e).insert.output i) = _
    simp only [fault, finalIdle_component]
    simp [Sector.component, Pi.single_apply]

private theorem detectors (hL : 2 ≤ L) (k : Fin (T + 1)) (a : Anc L) :
    ∑ i, fromLabel (history hT E u i) (fun f => detectorColumn hL i.val.1 f k a) =
      if k.val = T then Pauli.syndrome (checks hL) (output hT E u) a else 0 := by
  rw [sum_history]
  have flip (e : Edge L) : (fault u e).insert.flip = 0 := quiet_flip
  have last (e : Edge L) : (loc hT e).val.1.val + 1 = T := by simp only [loc]; omega
  simp only [detectorColumn, Insertions.nextDetector, Pi.add_apply, flip, Pi.zero_apply,
    ite_self, zero_add, add_zero, last, Pauli.syndrome_apply]
  by_cases h : k.val = T
  · simp only [h, ite_true, sum_output, map_sum]
  · simp [h]

/-- The actual complete observation, including the perfect terminal readout. -/
noncomputable def observation (hL : 2 ≤ L) :=
  records hL (assignedRounds (history hT E u)) 1

/-- **Full record criterion.** Two inputs are indistinguishable exactly
when their difference on the final leaked region commutes with the code. -/
theorem observation_eq_iff (hL : 2 ≤ L) (v : Symp (Edge L) F2) :
    observation hT E u hL = observation hT E v hL ↔
      Symp.restrict (E : Set (Edge L)) (u - v) ∈
        Symp.dual (toricCode L hL).toStabCode.hat := by
  have eq :
      observation hT E u hL = observation hT E v hL ↔
        Pauli.syndrome (checks hL) (output hT E v) =
          Pauli.syndrome (checks hL) (output hT E u) := by
    rw [observation, observation, assigned_records_eq_iff]
    simp_rw [detectors]
    constructor
    · intro h
      funext a
      simpa using (h (Fin.last T) a).symm
    · intro h k a
      rw [h]
  rw [eq, (checks_generate hL).syndrome_eq_iff, StabCode.mem_normalizer_iff_toSymp,
    GenPauli.toSymp_mul, GenPauli.toSymp_inv, output_symp, output_symp, map_sub,
    neg_add_eq_sub]

/-- Failure up to arbitrary global phase is the complement of stabilizer
recovery on the masked inputs. -/
theorem recordFailure_iff (hL : 2 ≤ L) (D : List (Anc L → F2) → Pauli (Edge L)) :
    RecordFailure hL (history hT E u) D ↔
      ¬ (toricCode L hL).toStabCode.Recovered E (fun a => observation hT E a hL)
        (fun y => (D y).toSymp) u := by
  rw [RecordFailure, ← StabCode.toSymp_mem_hat_iff, GenPauli.toSymp_mul]
  change (¬ (output hT E u).toSymp + (D (observation hT E u hL)).toSymp ∈ _) ↔ _
  rw [output_symp]
  rfl

/-- An arbitrary recovery with access to the whole circuit record. -/
abbrev Decoder (L : ℕ) := List (Anc L → F2) → Pauli (Edge L)

/-- Conditional failure probability when the final leaked region is `E`. -/
noncomputable def conditionalFailure (hL : 2 ≤ L) (D : Decoder L) : ℝ := by
  classical
  exact ∑ a with RecordFailure hL (history hT E a) D,
    1 / (Fintype.card (Symp (Edge L) F2) : ℝ)

/-- **Exact conditional optimum**, including all register and ancilla
records. Here the decoder can be chosen separately for each fixed `E`. -/
theorem least_conditionalFailure (hL : 2 ≤ L) :
    IsLeast (Set.range (conditionalFailure hT E hL))
      ((toricCode L hL).toStabCode.erasureRisk E) := by
  classical
  let S := (toricCode L hL).toStabCode
  let r := fun a => observation hT E a hL
  have h := S.least_erasureFailure E r (fun a => observation_eq_iff hT E a hL)
  have eq (D : Decoder L) : conditionalFailure hT E hL D =
      S.erasureFailure E r (fun y => (D y).toSymp) := by
    unfold conditionalFailure StabCode.erasureFailure
    refine sum_congr ?_ fun _ _ => rfl
    exact filter_congr fun a _ => recordFailure_iff hT E a hL D
  constructor
  · obtain ⟨D, hd⟩ := h.1
    refine ⟨fun y => Pauli.ofSymp (D y), ?_⟩
    rw [eq]
    simpa only [GenPauli.toSymp_ofSymp] using hd
  · rintro _ ⟨D, rfl⟩
    rw [eq]
    exact h.2 (Set.mem_range_self _)

end Toric.Extraction.Leakage.Idle
