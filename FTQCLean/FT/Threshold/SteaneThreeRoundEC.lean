/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneShiftedRound

/-!
# Three scheduled Steane EC rounds on arbitrary incoming data

All three rounds execute on the fixed layout, including the third round on agreement.
The classical frame uses the second complete syndrome when the first two agree and
otherwise uses the third. The branch retains all six selected and six unused factory
outputs and their measurement amplitudes.
-/

open Matrix Steane713.Ancilla Steane713.Syndrome.HadamardRect

namespace Steane713.Syndrome.Layout.ThreeRound

abbrev sector (r : Log) := r.selected.reports

def chosen (r s t : Log) : Sector := if sector r = sector s then sector s else sector t

noncomputable def scalar (r : Log) : ℂ := RoundFault.ideal.coeff r * amplitude r.selected

/-- Exact ideal branch on all 64 syndrome sectors, with its two spectator factors. -/
theorem ideal_select (r : Log) (d : Ket) :
    RoundFault.ideal.run r d =
      scalar r • act (representative (sector r)) (sectorCoordinates d (sector r)).val := by
  rw [RoundFault.refines]
  change _ • perfect r.selected d = _
  conv_lhs => rw [← assemble_coordinates d, perfect_assemble]
  rw [smul_smul]
  rfl

private theorem ideal_image (r : Log) (d : Ket) :
    ∃ ψ ∈ code.codeSpace, RoundFault.ideal.run r d = act (representative (sector r)) ψ := by
  refine ⟨scalar r • (sectorCoordinates d (sector r)).val,
    code.codeSpace.smul_mem _ (sectorCoordinates d _).property, ?_⟩
  simp only [ideal_select, act, Matrix.mulVec_smul]

theorem ideal_repeat (r : Log) (s : Sector) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    RoundFault.ideal.run r (act (representative s) ψ) =
      (if sector r = s then scalar r else 0) • act (representative s) ψ := by
  rw [RoundFault.refines]
  change _ • perfect r.selected (act (representative s) ψ) = _
  rw [representative, perfect_pauli _ _ _ hψ, report_decoder, report_decoder, Prod.mk.eta]
  by_cases h : sector r = s <;> simp only [sector] at h ⊢ <;> simp [h, scalar, smul_smul]

private theorem frame_act (s : Sector) (ψ : Ket) :
    frame s (act (representative s) ψ) = ψ := by
  change act (representative s)⁻¹ (act (representative s) ψ) = ψ
  rw [← act_mul, inv_mul_cancel, act, map_one, Matrix.one_mulVec]

private theorem code_le_one : code.codeSpace ≤ code.errorSpace 1 :=
  fun ψ hψ => errorSpan_le_filter hψ (self_mem ψ)

private theorem ideal_resets (t : Log) (v : Ket) :
    frame (sector t) (RoundFault.ideal.run t v) ∈ code.codeSpace := by
  obtain ⟨ψ, hψ, h⟩ := ideal_image t v
  rwa [h, frame_act]

/-- Interpreting a known sector's frame preserves the weight of any subsequent
Pauli error, even if the sector representative itself has weight two. -/
theorem frame_near (s : Sector) {ψ v : Ket} (hv : v ∈ errorSpan (act (representative s) ψ)) :
    frame s v ∈ errorSpan ψ := by
  apply map_errorSpan (L := frame s) _ hv
  intro x z hw
  let P := representative s
  change act P⁻¹ (act (xz x z) (act P ψ)) ∈ errorSpan ψ
  rw [← act_mul, ← act_mul]
  apply act_mem (le_trans _ hw)
  simp only [GenPauli.weight_eq_card_support]
  apply Finset.card_le_card
  intro j hj
  simp only [GenPauli.mem_support, GenPauli.mul_x, GenPauli.mul_z, GenPauli.inv_x,
    GenPauli.inv_z, Pi.add_apply, Pi.neg_apply] at *
  contrapose! hj
  simp at hj
  simp [hj.1, hj.2, F2.add_self]

private theorem ideal_near (r : Log) (P : Pauli Wire) {ψ v : Ket} (hψ : ψ ∈ code.codeSpace)
    (hv : v ∈ errorSpan (act P ψ)) : RoundFault.ideal.run r v ∈ errorSpan (act P ψ) := by
  rw [RoundFault.refines]
  change _ • perfect r.selected v ∈ _
  rw [perfect, LinearMap.comp_apply]
  exact (errorSpan _).smul_mem _ (idealCheck_shifted .phase r.selected.phaseFactory
    r.selected.phaseRaw P hψ
    (idealCheck_shifted .bit r.selected.bitFactory r.selected.bitRaw P hψ hv))

noncomputable def evaluate (p q u : RoundFault) (r s t : Log) (d : Ket) : Ket :=
  frame (chosen r s t) (u.run t (q.run s (p.run r d)))

private theorem first_fault (p : RoundFault) (r s t : Log) (d : Ket) :
    evaluate p .ideal .ideal r s t d ∈ code.codeSpace := by
  obtain ⟨ψ, hψ, h⟩ := ideal_image s (p.run r d)
  rw [evaluate, h, ideal_repeat _ _ hψ]
  by_cases he : sector t = sector s
  · have hc : chosen r s t = sector s := by simp [chosen, he]
    rw [hc, map_smul, frame_act]
    exact code.codeSpace.smul_mem _ hψ
  · simp [he]

/-- In particular, a spuriously agreeing second report need not describe the final
sector. The first report certifies the sector before the fault, which suffices. -/
theorem middle_fault (q : RoundFault) (r s t : Log) (d : Ket) :
    evaluate .ideal q .ideal r s t d ∈ code.errorSpace 1 := by
  by_cases he : sector r = sector s
  · obtain ⟨ψ, hψ, hr⟩ := ideal_image r d
    rw [evaluate, chosen, ite_eq_left he, ← he, hr]
    exact errorSpan_le_filter hψ (frame_near _ (ideal_near t _ hψ
      (scheduled_shifted q s _ _ hψ)))
  · rw [evaluate, chosen, ite_eq_right he]
    exact code_le_one (ideal_resets t _)

/-- Two ideal prefix rounds cannot disagree on a surviving path, even on an
arbitrary superposition of sectors. A third-round fault then acts on a definite sector. -/
private theorem last_fault (u : RoundFault) (r s t : Log) (d : Ket) :
    evaluate .ideal .ideal u r s t d ∈ code.errorSpace 1 := by
  by_cases he : sector r = sector s
  · obtain ⟨ψ, hψ, hs⟩ := ideal_image s (RoundFault.ideal.run r d)
    rw [evaluate, chosen, ite_eq_left he, hs]
    exact errorSpan_le_filter hψ (frame_near _ (scheduled_shifted u t _ _ hψ))
  · obtain ⟨ψ, hψ, hr⟩ := ideal_image r d
    rw [evaluate, hr, ideal_repeat _ _ hψ, ite_eq_right (Ne.symm he), zero_smul,
      u.run_zero, map_zero]
    exact (code.errorSpace 1).zero_mem

inductive Position | first | middle | last
  deriving DecidableEq

instance : Fintype Position where
  elems := {.first, .middle, .last}
  complete k := by cases k <;> decide

inductive Circuit
  | ideal
  | fault (where_ : Position) (axis : Axis) (site : Site) (F : site.Error)

def active : (a : Axis) → (l : Site) → l.Error → RoundFault
  | .bit => RoundFault.bit
  | .phase => RoundFault.phase

noncomputable def Circuit.run : Circuit → Log → Log → Log → Ket → Ket
  | .ideal => evaluate .ideal .ideal .ideal
  | .fault .first a l F => evaluate (active a l F) .ideal .ideal
  | .fault .middle a l F => evaluate .ideal (active a l F) .ideal
  | .fault .last a l F => evaluate .ideal .ideal (active a l F)

abbrev Address := Position × Axis × Site

instance : Fintype Axis where
  elems := {.bit, .phase}
  complete a := by cases a <;> decide

def portAt (logs : Position → Log) (k : Position) : Axis → Bool
  | .bit => (logs k).bit.port
  | .phase => (logs k).phase.port

/-- At each clock of the three-round run every live qubit occurs once in the
physical gates and waits. The enabled bank is determined by that half-round's log. -/
theorem clock_coverage (logs : Position → Log) (k : Position) (a : Axis) (n : Fin 23) :
    (∑ l : Address, if (l.1, l.2.1, l.2.2.clock (portAt logs l.1 l.2.1)) = (k, a, n.val)
      then (l.2.2.pins (portAt logs l.1 l.2.1)).val else 0) = (live n.val).val := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp only [Prod.mk.injEq, true_and]
      exact clock_partition (portAt logs k a) n
    · intro b _ hb; simp [hb]
    · simp
  · intro j _ hj; simp [hj]
  · simp

/-- Every one of the six half-rounds has both factory attempts, both coupling slots
and their waits. The same 35 wires are reused over 138 clocks, for 4152 locations. -/
theorem location_count : Fintype.card Address = 4152 ∧ 3*2*23 = 138 := by
  simp [Address, Fintype.card_prod, Layout.location_count, show Fintype.card Position = 3 by decide,
    show Fintype.card Axis = 2 by decide]

/-- Arbitrary physical input and zero or one internal faulty location. No acceptance,
incoming-error, normalized-input or nonzero-transcript hypothesis is needed. -/
theorem arbitrary_input (c : Circuit) (r s t : Log) (d : Ket) :
    c.run r s t d ∈ code.errorSpace 1 := by
  cases c with
  | ideal => exact code_le_one (first_fault .ideal r s t d)
  | fault k a l F =>
    cases k with
    | first => exact code_le_one (first_fault _ r s t d)
    | middle => exact middle_fault _ r s t d
    | last => exact last_fault _ r s t d

/-- Environment matrix blocks at one address can carry different incoming data kets.
They interfere coherently within each fixed physical record and output environment index. -/
theorem arbitrary_with_environment {I O : Type*} [Fintype I] (k : Position) (a : Axis)
    (l : Site) (F : O → I → l.Error) (d : I → Ket) (o : O) (r s t : Log) :
    (∑ i, (Circuit.fault k a l (F o i)).run r s t (d i)) ∈ code.errorSpace 1 :=
  (code.errorSpace 1).sum_mem fun _ _ => arbitrary_input _ r s t _

theorem run_smul (p : RoundFault) (r : Log) (c : ℂ) (v : Ket) :
    p.run r (c • v) = c • p.run r v := by
  rw [p.refines, p.refines, Round.run_smul, smul_comm]

/-- On ideal hardware the frame restores exactly the first record's logical component,
with all three raw amplitudes. Any incompatible sequence of reports has zero output. -/
theorem ideal_all_sectors (r s t : Log) (d : Ket) :
    Circuit.ideal.run r s t d =
      (if sector r = sector s ∧ sector s = sector t then scalar t * scalar s * scalar r else 0) •
        (sectorCoordinates d (sector r)).val := by
  let ψ := sectorCoordinates d (sector r)
  change evaluate .ideal .ideal .ideal r s t d = _ • ψ.val
  rw [evaluate, ideal_select r d, run_smul, ideal_repeat _ _ ψ.property, run_smul, run_smul,
    ideal_repeat _ _ ψ.property]
  by_cases hrs : sector r = sector s
  · by_cases hst : sector s = sector t
    · have htr := (hrs.trans hst).symm
      rw [ite_eq_left hrs.symm, ite_eq_left htr, ite_eq_left ⟨hrs, hst⟩, chosen,
        ite_eq_left hrs, ← hrs, map_smul, map_smul, map_smul, frame_act, smul_smul, smul_smul]
      exact congrArg (· • _) (by ring)
    · simp [hrs, hst, Ne.symm hst]
  · simp [hrs, Ne.symm hrs]

/-- A nonzero output certifies all six port selections directly from the verifier
records, even when the conditional frame uses the third report. -/
theorem first_success (c : Circuit) (r s t : Log) {d : Ket} (h : c.run r s t d ≠ 0) :
    r.hasPorts ∧ s.hasPorts ∧ t.hasPorts := by
  have ports (p : RoundFault) (j : Log) (v : Ket) (hv : p.run j v ≠ 0) : j.hasPorts := by
    obtain ⟨hb, hz⟩ := p.accepted_of_nonzero j hv
    exact ⟨j.bit.first_success hb, j.phase.first_success hz⟩
  have allPorts (p q u : RoundFault) (hn : evaluate p q u r s t d ≠ 0) :
      r.hasPorts ∧ s.hasPorts ∧ t.hasPorts := by
    have ht : u.run t (q.run s (p.run r d)) ≠ 0 := fun e => hn (by rw [evaluate, e, map_zero])
    have hs : q.run s (p.run r d) ≠ 0 := fun e => ht (by rw [e, u.run_zero])
    have hr : p.run r d ≠ 0 := fun e => hs (by rw [e, q.run_zero])
    exact ⟨ports p r d hr, ports q s _ hs, ports u t _ ht⟩
  cases c with
  | ideal => exact allPorts .ideal .ideal .ideal h
  | fault k a l F => cases k <;> exact allPorts _ _ _ h

private theorem clean_run (p : RoundFault) (r : Log) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    p.run r ψ ∈ errorSpan ψ := by
  simpa [xz, act] using scheduled_shifted p r 0 0 hψ

private theorem clean_near (r : Log) {ψ v : Ket} (hψ : ψ ∈ code.codeSpace)
    (hv : v ∈ errorSpan ψ) :
    RoundFault.ideal.run r v ∈ errorSpan ψ := by
  simpa [act] using ideal_near r 1 hψ (by simpa [act] using hv)

private theorem correct_read (r : Log) {ψ v : Ket} (hψ : ψ ∈ code.codeSpace)
    (hv : v ∈ errorSpan ψ) :
    frame (sector r) (RoundFault.ideal.run r v) ∈ ℂ ∙ ψ := by
  rw [RoundFault.refines, map_smul]
  exact (ℂ ∙ ψ).smul_mem _ (corrected_perfect r.selected hψ hv)

/-- Ideal hardware preserves the encoded logical ket when the incoming error is
correctable. This contract allows a coherent linear combination of one-site errors. -/
theorem ideal_corrects (r s t : Log) {ψ d : Ket} (hψ : ψ ∈ code.codeSpace)
    (hd : d ∈ errorSpan ψ) :
    Circuit.ideal.run r s t d ∈ ℂ ∙ ψ := by
  by_cases h : sector r = sector s ∧ sector s = sector t
  · have hc : chosen r s t = sector t := by simp [chosen, h.1, h.2]
    change evaluate .ideal .ideal .ideal r s t d ∈ _
    rw [evaluate, hc]
    exact correct_read _ hψ (clean_near _ hψ (clean_near _ hψ hd))
  · rw [ideal_all_sectors, ite_eq_right h, zero_smul]
    exact (ℂ ∙ ψ).zero_mem

private theorem clean_eigen (r : Log) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    RoundFault.ideal.run r ψ = (if sector r = 0 then scalar r else 0) • ψ := by
  have h0 : representative 0 = 1 := by decide
  simpa only [h0, act, map_one, Matrix.one_mulVec] using ideal_repeat r 0 hψ

private theorem zero_frame (v : Ket) : frame 0 v = v := by
  have h0 : representative 0 = 1 := by decide
  change act (representative 0)⁻¹ v = v
  simp [h0, act]

private theorem early_clean (p : RoundFault) (r s t : Log) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    evaluate p .ideal .ideal r s t ψ ∈ errorSpan ψ := by
  by_cases he : sector s = sector t
  · have hc : chosen r s t = sector t := by simp [chosen, he]
    rw [evaluate, hc]
    exact ((Submodule.span_singleton_le_iff_mem ..).mpr (self_mem _))
      (correct_read _ hψ (clean_near _ hψ (clean_run p r hψ)))
  · obtain ⟨v,hv,hs⟩ := ideal_image s (p.run r ψ)
    rw [evaluate, hs, ideal_repeat _ _ hv, ite_eq_right (Ne.symm he), zero_smul, map_zero]
    exact (errorSpan ψ).zero_mem

/-- Clean encoded input and one internal fault preserve the original logical ket
up to a one-site error. This is stronger than the arbitrary-input output filter. -/
theorem clean_one_fault (c : Circuit) (r s t : Log) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    c.run r s t ψ ∈ errorSpan ψ := by
  cases c with
  | ideal => exact early_clean .ideal r s t hψ
  | fault k a l F =>
    let p := active a l F
    cases k with
    | first => exact early_clean p r s t hψ
    | middle =>
      change evaluate .ideal p .ideal r s t ψ ∈ _
      rw [evaluate, clean_eigen _ hψ, run_smul, run_smul, map_smul]
      by_cases hr : sector r = 0
      · apply (errorSpan ψ).smul_mem
        by_cases he : sector r = sector s
        · rw [chosen, ite_eq_left he, ← he, hr, zero_frame]
          exact clean_near _ hψ (clean_run p s hψ)
        · rw [chosen, ite_eq_right he]
          exact ((Submodule.span_singleton_le_iff_mem ..).mpr (self_mem _))
            (correct_read _ hψ (clean_run p s hψ))
      · simp [hr]
    | last =>
      change evaluate .ideal .ideal p r s t ψ ∈ _
      rw [evaluate, clean_eigen r hψ, run_smul, clean_eigen s hψ, run_smul, run_smul,
        map_smul, map_smul]
      by_cases hr : sector r = 0 <;> by_cases hs : sector s = 0
      · simp only [hr, hs, chosen, ↓reduceIte, zero_frame]
        exact (errorSpan ψ).smul_mem _ ((errorSpan ψ).smul_mem _ (clean_run p t hψ))
      all_goals simp [*]

end Steane713.Syndrome.Layout.ThreeRound
