/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Syndrome.SyndromeFault

/-!
# Two syndrome rounds with a conditional Pauli frame

A round uses separate verified candidates for the bit and phase checks, in that order.
Two rounds retain all four verifier records and all four raw syndrome words. Perfect
classical processing changes the frame only when the two complete three-bit report pairs
agree. The inverse Pauli is the mathematical interpretation of the frame.
-/

open Matrix Finset Steane713.Ancilla

namespace Steane713.Syndrome

structure RoundRecord where
  bitFactory : Word
  bitRaw : Word
  phaseFactory : Word
  phaseRaw : Word

def RoundRecord.reports (r : RoundRecord) : Report × Report := (report r.bitRaw, report r.phaseRaw)

def RoundRecord.Accepted (r : RoundRecord) : Prop :=
  accepts r.bitFactory = true ∧ accepts r.phaseFactory = true

noncomputable def amplitude (r : RoundRecord) : ℂ :=
  (zeroKet r.phaseFactory * (1 / 4)) * (zeroKet r.bitFactory * (1 / 4))

noncomputable def idealCheck (a : Axis) (r m : Word) : Ket →ₗ[ℂ] Ket :=
  zeroKet r • dataMap a m (ancilla a)

/-- The ideal half-round consumes the actual unnormalized candidate on its resident wires. -/
theorem idealCheck_physical (a : Axis) (r m : Word) (ψ : Ket) :
    branch a m ψ (basis a (idealBranch r)) = idealCheck a r m ψ := by
  rw [idealBranch_eq, map_smul, basis_ideal, ← ancMap_apply, map_smul, ancMap_apply]
  rfl

noncomputable def perfect (r : RoundRecord) : Ket →ₗ[ℂ] Ket :=
  (idealCheck .phase r.phaseFactory r.phaseRaw).comp (idealCheck .bit r.bitFactory r.bitRaw)

/-- Both raw syndrome records and both factory records contribute their complex amplitudes. -/
theorem perfect_pauli (r : RoundRecord) (x z : Word) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    perfect r (act (xz x z) ψ) =
      (if r.reports = (report x, report z) then amplitude r else 0) • act (xz x z) ψ := by
  have step (a : Axis) (t m : Word) :
      idealCheck a t m (act (xz x z) ψ) =
        (if report m = report (component a x z) then zeroKet t * (1/4) else 0) •
          act (xz x z) ψ := by
    change zeroKet t • branch a m (act (xz x z) ψ) (ancilla a) = _
    rw [ideal_record _ _ _ _ hψ]
    split_ifs <;> simp only [smul_smul, zero_smul, smul_zero]
  rw [perfect, LinearMap.comp_apply, step, map_smul, step]
  by_cases hx : report r.bitRaw = report x <;> by_cases hz : report r.phaseRaw = report z <;>
    simp [component, hx, hz, RoundRecord.reports, Prod.ext_iff, amplitude, smul_smul, mul_comm]

private theorem perfect_clean (r : RoundRecord) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    perfect r ψ = (if r.reports = 0 then amplitude r else 0) • ψ := by
  change perfect r ψ = (if r.reports = (0, 0) then amplitude r else 0) • ψ
  simpa [act, xz, report] using perfect_pauli r 0 0 hψ

private theorem idealCheck_mem (a : Axis) (t m : Word) {ψ d : Ket} (hψ : ψ ∈ code.codeSpace)
    (hd : d ∈ errorSpan ψ) : idealCheck a t m d ∈ errorSpan ψ :=
  (errorSpan ψ).smul_mem _ (ideal_preserves a m hψ hd)

private theorem perfect_mem (r : RoundRecord) {ψ d : Ket} (hψ : ψ ∈ code.codeSpace)
    (hd : d ∈ errorSpan ψ) : perfect r d ∈ errorSpan ψ := by
  rw [perfect, LinearMap.comp_apply]
  exact idealCheck_mem .phase _ _ hψ (idealCheck_mem .bit _ _ hψ hd)

/-- Exactly zero or one faulty physical location in a complete bit-then-phase round. -/
inductive Round
  | ideal
  | bitFault (site : FaultSite) (F : site.Error)
  | phaseFault (site : FaultSite) (F : site.Error)

noncomputable def Round.run : Round → RoundRecord → Ket → Ket
  | .ideal, r, d => perfect r d
  | .bitFault l F, r, d => idealCheck .phase r.phaseFactory r.phaseRaw
      (faulty .bit r.bitFactory r.bitRaw d l F)
  | .phaseFault l F, r, d => faulty .phase r.phaseFactory r.phaseRaw
      (idealCheck .bit r.bitFactory r.bitRaw d) l F

theorem Round.run_smul (q : Round) (r : RoundRecord) (c : ℂ) (d : Ket) :
    q.run r (c • d) = c • q.run r d := by
  cases q <;> simp only [Round.run, map_smul, faulty_smul]

theorem round_one_fault (q : Round) {r : RoundRecord} (hr : r.Accepted)
    {ψ : Ket} (hψ : ψ ∈ code.codeSpace) : q.run r ψ ∈ errorSpan ψ := by
  cases q with
  | ideal => exact perfect_mem _ hψ (self_mem ψ)
  | bitFault l F => exact idealCheck_mem _ _ _ hψ (internal_one_fault _ hr.1 _ hψ l F)
  | phaseFault l F =>
    have h := ideal_record .bit r.bitRaw 0 0 hψ
    simp only [xz, GenPauli.ofX_zero, GenPauli.ofZ_zero, mul_one, act, map_one, one_mulVec] at h
    change faulty _ _ _ (zeroKet r.bitFactory • branch _ _ ψ _) l F ∈ _
    rw [h]
    split_ifs <;> simp only [← zero_smul ℂ ψ, faulty_smul]
    all_goals repeat apply (errorSpan ψ).smul_mem
    all_goals exact internal_one_fault _ hr.2 _ hψ l F

/-- Interpret the inverse decoded Pauli as a classical frame on the existing data register. -/
noncomputable def frame (s : Report × Report) : Ket →ₗ[ℂ] Ket :=
  (Pauli.toMatrix (xz (Hamming743.decoder s.1) (Hamming743.decoder s.2))⁻¹).mulVecLin

theorem decode_components {x z : Word} (h : (xz x z).weight ≤ 1) :
    Hamming743.decoder (report x) = x ∧ Hamming743.decoder (report z) = z := by
  have hx : hammingNorm x ≤ (xz x z).weight := by
    apply Finset.card_le_card (t := (xz x z).support)
    intro j hj
    simp [xz, GenPauli.mem_support, (Finset.mem_filter.mp hj).2]
  have hz : hammingNorm z ≤ (xz x z).weight := by
    apply Finset.card_le_card (t := (xz x z).support)
    intro j hj
    simp [xz, GenPauli.mem_support, (Finset.mem_filter.mp hj).2]
  exact ⟨Hamming743.isSyndromeDecoder_decoder _ (hx.trans h),
    Hamming743.isSyndromeDecoder_decoder _ (hz.trans h)⟩

theorem frame_cancel (x z : Word) (h : (xz x z).weight ≤ 1) (ψ : Ket) :
    frame (report x, report z) (act (xz x z) ψ) = ψ := by
  obtain ⟨hx, hz⟩ := decode_components h
  change Pauli.toMatrix (xz (Hamming743.decoder (report x)) (Hamming743.decoder (report z)))⁻¹ *ᵥ
    act (xz x z) ψ = _
  rw [hx, hz, act, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]

/-- The zero syndrome applies no correction. -/
theorem frame_zero (d : Ket) : frame 0 d = d := by
  have hz : Hamming743.decoder 0 = 0 := by decide
  change act (xz (Hamming743.decoder 0) (Hamming743.decoder 0))⁻¹ d = d
  simp [hz, act, xz]

/-- A fault-free full round with its own reported frame corrects any coherent one-site
input error on this branch, up to a complex scalar multiplying the initial logical ket. -/
theorem corrected_perfect (r : RoundRecord) {ψ d : Ket} (hψ : ψ ∈ code.codeSpace)
    (hd : d ∈ errorSpan ψ) : frame r.reports (perfect r d) ∈ ℂ ∙ ψ := by
  apply map_errorSpan (L := (frame r.reports).comp (perfect r)) _ hd
  intro x z hw
  rw [LinearMap.comp_apply, perfect_pauli _ _ _ hψ, map_smul]
  by_cases hr : r.reports = (report x, report z)
  · rw [hr, frame_cancel _ _ hw]
    exact (ℂ ∙ ψ).smul_mem _ (Submodule.mem_span_singleton_self ψ)
  · simp [hr]

noncomputable def feedback (s t : Report × Report) : Ket →ₗ[ℂ] Ket :=
  if s = t then frame t else LinearMap.id

noncomputable def twice (p q : Round) (r s : RoundRecord) (d : Ket) : Ket :=
  feedback r.reports s.reports (q.run s (p.run r d))

/-- With ideal hardware and a correctable input Pauli, matching reports restore the logical
ket with the product of all eight raw record amplitudes. Every incompatible branch is zero. -/
theorem twice_ideal_pauli (r s : RoundRecord) (x z : Word) (hw : (xz x z).weight ≤ 1)
    {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    twice .ideal .ideal r s (act (xz x z) ψ) =
      (if r.reports = (report x, report z) ∧ s.reports = (report x, report z)
       then amplitude r * amplitude s else 0) • ψ := by
  simp only [twice, Round.run, perfect_pauli _ _ _ hψ, map_smul]
  by_cases hr : r.reports = (report x, report z) <;>
    by_cases hs : s.reports = (report x, report z) <;>
    simp [hr, hs, feedback, smul_smul, frame_cancel _ _ hw]

/-- The two-round frame also corrects a coherent superposition of correctable input
errors. Every surviving branch is a scalar multiple of the original logical ket. -/
theorem twice_ideal_corrects (r s : RoundRecord) {ψ d : Ket} (hψ : ψ ∈ code.codeSpace)
    (hd : d ∈ errorSpan ψ) : twice .ideal .ideal r s d ∈ ℂ ∙ ψ := by
  let L := (feedback r.reports s.reports).comp ((perfect s).comp (perfect r))
  change L d ∈ ℂ ∙ ψ
  apply map_errorSpan (L := L) _ hd
  intro x z hw
  change twice .ideal .ideal r s (act (xz x z) ψ) ∈ ℂ ∙ ψ
  rw [twice_ideal_pauli _ _ _ _ hw hψ]
  exact (ℂ ∙ ψ).smul_mem _ (Submodule.mem_span_singleton_self ψ)

/-- With a single total internal fault and clean data, the matching rule always leaves
the data in its one-error span, including raw branches with inconsistent reports. -/
theorem twice_one_fault (p q : Round) (budget : p = .ideal ∨ q = .ideal)
    {r s : RoundRecord} (hr : r.Accepted) (hs : s.Accepted) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    twice p q r s ψ ∈ errorSpan ψ := by
  rcases budget with rfl | rfl
  · rw [twice, Round.run, perfect_clean _ hψ, Round.run_smul, map_smul]
    by_cases hzero : r.reports = 0
    · apply (errorSpan ψ).smul_mem
      by_cases he : r.reports = s.reports
      · rw [feedback, ite_eq_left he, ← he, hzero, frame_zero]
        exact round_one_fault q hs hψ
      · rw [feedback, ite_eq_right he, LinearMap.id_apply]
        exact round_one_fault q hs hψ
    · simp [hzero]
  · rw [twice, Round.run]
    have hd := round_one_fault p hr hψ
    by_cases he : r.reports = s.reports
    · rw [feedback, ite_eq_left he]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (corrected_perfect s hψ hd)
      rw [← hc]
      exact (errorSpan ψ).smul_mem c (self_mem ψ)
    · rw [feedback, ite_eq_right he, LinearMap.id_apply]
      exact perfect_mem s hψ hd

end Steane713.Syndrome
