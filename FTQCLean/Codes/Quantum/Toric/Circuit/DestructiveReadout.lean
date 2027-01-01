/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Circuit.ReadoutWords
import FTQCLean.Codes.Quantum.Toric.Circuit.ReadoutDecoder

/-!
# Fault-tolerant destructive logical Z and X measurements of the torus

All physical data are measured, with one charged location per flipped
classical readout. The decoder uses checks obtained from that very word.
The fixed-record theorem retains the state of an arbitrary reference; the
logical outcome theorem applies strictly inside half the directional distance.
-/

open Finset Matrix

namespace Toric.Extraction

variable {L : ℕ}

/-- Physical branch for the *reported* data word and all noisy repeated
ancilla records. The actual onsite measurement word differs by the classical
flip mask. -/
noncomputable def reportedBra (s : Sector) (H : ReadoutHistory L) (rs : List (Anc L → F2))
    (v : Edge L → F2) : Matrix Unit (Edge L → F2) ℂ :=
  destructiveOperator s (v + flipMask H.flips) H.rounds rs

private theorem reported_action (s : Sector) (hL : 2 ≤ L) (H : ReadoutHistory L)
    (rs : List (Anc L → F2)) (v : Edge L → F2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ ψ ∈ (toricCode L hL).toStabCode.codeSpace,
      reportedBra s H rs v *ᵥ ψ = if rs = extractionRecords hL H.rounds 1 then
        c • (terminalBra s (v + H.effective s) *ᵥ ψ) else 0 := by
  obtain ⟨c,hc,h⟩ :=
    destructiveOperator_on_encoded s hL (v + flipMask H.flips) H.rounds rs 1
  refine ⟨c,hc,fun ψ hψ => ?_⟩
  simpa only [reportedBra, map_one, Matrix.one_mulVec, ReadoutHistory.effective, add_right_comm,
    add_assoc, add_comm (flipMask H.flips) _] using h ψ hψ

/-- Exact fixed-record bra factorization for data possibly entangled with an
arbitrary reference. Columns are reference slices, and a single phase
multiplies the entire surviving reference state. -/
theorem reportedBra_on_reference (s : Sector) (hL : 2 ≤ L) (H : ReadoutHistory L)
    (rs : List (Anc L → F2)) (v : Edge L → F2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ {R : Type} (Ψ : Matrix (Edge L → F2) R ℂ),
      (∀ j, Ψ.col j ∈ (toricCode L hL).toStabCode.codeSpace) →
      reportedBra s H rs v * Ψ = if rs = extractionRecords hL H.rounds 1 then
        c • (terminalBra s (v + H.effective s) * Ψ) else 0 := by
  obtain ⟨c,hc,h⟩ := reported_action s hL H rs v
  refine ⟨c,hc,?_⟩
  intro R Ψ hΨ
  ext i j
  have hj := congrFun (h (Ψ.col j) (hΨ j)) i
  have entry (M : Matrix Unit (Edge L → F2) ℂ) :
      (M *ᵥ Ψ.col j) i = (M * Ψ) i j := rfl
  by_cases eq : rs = extractionRecords hL H.rounds 1 <;> simpa [eq, entry] using hj

/-- Every nonzero physical branch yields the ideal word's logical label.
The ideal word is the reported word with the actual binary frame and data
readout flips removed. -/
theorem nonzeroBranch_correct (s : Sector) (hL : 2 ≤ L) (cut : Site L) (H : ReadoutHistory L)
    (ha : Admissible H.rounds) (short : 2 * H.weight < L) (rs : List (Anc L → F2))
    (v : Edge L → F2) {ψ : (Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace)
    (hne : (reportedBra s H rs v *ᵥ ψ) () ≠ 0) :
    rs = extractionRecords hL H.rounds 1 ∧ (terminalBra s (v + H.effective s) *ᵥ ψ) () ≠ 0 ∧
      correctedReadout s hL cut (checkRows s rs) v = s.logicalLabel cut (v + H.effective s) := by
  obtain ⟨c,_,act⟩ := reported_action s hL H rs v
  have eq := congrFun (act ψ hψ) ()
  by_cases fit : rs = extractionRecords hL H.rounds 1
  · simp only [ite_eq_left fit, Pi.smul_apply, smul_eq_mul] at eq
    have nz : (terminalBra s (v + H.effective s) *ᵥ ψ) () ≠ 0 := by
      intro h
      exact hne (by rw [eq,h,mul_zero])
    refine ⟨fit,nz,?_⟩
    rw [fit]
    exact correctedReadout_of_fit s hL cut H ha short v (idealWord_closed s hL _ hψ nz)
  · exact False.elim (hne (by simpa [fit] using eq))

/-- For a logical eigenstate, all nonzero reported branches have its two
prescribed logical measurement bits. Sector X gives logical Z readout;
sector Z gives logical X readout. -/
theorem logicalReadout_on_eigenstate (s : Sector) (hL : 2 ≤ L) (cut : Site L)
    (H : ReadoutHistory L) (ha : Admissible H.rounds) (short : 2 * H.weight < L)
    (rs : List (Anc L → F2)) (v : Edge L → F2) {ψ : (Edge L → F2) → ℂ}
    (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace) (label : F2 × F2)
    (he : HasReadoutLabel s cut label ψ) (hne : (reportedBra s H rs v *ᵥ ψ) () ≠ 0) :
    correctedReadout s hL cut (checkRows s rs) v = label := by
  obtain ⟨_,nz,correct⟩ := nonzeroBranch_correct s hL cut H ha short rs v hψ hne
  exact correct.trans (idealWord_label s cut _ label he nz)

/-- An arbitrary encoded superposition has exactly the ideal logical outcome
weights after correction. This sums the actual destructive branches at the
unique extraction record of the specified fault history. -/
theorem correctedReadout_mass (s : Sector) (hL : 2 ≤ L) (cut : Site L) (H : ReadoutHistory L)
    (ha : Admissible H.rounds) (short : 2 * H.weight < L)
    {ψ : (Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace)
    (label : F2 × F2) :
    let rs := extractionRecords hL H.rounds 1
    (∑ v with correctedReadout s hL cut (checkRows s rs) v = label,
      ‖(reportedBra s H rs v *ᵥ ψ) ()‖ ^ 2) =
      ∑ w with s.logicalLabel cut w = label, ‖(terminalBra s w *ᵥ ψ) ()‖ ^ 2 := by
  classical
  dsimp only
  let rs := extractionRecords hL H.rounds 1
  let q (w : Edge L → F2) := if s.logicalLabel cut w = label then
    ‖(terminalBra s w *ᵥ ψ) ()‖ ^ 2 else 0
  simp only [Finset.sum_filter]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (H.effective s)) q)
  apply Finset.sum_congr rfl
  intro v _
  obtain ⟨c,hc,act⟩ := reported_action s hL H rs v
  have eq := congrFun (act ψ hψ) ()
  have mag : ‖(reportedBra s H rs v *ᵥ ψ) ()‖ = ‖(terminalBra s (v + H.effective s) *ᵥ ψ) ()‖ := by
    simpa [rs, norm_mul, hc] using congrArg norm eq
  by_cases nz : (reportedBra s H rs v *ᵥ ψ) () = 0
  · have zero : (terminalBra s (v + H.effective s) *ᵥ ψ) () = 0 := by
      simpa [nz] using mag.symm
    change (if correctedReadout s hL cut (checkRows s rs) v = label then
      ‖(reportedBra s H rs v *ᵥ ψ) ()‖ ^ 2 else 0) = q (v + H.effective s)
    simp [q, nz, zero]
  · obtain ⟨_,_,correct⟩ := nonzeroBranch_correct s hL cut H ha short rs v hψ nz
    change (if correctedReadout s hL cut (checkRows s rs) v = label then
      ‖(reportedBra s H rs v *ᵥ ψ) ()‖ ^ 2 else 0) = _
    rw [correct, mag]
    rfl

end Toric.Extraction
