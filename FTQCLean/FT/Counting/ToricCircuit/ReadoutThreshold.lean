/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricCircuit.ReadoutWitness
import FTQCLean.Codes.Quantum.Toric.Circuit.ReadoutBorn
import FTQCLean.FT.Counting.Peierls

/-!
# A local-stochastic threshold for destructive logical Z and X readout

The joint classical law is on extraction Pauli labels and final data-read
flips. For a fixed encoded input the corrected label and the ideal label
are coupled through the actual Born branches. A connected physical witness
bounds their mismatch probability. The reference system may be entangled
with the encoded data.
-/

namespace Toric.Extraction.Destructive

open Finset Filter DetectorGraph

variable {L T : ℕ} {R : Type} [Fintype R]

/-- Sector correction computed solely from the reported data and ancilla
bits. Sector X measures logical Z and sector Z measures logical X. -/
noncomputable def corrected (s : Sector) (hL : 2 ≤ L) (cut : Site L) (rs : Raw L T)
    (v : Edge L → F2) : F2 × F2 :=
  let B := estimate s hL (observed s T (List.ofFn rs) v)
  s.logicalLabel cut (v + (physical B).effective s)

private theorem duration (A : History L T) : (physical A).rounds.length = T := by
  simp [physical,assignedRounds]

/-- The actual corrected label differs from its coupled ideal outcome
exactly when the chosen history has the wrong winding on this sector. -/
theorem corrected_eq_iff (s : Sector) (hL : 2 ≤ L) (cut : Site L) (A : History L T)
    (w : Edge L → F2) (hw : s.checkBoundary w = 0) :
    let B := estimate s hL (record s hL A)
    corrected s hL cut (raw hL (physical A) (duration A)) (w + (physical A).effective s) =
      s.logicalLabel cut w ↔
      s.logicalLabel cut ((physical A).effective s) =
        s.logicalLabel cut ((physical B).effective s) := by
  dsimp only [corrected]
  have word : s.checkBoundary (w + (physical A).effective s) =
      s.checkBoundary ((physical A).effective s) := by rw [map_add,hw,zero_add]
  rw [raw_list,observed_eq s hL A _ word]
  simp only [map_add,add_assoc,add_eq_left]
  constructor
  · intro h
    exact add_right_cancel (h.trans (show (s.logicalLabel cut _) + (s.logicalLabel cut _) = 0 from
      Prod.ext (F2.add_self _) (F2.add_self _)).symm)
  · intro h
    rw [h]
    exact Prod.ext (F2.add_self _) (F2.add_self _)

/-- On each nonzero actual branch the inferred terminal parity is the effective
error boundary, and the two corrected bits match the coupled ideal label
exactly when the decoder gets the winding shift right. -/
theorem nonzero_branch (s : Sector) (hL : 2 ≤ L) (cut : Site L) (A : History L T)
    (Ψ : Matrix (Edge L → F2) R ℂ) (enc : ∀ j, Ψ.col j ∈ (toricCode L hL).toStabCode.codeSpace)
    (rs : Raw L T) (v : Edge L → F2) (nonzero : mass (reportedBra s (physical A) (List.ofFn rs) v)
      Ψ ≠ 0) :
    s.checkBoundary v = s.checkBoundary ((physical A).effective s) ∧
      (corrected s hL cut rs v = s.logicalLabel cut (v + (physical A).effective s) ↔
        s.logicalLabel cut ((physical A).effective s) =
          s.logicalLabel cut ((physical (estimate s hL (record s hL A))).effective s)) := by
  rw [reported_mass s hL _ (duration A) Ψ enc] at nonzero
  split at nonzero
  · rename_i fit
    subst rs
    have closed := ideal_closed_of_mass_ne s hL Ψ enc _ nonzero
    have hv : s.checkBoundary v = s.checkBoundary ((physical A).effective s) := by
      funext u
      exact CharTwo.add_eq_zero.mp (congrFun ((map_add _ _ _).symm.trans closed) u)
    refine ⟨hv,?_⟩
    simpa only [add_assoc,F2.vec_add_self,add_zero] using corrected_eq_iff s hL cut A _ closed
  · exact False.elim (nonzero rfl)

/-- Fully summed Born mass for disagreement. Both inferred logical bits
are compared together; all ancilla transcripts and all data words appear. -/
noncomputable def mismatch (s : Sector) (hL : 2 ≤ L) (cut : Site L) (A : History L T)
    (Ψ : Matrix (Edge L → F2) R ℂ) : ℝ :=
  ∑ rs : Raw L T, ∑ v, (if corrected s hL cut rs v ≠
    s.logicalLabel cut (v + (physical A).effective s) then (1 : ℝ) else 0) *
      mass (reportedBra s (physical A) (List.ofFn rs) v) Ψ

/-- Exact conditional mass for a fixed classical fault history. The Born
experiment itself has no success or postselection condition. -/
theorem mismatch_eq (s : Sector) (hL : 2 ≤ L) (cut : Site L) (A : History L T)
    (Ψ : Matrix (Edge L → F2) R ℂ) (enc : ∀ j, Ψ.col j ∈ (toricCode L hL).toStabCode.codeSpace) :
    let B := estimate s hL (record s hL A)
    mismatch s hL cut A Ψ = if s.logicalLabel cut ((physical A).effective s) =
      s.logicalLabel cut ((physical B).effective s) then 0 else inputMass Ψ := by
  classical
  dsimp only
  let H := physical A
  let B := estimate s hL (record s hL A)
  let ok := s.logicalLabel cut (H.effective s) = s.logicalLabel cut ((physical B).effective s)
  let f (rs : Raw L T) (v : Edge L → F2) : ℝ :=
    if corrected s hL cut rs v ≠ s.logicalLabel cut (v + H.effective s) then 1 else 0
  change (∑ rs, ∑ v, f rs v * mass (reportedBra s H (List.ofFn rs) v) Ψ) =
    if ok then 0 else inputMass Ψ
  rw [sum_reported s hL H (duration A) Ψ enc f]
  have term (w : Edge L → F2) :
      f (raw hL H (duration A)) (w + H.effective s) * mass (terminalBra s w) Ψ =
        if ok then 0 else mass (terminalBra s w) Ψ := by
    by_cases hz : mass (terminalBra s w) Ψ = 0
    · simp [hz]
    · have iff := corrected_eq_iff s hL cut A w (ideal_closed_of_mass_ne s hL Ψ enc w hz)
      change corrected s hL cut (raw hL H (duration A)) (w + H.effective s) =
        s.logicalLabel cut w ↔ ok at iff
      simp only [f,add_assoc,F2.vec_add_self,add_zero]
      by_cases good : ok
      · rw [ite_eq_right (fun ne => ne (iff.mpr good)),ite_eq_left good,zero_mul]
      · rw [ite_eq_left (mt iff.mp good),ite_eq_right good,one_mul]
  calc
    _ = ∑ w, if ok then 0 else mass (terminalBra s w) Ψ := sum_congr rfl fun w _ => term w
    _ = _ := by by_cases ho : ok <;> simp [ho,total_ideal]

/-- Support law on distinct physical sites, including destructive readout. -/
noncomputable def law {Ω : Type*} [Fintype Ω] (A : Ω → History L T) (μ : Ω → ℝ)
    (S : Finset (Location L T)) := ∑ ω with support (A ω) = S, μ ω

noncomputable def failureMass (s : Sector) (hL : 2 ≤ L) (cut : Site L) {Ω : Type*} [Fintype Ω]
    (A : Ω → History L T) (μ : Ω → ℝ) (Ψ : Matrix (Edge L → F2) R ℂ) :=
  ∑ ω, μ ω * mismatch s hL cut (A ω) Ψ

/-- Finite-size bound on the coupled logical-label error for any fixed
normalized encoded input and reference. The finite classical law may
correlate the Pauli labels and all extraction/readout supports. -/
theorem failureMass_le (s : Sector) (hL : 2 ≤ L) (cut : Site L) {Ω : Type*} [Fintype Ω]
    (A : Ω → History L T) (μ : Ω → ℝ) (pos : ∀ ω, 0 ≤ μ ω)
    (Ψ : Matrix (Edge L → F2) R ℂ) (enc : ∀ j, Ψ.col j ∈ (toricCode L hL).toStabCode.codeSpace)
    (unit : inputMass Ψ = 1) {p : ℝ} (noise : IsLocalStochastic (law A μ) (fun _ => p))
    (small : 2 * Real.exp 1 * 192 * Real.sqrt p < 1) :
    failureMass s hL cut A μ Ψ ≤ (Fintype.card (Location L T) : ℝ) / (Real.exp 1 * 192) *
      (2 * Real.exp 1 * 192 * Real.sqrt p) ^ L / (1 - 2 * Real.exp 1 * 192 * Real.sqrt p) := by
  classical
  let event (S : Finset (Location L T)) := ∃ C : Finset (Location L T),
    L ≤ C.card ∧ (overlap s hL T).IsConnectedFinset C ∧ C.card ≤ 2 * (C ∩ S).card
  calc
    _ ≤ ∑ ω with event (support (A ω)), μ ω := by
      rw [sum_filter]
      apply sum_le_sum
      intro ω _
      rw [mismatch_eq s hL cut _ Ψ enc,unit]
      split
      · simp only [mul_zero]
        split <;> first | exact pos ω | exact le_rfl
      · rename_i bad
        obtain ⟨fit,minimum⟩ := estimate_spec s hL (A ω)
        have yes : event (support (A ω)) := connected_witness s hL cut _ _ fit.symm
          (fun F hf => minimum F (hf.trans fit)) bad
        simp [yes]
    _ = ∑ S with event S, law A μ S := by
      unfold law
      rw [Finset.sum_fiberwise_eq_sum_filter]
      simp
    _ ≤ _ := (overlap s hL T).prob_exists_halfFaulty_connected_le (Δ := 192)
      (degree_le s hL) (by decide) (by omega) noise small

/-- Probability assigned to an event in the two reported logical bits,
using all physical Born branches and the classical history weights. -/
noncomputable def outcomeMass (s : Sector) (hL : 2 ≤ L) (cut : Site L) {Ω : Type*} [Fintype Ω]
    (A : Ω → History L T) (μ : Ω → ℝ) (Ψ : Matrix (Edge L → F2) R ℂ) (E : Finset (F2 × F2)) :=
  ∑ ω, μ ω * ∑ rs : Raw L T, ∑ v with corrected s hL cut rs v ∈ E,
    mass (reportedBra s (physical (A ω)) (List.ofFn rs) v) Ψ

private theorem sum_gap {ι : Type*} [Fintype ι] (f g b : ι → ℝ) (bound : ∀ i, |f i - g i| ≤ b i) :
    |(∑ i, f i) - ∑ i, g i| ≤ ∑ i, b i := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => bound i)

/-- Uniform over events in the two-bit logical result. In particular this
bounds total variation from the ideal measurement by the coupled failure mass. -/
theorem outcome_gap_le (s : Sector) (hL : 2 ≤ L) (cut : Site L) {Ω : Type*} [Fintype Ω]
    (A : Ω → History L T) (μ : Ω → ℝ) (pos : ∀ ω, 0 ≤ μ ω) (total : ∑ ω, μ ω = 1)
    (Ψ : Matrix (Edge L → F2) R ℂ) (enc : ∀ j, Ψ.col j ∈ (toricCode L hL).toStabCode.codeSpace)
    (E : Finset (F2 × F2)) :
    |outcomeMass s hL cut A μ Ψ E - ∑ w with s.logicalLabel cut w ∈ E, mass (terminalBra s w) Ψ| ≤
      failureMass s hL cut A μ Ψ := by
  classical
  let ideal := ∑ w with s.logicalLabel cut w ∈ E, mass (terminalBra s w) Ψ
  have denom : ∑ ω, μ ω * ideal = ideal := by rw [← sum_mul,total,one_mul]
  change |(∑ ω, μ ω * _) - ideal| ≤ _
  rw [← denom]
  apply sum_gap
  intro ω
  rw [← mul_sub,abs_mul,abs_of_nonneg (pos ω)]
  apply mul_le_mul_of_nonneg_left _ (pos ω)
  let H := physical (A ω)
  let paired (rs : Raw L T) (v : Edge L → F2) : ℝ :=
    if s.logicalLabel cut (v + H.effective s) ∈ E then 1 else 0
  have marginal := sum_reported s hL H (duration _) Ψ enc paired
  have marg : (∑ rs, ∑ v, paired rs v * mass (reportedBra s H (List.ofFn rs) v) Ψ) = ideal := by
    simpa only [paired,add_assoc,F2.vec_add_self,add_zero,ite_mul,one_mul,zero_mul,
      ideal,sum_filter] using marginal
  rw [← marg]
  apply sum_gap
  intro rs
  rw [sum_filter]
  apply sum_gap
  intro v
  let M := mass (reportedBra s H (List.ofFn rs) v) Ψ
  have hn : 0 ≤ M := sum_nonneg fun _ _ => sq_nonneg _
  change |(if corrected s hL cut rs v ∈ E then M else 0) - paired rs v * M| ≤
    (if corrected s hL cut rs v ≠ s.logicalLabel cut (v + H.effective s) then 1 else 0) * M
  by_cases eq : corrected s hL cut rs v = s.logicalLabel cut (v + H.effective s)
  · rw [eq]
    simp [paired,ite_mul]
  · simp only [paired,ite_eq_left eq,one_mul]
    split_ifs <;> simp [abs_of_nonneg hn,hn]

/-- The explicit finite-size threshold bound applies to every event in the
corrected logical output distribution. Normalization of the fault-history
weights follows from normalization of their local-stochastic support law. -/
theorem outcome_threshold (s : Sector) (hL : 2 ≤ L) (cut : Site L) {Ω : Type*} [Fintype Ω]
    (A : Ω → History L T) (μ : Ω → ℝ) (pos : ∀ ω, 0 ≤ μ ω)
    (Ψ : Matrix (Edge L → F2) R ℂ) (enc : ∀ j, Ψ.col j ∈ (toricCode L hL).toStabCode.codeSpace)
    (unit : inputMass Ψ = 1) {p : ℝ} (noise : IsLocalStochastic (law A μ) (fun _ => p))
    (small : 2 * Real.exp 1 * 192 * Real.sqrt p < 1) (E : Finset (F2 × F2)) :
    |outcomeMass s hL cut A μ Ψ E - ∑ w with s.logicalLabel cut w ∈ E, mass (terminalBra s w) Ψ| ≤
      (Fintype.card (Location L T) : ℝ) / (Real.exp 1 * 192) *
        (2 * Real.exp 1 * 192 * Real.sqrt p) ^ L / (1 - 2 * Real.exp 1 * 192 * Real.sqrt p) := by
  have total := noise.sum_eq_one
  unfold law at total
  rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)] at total
  exact (outcome_gap_le s hL cut A μ pos total Ψ enc E).trans
    (failureMass_le s hL cut A μ pos Ψ enc unit noise small)

/-- With polynomially many extraction rounds the physical destructive
logical distribution admits a coupling to the ideal with vanishing error. -/
theorem failureMass_tendsto_zero (s : Sector) {T : ℕ → ℕ} {Ω R : ℕ → Type}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (R n)] (cut : ∀ n, Site (n + 2))
    (A : ∀ n, Ω n → History (n + 2) (T n)) (μ : ∀ n, Ω n → ℝ) (pos : ∀ n ω, 0 ≤ μ n ω)
    (Ψ : ∀ n, Matrix (Edge (n + 2) → F2) (R n) ℂ)
    (enc : ∀ n j, (Ψ n).col j ∈ (toricCode (n + 2) (by omega)).toStabCode.codeSpace)
    (unit : ∀ n, inputMass (Ψ n) = 1) {p : ℝ} (hp : 0 ≤ p)
    (noise : ∀ n, IsLocalStochastic (law (A n) (μ n)) (fun _ => p))
    (small : p < ((2 * Real.exp 1 * 192) ^ 2)⁻¹) {c : ℝ} {d : ℕ}
    (time : ∀ n, (T n : ℝ) ≤ c * ((n + 2 : ℕ) : ℝ) ^ d) :
    Tendsto (fun n => failureMass s (by omega) (cut n) (A n) (μ n) (Ψ n)) atTop (nhds 0) := by
  classical
  let r := 2 * Real.exp 1 * 192 * Real.sqrt p
  have hr : r < 1 := two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq (Δ := 192) (by decide) hp small
  have nonneg (n) : 0 ≤ failureMass s (by omega) (cut n) (A n) (μ n) (Ψ n) := by
    apply sum_nonneg
    intro ω _
    apply mul_nonneg (pos n ω)
    rw [mismatch_eq s _ _ _ _ (enc n),unit n]
    split <;> norm_num
  apply squeeze_zero nonneg (fun n => failureMass_le s (by omega) _ _ _ (pos n) _
    (enc n) (unit n) (noise n) hr)
  apply AFT.tendsto_zero_of_poly_in_dist (Δ := 192) (A := 18*c + 2) (a := d+2)
      (by decide) (by positivity) hr (fun _ => by positivity)
  · intro n
    have he : Fintype.card (Edge (n + 2)) = 2 * (n + 2)^2 := by simp [Edge,Site,pow_two]; ring
    rw [Fintype.card_sum,he,Nat.cast_add]
    have old := card_chargedLocation_le (L := n + 2) (T := T n)
    have dist : 1 ≤ ((n + 2 : ℕ) : ℝ)^d := one_le_pow₀ (by norm_cast; omega)
    push_cast
    calc
      _ ≤ 18 * (T n : ℝ) * (n + 2 : ℝ)^2 + 2*(n + 2 : ℝ)^2 := by
        gcongr
        exact_mod_cast old
      _ ≤ _ := by
        have h := time n
        push_cast at h dist
        rw [pow_add]
        nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (n + 2 : ℝ)),
          mul_le_mul_of_nonneg_right dist (sq_nonneg (n + 2 : ℝ))]
  · exact tendsto_add_atTop_nat 2

end Toric.Extraction.Destructive
