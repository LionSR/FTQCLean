/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.EdgeNoise
import FTQCLean.FT.FowlerCircuit.PlanarGraph
import FTQCLean.FT.FowlerCircuit.PlanarRates

/-!
# The threshold of the surface code from its syndrome extraction circuit

This file proves the threshold theorem of Fowler (`1206.0800`) for the circuit that measures the
checks of the planar surface code, with no assumption on the error rates of the matching graph. The
circuit (`PlanarSchedule.lean`) consists of `T` rounds in which all checks are measured in parallel
with one ancilla each, followed by a measurement of all data qubits. Every operation fails with
probability `p` and then suffers a Pauli error (`PlanarFaults.lean`). The detection events of the
`Z`-checks are corrected by minimum-weight matching. The logical readout fails if the parity of the
measured left column and the correction disagree, which means that a chain of `X` errors has crossed
the code undetected.

For a code with `m + 1` rows and `C` columns of `Z`-checks and with `c` the constant
`Cycle.lineRate`, the failure probability is at most

`(3 (m + 1) (T + 1) / 11) (22 √(c p)) ^ (C + 1) / (1 - 22 √(c p))` for `p < 1 / (484 c)`.

With `m + 1 = C = T + 1 = n` this is the bound of the source with the line probability `ε = c p`.
The threshold is `5 / 6776 ≈ 7.379 · 10⁻⁴` for the circuit of `1009.3686`, whose largest line
probability `14 p / 5` the source uses, and `5 / 11616 ≈ 4.304 · 10⁻⁴` for the circuit drawn in the
source, which has additional preparation and Hadamard steps.

**Scope restriction:** only the detection of `X` errors by the `Z`-checks and the logical `Z`
readout are treated; `Z` errors on the matching graph of the `X`-checks are not.

## Main definitions

* `PlanarCode.recordFlips O cyc Φ`: the measurement outcomes that a set `Φ` of errors flips.
* `PlanarCode.Fails O cyc dec Φ`: the logical readout is wrong after the correction.

## Main results

* `PlanarCode.det_mulVec_recordFlips`, `PlanarCode.obs_mulVec_recordFlips`: detection events and
  logical readout in terms of the lines that carry an odd number of errors.
* `PlanarCode.prob_fails_le`: **the bound on the failure probability**.
* `PlanarCode.prob_fails_nondemolition_le`, `PlanarCode.prob_fails_standard_le`: the two circuits.
* `PlanarCode.tendsto_prob_fails`: **below the threshold the failure probability tends to zero**
  with the size of the code.
-/

open Matrix FlatCircuit Finset

/-! ### Lines with an odd number of errors -/

namespace Fowler

variable {Fault Line : Type*} [Fintype Line] [DecidableEq Line]

/-- The lines that carry an odd number of the errors of `Φ`. -/
def oddLines (f : Fault → Option Line) (Φ : Finset Fault) : Finset Line :=
  univ.filter fun e => ((Φ.filter fun μ => f μ = some e).card : F2) = 1

/-- A line with an odd number of errors carries an error. -/
theorem oddLines_subset_hitLines (f : Fault → Option Line) (Φ : Finset Fault) :
    oddLines f Φ ⊆ hitLines f Φ := by
  intro e he
  have h1 := (mem_filter.1 he).2
  rw [mem_hitLines]
  by_contra h
  have h2 : (Φ.filter fun μ => f μ = some e) = ∅ :=
    filter_eq_empty_iff.2 fun μ hμ h3 => h ⟨μ, hμ, h3⟩
  rw [h2] at h1
  simp at h1

/-- Modulo two, errors on the same line cancel in pairs. -/
theorem sum_elim_eq_sum_oddLines (f : Fault → Option Line) (Φ : Finset Fault) (F : Line → F2) :
    ∑ μ ∈ Φ, (f μ).elim 0 F = ∑ e ∈ oddLines f Φ, F e := by
  have h1 : ∀ μ, (f μ).elim 0 F = ∑ e, if f μ = some e then F e else 0 := by
    intro μ
    cases f μ with
    | none => simp
    | some l => simp [Option.some.injEq]
  have h2 : ∀ x : F2, x = 0 ∨ x = 1 := by decide
  simp only [h1]
  rw [sum_comm, oddLines, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rcases h2 ((Φ.filter fun μ => f μ = some e).card : F2) with h | h <;> simp [h]

/-- A parity of the measurement outcomes that a set of errors flips is the sum of the parities that
the single errors flip. -/
theorem mulVec_recordShift_apply {ι D : Type*} [Fintype ι] [DecidableEq ι] {c : FlatCircuit ι}
    (Λ : FaultModel c) (A : Matrix D (Fin c.numMeas) F2) (Φ : Finset Λ.Mech) (d : D) :
    (A *ᵥ c.recordShift (Λ.combinedPauli Φ) (Λ.combinedRo Φ)) d =
      ∑ μ ∈ Φ, (A *ᵥ Λ.flipVec μ) d := by
  rw [FaultModel.recordShift_combined_eq_rShift, FaultModel.rShift, mulVec_sum, Finset.sum_apply]

end Fowler

namespace PlanarCode

variable {m C T : ℕ}
variable (O : ParallelSched.Serialization (Data m C) (XCheck m C) (ZCheck m C) T) (cyc : Cycle)

/-! ### Failure of the decoder -/

/-- The flips of the measurement record of the circuit when the errors `Φ` happen: the errors are
propagated through the circuit step by step. -/
noncomputable def recordFlips (Φ : Finset (Fault cyc m C T)) : Fin (circuit O).numMeas → F2 :=
  (circuit O).recordShift ((faultModel O cyc).combinedPauli Φ) ((faultModel O cyc).combinedRo Φ)

/-- The detection events are the ends of the lines with an odd number of errors. -/
theorem det_mulVec_recordFlips (Φ : Finset (Fault cyc m C T)) :
    (detectors O).det *ᵥ recordFlips O cyc Φ =
      Fowler.lineSyndrome ends vtx (Fowler.oddLines Fault.line Φ) := by
  funext d
  have h : ((detectors O).det *ᵥ recordFlips O cyc Φ) d =
      ∑ μ ∈ Φ, ((detectors O).det *ᵥ (faultModel O cyc).flipVec μ) d :=
    Fowler.mulVec_recordShift_apply (faultModel O cyc) _ Φ d
  refine h.trans ((sum_congr rfl fun μ _ => ?_).trans (Fowler.sum_elim_eq_sum_oddLines _ _ _))
  exact (dem_H_apply (circuit O) (detectors O) (faultModel O cyc) d μ).symm.trans
    (dem_H_eq O cyc d μ)

/-- The logical readout is flipped by the parity of the line ends on the left boundary. -/
theorem obs_mulVec_recordFlips (Φ : Finset (Fault cyc m C T)) (u : Unit) :
    ((detectors O).obs *ᵥ recordFlips O cyc Φ) u =
      Fowler.leftParity ends IsLeft (Fowler.oddLines Fault.line Φ) := by
  have h : ((detectors O).obs *ᵥ recordFlips O cyc Φ) u =
      ∑ μ ∈ Φ, ((detectors O).obs *ᵥ (faultModel O cyc).flipVec μ) u :=
    Fowler.mulVec_recordShift_apply (faultModel O cyc) _ Φ u
  refine h.trans ((sum_congr rfl fun μ _ => ?_).trans (Fowler.sum_elim_eq_sum_oddLines _ _ _))
  exact (dem_L_apply (circuit O) (detectors O) (faultModel O cyc) u μ).symm.trans
    (dem_L_eq O cyc u μ)

/-- **Failure of the logical readout**: the decoder `dec` finds a set of lines from the detection
events, and the parity of its ends on the left boundary differs from the flip of the logical
readout. -/
def Fails (dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T))
    (Φ : Finset (Fault cyc m C T)) : Prop :=
  Fowler.leftParity ends IsLeft (dec ((detectors O).det *ᵥ recordFlips O cyc Φ)) ≠
    ((detectors O).obs *ᵥ recordFlips O cyc Φ) ()

/-- Every vertex is on the left boundary, on the right boundary, or a detection event. -/
theorem left_or_right_or_vtx (v : Vertex m C T) :
    IsLeft v ∨ IsRight v ∨ ∃ d, vtx d = v := by
  obtain ⟨i, c, t⟩ := v
  refine Fin.cases (Or.inl rfl) (fun c => ?_) c
  refine Fin.lastCases (Or.inr (Or.inl rfl)) (fun c => ?_) c
  exact Or.inr (Or.inr ⟨(t, (i, c)), rfl⟩)

theorem not_isLeft_vtx (d : Fin (T + 1) × ZCheck m C) : ¬ IsLeft (vtx d) := by
  simp [IsLeft, vtx, Fin.ext_iff]

theorem not_isRight_vtx (d : Fin (T + 1) × ZCheck m C) : ¬ IsRight (vtx d) := by
  have h := d.2.2.isLt
  simp only [IsRight, vtx, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  omega

/-- **A failure requires a crossing with errors on at least half of its lines** (Fowler
`1206.0800`, p. 3). -/
theorem exists_crossing_of_fails {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsMinWeightMatching ends vtx dec) {Φ : Finset (Fault cyc m C T)}
    (h : Fails O cyc dec Φ) :
    ∃ P ∈ crossings m C T, P.card ≤ 2 * (P ∩ Fowler.hitLines Fault.line Φ).card := by
  classical
  rw [Fails, det_mulVec_recordFlips, obs_mulVec_recordFlips] at h
  obtain ⟨k, v, e, hc, hk⟩ := hdec.exists_halfFaulty_crossing left_or_right_or_vtx not_isLeft_vtx
    not_isRight_vtx _ h
  refine ⟨univ.image e, mem_filter.2 ⟨mem_univ _, k, v, e, hc, ?_⟩, ?_⟩
  · convert rfl
  · have h1 : (univ.image e).card = k := by
      convert card_image_of_isCrossing hc
    rw [h1]
    refine hk.trans (Nat.mul_le_mul_left 2 (card_le_card ?_))
    exact inter_subset_inter_left (Fowler.oddLines_subset_hitLines _ _)

/-! ### The threshold -/

open Classical in
/-- **The threshold theorem for the syndrome extraction circuit of the planar surface code**
(Fowler `1206.0800`, p. 4). Every operation of the circuit fails with probability `p`, where
`p < 1 / (484 c)` and `c` is the constant `Cycle.lineRate` of the measurement cycle. Then a
minimum-weight matching decoder fails with probability at most
`(3 (m + 1) (T + 1) / 11) (22 √(c p)) ^ (C + 1) / (1 - 22 √(c p))`. -/
theorem prob_fails_le (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / (484 * cyc.lineRate))
    {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsMinWeightMatching ends vtx dec) :
    ∑ Φ with Fails O cyc dec Φ, noise cyc p Φ ≤
      3 * ((m + 1) * (T + 1)) / 11 * (22 * √(cyc.lineRate * p)) ^ (C + 1) /
        (1 - 22 * √(cyc.lineRate * p)) := by
  have hc := cyc.lineRate_pos
  have hc1 : 14 / 5 ≤ cyc.lineRate := by
    unfold Cycle.lineRate
    have : (0 : ℝ) ≤ (2 * cyc.prep + 4 * cyc.single) / 3 := by positivity
    linarith
  have hε : cyc.lineRate * p < 1 / 484 := by
    rw [lt_div_iff₀ (by positivity)] at hp ⊢
    linarith
  have hε0 : 0 ≤ cyc.lineRate * p := by positivity
  have hp1 : p ≤ 1 := by nlinarith
  have hw : IsLocalStochastic
      (Fowler.lineWeight Fault.line (noise (m := m) (C := C) (T := T) cyc p))
      (fun _ => cyc.lineRate * p) :=
    (Fowler.isLocalStochastic_lineWeight (isLocalStochastic_noise cyc hp0 hp1) Fault.line).mono
      fun e => sum_rate_line_le hm hp0 e
  have hr := (Fowler.twentyTwo_mul_sqrt_lt_one_iff hε0).2 hε
  have hbound := Fowler.prob_logicalFail_le_general (B := 3 * ((m + 1) * (T + 1))) (d := C + 1)
    (Δ := 12) hw (crossings m C T) (Nat.succ_pos C) (by norm_num) (by positivity) hε0
    (by norm_num; exact hr)
    (fun k hk => by
      have h := card_crossings_le (m := m) (C := C) (T := T) (k := k) (by omega)
      have h' : (((crossings m C T).filter fun P => P.card = k).card : ℝ) ≤
          ((3 * ((m + 1) * (T + 1)) * 11 ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast h
      refine h'.trans_eq ?_
      push_cast
      norm_num)
    (fun P hP => le_card_of_mem_crossings hP)
  rw [Fowler.sum_filter_lineWeight] at hbound
  calc ∑ Φ with Fails O cyc dec Φ, noise cyc p Φ
      ≤ ∑ Φ with ∃ P ∈ crossings m C T,
          P.card ≤ 2 * (P ∩ Fowler.hitLines Fault.line Φ).card, noise cyc p Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ =>
          (isLocalStochastic_noise cyc hp0 hp1).nonneg Φ
        exact mem_filter.2 ⟨mem_univ _,
          exists_crossing_of_fails O cyc hdec (mem_filter.1 hΦ).2⟩
    _ ≤ _ := hbound
    _ = _ := by norm_num

open Classical in
/-- **The threshold `5 / 6776 ≈ 7.379 · 10⁻⁴` for the circuit of `1009.3686`**, whose rounds consist
of four `CNOT` layers and one measurement step: the value of Fowler (`1206.0800`, p. 4), which the
source rounds to `7.4 · 10⁻⁴`. -/
theorem prob_fails_nondemolition_le (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 5 / 6776)
    {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsMinWeightMatching ends vtx dec) :
    ∑ Φ with Fails O .nondemolition dec Φ, noise .nondemolition p Φ ≤
      3 * ((m + 1) * (T + 1)) / 11 * (22 * √(14 / 5 * p)) ^ (C + 1) / (1 - 22 * √(14 / 5 * p)) := by
  have h := prob_fails_le O .nondemolition hm hp0
    (by rw [Cycle.lineRate_nondemolition]; norm_num; exact hp) hdec
  rwa [Cycle.lineRate_nondemolition] at h

open Classical in
/-- **The threshold `5 / 11616 ≈ 4.304 · 10⁻⁴` for the circuit drawn in Fowler `1206.0800`,
Fig. 2**, whose rounds have in addition a preparation step and two steps with Hadamard gates. -/
theorem prob_fails_standard_le (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 5 / 11616)
    {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsMinWeightMatching ends vtx dec) :
    ∑ Φ with Fails O .standard dec Φ, noise .standard p Φ ≤
      3 * ((m + 1) * (T + 1)) / 11 * (22 * √(24 / 5 * p)) ^ (C + 1) / (1 - 22 * √(24 / 5 * p)) := by
  have h := prob_fails_le O .standard hm hp0
    (by rw [Cycle.lineRate_standard]; norm_num; exact hp) hdec
  rwa [Cycle.lineRate_standard] at h

omit O in
open Classical in
/-- **Below the threshold the failure probability tends to zero with the size of the code.** The
matching graphs are the cubes with `n + 2` detection events in every direction: codes with `n + 2`
rows and columns of `Z`-checks and `n + 1` rounds of measurement. -/
theorem tendsto_prob_fails {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / (484 * cyc.lineRate))
    (O : ∀ n, ParallelSched.Serialization (Data (n + 1) (n + 2)) (XCheck (n + 1) (n + 2))
      (ZCheck (n + 1) (n + 2)) (n + 1))
    (dec : ∀ n, (Fin (n + 1 + 1) × ZCheck (n + 1) (n + 2) → F2) →
      Finset (Line (n + 1) (n + 2) (n + 1)))
    (hdec : ∀ n, Fowler.IsMinWeightMatching ends vtx (dec n)) :
    Filter.Tendsto (fun n => ∑ Φ with Fails (O n) cyc (dec n) Φ, noise cyc p Φ)
      Filter.atTop (nhds 0) := by
  have hε : cyc.lineRate * p < 1 / 484 := by
    have hc := cyc.lineRate_pos
    rw [lt_div_iff₀ (by positivity)] at hp ⊢
    linarith
  have hε0 : 0 ≤ cyc.lineRate * p := mul_nonneg cyc.lineRate_pos.le hp0
  have hlim := (Fowler.tendsto_zero_surface hε0 hε).comp (Filter.tendsto_add_atTop_nat 2)
  have hp1 : p ≤ 1 := by
    have hc1 : 14 / 5 ≤ cyc.lineRate := by
      unfold Cycle.lineRate
      have : (0 : ℝ) ≤ (2 * cyc.prep + 4 * cyc.single) / 3 := by positivity
      linarith
    nlinarith
  refine squeeze_zero (fun n => sum_nonneg fun Φ _ =>
    (isLocalStochastic_noise cyc hp0 hp1).nonneg Φ) (fun n => ?_) hlim
  refine (prob_fails_le (O n) cyc (Nat.succ_pos n) hp0 hp (hdec n)).trans_eq ?_
  simp only [Function.comp_apply]
  push_cast
  ring

end PlanarCode
