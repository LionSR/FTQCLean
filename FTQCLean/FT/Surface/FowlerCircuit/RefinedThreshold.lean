/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.LineKinds
import FTQCLean.FT.Surface.FowlerCircuit.OutputLaw

/-!
# A larger threshold for Fowler's circuit

The threshold theorem of `Threshold.lean` uses one bound for the rates of all lines in the time
direction. Away from the closed sides `Y = 0` and `Y = m` no ancilla of a check waits, and the rate
of these lines is smaller: `46 p + 20 h` in place of `52 p + 20 h`, in units of `1/15`
(`rate_time_le_of_side`). At the closed sides one line at every vertex is missing. With both facts
the threshold is

* `1/960 > 1.04 · 10⁻³` for the printed circuit of `1206.0800v2`, Fig. 2, with eight steps in a
  round (`eightStep_logicalFail_le_of_side`);
* `1/740 > 1.35 · 10⁻³` for the circuit with six steps in a round
  (`sixStep_logicalFail_le_of_side`).

As in `Threshold.lean`, the decoder minimizes the total cost `-log r`, where `r` is the bound for
the rate of a line. Nothing is assumed about the lines.

## Main definitions

* `sideRates b p h`: the bounds for the rates of the lines by their kinds.

## Main statements

* `isPatchGraph_matchingGraph`: the lines of the circuit have the kinds of `LineKinds.lean`.
* `eightStep_logicalFail_le_of_side`, `eightStep_tvDist_memoryLaw_le_of_side`: the threshold theorem
  for the printed circuit, on the detector error model and for the quantum circuit.
-/

open Finset Matrix ComposableFT

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-- The lines of the circuit lie in the patch and have the kinds of `LineKinds.lean`. -/
theorem isPatchGraph_matchingGraph : IsPatchGraph b m T (matchingGraph b m T) where
  A_eq := rfl
  B_eq := rfl
  dir _ _ _ h := directions_subset_lineDirections (sub_mem_directions h)
  box _ _ h _ hx := ⟨(mem_box_of_lab h hx).1, (mem_box_of_lab h hx).2.2⟩

/-- The rate of a line in the time direction. It is larger at the closed sides, where the ancilla of
the check waits in one of the `CNOT` steps. -/
theorem rate_time_le_of_side {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hm : 1 ≤ m) (t X Y : ℤ) :
    rate b m T p h s((t, X, Y), (t + 1, X, Y)) ≤
      ((if Y = 0 ∨ Y = m then 52 else 46) * p + 20 * h) / 15 := by
  refine (rate_le_of_table hp hh t (timeTable b m p h Y) 8 ?_ ?_ ?_).trans ?_
  · intro k hk
    interval_cases k <;> simp only [timeTable] <;> (try split_ifs) <;> positivity
  · rintro ⟨n, q⟩ ⟨n', q'⟩ hw hw' hφ
    have hl := lag_mem b
    cases q with
    | za r i Y₁ =>
      cases q' with
      | za r' i' Y₂ =>
        simp only [link_za_eq_some] at hw hw'
        obtain ⟨hn, hw⟩ := hw
        obtain ⟨hn', hw'⟩ := hw'
        simp only [Sym2.eq_iff, Prod.mk.injEq] at hw hw'
        simp only [wireName, Prod.mk.injEq, Qubit.za.injEq, Fin.ext_iff] at hφ ⊢
        omega
      | h => cases b <;> simp only [link_h_eq_some, Sym2.eq_iff, Prod.mk.injEq] at hw' <;> omega
      | v => cases b <;> simp only [link_v_eq_some, Sym2.eq_iff, Prod.mk.injEq] at hw' <;> omega
      | xa =>
        cases b <;> simp only [link_xa_Z_eq_some, link_xa_X_eq_some, Sym2.eq_iff,
          Prod.mk.injEq] at hw' <;> omega
    | h => cases b <;> simp only [link_h_eq_some, Sym2.eq_iff, Prod.mk.injEq] at hw <;> omega
    | v => cases b <;> simp only [link_v_eq_some, Sym2.eq_iff, Prod.mk.injEq] at hw <;> omega
    | xa =>
      cases b <;> simp only [link_xa_Z_eq_some, link_xa_X_eq_some, Sym2.eq_iff,
        Prod.mk.injEq] at hw <;> omega
  · intro k q hw
    cases q with
    | za r i Y' =>
      simp only [link_za_eq_some, Sym2.eq_iff, Prod.mk.injEq] at hw
      by_cases hk : k < 8 * r
      · left
        have h1 : after b k (Qubit.za r i Y' : Qubit m T) = 0 := by
          simp only [after]
          rw [ite_eq_right (by omega), ite_eq_left hk]
        have h2 : before b (k + 1) (Qubit.za r i Y' : Qubit m T) = 0 := by
          simp only [before]
          rw [ite_eq_right (by omega)]
        simp [h1, h2]
      · obtain ⟨j, rfl⟩ : ∃ j, k = 8 * r + j := ⟨k - 8 * r, by omega⟩
        have hname : wireName t (8 * r + j + 1, (Qubit.za r i Y' : Qubit m T)) = j + 1 := by
          simp only [wireName]; omega
        rw [hname]
        have hj7 : j < 7 := by omega
        refine Or.inr ⟨by omega, ?_⟩
        cases b <;> interval_cases j <;>
          (norm_num [after, before, lag, strength, Nat.add_mod, -Fin.val_eq_zero_iff, timeTable]
           try split_ifs
           all_goals first | (exfalso; omega) | linarith)
    | h => cases b <;> simp only [link_h_eq_some, Sym2.eq_iff, Prod.mk.injEq] at hw <;> omega
    | v => cases b <;> simp only [link_v_eq_some, Sym2.eq_iff, Prod.mk.injEq] at hw <;> omega
    | xa =>
      cases b <;> simp only [link_xa_Z_eq_some, link_xa_X_eq_some, Sym2.eq_iff,
        Prod.mk.injEq] at hw <;> omega
  · cases b <;>
      simp only [sum_range_succ, range_zero, sum_empty, timeTable, reduceCtorEq, false_and,
        true_and, ite_false] <;>
      split_ifs <;> first | (exfalso; omega) | linarith

/-- **The bounds for the rates of the lines by their kinds**, for noise of strength `h` in the steps
with Hadamard gates and `p` in the others. The second argument says whether the line lies in the
first or last row. -/
noncomputable def sideRates (b : CheckBasis) (p h : ℝ) : LineKind → Bool → ℝ
  | .h, _ => match b with
    | .Z => (52 * p + 20 * h) / 15
    | .X => (28 * p + 20 * h) / 15
  | .v, _ => match b with
    | .Z => (28 * p + 20 * h) / 15
    | .X => (52 * p + 20 * h) / 15
  | .s, side => ((if side then 52 else 46) * p + 20 * h) / 15
  | .hs, side => match b with
    | .Z => 8 * p / 15
    | .X => (if side then 22 else 16) * p / 15
  | .vs, _ => match b with
    | .Z => 16 * p / 15
    | .X => 8 * p / 15
  | .ds, _ => 8 * p / 15
  | .long, _ => 0

theorem sideRates_nonneg {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (k : LineKind) (s : Bool) :
    0 ≤ sideRates b p h k s := by
  cases k <;> cases b <;> cases s <;> simp only [sideRates] <;> positivity

/-- **The rate of every line** is at most its bound, times two at the open boundaries. -/
theorem rate_le_sideRates {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hm : 1 ≤ m)
    (e : Sym2 (ℤ × ℤ × ℤ)) : rate b m T p h e ≤
      (matchingGraph b m T).boundaryFactor 2 e * lineVal b m (sideRates b p h) e := by
  have hG := isPatchGraph_matchingGraph (b := b) (m := m) (T := T)
  refine hG.linkRate_le_lineVal (sideRates_nonneg hp hh) (fun k u hu0 hum hv0 hvm => ?_) e
  obtain ⟨t, X, Y⟩ := u
  have hnn := sideRates_nonneg (b := b) hp hh k
  change rate b m T p h _ ≤ _
  cases k with
  | long =>
    refine (linkRate_long_eq_zero (fun _ _ _ => sub_mem_directions) _ _).trans_le ?_
    simp [sideRates]
  | s =>
    have h1 := rate_time_le_of_side (b := b) (T := T) hp hh hm t X Y
    simp only [LineKind.dir, Prod.mk_add_mk, add_zero, true_and, sideRates, decide_eq_true_eq]
    refine hG.le_boundaryFactor_mul_of_le h1 ?_ le_rfl
    split_ifs <;> positivity
  | h =>
    simp only [LineKind.dir, Prod.mk_add_mk, add_zero]
    cases b
    · exact hG.le_boundaryFactor_mul _ (rate_space_X_le hp hh t X Y) (by positivity) le_rfl
        (by simp only; omega)
    · exact hG.le_boundaryFactor_mul _ (rate_space_Z_le hp hh hm t X Y) (by positivity) le_rfl
        (by simp only; omega)
  | v =>
    simp only [LineKind.dir, Prod.mk_add_mk, add_zero]
    cases b
    · exact hG.le_boundaryFactor_mul _ (rate_row_X_le hp hh t X Y) (by positivity) le_rfl
        (by simp only; omega)
    · exact hG.le_boundaryFactor_mul_of_le (rate_row_Z_le hp hh t X Y) (by positivity) le_rfl
  | hs =>
    cases b
    · simp only [LineKind.dir, Prod.mk_add_mk, add_zero, true_and, sideRates, decide_eq_true_eq]
      refine hG.le_boundaryFactor_mul _ (rate_spaceDiag_X_le hp hh hm t X Y) ?_ le_rfl
        (by simp only; omega)
      split_ifs <;> positivity
    · simp only [LineKind.dir, Prod.mk_add_mk, add_zero]
      exact hG.le_boundaryFactor_mul _ (rate_spaceDiag_Z_le hp hh t X Y) (by positivity) le_rfl
        (by simp only; omega)
  | vs =>
    simp only [LineKind.dir, Prod.mk_add_mk, add_zero]
    cases b
    · exact hG.le_boundaryFactor_mul_of_le (rate_rowDiag_X_le hp hh t X Y) (by positivity) le_rfl
    · exact hG.le_boundaryFactor_mul_of_le (rate_rowDiag_Z_le hp hh t X Y) (by positivity) le_rfl
  | ds =>
    cases b
    · simp only [LineKind.dir, Prod.mk_add_mk, ← sub_eq_add_neg]
      exact hG.le_boundaryFactor_mul_of_le (rate_antiDiag_X_le hp hh t X Y) (by positivity) le_rfl
    · simp only [LineKind.dir, Prod.mk_add_mk, ← sub_eq_add_neg]
      exact hG.le_boundaryFactor_mul _ (rate_antiDiag_Z_le hp hh t X Y) (by positivity) le_rfl
        (by simp only; omega)

/-- **A decoder of least cost**, where a line of the matching graph costs `-log r` for the bound `r`
of its rate. -/
def IsSideDecoder (p h : ℝ) (dec : Decoder (problem b m T)) : Prop :=
  dec.IsMinCost ((matchingGraph b m T).linkCost (lineVal b m (sideRates b p h)))

/-- Such decoders exist. -/
theorem exists_isSideDecoder (p h : ℝ) :
    ∃ dec : Decoder (problem b m T), IsSideDecoder p h dec :=
  ⟨_, (problem b m T).isMinCost_minCostDecoder _⟩

/-- Numbers `W k s ≥ 2 √(a k s / 960)` for the rates `a k s p` of the printed circuit. -/
noncomputable def eightStepFactors (b : CheckBasis) : LineKind → Bool → ℝ
  | .h, _ => match b with | .Z => 0.14143 | .X => 0.11548
  | .v, _ => match b with | .Z => 0.11548 | .X => 0.14143
  | .s, side => if side then 0.14143 else 0.13541
  | .hs, side => match b with | .Z => 0.04715 | .X => if side then 0.07818 else 0.06667
  | .vs, _ => match b with | .Z => 0.06667 | .X => 0.04715
  | .ds, _ => 0.04715
  | .long, _ => 0

/-- Numbers `W k s ≥ 2 √(a k s / 740)` for the rates `a k s p` of the six-step circuit. -/
noncomputable def sixStepFactors (b : CheckBasis) : LineKind → Bool → ℝ
  | .h, _ => match b with | .Z => 0.1369 | .X => 0.10046
  | .v, _ => match b with | .Z => 0.10046 | .X => 0.1369
  | .s, side => if side then 0.1369 else 0.12876
  | .hs, side => match b with | .Z => 0.0537 | .X => if side then 0.08905 else 0.07594
  | .vs, _ => match b with | .Z => 0.07594 | .X => 0.0537
  | .ds, _ => 0.0537
  | .long, _ => 0

/-- **The threshold theorem for Fowler's circuit** (`1206.0800v2`, Fig. 2, eight steps in a round),
with the smaller rate of the lines in the time direction away from the closed sides. For
`p < 1/960 ≈ 1.04 · 10⁻³`, distance `d = m + 1 ≥ 2`, `T + 1` rounds and both bases `b`, a matching
decoder fails with probability at most `5 (T + 2) d ρ ^ d / (1 - ρ)`, with `ρ = √(960 p) < 1`. -/
theorem eightStep_logicalFail_le_of_side {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 960) (hm : 1 ≤ m)
    {dec : Decoder (problem b m T)} (hdec : IsSideDecoder p p dec) :
    logicalFail p p dec ≤ 5 * (T + 2) * (m + 1) * √(p * 960) ^ (m + 1) / (1 - √(p * 960)) := by
  rw [logicalFail, hdec.1.failProb_eq_failProb]
  refine isPatchGraph_matchingGraph.failProb_le_of_scaled (fun _ _ _ => sub_mem_directions)
    ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le) fun n => ?_)
    (W := eightStepFactors b) ?_ ?_ (fun _ => rfl) (rate_le_sideRates hp.le hp.le hm) hp
    (by norm_num) hp0 ?_ ?_ ?_ ?_ ?_ hdec
  · unfold strength
    split_ifs <;> linarith
  · rintro (_ | _) (_ | _) <;> cases b <;> simp only [sideRates, ite_true, Bool.false_eq_true,
      ite_false] <;> linarith
  · rintro (_ | _) (_ | _) h <;> cases b <;> simp only [sideRates, ne_eq, not_true] at h ⊢ <;>
      positivity
  · rintro (_ | _) (_ | _) <;> cases b <;> norm_num [eightStepFactors]
  · rintro (_ | _) (_ | _) <;> cases b <;> norm_num [eightStepFactors]
  · rintro (_ | _) (_ | _) <;> cases b <;> norm_num [eightStepFactors, sideRates] <;> linarith
  · cases b <;> norm_num [bulkSum, eightStepFactors]
  · cases b <;> norm_num [sideSum, eightStepFactors]

/-- **The threshold theorem for the six-step circuit**, with threshold `1/740 ≈ 1.35 · 10⁻³`. -/
theorem sixStep_logicalFail_le_of_side {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 740) (hm : 1 ≤ m)
    {dec : Decoder (problem b m T)} (hdec : IsSideDecoder p 0 dec) :
    logicalFail p 0 dec ≤ 5 * (T + 2) * (m + 1) * √(p * 740) ^ (m + 1) / (1 - √(p * 740)) := by
  rw [logicalFail, hdec.1.failProb_eq_failProb]
  refine isPatchGraph_matchingGraph.failProb_le_of_scaled (fun _ _ _ => sub_mem_directions)
    ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le le_rfl) fun n => ?_)
    (W := sixStepFactors b) ?_ ?_ (fun _ => rfl) (rate_le_sideRates hp.le le_rfl hm) hp
    (by norm_num) hp0 ?_ ?_ ?_ ?_ ?_ hdec
  · unfold strength
    split_ifs <;> linarith
  · rintro (_ | _) (_ | _) <;> cases b <;> simp only [sideRates, ite_true, Bool.false_eq_true,
      ite_false] <;> linarith
  · rintro (_ | _) (_ | _) h <;> cases b <;> simp only [sideRates, ne_eq, not_true] at h ⊢ <;>
      positivity
  · rintro (_ | _) (_ | _) <;> cases b <;> norm_num [sixStepFactors]
  · rintro (_ | _) (_ | _) <;> cases b <;> norm_num [sixStepFactors]
  · rintro (_ | _) (_ | _) <;> cases b <;> norm_num [sixStepFactors, sideRates] <;> linarith
  · cases b <;> norm_num [bulkSum, sixStepFactors]
  · cases b <;> norm_num [sideSum, sixStepFactors]

/-- **The threshold theorem for the output of the quantum circuit** (`1206.0800v2`, Fig. 2): for
depolarizing noise of strength `p < 1/960` on every operation, the corrected logical operator is
within `5 (T + 2) d ρ ^ d / (1 - ρ)` of its noiseless value, with `ρ = √(960 p)`. -/
theorem eightStep_tvDist_memoryLaw_le_of_side {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 960)
    (hm : 1 ≤ m) {dec : Decoder (problem b m T)} (hdec : IsSideDecoder p p dec) :
    tvDist (memoryLaw p p dec) (pointDistOn (some 0)) ≤
      5 * (T + 2) * (m + 1) * √(p * 960) ^ (m + 1) / (1 - √(p * 960)) :=
  (tvDist_memoryLaw_eq hp.le (by linarith) hp.le (by linarith) dec).le.trans
    (eightStep_logicalFail_le_of_side hp hp0 hm hdec)

/-- **Below the threshold `1/960` the corrected logical operator tends to its noiseless value** with
the size of the code, for the printed circuit. -/
theorem tendsto_eightStep_tvDist_memoryLaw_of_side {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 960)
    {dec : ∀ n, Decoder (problem b (n + 1) (n + 1))} (hdec : ∀ n, IsSideDecoder p p (dec n)) :
    Filter.Tendsto (fun n => tvDist (memoryLaw p p (dec n)) (pointDistOn (some 0))) Filter.atTop
      (nhds 0) :=
  squeeze_zero (fun _ => tvDist_nonneg _ _)
    (fun n => eightStep_tvDist_memoryLaw_le_of_side hp hp0 (Nat.succ_pos n) (hdec n))
    (tendsto_failureBound (Real.sqrt_nonneg _) ((Real.sqrt_lt' one_pos).2 (by linarith)))

/-- The threshold theorem for the output of the six-step circuit, with threshold `1/740`. -/
theorem sixStep_tvDist_memoryLaw_le_of_side {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 740)
    (hm : 1 ≤ m) {dec : Decoder (problem b m T)} (hdec : IsSideDecoder p 0 dec) :
    tvDist (memoryLaw p 0 dec) (pointDistOn (some 0)) ≤
      5 * (T + 2) * (m + 1) * √(p * 740) ^ (m + 1) / (1 - √(p * 740)) :=
  (tvDist_memoryLaw_eq hp.le (by linarith) le_rfl zero_le_one dec).le.trans
    (sixStep_logicalFail_le_of_side hp hp0 hm hdec)

end FowlerCircuit
