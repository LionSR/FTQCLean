/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.RefinedThreshold

/-!
# Matching of minimum weight

Fowler (`1206.0800v2`) considers minimum-weight matching: the decoder chooses a correction with the
least number of lines, and every line has probability at most `r`. He counts at most eleven ways to
continue a path, so that a path of `n` lines contributes `(22 √r) ^ n`, and the failure probability
decays exponentially for `r < 1 / 484`.

Here this argument is an instance of the threshold theorem of `LineKinds.lean` with equal weights
for all lines (`IsPatchGraph.failProb_le_of_minWeight`). The bound for `r` comes from the circuit.
For the circuit of `1206.0800v2`, Fig. 2, with all operations noisy, `r = 24 p / 5`, so
the threshold for the operations is at least `5 / 11616 ≈ 4.3 · 10⁻⁴`.
(Fowler uses `14 p / 5`; see `docs/paper-gaps/fowler_line_rates.tex`.)

## Main definitions

* `IsMinWeightMatching`: decoders that choose the least number of lines.

## Main statements

* `IsPatchGraph.failProb_le_of_minWeight`: **the bound of Fowler** for minimum-weight matching.
* `eightStep_logicalFail_le_of_minWeight`: the threshold for the printed circuit.
-/

open Finset Matrix ComposableFT

namespace FowlerCircuit

variable {b : CheckBasis} {m T : ℕ}

section Graph

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] {P : DistProblem Con Obs ι}
  {G : MatchingGraph P (ℤ × ℤ × ℤ)}

/-- **Matching of minimum weight**: the correction has the right syndrome and consists of the least
number of lines. -/
def IsMinWeightMatching (G : MatchingGraph P (ℤ × ℤ × ℤ)) (dec : Decoder P) : Prop :=
  dec.IsMinCost fun μ => (G.lab μ).elim 0 fun _ => 1

/-- Decoders of minimum weight exist. -/
theorem exists_isMinWeightMatching (G : MatchingGraph P (ℤ × ℤ × ℤ)) :
    ∃ dec : Decoder P, IsMinWeightMatching G dec :=
  ⟨_, P.isMinCost_minCostDecoder _⟩

/-- The same number for all lines except the long lines. -/
noncomputable def equalWeight (c : ℝ) (k : LineKind) (_ : Bool) : ℝ := if k = .long then 0 else c

/-- A decoder of minimum weight has the least cost for equal weights of the lines. -/
theorem IsPatchGraph.isMinCost_of_isMinWeightMatching (hG : IsPatchGraph b m T G)
    (hdir : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ directions b) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) {dec : Decoder P} (hdec : IsMinWeightMatching G dec) :
    dec.IsMinCost (G.linkCost (lineVal b m (equalWeight c))) := by
  have h : G.linkCost (lineVal b m (equalWeight c)) =
      fun μ => -Real.log c * (G.lab μ).elim 0 fun _ => 1 := by
    funext μ
    unfold MatchingGraph.linkCost
    cases he : G.lab μ with
    | none => simp
    | some e =>
      induction e with
      | _ u v =>
        obtain ⟨k, s, hk, hv⟩ := exists_lineVal_eq (m := m) (hG.dir μ u v he)
          (hG.box μ _ he _ (Sym2.mem_mk_left _ _)).2 (hG.box μ _ he _ (Sym2.mem_mk_right _ _)).2
        have hkl : k ≠ .long := fun h => hk h (hdir μ u v he)
        simp only [Option.elim_some, hv, equalWeight, hkl, ite_false, mul_one]
  rw [h]
  exact hdec.const_mul (neg_nonneg.2 (Real.log_nonpos hc0 hc1))

variable [DecidableEq ι] [DecidableEq Obs]

/-- **Fowler's bound for minimum-weight matching** (`1206.0800v2`). If every line has probability at
most `r < 1 / 484`, twice as much at the open boundaries, then the decoder fails with probability at
most `5 (T + 2) d ρ ^ d / (1 - ρ)`, with `d = m + 1` and `ρ = 22 √r < 1`. -/
theorem IsPatchGraph.failProb_le_of_minWeight (hG : IsPatchGraph b m T G)
    (hdir : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ directions b)
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q) {r : ℝ} (hr0 : 0 < r)
    (hr : r < 1 / 484)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor 2 e * lineVal b m (equalWeight r) e)
    {dec : Decoder P} (hdec : IsMinWeightMatching G dec) :
    failProb dec w ≤
      5 * (T + 2) * (m + 1) * (22 * √r) ^ (m + 1) / (1 - 22 * √r) := by
  have hs0 : 0 < √r := Real.sqrt_pos.2 hr0
  have hs1 : √r < 1 / 22 := (Real.sqrt_lt' (by norm_num)).2 (hr.trans_eq (by norm_num))
  have hss : r / √r = √r := Real.div_sqrt
  have hterm : ∀ k s, (equalWeight r k s / equalWeight √r k s + equalWeight √r k s) /
      (22 * √r + (equalWeight r k s / equalWeight √r k s + equalWeight √r k s)) =
        if k = .long then 0 else 1 / 12 := by
    intro k s
    unfold equalWeight
    split_ifs
    · simp
    · rw [hss]
      field_simp
      norm_num
  refine hG.failProb_le_of_weights hw (r := equalWeight r) (y := equalWeight √r)
    (fun k s => ?_) (fun k s => ?_) (fun k s => ?_) (fun k s hk => ?_) (Or.inr hdir) hrate
    (by positivity) (by linarith) (fun k s => ?_) ?_ ?_
    (hG.isMinCost_of_isMinWeightMatching hdir hs0.le (by linarith) hdec)
  · unfold equalWeight; split_ifs <;> positivity
  · unfold equalWeight; split_ifs <;> positivity
  · unfold equalWeight; split_ifs <;> linarith
  · simpa only [equalWeight, hk, ite_false] using hs0
  · unfold equalWeight
    split_ifs
    · rw [div_zero, zero_add]; positivity
    · rw [hss]; linarith
  · simp only [hterm, bulkSum]
    norm_num
  · simp only [hterm, sideSum]
    norm_num

end Graph

/-- A bound for all rates of the printed circuit. -/
theorem lineVal_sideRates_le {p : ℝ} (hp : 0 ≤ p) (e : Sym2 (ℤ × ℤ × ℤ)) :
    lineVal b m (sideRates b p p) e ≤ lineVal b m (equalWeight (24 / 5 * p)) e := by
  refine lineVal_mono (fun k s => ?_) e
  unfold equalWeight
  cases k <;> cases b <;> cases s <;> simp only [sideRates, reduceCtorEq, ite_false, ite_true,
    Bool.false_eq_true] <;> linarith

/-- **Minimum-weight matching for the circuit of `1206.0800v2`, Fig. 2.** For depolarizing noise of
strength `p < 5/11616 ≈ 4.3 · 10⁻⁴` on every operation, the failure probability is at most
`5 (T + 2) d ρ ^ d / (1 - ρ)`, with `d = m + 1` and `ρ = 22 √(24 p / 5)`. -/
theorem eightStep_logicalFail_le_of_minWeight {p : ℝ} (hp : 0 < p) (hp0 : p < 5 / 11616)
    (hm : 1 ≤ m) {dec : Decoder (problem b m T)}
    (hdec : IsMinWeightMatching (matchingGraph b m T) dec) :
    logicalFail p p dec ≤ 5 * (T + 2) * (m + 1) * (22 * √(24 / 5 * p)) ^ (m + 1) /
      (1 - 22 * √(24 / 5 * p)) := by
  rw [logicalFail, hdec.1.failProb_eq_failProb]
  refine isPatchGraph_matchingGraph.failProb_le_of_minWeight (fun _ _ _ => sub_mem_directions)
    ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le) fun n => ?_)
    (by positivity) (by linarith) (fun e => (rate_le_sideRates hp.le hp.le hm e).trans
      (mul_le_mul_of_nonneg_left (lineVal_sideRates_le hp.le e) (boundaryFactor_two_nonneg e))) hdec
  unfold strength
  split_ifs <;> linarith

/-- The bound for the output of the quantum circuit, with minimum-weight matching. -/
theorem eightStep_tvDist_memoryLaw_le_of_minWeight {p : ℝ} (hp : 0 < p) (hp0 : p < 5 / 11616)
    (hm : 1 ≤ m) {dec : Decoder (problem b m T)}
    (hdec : IsMinWeightMatching (matchingGraph b m T) dec) :
    tvDist (memoryLaw p p dec) (pointDistOn (some 0)) ≤
      5 * (T + 2) * (m + 1) * (22 * √(24 / 5 * p)) ^ (m + 1) / (1 - 22 * √(24 / 5 * p)) :=
  (tvDist_memoryLaw_eq hp.le (by linarith) hp.le (by linarith) dec).le.trans
    (eightStep_logicalFail_le_of_minWeight hp hp0 hm hdec)

/-- **Below the threshold `5/11616` of minimum-weight matching the corrected logical operator tends
to its noiseless value** with the size of the code, for the printed circuit. -/
theorem tendsto_eightStep_tvDist_memoryLaw_of_minWeight {p : ℝ} (hp : 0 < p) (hp0 : p < 5 / 11616)
    {dec : ∀ n, Decoder (problem b (n + 1) (n + 1))}
    (hdec : ∀ n, IsMinWeightMatching (matchingGraph b (n + 1) (n + 1)) (dec n)) :
    Filter.Tendsto (fun n => tvDist (memoryLaw p p (dec n)) (pointDistOn (some 0))) Filter.atTop
      (nhds 0) := by
  have h1 : √(24 / 5 * p) < 1 / 22 := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  exact squeeze_zero (fun _ => tvDist_nonneg _ _)
    (fun n => eightStep_tvDist_memoryLaw_le_of_minWeight hp hp0 (Nat.succ_pos n) (hdec n))
    (tendsto_failureBound (by positivity) (by linarith))

end FowlerCircuit
