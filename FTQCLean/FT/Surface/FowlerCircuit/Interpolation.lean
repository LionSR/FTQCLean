/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.UnitScaling

/-!
# Exact low-noise power for the ordinary blossom decoder

New interpolation bound on the output law of Fowler's reset memory
(arXiv:1206.0800v2, Fig. 2). The minimum number of faulty links in
a half-faulty witness is an integer. At a fraction `z` of the
design rate the upper bound gains a factor `z ^ ⌈d/2⌉`, including
the extra half power when the patch distance is odd.
-/

open Finset MatchingGraph ComposableFT

namespace FowlerCircuit

open FowlerCircuit.Directed

variable {m T : ℕ} {b : CheckBasis} {p h P H z ε t : ℝ}

/-- Scaling the strengths scales all the link rates, even when the
two kinds of step improve by different factors. -/
theorem rate_scaled (hp : p ≤ z * P) (hh : h ≤ z * H) (e : Sym2 Point) :
    rate b m T p h e ≤ z * rate b m T P H e := by
  unfold rate linkRate
  rw [mul_sum]
  refine sum_le_sum fun μ _ => ?_
  unfold TimedCircuit.faultRate
  split
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (TimedOp.errorProb_nonneg _ _)
    unfold strength
    split <;> assumption
  · simp

private theorem count_uniform (he : 0 < ε) (he1 : ε < 1) (E : Finset (Sym2 Point))
    (hl : ∀ e ∈ E, ∃ μ, (matchingGraph b m T).lab μ = some e) (hd : m + 1 ≤ E.card)
    (C : Finset (Sym2 Point)) (hC : C ⊆ E)
    (hc : 2 * ∑ e ∈ C, Real.log (lineVal b m (equalWeight ε) e) ≤
      ∑ e ∈ E, Real.log (lineVal b m (equalWeight ε) e)) : (m + 2) / 2 ≤ C.card := by
  have hsum (s : Finset (Sym2 Point)) (hs : s ⊆ E) :
      ∑ e ∈ s, Real.log (lineVal b m (equalWeight ε) e) = s.card * Real.log ε := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨μ,hμ⟩ := hl e (hs he)
    rw [lineVal_uniform hμ]
  rw [hsum C hC,hsum E (Subset.refl _),← mul_assoc] at hc
  have hnum : E.card ≤ 2 * C.card := by
    by_contra! h
    have hv : 2 * (C.card : ℝ) < E.card := by exact_mod_cast h
    exact (not_lt_of_ge hc) (mul_lt_mul_of_neg_right hv (Real.log_neg he he1))
  omega

/-- **Interpolation from any certified row sum.** The design rates
`P` and `H` enter only the potential. The actual physical law uses
`p` and `h`. The decoder is the same for all these parameter choices. -/
theorem unit_tvDist_scaled (hp : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hP : 0 ≤ P) (hH : 0 ≤ H) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hpP : p ≤ z * P) (hhH : h ≤ z * H) (ht : 1 ≤ t)
    (hl : 4 * (tiltSum t + 2) * load b P H (tiltSum t) ≤ 5) (hm : 1 ≤ m) :
    tvDist (memoryLaw p h (blossomDecoder b m T)) (pointDistOn (some 0)) ≤
      4 * (T + 2) * (m + 1) / t ^ (m + 1) * z ^ ((m + 2) / 2) := by
  obtain ⟨ε,he,he1,hrow⟩ := row_strict_of_load ht hl
  have ht0 : 0 < t := by linarith
  have hdec := (isUnitMatchingDecoder_blossomDecoder (b := b) (m := m) (T := T)).uniform
    he.le he1.le
  rw [tvDist_memoryLaw_eq hp hp1 hh hh1,logicalFail,hdec.1.failProb_eq_failProb,div_eq_mul_inv]
  refine isPatchGraph_matchingGraph.failProb_of_certificate_scaled
    ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp hh) fun _ => by
      unfold strength; split_ifs <;> assumption)
    (sideRates_nonneg hP hH) (equalWeight_nonneg he.le)
    (fun k s => by unfold equalWeight; split <;> first | exact he1.le | exact zero_le_one)
    (fun k s hk => by simpa [equalWeight,hk] using he)
    (Or.inr fun _ _ _ => sub_mem_directions) hz hz1 (count_uniform he he1)
    (fun e => (rate_scaled hpP hhH e).trans
      (mul_le_mul_of_nonneg_left (rate_le_sideRates hP hH hm e) hz))
    (row_certificate hP hH he.le ht hrow m) (by positivity) ?_ hdec
  intro u hu
  rw [profile,zpow_sub₀ ht0.ne',zpow_natCast,div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (by simpa using zpow_le_zpow_right₀ ht hu)

/-- Convenient specialization for both reset schedules. Decreasing
`p` by a factor of two from `P` gains `⌈d/2⌉` bits in this bound. -/
theorem unit_tvDist_interpolate (hp : 0 ≤ p) (hh : 0 ≤ h) (hhp : h ≤ p)
    (hP : 0 < P) (hP1 : P ≤ 1) (hpP : p ≤ P)
    (ht : 3 ≤ t) (hl : 352 * P * (t + 3) ^ 2 ≤ 5) (hm : 1 ≤ m) :
    tvDist (memoryLaw p h (blossomDecoder b m T)) (pointDistOn (some 0)) ≤
      4 * (T + 2) * (m + 1) / t ^ (m + 1) * (p / P) ^ ((m + 2) / 2) := by
  have hle : p ≤ p / P * P := (div_mul_cancel₀ p hP.ne').symm.le
  refine unit_tvDist_scaled hp (hpP.trans hP1) hh (hhp.trans (hpP.trans hP1)) hP.le hP.le
    (by positivity) ((div_le_one hP).mpr hpP) hle (hhp.trans hle) (by linarith) ?_ hm
  exact (load_low hP.le hP.le le_rfl ht).trans (by linarith)

end FowlerCircuit
