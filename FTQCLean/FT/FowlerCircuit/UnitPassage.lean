/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.FirstPassageThreshold
import FTQCLean.FT.FowlerCircuit.BlossomDecoder

/-!
# First passage without integer edge subdivision

All six line kinds of the reset circuit can use the same positive
weight. This permits the ordinary Edmonds decoder on the original
matching graph. In the low-noise regime a potential depending only on
position gives a convenient analytic test without restrictions on the
largest forward mass.
-/

open Finset MatchingGraph MatchingGraph.FirstPassage ComposableFT

namespace FowlerCircuit

open FowlerCircuit.Directed

variable {m T : ℕ} {b : CheckBasis} {p h ε t : ℝ}

namespace Directed

/-- The time-like double step is absent in the reset circuit. -/
def uniform (ε : ℝ) (k : LineKind) (_ : Bool) := if k = .long then 0 else ε

theorem uniform_nonneg (hε : 0 ≤ ε) (k : LineKind) (s : Bool) : 0 ≤ uniform ε k s :=
  by unfold uniform; split <;> first | exact le_rfl | exact hε

theorem lineVal_uniform {μ} {e : Sym2 Point} (he : (matchingGraph b m T).lab μ = some e) :
    lineVal b m (uniform ε) e = ε := by
  induction e with
  | _ u v =>
    have hG := isPatchGraph_matchingGraph (b := b) (m := m) (T := T)
    obtain ⟨k,s,hk,eq⟩ := exists_lineVal_eq (m := m) (hG.dir μ u v he)
      (hG.box μ _ he _ (Sym2.mem_mk_left _ _)).2 (hG.box μ _ he _ (Sym2.mem_mk_right _ _)).2
    rw [eq,uniform,ite_eq_right]
    exact fun e => hk e (sub_mem_directions he)

/-- Upper bound on a row using the larger rates at either closed side. -/
noncomputable def row (b : CheckBasis) (p h ε t : ℝ) :=
  ∑ d : Dir, (sideRates b p h d.1 true / uniform ε d.1 true + uniform ε d.1 true) *
    t ^ (vec b d).2.1

private theorem max_side (hp : 0 ≤ p) (k : LineKind) (s : Bool) :
    sideRates b p h k s ≤ sideRates b p h k true := by
  cases b <;> cases k <;> cases s <;> norm_num [sideRates] <;> linarith

private theorem tilted_sum (hp : 0 ≤ p) (hh : 0 ≤ h) (he : 0 ≤ ε) (ht : 1 ≤ t)
    (u : Point) : (∑ v ∈ around b u,
      tilted (linkFactor (lineVal b m (sideRates b p h)) (lineVal b m (uniform ε)))
        height t u v) ≤ row b p h ε t := by
  have ht0 : 0 < t := by linarith
  rw [around, sum_image (fun _ _ _ _ e => vec_injective b (add_left_cancel e)),row]
  refine sum_le_sum fun d _ => ?_
  rw [tilted,linkFactor,map_add,add_sub_cancel_left,lineVal_add _ u (vec_cases b d),
    lineVal_add _ u (vec_cases b d)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  split
  · unfold uniform
    exact add_le_add (div_le_div_of_nonneg_right (max_side hp _ _)
      (uniform_nonneg he _ true)) le_rfl
  · rw [zero_div,add_zero]
    exact add_nonneg (div_nonneg (sideRates_nonneg hp hh _ _) (uniform_nonneg he _ _))
      (uniform_nonneg he _ _)

/-- The tilted weight depends only on the current position. -/
noncomputable def profile (m : ℕ) (t : ℝ) (u : Point) (_ : List Point) : ℝ :=
  t ^ (height u - (m + 1 : ℕ))

theorem row_certificate (hp : 0 ≤ p) (hh : 0 ≤ h) (he : 0 ≤ ε) (ht : 1 ≤ t)
    (hrow : row b p h ε t ≤ 1) (m : ℕ) :
    Certificate (around b) (boundaryB m)
      (linkFactor (lineVal b m (sideRates b p h)) (lineVal b m (uniform ε))) (profile m t) where
  nonneg _ _ _ := by have ht0 : 0 < t := by linarith
                     unfold profile; positivity
  terminal u _ _ hu := by
    change u.2.1 = m + 1 at hu
    apply one_le_zpow₀ ht
    change 0 ≤ u.2.1 - ((m + 1 : ℕ) : ℤ)
    simp [hu]
  step u seen _ _ := by
    have ht0 : 0 < t := by linarith
    have hw (v) : 0 ≤ tilted (linkFactor (lineVal b m (sideRates b p h))
        (lineVal b m (uniform ε))) height t u v :=
      mul_nonneg (linkFactor_nonneg (lineVal_nonneg (sideRates_nonneg hp hh))
        (lineVal_nonneg (uniform_nonneg he)) _) (by positivity)
    have hs := (tilted_sum (b := b) (m := m) hp hh he ht u).trans hrow
    have hf := (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun v => v ∉ u :: seen) (around b u)) (fun v _ _ => hw v)).trans hs
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right
      (show 0 ≤ profile m t u seen by unfold profile; positivity) hf)
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have hz : t ^ (height v - (m + 1 : ℕ)) =
        t ^ (height u - (m + 1 : ℕ)) * t ^ (height v - height u) := by
      rw [← zpow_add₀ ht0.ne']
      congr 1
      omega
    unfold profile tilted
    rw [hz]
    ring

end Directed

/-- An ordinary matching decoder has constant logarithmic link cost
on every edge in the reset circuit. -/
theorem IsUnitMatchingDecoder.uniform {dec : Decoder (problem b m T)}
    (hd : IsUnitMatchingDecoder dec) (he : 0 ≤ ε) (he1 : ε ≤ 1) :
    dec.IsMinCost ((matchingGraph b m T).linkCost (lineVal b m (Directed.uniform ε))) := by
  have eq : (matchingGraph b m T).linkCost (lineVal b m (Directed.uniform ε)) =
      (matchingGraph b m T).linkCost (fun _ => ε) := by
    funext μ
    unfold MatchingGraph.linkCost
    cases e : (matchingGraph b m T).lab μ with
    | none => rfl
    | some a => simp [lineVal_uniform e]
  rw [eq]
  exact hd.isMinCost he he1

/-- A row sum of at most one suffices. No rate-dependent weights or
edge subdivision are needed by the decoder. -/
theorem unit_tvDist_of_row (hp : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (he : 0 < ε) (he1 : ε ≤ 1) (ht : 1 ≤ t) (hrow : row b p h ε t ≤ 1)
    (hm : 1 ≤ m) {dec : Decoder (problem b m T)} (hd : IsUnitMatchingDecoder dec) :
    tvDist (memoryLaw p h dec) (delta (some 0)) ≤
      4 * (T + 2) * (m + 1) / t ^ (m + 1) := by
  have ht0 : 0 < t := by linarith
  have hdec := hd.uniform he.le he1
  rw [tvDist_memoryLaw_eq hp hp1 hh hh1, logicalFail,hdec.1.failProb_eq_failProb]
  rw [div_eq_mul_inv]
  refine isPatchGraph_matchingGraph.failProb_of_certificate
    ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp hh) fun _ => by
      unfold strength; split_ifs <;> assumption)
    (sideRates_nonneg hp hh) (uniform_nonneg he.le)
    (fun k s => by unfold Directed.uniform; split <;> first | exact he1 | exact zero_le_one)
    (fun k s hk => by simpa [Directed.uniform,hk] using he)
    (Or.inr fun _ _ _ => sub_mem_directions) (rate_le_sideRates hp hh hm)
    (row_certificate hp hh he.le ht hrow m) (by positivity) ?_ hdec
  intro u hu
  rw [profile,zpow_sub₀ ht0.ne',zpow_natCast,div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (by simpa using zpow_le_zpow_right₀ ht hu)

end FowlerCircuit
