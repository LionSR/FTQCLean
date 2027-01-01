/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Injection.AcceptedLaw
import FTQCLean.FT.Noise.Models.ExclusiveLower

/-!
# The leading coefficient of the error of postselected corner injection

`Postselected.lean` bounds the probability that a run of corner injection is accepted and the
decoder flips the logical operator by `c p + O(p ^ 2)`, where `c = directCoeff b` is the total rate
of the faults that no detector sees: `34/5` in the basis `Z` and `58/15` in the basis `X`. This file
proves the matching lower bound.

* `le_postselectedFail`: the probability is at least `c p (1 - p) ^ L`, where `L` is the number of
  operations of the circuit. A run with exactly one fault, on a direct line, is accepted and fails
  for every matching decoder.
* `tendsto_postselectedFail_div`: for fixed size, number of rounds and `r ≥ 3` the ratio of the
  probability and `p` tends to `c` as `p → 0`. So **the coefficient of `p` is exact**.
* `tendsto_acceptedFailRate_div`: the same for the probability given acceptance.

So no matching decoder removes the term of first order, and no choice of `r` lowers it.
-/

open Finset Matrix QuantumCircuit Filter Topology

namespace TimedCircuit

variable {ι : Type} [DecidableEq ι] [Fintype ι] (C : TimedCircuit ι)

/-- The number of operations of a timed circuit. -/
def numOps : ℕ := ∑ n : Fin C.N, #(C.ops n)

/-- **The probability of exactly one fault**: at least the rate of the fault times the probability
that no other operation fails. -/
theorem le_depolWeight_singleton {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {s : ℕ → ℝ}
    (hs0 : ∀ n, 0 ≤ s n) (hs : ∀ n, s n ≤ p) (μ : C.Mech) :
    C.faultRate s μ * (1 - p) ^ C.numOps ≤ C.depolWeight s {μ} := by
  classical
  set σ : C.Mech → Fin C.N × TimedOp ι := fun μ => (μ.1, μ.2.1) with hσ
  have hq0 := C.faultRate_nonneg hs0
  have hsite : ∀ x : Fin C.N × TimedOp ι, ∑ l with σ l = x, C.faultRate s l ≤
      if x.2 ∈ C.ops x.1 then p else 0 := by
    rintro ⟨n, op⟩
    have h : ∑ l with σ l = (n, op), C.faultRate s l = ∑ P, C.faultRate s (n, op, P) := by
      refine sum_bij' (fun l _ => l.2.2) (fun P _ => (n, op, P)) ?_ ?_ ?_ ?_ ?_
      · simp
      · simp [hσ]
      · rintro ⟨n', op', P⟩ hl
        obtain ⟨rfl, rfl⟩ : n' = n ∧ op' = op := by simpa [hσ] using hl
        rfl
      · simp
      · rintro ⟨n', op', P⟩ hl
        obtain ⟨rfl, rfl⟩ : n' = n ∧ op' = op := by simpa [hσ] using hl
        rfl
    rw [h]
    by_cases hop : op ∈ C.ops n
    · simp only [faultRate, hop, ite_true, ← mul_sum, TimedOp.sum_errorProb, mul_one]
      exact hs n
    · simp [faultRate, hop]
  have h1 := le_exclusiveWeight (σ := σ) (q := C.faultRate s) hq0
    (fun x => (hsite x).trans (by split_ifs <;> linarith)) (Φ := {μ}) (by simp)
  refine le_trans ?_ h1
  have hnone : ∀ x : Fin C.N × TimedOp ι, x ≠ σ μ →
      (if x.2 ∈ C.ops x.1 then 1 - p else 1) ≤
        siteProb σ (C.faultRate s) x (choiceOf σ {μ} x) := by
    intro x hx
    rw [choiceOf_of_not_mem fun l hl h => hx (by rw [← h, mem_singleton.1 hl])]
    simp only [siteProb]
    have := hsite x
    split_ifs at this ⊢ <;> linarith
  have hnn : ∀ x : Fin C.N × TimedOp ι, (0 : ℝ) ≤ if x.2 ∈ C.ops x.1 then 1 - p else 1 := by
    intro x
    split_ifs <;> linarith
  have hcount : ∏ x : Fin C.N × TimedOp ι, (if x.2 ∈ C.ops x.1 then 1 - p else 1) =
      (1 - p) ^ C.numOps := by
    rw [Fintype.prod_prod_type, numOps, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun n _ => ?_
    dsimp only
    rw [prod_ite_mem, univ_inter, prod_const]
  rw [← hcount, ← mul_prod_erase univ _ (mem_univ (σ μ)),
    ← mul_prod_erase univ (fun x => siteProb σ (C.faultRate s) x (choiceOf σ {μ} x))
      (mem_univ (σ μ)), choiceOf_of_mem (by simp) (mem_singleton_self μ)]
  have h2 : siteProb σ (C.faultRate s) (σ μ) (some μ) = C.faultRate s μ := by simp [siteProb]
  rw [h2]
  refine mul_le_mul_of_nonneg_left ?_ (hq0 μ)
  refine (mul_le_of_le_one_left (prod_nonneg fun x _ => hnn x) (by split_ifs <;> linarith)).trans ?_
  exact prod_le_prod₀ (fun x _ => hnn x) fun x hx => hnone x (mem_erase.1 hx).1

end TimedCircuit

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-- A matching decoder does not flip the logical operator if no detector fires. -/
theorem IsInjectionDecoder.L_decode_zero {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720)
    {dec : Decoder (injProblem b m T)} (hdec : IsInjectionDecoder p dec) :
    (injProblem b m T).L *ᵥ dec.decode 0 = 0 := by
  classical
  have hcost : ∀ μ, 0 ≤ (injGraph b m T).linkCost (lineRate b m p p) μ := by
    intro μ
    unfold MatchingGraph.linkCost
    cases h : (injGraph b m T).lab μ with
    | none => exact le_rfl
    | some e => exact neg_nonneg.2 (log_lineRate_neg hp hp0 h).le
  have h1 := hdec.2 0 0 rfl
  rw [mulVec_zero] at h1
  have h2 : F2.cost ((injGraph b m T).linkCost (lineRate b m p p)) 0 = 0 := by simp [F2.cost]
  rw [h2] at h1
  funext o
  rw [Pi.zero_apply, mulVec, dotProduct]
  refine sum_eq_zero fun μ _ => ?_
  by_cases hμ : dec.decode 0 μ = 0
  · rw [hμ, mul_zero]
  have h3 : (injGraph b m T).linkCost (lineRate b m p p) μ ≤ 0 := by
    have h4 := single_le_sum (f := fun μ => if dec.decode 0 μ = 0 then 0 else
      (injGraph b m T).linkCost (lineRate b m p p) μ) (fun μ _ => by
        split_ifs
        · exact le_rfl
        · exact hcost μ) (mem_univ μ)
    rw [ite_eq_right hμ] at h4
    exact h4.trans h1
  rw [(injGraph b m T).L_eq o μ]
  unfold MatchingGraph.linkCost at h3
  cases h : (injGraph b m T).lab μ with
  | none => simp
  | some e =>
    rw [h, Option.elim_some] at h3
    linarith [log_lineRate_neg hp hp0 h]

/-- **A lower bound for the accepted failures**: a run with exactly one fault, on a direct line, is
accepted and flips the logical operator. -/
theorem le_postselectedFail {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 2 ≤ m) (r : ℕ)
    {dec : Decoder (injProblem b m T)} (hdec : IsInjectionDecoder p dec) :
    directCoeff b * p * (1 - p) ^ (circuit b m T).numOps ≤ postselectedFail p r dec := by
  classical
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
  set D := univ.filter fun μ => ∃ e ∈ directLinks b, (injGraph b m T).lab μ = some e with hD
  have hrate : ∑ μ ∈ D, (circuit b m T).faultRate (strength p p) μ = directCoeff b * p := by
    rw [← sum_directLinks_eq (T := T) hp.le hm]
    unfold linkRate
    rw [← sum_biUnion]
    · refine sum_congr ?_ fun _ _ => rfl
      ext μ
      simp [hD]
    · intro e _ e' _ hne
      refine disjoint_left.2 fun μ h h' => hne ?_
      have h1 := (mem_filter.1 h).2
      rw [(mem_filter.1 h').2] at h1
      exact (Option.some.inj h1).symm
  have hev : ∀ μ ∈ D, IsQuiet r ((injProblem b m T).H *ᵥ F2.indicator {μ}) ∧
      (injProblem b m T).L *ᵥ (F2.indicator {μ} +
        dec.decode ((injProblem b m T).H *ᵥ F2.indicator {μ})) ≠ 0 := by
    intro μ hμ
    obtain ⟨e, he, hlab⟩ := (mem_filter.1 hμ).2
    obtain ⟨hH, hL⟩ := directLinks_undetected hm he hlab
    have hcol : ∀ {R : Type} (M : Matrix R (circuit b m T).Mech F2) (i : R),
        (M *ᵥ F2.indicator {μ}) i = M i μ := by
      intro R M i
      simp [mulVec, dotProduct, F2.indicator_apply]
    have h0 : (injProblem b m T).H *ᵥ F2.indicator {μ} = 0 := by
      funext d
      rw [hcol, hH d, Pi.zero_apply]
    rw [h0]
    refine ⟨fun d _ _ _ => rfl, fun h => ?_⟩
    rw [mulVec_add, hdec.L_decode_zero hp hp0, add_zero] at h
    have h1 := congrFun h 0
    rw [hcol, hL 0] at h1
    exact one_ne_zero h1
  calc directCoeff b * p * (1 - p) ^ (circuit b m T).numOps
      = ∑ μ ∈ D, (circuit b m T).faultRate (strength p p) μ *
          (1 - p) ^ (circuit b m T).numOps := by rw [← sum_mul, hrate]
    _ ≤ ∑ μ ∈ D, (circuit b m T).depolWeight (strength p p) {μ} :=
        sum_le_sum fun μ _ => (circuit b m T).le_depolWeight_singleton hp.le (by linarith)
          (strength_nonneg hp.le hp.le) (fun n => (strength_self p n).le) μ
    _ = ∑ Φ ∈ D.image fun μ => ({μ} : Finset (circuit b m T).Mech),
          (circuit b m T).depolWeight (strength p p) Φ :=
        (sum_image fun _ _ _ _ h => singleton_injective h).symm
    _ ≤ postselectedFail p r dec := by
        unfold postselectedFail
        rw [← sum_filter_eq_eventProb]
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw.nonneg Φ
        obtain ⟨μ, hμ, rfl⟩ := mem_image.1 hΦ
        exact mem_filter.2 ⟨mem_univ _, hev μ hμ⟩

/-- An upper bound with a remainder of second order, for a fixed size of the circuit. -/
theorem postselectedFail_le_quadratic {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 3 ≤ m)
    {r : ℕ} (hr : 3 ≤ r) {dec : Decoder (injProblem b m T)} (hdec : IsInjectionDecoder p dec) :
    postselectedFail p r dec ≤
      directCoeff b * p + (2100000000 + 5762400 * (T + 2) * (m + 1)) * p ^ 2 := by
  refine (postselectedFail_le_directCoeff hp hp0 hm hr hdec).trans ?_
  have hρ0 : 0 ≤ √(p * 980) := Real.sqrt_nonneg _
  have hρ1 : √(p * 980) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have h1 : √(p * 980) ^ (m + 1) ≤ 960400 * p ^ 2 := by
    refine (pow_le_pow_of_le_one hρ0 hρ1 (by omega : 4 ≤ m + 1)).trans_eq ?_
    rw [show √(p * 980) ^ 4 = (√(p * 980) ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity)]
    ring
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6 * ((T : ℝ) + 2) * (m + 1))
  linarith

/-- **The coefficient of `p` is exact**: for a fixed size `m ≥ 3`, a fixed number of rounds and
`r ≥ 3`, the probability that a run is accepted and the decoder flips the logical operator is
`directCoeff b * p + o(p)`, with `directCoeff .Z = 34/5` and `directCoeff .X = 58/15`, for every
choice of matching decoders. -/
theorem tendsto_postselectedFail_div (hm : 3 ≤ m) {r : ℕ} (hr : 3 ≤ r)
    {dec : ℝ → Decoder (injProblem b m T)} (hdec : ∀ p, 0 < p → IsInjectionDecoder p (dec p)) :
    Tendsto (fun p => postselectedFail p r (dec p) / p) (𝓝[>] 0) (𝓝 (directCoeff b)) := by
  set K : ℝ := 2100000000 + 5762400 * (T + 2) * (m + 1)
  have hlow : Tendsto (fun p : ℝ => directCoeff b * (1 - p) ^ (circuit b m T).numOps) (𝓝[>] 0)
      (𝓝 (directCoeff b)) := by
    have h : Continuous fun p : ℝ => directCoeff b * (1 - p) ^ (circuit b m T).numOps := by
      fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hup : Tendsto (fun p : ℝ => directCoeff b + K * p) (𝓝[>] 0) (𝓝 (directCoeff b)) := by
    have h : Continuous fun p : ℝ => directCoeff b + K * p := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p ∧ p ≤ 1 / 62720 := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 62720)] with p hp using hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hev] with p hp
    rw [le_div_iff₀ hp.1]
    refine le_trans (le_of_eq (by ring)) (le_postselectedFail hp.1 hp.2 (by omega) r (hdec p hp.1))
  · filter_upwards [hev] with p hp
    rw [div_le_iff₀ hp.1]
    refine (postselectedFail_le_quadratic hp.1 hp.2 hm hr (hdec p hp.1)).trans (le_of_eq (by ring))

/-- **The coefficient of `p` given acceptance** is the same. -/
theorem tendsto_acceptedFailRate_div (hm : 3 ≤ m) {r : ℕ} (hr : 3 ≤ r)
    {dec : ℝ → Decoder (injProblem b m T)} (hdec : ∀ p, 0 < p → IsInjectionDecoder p (dec p)) :
    Tendsto (fun p => acceptedFailRate p r (dec p) / p) (𝓝[>] 0) (𝓝 (directCoeff b)) := by
  have hrej : Tendsto (fun p => rejectedInjection b m T p r) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun p : ℝ => 231 * ((r : ℝ) * (r + 1)) * p := by fun_prop
    have hup : Tendsto (fun p : ℝ => 231 * ((r : ℝ) * (r + 1)) * p) (𝓝[>] 0) (𝓝 0) := by
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p ∧ p ≤ 1 := by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with p hp using hp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hev] with p hp
      have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.1.le hp.1.le)
        fun n => (strength_self p n).le.trans hp.2
      exact Finset.sum_nonneg fun Φ _ => hw.nonneg Φ
    · filter_upwards [hev] with p hp using rejectedInjection_le hp.1 hp.2 (by omega) r
  have h := (tendsto_postselectedFail_div hm hr hdec).div
    (tendsto_const_nhds.sub hrej : Tendsto (fun p => 1 - rejectedInjection b m T p r) _ (𝓝 (1 - 0)))
    (by norm_num)
  rw [sub_zero, div_one] at h
  refine h.congr fun p => ?_
  simp only [Pi.div_apply, acceptedFailRate]
  exact div_right_comm _ _ _

end FowlerCircuit
