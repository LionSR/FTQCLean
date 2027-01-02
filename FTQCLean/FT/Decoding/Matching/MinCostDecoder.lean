/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls.Decoders

/-!
# Minimum-cost decoders

A minimum-weight decoder returns a correction with the fewest faults. When the faults have unequal
rates, a decoder should minimize a *cost* `∑ c μ` over the faults `μ` of the correction, usually
with `c μ = -log (rate of μ)`. For matching decoders this is minimum-weight perfect matching with
weighted edges (Dennis–Kitaev–Landahl–Preskill `quant-ph/0110143`, Section V;
Wang–Fowler–Hollenberg `1009.3686`).

## Main definitions

* `F2.cost c f`: the total cost of the support of `f`.
* `Decoder.IsMinCost c dec`: the correction has the right syndrome and the least cost.
* `DistProblem.minCostDecoder`: such a decoder.

## Main statements

* `Decoder.IsMinCost.cost_le_two_mul`: every closed part `s` of the residual error has at least half
  of its cost on faults that occurred.
-/

open Finset Matrix

/-- The total cost of the support of `f`. -/
def F2.cost {ι : Type*} [Fintype ι] (c : ι → ℝ) (f : ι → F2) : ℝ :=
  ∑ i, if f i = 0 then 0 else c i

namespace Decoder

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] {P : DistProblem Con Obs ι}

/-- A decoder is **minimum-cost** for the costs `c` if its correction has the measured syndrome and
no other vector with this syndrome costs less. -/
def IsMinCost (c : ι → ℝ) (dec : Decoder P) : Prop :=
  dec.IsConsistent ∧
    ∀ f e : ι → F2, P.H *ᵥ e = P.H *ᵥ f → F2.cost c (dec.decode (P.H *ᵥ f)) ≤ F2.cost c e

/-- **Half of the cost of a closed part of the residual error lies on faults.** If `s` is a set of
coordinates of the residual error `f + dec (H f)` with vanishing syndrome, then `s` costs at most
twice as much as its part in the support of `f`. -/
theorem IsMinCost.cost_le_two_mul [DecidableEq ι] {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    {dec : Decoder P} (hdec : dec.IsMinCost c) (f : ι → F2) {s : Finset ι}
    (hs : ∀ i ∈ s, f i + dec.decode (P.H *ᵥ f) i ≠ 0) (hH : P.H *ᵥ F2.indicator s = 0) :
    ∑ i ∈ s, c i ≤ 2 * ∑ i ∈ s with f i ≠ 0, c i := by
  set g := dec.decode (P.H *ᵥ f)
  have hle : F2.cost c g ≤ F2.cost c (g + F2.indicator s) :=
    hdec.2 f _ (by rw [mulVec_add, hdec.1 f, hH, add_zero])
  have hpt : ∀ i, (if (g + F2.indicator s) i = 0 then 0 else c i) ≤
      (if g i = 0 then 0 else c i) +
        ((if i ∈ s then (if f i ≠ 0 then 2 * c i else 0) else 0) - if i ∈ s then c i else 0) := by
    intro i
    have hci := hc i
    by_cases hi : i ∈ s
    · have hne := hs i hi
      simp only [Pi.add_apply, F2.indicator_apply, hi, ite_true]
      rcases F2.eq_zero_or_eq_one (f i) with hf | hf <;>
        rcases F2.eq_zero_or_eq_one (g i) with hg | hg
      · exact absurd (by rw [hf]; simpa using hg) hne
      · simp [hf, hg, CharTwo.add_self_eq_zero]
      · simp only [hf, hg, zero_add, one_ne_zero, ite_false, ite_true, ne_eq, not_false_eq_true]
        linarith
      · exact absurd (by rw [hf]; rw [hg]; exact CharTwo.add_self_eq_zero _) hne
    · simp [F2.indicator_apply, hi]
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hpt i
  rw [sum_add_distrib, sum_sub_distrib] at hsum
  simp only [sum_ite_mem, univ_inter] at hsum
  have h2 : ∑ i ∈ s, (if f i ≠ 0 then 2 * c i else 0) = 2 * ∑ i ∈ s with f i ≠ 0, c i := by
    rw [← sum_filter, mul_sum]
  rw [h2] at hsum
  have := hle.trans hsum
  change F2.cost c g ≤ F2.cost c g + _ at this
  linarith

end Decoder

open Classical in
/-- A minimum-cost decoder. -/
noncomputable def DistProblem.minCostDecoder {Con Obs ι : Type*} [Fintype Con] [Fintype Obs]
    [Fintype ι] (P : DistProblem Con Obs ι) (c : ι → ℝ) : Decoder P where
  decode σ := if h : (univ.filter fun e : ι → F2 => P.H *ᵥ e = σ).Nonempty then
    (exists_min_image _ (F2.cost c) h).choose else 0

theorem DistProblem.isMinCost_minCostDecoder {Con Obs ι : Type*} [Fintype Con] [Fintype Obs]
    [Fintype ι] (P : DistProblem Con Obs ι) (c : ι → ℝ) : (P.minCostDecoder c).IsMinCost c := by
  classical
  have key : ∀ f : ι → F2, P.H *ᵥ (P.minCostDecoder c).decode (P.H *ᵥ f) = P.H *ᵥ f ∧
      ∀ e, P.H *ᵥ e = P.H *ᵥ f →
        F2.cost c ((P.minCostDecoder c).decode (P.H *ᵥ f)) ≤ F2.cost c e := by
    intro f
    have h : (univ.filter fun e : ι → F2 => P.H *ᵥ e = P.H *ᵥ f).Nonempty := ⟨f, by simp⟩
    have hs := (exists_min_image _ (F2.cost c) h).choose_spec
    simp only [DistProblem.minCostDecoder, dite_eq_left h]
    exact ⟨(mem_filter.1 hs.1).2, fun e he => hs.2 e (by simpa using he)⟩
  exact ⟨fun f => (key f).1, fun f e he => (key f).2 e he⟩
