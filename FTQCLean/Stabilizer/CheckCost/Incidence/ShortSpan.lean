/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.IncidenceAlternative
import FTQCLean.Stabilizer.CheckCost.Incidence.LocalHamming

/-!
# The local price of the span of short checks

If the short checks have rank at least `k`, at most `k * w`
sites suffice to support `k` independent checks of weight at most
`w` in total span. Erasing that patch leaves a second family
whose packing cost gets multiplied by `2^k`. These statements
are independent of the long generators and their number.
-/

open Finset Module

namespace Symp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Submodule F2 (Symp ι F2)}
  {G : Finset (Finset ι)} {k w t d L v : ℕ}

/-- All possibly dependent checks through weight `w` generate
this subspace. -/
noncomputable def shortSpan (U : Submodule F2 (Symp ι F2)) (w : ℕ) :=
  Submodule.span F2 {z | z ∈ U ∧ weight z ≤ w}

omit [DecidableEq ι] in
theorem mem_shortSpan {z : Symp ι F2} (h : z ∈ U) (hw : weight z ≤ w) :
    z ∈ shortSpan U w := Submodule.subset_span ⟨h, hw⟩

omit [DecidableEq ι] in
theorem short_patch (hk : k ≤ finrank F2 (shortSpan U w)) :
    ∃ R : Finset ι, #R ≤ k * w ∧ k ≤ localRank U R := by
  classical
  induction k with
  | zero => exact ⟨∅, by simp, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨R, hs, hr⟩ := ih (by omega)
    by_cases hh : k < localRank U R
    · exact ⟨R, hs.trans (Nat.mul_le_mul_right w (Nat.le_succ k)), hh⟩
    let V := U ⊓ supported (R : Set ι)
    have hx : ¬shortSpan U w ≤ V := by
      intro h
      have he : finrank F2 (shortSpan U w) ≤ localRank U R := Submodule.finrank_mono h
      omega
    rw [shortSpan, Submodule.span_le] at hx
    obtain ⟨z, hz, he⟩ := Set.not_subset.mp hx
    obtain ⟨hu, hw⟩ := hz
    refine ⟨R ∪ z.support, (card_union_le _ _).trans ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact Nat.add_le_add hs hw
    have hlt : V < U ⊓ supported ((R ∪ z.support : Finset ι) : Set ι) := by
      refine lt_of_le_not_ge (inf_le_inf_left _ (supported_mono
        (coe_subset.mpr subset_union_left))) ?_
      exact fun h => he (h ⟨hu, mem_supported_iff.mpr (coe_subset.mpr subset_union_right)⟩)
    exact Nat.succ_le_of_lt (hr.trans_lt (Submodule.finrank_lt_finrank_of_lt hlt))

omit [Fintype ι] in
theorem away_rank_patch [Finite ι] (U : Submodule F2 (Symp ι F2)) (R : Finset ι) :
    finrank F2 (U.map (away R)) + localRank U R ≤ finrank F2 U := by
  have hk : (supported (R : Set ι) : Submodule F2 (Symp ι F2)) ≤ LinearMap.ker (away R) := by
    intro z hz
    rw [LinearMap.mem_ker]
    have he (i) (hi : i ∉ R) := mem_supported.mp hz i hi
    funext j
    rcases j with i | i <;> by_cases hi : i ∈ R
    · simp [away, hi]
    · simp [away, hi, (he i hi).1]
    · simp [away, hi]
    · simp [away, hi, (he i hi).2]
  have h := U.finrank_map_add_finrank_inf_ker (away R)
  exact (Nat.add_le_add_left (Submodule.finrank_mono (inf_le_inf_left U hk)) _).trans_eq h

/-- A rank penalty even if the family omits some single faults. -/
theorem SeparatesSupports.short_price (h : SeparatesSupports U G)
    (ht : ∀ A ∈ G, #A ≤ t) (hd : IncidenceLE G d)
    (hk : k ≤ finrank F2 (shortSpan U w)) (hv : v + k * w * d ≤ labelCount G)
    (hc : 3 ^ t * v + 2 ^ L * (L * (2 * t * d)) ≤ 2 ^ L * v) :
    2 ^ k * v ≤ 2 ^ finrank F2 U := by
  obtain ⟨R, hr, he⟩ := short_patch hk
  have hh := away_rank_patch U R
  have hl : v ≤ labelCount (G.filter (Disjoint · R)) := Nat.le_of_add_le_add_right
    (hv.trans ((hd.remove R).trans (Nat.add_le_add_left (Nat.mul_le_mul_right d hr) _)))
  have hw := (h.away R).target (fun A ha => ht A (mem_filter.mp ha).1)
    (hd.mono (filter_subset _ _)) hl hc
  refine (Nat.mul_le_mul_left _ hw).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Symp
