/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
# The inclusion-exclusion identity of Claim 15.8

In the proof of Lemma 15.7 (Gottesman, Section 15.8.3) the fault-path operators `W_Ω` are
indexed by sets `Ω` of locations, and two kinds of sums of them appear:

* the superset sums `E_Υ = ∑_{P ⊇ Υ} W_P` (the operators that the noise assumption bounds), and
* for a subcircuit `C` and `Φ ⊆ C`, `V_{C,Φ} = ∑_{Ω ∩ C = Φ} W_Ω` (eq. (15.68)): the fault paths
  whose faults inside `C` are exactly those of `Φ`.

**Claim 15.8** (eq. (15.74)) writes `V_{C,Ξ}` for `Ξ ⊆ C` as an alternating sum of superset sums:
`V_{C,Ξ} = ∑_{s=0}^{|C|-|Ξ|} (-1)^s ∑_{Φ ⊆ C, Φ ∩ Ξ = ∅, |Φ| = s} E_{Φ ∪ Ξ}`. The identity is
purely combinatorial; it holds for operators with values in any additive commutative group.
The bound it is used for is `AmplitudeRep.hasRep_indicator` of
`FTQCLean.FT.Hamiltonian.NonMarkovian.LevelReduction`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, eqs. (15.68), (15.74)-(15.78) (Claim 15.8).

## Main statements

* `AmplitudeRep.sum_inter_eq_sum_powerset_sdiff`: `V_{C,Ξ}` as a signed sum over `Φ ⊆ C \ Ξ`.
* `AmplitudeRep.sum_inter_eq_alternating`: Claim 15.8, eq. (15.74), in the book's form.
-/

open Finset

namespace AmplitudeRep

variable {Loc M : Type*} [Fintype Loc] [DecidableEq Loc] [AddCommGroup M]

omit [Fintype Loc] in
/-- The signed count behind eq. (15.78): for `Ξ ⊆ C`, the sum of `(-1) ^ |Φ|` over the sets
`Φ ⊆ C \ Ξ` with `Φ ∪ Ξ ⊆ Ω` is `1` when `Ω ∩ C = Ξ` and `0` otherwise. -/
theorem sum_powerset_sdiff_neg_one_pow {C Ξ : Finset Loc} (hΞ : Ξ ⊆ C) (Ω : Finset Loc) :
    (∑ Φ ∈ (C \ Ξ).powerset, if Φ ∪ Ξ ⊆ Ω then (-1 : ℤ) ^ #Φ else 0) =
      if Ω ∩ C = Ξ then 1 else 0 := by
  by_cases hΞΩ : Ξ ⊆ Ω
  · have hcond : ∀ Φ : Finset Loc, (Φ ∪ Ξ ⊆ Ω ↔ Φ ⊆ Ω) := fun Φ => by
      rw [union_subset_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, hΞΩ⟩⟩
    simp_rw [hcond]
    rw [← sum_filter, show (C \ Ξ).powerset.filter (· ⊆ Ω) = (C \ Ξ ∩ Ω).powerset by
      ext Φ; simp [subset_inter_iff], sum_powerset_neg_one_pow_card]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h
      ext x
      simp only [mem_inter]
      constructor
      · rintro ⟨hxΩ, hxC⟩
        by_contra hxΞ
        have hx : x ∈ C \ Ξ ∩ Ω := mem_inter.2 ⟨mem_sdiff.2 ⟨hxC, hxΞ⟩, hxΩ⟩
        rw [h] at hx
        exact notMem_empty x hx
      · intro hx
        exact ⟨hΞΩ hx, hΞ hx⟩
    · intro h
      ext x
      simp only [mem_inter, mem_sdiff, notMem_empty, iff_false]
      rintro ⟨⟨hxC, hxΞ⟩, hxΩ⟩
      exact hxΞ (h ▸ mem_inter.2 ⟨hxΩ, hxC⟩)
  · have h0 : ∀ Φ ∈ (C \ Ξ).powerset, (if Φ ∪ Ξ ⊆ Ω then (-1 : ℤ) ^ #Φ else 0) = 0 :=
      fun Φ _ => ite_eq_right fun h => hΞΩ ((union_subset_iff.1 h).2)
    rw [sum_eq_zero h0, ite_eq_right]
    rintro h
    exact hΞΩ (h ▸ inter_subset_left)

/-- **Claim 15.8**, unsorted form (Gottesman, eqs. (15.74)-(15.78)): for `Ξ ⊆ C`,
`∑_{Ω ∩ C = Ξ} W_Ω = ∑_{Φ ⊆ C \ Ξ} (-1) ^ |Φ| E_{Φ ∪ Ξ}`, where `E_Υ = ∑_{P ⊇ Υ} W_P`. -/
theorem sum_inter_eq_sum_powerset_sdiff (W : Finset Loc → M) {C Ξ : Finset Loc}
    (hΞ : Ξ ⊆ C) :
    ∑ Ω with Ω ∩ C = Ξ, W Ω =
      ∑ Φ ∈ (C \ Ξ).powerset, (-1 : ℤ) ^ #Φ • ∑ P with Φ ∪ Ξ ⊆ P, W P := by
  simp_rw [sum_filter, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun Ω _ => ?_
  have hterm : ∀ Φ ∈ (C \ Ξ).powerset, ((-1 : ℤ) ^ #Φ • if Φ ∪ Ξ ⊆ Ω then W Ω else 0) =
      (if Φ ∪ Ξ ⊆ Ω then (-1 : ℤ) ^ #Φ else 0) • W Ω := fun Φ _ => by
    split_ifs <;> simp
  rw [sum_congr rfl hterm, ← sum_smul, sum_powerset_sdiff_neg_one_pow hΞ]
  split_ifs <;> simp

/-- **Claim 15.8** (Gottesman, Section 15.8.3, eq. (15.74)): for a subcircuit `C` and `Ξ ⊆ C`,
with `V_{C,Ξ} = ∑_{Ω ∩ C = Ξ} W_Ω` (eq. (15.68)) and `E_Υ = ∑_{P ⊇ Υ} W_P`,
`V_{C,Ξ} = ∑_{s=0}^{|C|-|Ξ|} (-1)^s ∑_{Φ ⊆ C, Φ ∩ Ξ = ∅, |Φ| = s} E_{Φ ∪ Ξ}`. -/
theorem sum_inter_eq_alternating (W : Finset Loc → M) {C Ξ : Finset Loc} (hΞ : Ξ ⊆ C) :
    ∑ Ω with Ω ∩ C = Ξ, W Ω =
      ∑ s ∈ range (#C - #Ξ + 1), (-1 : ℤ) ^ s •
        ∑ Φ ∈ C.powerset with Disjoint Φ Ξ ∧ #Φ = s, ∑ P with Φ ∪ Ξ ⊆ P, W P := by
  rw [sum_inter_eq_sum_powerset_sdiff W hΞ]
  have hset : ∀ s, C.powerset.filter (fun Φ => Disjoint Φ Ξ ∧ #Φ = s) =
      (C \ Ξ).powerset.filter (fun Φ => #Φ = s) := fun s => by
    ext Φ
    simp only [mem_filter, mem_powerset, subset_sdiff, and_assoc]
  simp_rw [hset, smul_sum]
  have hmaps : ∀ Φ ∈ (C \ Ξ).powerset, #Φ ∈ range (#C - #Ξ + 1) := fun Φ hΦ => by
    rw [mem_range, Nat.lt_succ_iff, ← card_sdiff_of_subset hΞ]
    exact card_le_card (mem_powerset.1 hΦ)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun s _ => sum_congr rfl fun Φ hΦ => ?_
  rw [(mem_filter.1 hΦ).2]

end AmplitudeRep
