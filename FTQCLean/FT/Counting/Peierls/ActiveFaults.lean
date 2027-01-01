/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls
import FTQCLean.FT.Noise.Models.Pushforward

/-!
# The logical failure bound with the number of active faults

The bound `Decoder.IsClusterHalving.prob_logicalFail_le` for the probability of a logical failure is
proportional to the number of coordinates of the decoding problem. A coordinate whose columns in `H`
and `L` are zero does not take part in a logical failure. We prove the bound with the number of the
other coordinates. For a circuit, this replaces the number of all possible faults by the number of
faults at the operations of the circuit, its spacetime volume.

## Main statements

* `Decoder.IsClusterHalving.prob_logicalFail_le_of_active`: the bound for the logical failure.
-/

open Matrix Finset

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
  {P : DistProblem Con Obs ι}

/-- A connected component of a nontrivial logical operator consists of active coordinates. -/
theorem DistProblem.IsLogical.subset_of_isConnectedFinset {A : Finset ι}
    (hA : ∀ i ∉ A, (∀ k, P.H k i = 0) ∧ ∀ o, P.L o i = 0) {e : ι → F2} {C : Finset ι}
    (hconn : P.adjGraph.IsConnectedFinset C)
    (hlog : P.IsLogical (F2.restrict C e)) : C ⊆ A := by
  intro v hv
  by_contra hvA
  obtain ⟨hH, hL⟩ := hA v hvA
  have hsingle : ∀ u ∈ C, u = v := by
    intro u hu
    by_contra hne
    obtain ⟨p⟩ := hconn.preconnected ⟨v, hv⟩ ⟨u, hu⟩
    cases p with
    | nil => exact hne rfl
    | cons h _ =>
      obtain ⟨-, k, hk, -⟩ := h
      exact hk (hH k)
  refine hlog.2 (funext fun o => ?_)
  rw [Pi.zero_apply, mulVec, dotProduct]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ C
  · rw [hsingle i hi, hL, zero_mul]
  · rw [F2.restrict_apply, ite_eq_right hi, mul_zero]

/-- **The logical failure bound with active faults**: as in
`Decoder.IsClusterHalving.prob_logicalFail_le`, with the number of coordinates replaced by the
number of coordinates in a set `A` outside of which the columns of `H` and `L` are zero. -/
theorem Decoder.IsClusterHalving.prob_logicalFail_le_of_active {dec : Decoder P}
    (hdec : dec.IsClusterHalving) [DecidableRel P.adjGraph.Adj] {Δ d : ℕ}
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd : P.DistGE d)
    (hd1 : 1 ≤ d) {A : Finset ι} (hA : ∀ i ∉ A, (∀ k, P.H k i = 0) ∧ ∀ o, P.L o i = 0)
    {w : Finset ι → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (#A : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  classical
  set G' : SimpleGraph A := P.adjGraph.induce (A : Set ι) with hG'
  set f : ι → Option A := fun i => if hi : i ∈ A then some ⟨i, hi⟩ else none with hf
  have hfs : ∀ i (a : A), f i = some a ↔ i = a := by
    intro i a
    simp only [hf]
    split_ifs with hi
    · rw [Option.some.injEq, Subtype.ext_iff]
    · simp only [false_iff]
      rintro rfl
      exact hi a.property
  have hrate : linkRate f (fun _ => p) = fun _ => p := by
    funext a
    rw [linkRate, filter_congr fun i _ => hfs i a, filter_eq' univ (a : ι),
      ite_eq_left (mem_univ _), sum_singleton]
  have hw := h.pushWeight f
  rw [hrate] at hw
  have hdeg : ∀ v, (G'.neighborFinset v).card ≤ Δ := fun v => by
    refine le_trans (card_le_card_of_injOn Subtype.val (fun u hu => ?_)
      Subtype.val_injective.injOn) (hΔ v)
    simpa [hG'] using hu
  refine le_trans ?_ ((G'.prob_exists_halfFaulty_connected_le hdeg hΔ1 hd1 hw hr).trans_eq
    (by rw [Fintype.card_coe]))
  rw [sum_pushWeight]
  refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ
  have hfail : P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0 :=
    (mem_filter.1 hΦ).2
  have heLog : P.IsLogical (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) :=
    ⟨by rw [mulVec_add, hdec.1, F2.vec_add_self], hfail⟩
  obtain ⟨C, hC, hconn, hiso, hClog⟩ := P.exists_connected_logical_component heLog
  have hCA := hClog.subset_of_isConnectedFinset hA hconn
  have hmap : ∀ S : Finset ι, #((C ∩ S).subtype (· ∈ A)) = #(C ∩ S) := fun S => by
    rw [← card_map (Function.Embedding.subtype (· ∈ A)), subtype_map,
      filter_true_of_mem fun i hi => hCA (mem_inter.1 hi).1]
  have hcard : #(C.subtype (· ∈ A)) = #C := by simpa using hmap univ
  have hle : d ≤ #C := by
    have h := hd _ hClog
    rwa [F2.hammingNorm_restrict_of_subset hC] at h
  refine mem_filter.2 ⟨mem_univ Φ, C.subtype (· ∈ A), hcard ▸ hle, ?_, ?_⟩
  · let i : G'.induce (C.subtype (· ∈ A) : Set A) ≃g P.adjGraph.induce (C : Set ι) :=
      { toFun := fun x => ⟨x.val.val, mem_subtype.1 x.property⟩
        invFun := fun y => ⟨⟨y.val, hCA y.property⟩, mem_subtype.2 y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact i.connected_iff.2 hconn
  · rw [hcard]
    refine (hdec.2 _ C hC hiso).trans (Nat.mul_le_mul_left 2 ?_)
    rw [F2.support_indicator, ← hmap]
    refine card_le_card fun a ha => ?_
    have ha' := mem_inter.1 (mem_subtype.1 ha)
    exact mem_inter.2 ⟨mem_subtype.2 ha'.1, mem_labelSet.2 ⟨a, ha'.2, (hfs a a).2 rfl⟩⟩
