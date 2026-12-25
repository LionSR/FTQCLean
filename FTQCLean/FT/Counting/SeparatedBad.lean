/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.FractionPeierls

/-!
# Bad events in disjoint regions

Local stochastic noise and several bad events, each decided by the faults in a region of its own.

* `prob_forall_family_le`: if the regions `W i` are disjoint and the event `i` says that some member
  of a family of subsets of `W i` is faulty, then the probability that all events occur is at most
  the product of the enumerators. For independent noise this is the independence of the events and
  the union bound; local stochastic noise gives the same bound.
* `SimpleGraph.prob_forall_dense_le`: the case of connected clusters with a fraction `1/M` of faults
  in `W i`.
-/

open Finset

namespace BadFamily

variable {Ω ι : Type*} [DecidableEq Ω]

/-- **Bad events in disjoint regions.** -/
theorem prob_forall_family_le [Fintype Ω] {w : Finset Ω → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p)) (A : Finset ι) (W : ι → Finset Ω)
    (hW : (A : Set ι).PairwiseDisjoint W) (F : ι → BadFamily Ω)
    (hF : ∀ i ∈ A, ∀ S ∈ F i, S ⊆ W i) :
    ∑ Φ with ∀ i ∈ A, ∃ S ∈ F i, S ⊆ Φ, w Φ ≤ ∏ i ∈ A, (F i).enumerator (fun _ => p) := by
  classical
  -- the union of a choice of members
  set U : (∀ i ∈ A, Finset Ω) → Finset Ω := fun f =>
    A.attach.biUnion fun i => f i.val i.property with hU
  calc ∑ Φ with ∀ i ∈ A, ∃ S ∈ F i, S ⊆ Φ, w Φ
      ≤ ∑ Φ ∈ (A.pi F).biUnion fun f => univ.filter (U f ⊆ ·), w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ
        have h1 := (mem_filter.1 hΦ).2
        choose! S hS hSΦ using h1
        refine mem_biUnion.2 ⟨fun i _ => S i, mem_pi.2 hS, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        exact biUnion_subset.2 fun i _ => hSΦ i.val i.property
    _ ≤ ∑ f ∈ A.pi F, ∑ Φ with U f ⊆ Φ, w Φ :=
        sum_biUnion_le_sum_of_nonneg _ _ _ fun Φ => h.nonneg Φ
    _ ≤ ∑ f ∈ A.pi F, ∏ i ∈ A.attach, ∏ _l ∈ f i.val i.property, p := by
        refine sum_le_sum fun f hf => (h.sum_superset_le (U f)).trans (le_of_eq ?_)
        refine prod_biUnion fun i _ j _ hij => ?_
        have hf' := mem_pi.1 hf
        exact (hW i.property j.property fun h => hij (Subtype.ext h)).mono
          (hF _ i.property _ (hf' _ i.property)) (hF _ j.property _ (hf' _ j.property))
    _ = ∏ i ∈ A, (F i).enumerator (fun _ => p) := by
        unfold enumerator
        rw [prod_sum]

end BadFamily

namespace SimpleGraph

variable {V ι : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **Dense connected clusters in disjoint regions.** In a graph of maximum degree at most `Δ ≥ 1`,
under local stochastic noise of rate `p ≤ q^M` with `r = 2 e Δ q < 1`, let `W i`, `i ∈ A`, be
disjoint sets of at most `m` vertices. The probability that for every `i ∈ A` there is a connected
set `C` of at least `d ≥ 1` vertices with `|C| ≤ M |C ∩ Φ ∩ W i|` is at most
`(m / (e Δ) · r^d / (1 - r)) ^ |A|`. -/
theorem prob_forall_dense_le (G : SimpleGraph V) [DecidableRel G.Adj] {M Δ d m : ℕ} (hM : 1 ≤ M)
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    {w : Finset V → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ M) (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1)
    (A : Finset ι) (W : ι → Finset V) (hW : (A : Set ι).PairwiseDisjoint W)
    (hm : ∀ i ∈ A, #(W i) ≤ m) :
    ∑ Φ with ∀ i ∈ A, ∃ C : Finset V, d ≤ #C ∧ G.IsConnectedFinset C ∧ #C ≤ M * #(C ∩ (Φ ∩ W i)),
        w Φ ≤
      ((m : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * q)) ^ #A := by
  have hmul : 2 * (Real.exp 1 * (Δ : ℝ)) * q = 2 * Real.exp 1 * (Δ : ℝ) * q := by ring
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
  -- the clusters that meet the region, and their faulty subsets in the region
  set 𝒞 : ι → Finset (Finset V) := fun i =>
    univ.filter fun C => d ≤ #C ∧ G.IsConnectedFinset C ∧ (C ∩ W i).Nonempty with h𝒞
  set F : ι → BadFamily V := fun i =>
    (𝒞 i).biUnion fun C => (C ∩ W i).powersetCard ((#C + M - 1) / M) with hF
  have henum : ∀ i ∈ A, (F i).enumerator (fun _ => p) ≤
      (m : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) := by
    intro i hi
    have hsub : F i ⊆ BadFamily.fracBad M (𝒞 i) := by
      refine biUnion_mono fun C _ => ?_
      exact powersetCard_mono inter_subset_left
    have h1 : (F i).enumerator (fun _ => p) ≤
        (BadFamily.fracBad M (𝒞 i)).enumerator (fun _ => p) :=
      sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => prod_nonneg fun _ _ => hp0
    refine h1.trans ?_
    rw [← hmul]
    refine BadFamily.enumerator_fracBad_le hM (𝒞 i) hp0 hq0 hq1 hpq (by positivity)
      (by positivity) (hmul.symm ▸ hr) (fun s hs => ?_) fun C hC => (mem_filter.1 hC).2.1
    have hs1 : 1 ≤ s := hd1.trans hs
    have h2 : ((𝒞 i).filter fun C => #C = s) ⊆ (W i).biUnion fun v =>
        univ.filter fun S : Finset V => #S = s ∧ v ∈ S ∧ G.IsConnectedFinset S := by
      intro C hC
      obtain ⟨hC, hs⟩ := mem_filter.1 hC
      obtain ⟨-, -, hconn, v, hv⟩ := mem_filter.1 hC
      obtain ⟨h3, h4⟩ := mem_inter.1 hv
      exact mem_biUnion.2 ⟨v, h4, mem_filter.2 ⟨mem_univ _, hs, h3, hconn⟩⟩
    calc (#((𝒞 i).filter fun C => #C = s) : ℝ)
        ≤ ∑ v ∈ W i, (#(univ.filter fun S : Finset V =>
            #S = s ∧ v ∈ S ∧ G.IsConnectedFinset S) : ℝ) := by
          exact_mod_cast (card_le_card h2).trans card_biUnion_le
      _ ≤ ∑ _v ∈ W i, (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) :=
          sum_le_sum fun v _ => G.card_connectedFinset_mem_le hΔ v s
      _ = #(W i) * (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ m * (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) := by
          have h5 : (#(W i) : ℝ) ≤ m := by exact_mod_cast hm i hi
          gcongr
      _ = m / (Real.exp 1 * (Δ : ℝ)) * (Real.exp 1 * (Δ : ℝ)) ^ s := by
          conv_rhs => rw [← Nat.sub_add_cancel hs1, pow_succ']
          field_simp
  calc _ ≤ ∑ Φ with ∀ i ∈ A, ∃ S ∈ F i, S ⊆ Φ, w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ
        refine mem_filter.2 ⟨mem_univ _, fun i hi => ?_⟩
        obtain ⟨C, h1, h2, h3⟩ := (mem_filter.1 hΦ).2 i hi
        obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq ((BadFamily.ceil_div_le_iff hM).2 h3)
        have hSW : S ⊆ C ∩ W i := fun x hx => by
          obtain ⟨h4, h5⟩ := mem_inter.1 (hS hx)
          exact mem_inter.2 ⟨h4, (mem_inter.1 h5).2⟩
        have hne : (C ∩ W i).Nonempty := by
          have h4 : 0 < #(C ∩ (Φ ∩ W i)) := by
            by_contra h0
            rw [Nat.eq_zero_of_not_pos h0] at h3
            omega
          exact (card_pos.1 h4).mono (inter_subset_inter_left inter_subset_right)
        refine ⟨S, mem_biUnion.2 ⟨C, mem_filter.2 ⟨mem_univ _, h1, h2, hne⟩,
          mem_powersetCard.2 ⟨hSW, hcard⟩⟩, fun x hx => ?_⟩
        exact (mem_inter.1 (mem_inter.1 (hS hx)).2).1
    _ ≤ ∏ i ∈ A, (F i).enumerator (fun _ => p) := by
        refine BadFamily.prob_forall_family_le h A W hW F fun i _ S hS => ?_
        obtain ⟨C, -, hSC⟩ := mem_biUnion.1 hS
        exact (mem_powersetCard.1 hSC).1.trans inter_subset_right
    _ ≤ ∏ _i ∈ A, _ := prod_le_prod₀ (fun i _ => sum_nonneg fun S _ =>
        prod_nonneg fun _ _ => hp0) henum
    _ = _ := by rw [prod_const]

end SimpleGraph
