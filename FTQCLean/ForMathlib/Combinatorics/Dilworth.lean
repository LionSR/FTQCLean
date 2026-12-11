/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Antichain
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Dilworth's and Mirsky's theorems

Let `S` be a finite subset of a partial order.

**Theorems.**

* **Dilworth** (`Dilworth.exists_chain_partition`). If every antichain in `S` has at most `k`
  elements, then `S` is the disjoint union of at most `k` chains.
* **Mirsky** (`Dilworth.exists_antichain_partition`). If every chain in `S` has at most `k`
  elements, then `S` is the disjoint union of at most `k` antichains.

**Proof of Dilworth** (Galvin). Induct on `|S|`. Remove a maximal element `a`; let `w` be the
width of `S' = S \ {a}` and partition `S'` into `w` chains `Cᵢ`. Every `w`-antichain of `S'` meets
every `Cᵢ` (`Dilworth.exists_mem_inter`). Let `xᵢ` be the largest element of `Cᵢ` lying in some
`w`-antichain; the `xᵢ` form an antichain. If `a` is above no `xᵢ`, then `{xᵢ} ∪ {a}` is an
antichain, so `w < k`, and we add the chain `{a}`. Otherwise `a > xᵢ` for some `i`; the chain
`K = {a} ∪ {z ∈ Cᵢ : z ≤ xᵢ}` meets every `w`-antichain of `S'`, so `S \ K` has width less than
`w`, and we add `K` to a partition of `S \ K`.

**Proof of Mirsky.** Remove the maximal elements of `S`, an antichain; every chain of the rest
extends by a maximal element, so the rest has chains of size at most `k - 1`.

## References

* R. P. Dilworth, *A decomposition theorem for partially ordered sets*, Ann. of Math. 51 (1950).
* F. Galvin, *A proof of Dilworth's chain decomposition theorem*, Amer. Math. Monthly 101 (1994).
* L. Mirsky, *A dual of Dilworth's decomposition theorem*, Amer. Math. Monthly 78 (1971).
-/

open Finset

namespace Dilworth

variable {α : Type*} [PartialOrder α]

/-- An antichain meets a chain in at most one point. -/
theorem eq_of_mem_antichain_chain {A c : Finset α} (hA : IsAntichain (· ≤ ·) (A : Set α))
    (hc : IsChain (· ≤ ·) (c : Set α)) {x y : α} (hxA : x ∈ A) (hyA : y ∈ A) (hxc : x ∈ c)
    (hyc : y ∈ c) : x = y := by
  by_contra hxy
  rcases hc hxc hyc hxy with h | h
  · exact hA hxA hyA hxy h
  · exact hA hyA hxA (Ne.symm hxy) h

theorem card_inter_le_one [DecidableEq α] {A c : Finset α}
    (hA : IsAntichain (· ≤ ·) (A : Set α)) (hc : IsChain (· ≤ ·) (c : Set α)) :
    #(A ∩ c) ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  rw [mem_inter] at hx hy
  exact eq_of_mem_antichain_chain hA hc hx.1 hy.1 hx.2 hy.2

/-- A partition of `S` into chains. -/
structure IsChainPartition (S : Finset α) (C : Finset (Finset α)) : Prop where
  chain : ∀ c ∈ C, IsChain (· ≤ ·) (c : Set α)
  disj : (C : Set (Finset α)).PairwiseDisjoint id
  mem_iff : ∀ x, x ∈ S ↔ ∃ c ∈ C, x ∈ c

theorem IsChainPartition.subset {S : Finset α} {C : Finset (Finset α)}
    (h : IsChainPartition S C) {c : Finset α} (hc : c ∈ C) : c ⊆ S :=
  fun x hx => (h.mem_iff x).mpr ⟨c, hc, hx⟩

theorem IsChainPartition.exists_mem {S : Finset α} {C : Finset (Finset α)}
    (h : IsChainPartition S C) {x : α} (hx : x ∈ S) : ∃ c ∈ C, x ∈ c :=
  (h.mem_iff x).mp hx

/-- An antichain of `S` has at most as many points as a chain partition has parts. -/
theorem card_le_card_of_partition {S : Finset α} {C : Finset (Finset α)}
    (h : IsChainPartition S C) {A : Finset α} (hAS : A ⊆ S)
    (hA : IsAntichain (· ≤ ·) (A : Set α)) : #A ≤ #C := by
  classical
  calc #A ≤ #(C.biUnion fun c => A ∩ c) := card_le_card fun x hx => by
        obtain ⟨c, hc, hxc⟩ := h.exists_mem (hAS hx)
        exact mem_biUnion.mpr ⟨c, hc, mem_inter.mpr ⟨hx, hxc⟩⟩
    _ ≤ ∑ c ∈ C, #(A ∩ c) := card_biUnion_le
    _ ≤ ∑ _c ∈ C, 1 := sum_le_sum fun c hc => card_inter_le_one hA (h.chain c hc)
    _ = #C := by simp

/-- An antichain with as many points as the parts of a chain partition meets every part. -/
theorem exists_mem_inter {S : Finset α} {C : Finset (Finset α)}
    (h : IsChainPartition S C) {A : Finset α} (hAS : A ⊆ S)
    (hA : IsAntichain (· ≤ ·) (A : Set α)) (hcard : #C ≤ #A) {c : Finset α} (hc : c ∈ C) :
    ∃ z ∈ A, z ∈ c := by
  classical
  by_contra! hno
  have hsub : IsChainPartition (S \ c) (C.erase c) := by
    refine ⟨fun c' hc' => h.chain c' (mem_of_mem_erase hc'), h.disj.subset (by simp), ?_⟩
    intro x
    simp only [mem_erase, mem_sdiff]
    constructor
    · rintro ⟨hxS, hxc⟩
      obtain ⟨c', hc', hxc'⟩ := h.exists_mem hxS
      exact ⟨c', ⟨fun he => hxc (he ▸ hxc'), hc'⟩, hxc'⟩
    · rintro ⟨c', ⟨hne, hc'⟩, hx⟩
      refine ⟨h.subset hc' hx, fun hxc => hne ?_⟩
      exact h.disj.elim hc' hc (not_disjoint_iff.mpr ⟨x, hx, hxc⟩)
  have := card_le_card_of_partition hsub (fun x hx => mem_sdiff.mpr ⟨hAS hx, hno x hx⟩) hA
  rw [card_erase_of_mem hc] at this
  have : 0 < #C := card_pos.mpr ⟨c, hc⟩
  omega

/-- **Dilworth's theorem.** -/
theorem exists_chain_partition (S : Finset α) (k : ℕ)
    (hk : ∀ A ⊆ S, IsAntichain (· ≤ ·) (A : Set α) → #A ≤ k) :
    ∃ C : Finset (Finset α), #C ≤ k ∧ IsChainPartition S C := by
  classical
  induction S using Finset.strongInduction generalizing k with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, ⟨by simp, by simp, fun x => by simp⟩⟩
  obtain ⟨a, haS, hamax⟩ := S.exists_maximal hne
  set S' := S.erase a
  have hS'S : S' ⊆ S := erase_subset a S
  -- the width of `S'`
  set ants : Finset (Finset α) :=
    S'.powerset.filter fun A : Finset α => IsAntichain (· ≤ ·) (A : Set α)
  set w := ants.sup card
  have hw : ∀ A ⊆ S', IsAntichain (· ≤ ·) (A : Set α) → #A ≤ w := fun A hA hanti =>
    le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hA, hanti⟩)
  obtain ⟨A₀, hA₀mem, hA₀w⟩ := exists_mem_eq_sup ants
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩ card
  change w = #A₀ at hA₀w
  obtain ⟨hA₀S', hA₀anti⟩ := mem_filter.mp hA₀mem
  rw [mem_powerset] at hA₀S'
  have hwk : w ≤ k := by
    rw [hA₀w]; exact hk A₀ (hA₀S'.trans hS'S) hA₀anti
  obtain ⟨C', hC'w, hC'⟩ := ih S' (erase_ssubset haS) w hw
  have hC'eq : #C' = w := le_antisymm hC'w (hA₀w ▸ card_le_card_of_partition hC' hA₀S' hA₀anti)
  -- `T c`: the points of `c` lying in a `w`-antichain of `S'`
  set T : Finset α → Finset α := fun c =>
    c.filter fun z => ∃ A ⊆ S', IsAntichain (· ≤ ·) (A : Set α) ∧ #A = w ∧ z ∈ A
  have hTne : ∀ c ∈ C', (T c).Nonempty := by
    intro c hc
    obtain ⟨z, hzA, hzc⟩ := exists_mem_inter hC' hA₀S' hA₀anti (by omega) hc
    exact ⟨z, mem_filter.mpr ⟨hzc, A₀, hA₀S', hA₀anti, hA₀w.symm, hzA⟩⟩
  -- `x c`: the largest element of `T c`
  have hxex : ∀ c ∈ C', ∃ x ∈ T c, ∀ z ∈ T c, z ≤ x := by
    intro c hc
    obtain ⟨x, hxT, hxmax⟩ := (T c).exists_maximal (hTne c hc)
    refine ⟨x, hxT, fun z hz => ?_⟩
    have hxc := (mem_filter.mp hxT).1
    have hzc := (mem_filter.mp hz).1
    by_cases hzx : z = x
    · exact hzx.le
    rcases hC'.chain c hc hzc hxc hzx with h | h
    · exact h
    · exact hxmax hz h
  have : Nonempty α := ⟨a⟩
  choose! x hxT hxmax using hxex
  have hxc : ∀ c ∈ C', x c ∈ c := fun c hc => (mem_filter.mp (hxT c hc)).1
  have hxS' : ∀ c ∈ C', x c ∈ S' := fun c hc => hC'.subset hc (hxc c hc)
  -- the `x c` form an antichain
  have hxanti : ∀ c ∈ C', ∀ c' ∈ C', x c ≤ x c' → x c = x c' := by
    intro c hc c' hc' hle
    obtain ⟨-, A', hA'S, hA'anti, hA'w, hxA'⟩ := mem_filter.mp (hxT c' hc')
    obtain ⟨y, hyA', hyc⟩ := exists_mem_inter hC' hA'S hA'anti (by omega) hc
    have hyT : y ∈ T c := mem_filter.mpr ⟨hyc, A', hA'S, hA'anti, hA'w, hyA'⟩
    have hyx : y ≤ x c' := (hxmax c hc y hyT).trans hle
    by_contra hne
    by_cases hy : y = x c'
    · exact hne (le_antisymm hle (hy ▸ hxmax c hc y hyT))
    · exact hA'anti hyA' hxA' hy hyx
  have hxinj : ∀ c ∈ C', ∀ c' ∈ C', x c = x c' → c = c' := by
    intro c hc c' hc' h
    by_contra hne
    exact (Finset.disjoint_left.mp (hC'.disj hc hc' hne)) (hxc c hc) (h ▸ hxc c' hc')
  by_cases hbelow : ∃ c ∈ C', x c < a
  · -- remove the chain `K = {a} ∪ {z ∈ c₀ : z ≤ x c₀}`
    obtain ⟨c₀, hc₀, hxa⟩ := hbelow
    set K := insert a (c₀.filter fun z => z ≤ x c₀)
    have hK : IsChain (· ≤ ·) (K : Set α) := by
      intro y hy z hz hyz
      simp only [K, coe_insert, coe_filter, Set.mem_insert_iff, Set.mem_ofPred_eq] at hy hz
      rcases hy with rfl | ⟨hyc, hyx⟩ <;> rcases hz with rfl | ⟨hzc, hzx⟩
      · exact absurd rfl hyz
      · exact Or.inr (hzx.trans hxa.le)
      · exact Or.inl (hyx.trans hxa.le)
      · exact hC'.chain c₀ hc₀ hyc hzc hyz
    have hKS : K ⊆ S := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact haS
      · exact hS'S (hC'.subset hc₀ (mem_filter.mp hy).1)
    have hw1 : ∀ A ⊆ S \ K, IsAntichain (· ≤ ·) (A : Set α) → #A ≤ w - 1 := by
      intro A hA hanti
      have hAS' : A ⊆ S' := fun y hy => mem_erase.mpr
        ⟨fun h => (mem_sdiff.mp (hA hy)).2 (h ▸ mem_insert_self _ _), (mem_sdiff.mp (hA hy)).1⟩
      have hle := hw A hAS' hanti
      by_contra hgt
      have hAw : #A = w := by omega
      obtain ⟨z, hzA, hzc⟩ := exists_mem_inter hC' hAS' hanti (by omega) hc₀
      have hzT : z ∈ T c₀ := mem_filter.mpr ⟨hzc, A, hAS', hanti, hAw, hzA⟩
      exact (mem_sdiff.mp (hA hzA)).2
        (mem_insert_of_mem (mem_filter.mpr ⟨hzc, hxmax c₀ hc₀ z hzT⟩))
    obtain ⟨C'', hC''w, hC''⟩ := ih (S \ K) (sdiff_ssubset hKS ⟨a, mem_insert_self _ _⟩) _ hw1
    have hKnot : K ∉ C'' := fun h => by
      have := hC''.subset h (mem_insert_self a _)
      exact (mem_sdiff.mp this).2 (mem_insert_self a _)
    refine ⟨insert K C'', ?_, ⟨?_, ?_, ?_⟩⟩
    · have : 0 < #C' := card_pos.mpr ⟨c₀, hc₀⟩
      rw [card_insert_of_notMem hKnot]; omega
    · intro c hc
      rcases mem_insert.mp hc with rfl | hc
      · exact hK
      · exact hC''.chain c hc
    · rw [coe_insert]
      refine hC''.disj.insert fun c hc _ => ?_
      exact Finset.disjoint_left.mpr fun y hyK hyc => (mem_sdiff.mp (hC''.subset hc hyc)).2 hyK
    · intro y
      constructor
      · intro hy
        by_cases hyK : y ∈ K
        · exact ⟨K, mem_insert_self _ _, hyK⟩
        · obtain ⟨c, hc, hyc⟩ := hC''.exists_mem (mem_sdiff.mpr ⟨hy, hyK⟩)
          exact ⟨c, mem_insert_of_mem hc, hyc⟩
      · rintro ⟨c, hc, hyc⟩
        rcases mem_insert.mp hc with rfl | hc
        · exact hKS hyc
        · exact (mem_sdiff.mp (hC''.subset hc hyc)).1
  · -- `{x c} ∪ {a}` is an antichain, so `w < k`
    push Not at hbelow
    have hanti : IsAntichain (· ≤ ·) ((insert a (C'.image x) : Finset α) : Set α) := by
      intro y hy z hz hyz hle
      simp only [coe_insert, coe_image, Set.mem_insert_iff, Set.mem_image, mem_coe] at hy hz
      have hxa : ∀ c ∈ C', x c ≠ a := fun c hc h => by
        have := hxS' c hc; rw [h] at this; exact (notMem_erase a S) this
      rcases hy with rfl | ⟨c, hc, rfl⟩ <;> rcases hz with rfl | ⟨c', hc', rfl⟩
      · exact hyz rfl
      · exact hxa c' hc' (le_antisymm (hamax (hS'S (hxS' c' hc')) hle) hle)
      · exact hbelow c hc (lt_of_le_of_ne hle (hxa c hc))
      · exact hyz (hxanti c hc c' hc' hle)
    have hcard : #(insert a (C'.image x)) = w + 1 := by
      rw [card_insert_of_notMem, card_image_of_injOn (fun c hc c' hc' h => hxinj c hc c' hc' h),
        hC'eq]
      intro h
      obtain ⟨c, hc, hca⟩ := mem_image.mp h
      have := hxS' c hc; rw [hca] at this; exact (notMem_erase a S) this
    have hle := hk _ (insert_subset haS fun y hy => by
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hy; exact hS'S (hxS' c hc)) hanti
    have hanot : {a} ∉ C' := fun h => notMem_erase a S (hC'.subset h (mem_singleton_self a))
    refine ⟨insert {a} C', ?_, ⟨?_, ?_, ?_⟩⟩
    · rw [card_insert_of_notMem hanot]; omega
    · intro c hc
      rcases mem_insert.mp hc with rfl | hc
      · simp [IsChain]
      · exact hC'.chain c hc
    · rw [coe_insert]
      refine hC'.disj.insert fun c hc _ => ?_
      exact disjoint_singleton_left.mpr fun h => notMem_erase a S (hC'.subset hc h)
    · intro y
      constructor
      · intro hy
        by_cases hya : y = a
        · exact ⟨{a}, mem_insert_self _ _, hya ▸ mem_singleton_self a⟩
        · obtain ⟨c, hc, hyc⟩ := hC'.exists_mem (mem_erase.mpr ⟨hya, hy⟩)
          exact ⟨c, mem_insert_of_mem hc, hyc⟩
      · rintro ⟨c, hc, hyc⟩
        rcases mem_insert.mp hc with rfl | hc
        · rw [mem_singleton.mp hyc]; exact haS
        · exact hS'S (hC'.subset hc hyc)

/-- **Mirsky's theorem.** -/
theorem exists_antichain_partition (S : Finset α) (k : ℕ)
    (hk : ∀ c ⊆ S, IsChain (· ≤ ·) (c : Set α) → #c ≤ k) :
    ∃ C : Finset (Finset α), #C ≤ k ∧ (∀ A ∈ C, IsAntichain (· ≤ ·) (A : Set α)) ∧
      (C : Set (Finset α)).PairwiseDisjoint id ∧ ∀ x, x ∈ S ↔ ∃ A ∈ C, x ∈ A := by
  classical
  induction k generalizing S with
  | zero =>
    have hS : S = ∅ := by
      by_contra h
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr h
      have := hk {x} (singleton_subset_iff.mpr hx) (by simp [IsChain])
      simp at this
    subst hS
    exact ⟨∅, by simp, by simp, by simp, fun x => by simp⟩
  | succ k ih =>
    -- the maximal elements form an antichain
    set M := S.filter fun x => ∀ y ∈ S, x ≤ y → y ≤ x
    have hManti : IsAntichain (· ≤ ·) (M : Set α) := by
      intro x hx y hy hxy hle
      simp only [M, coe_filter, Set.mem_ofPred_eq] at hx hy
      exact hxy (le_antisymm hle (hx.2 y hy.1 hle))
    set S' := S \ M
    have hk' : ∀ c ⊆ S', IsChain (· ≤ ·) (c : Set α) → #c ≤ k := by
      intro c hcS hc
      rcases c.eq_empty_or_nonempty with rfl | hne
      · simp
      -- the top of `c` is not maximal in `S`; extend `c` by a maximal element above it
      obtain ⟨t, htc, htmax⟩ := c.exists_maximal hne
      have htS : t ∈ S := (mem_sdiff.mp (hcS htc)).1
      have htM : t ∉ M := (mem_sdiff.mp (hcS htc)).2
      simp only [M, mem_filter, not_and, not_forall] at htM
      obtain ⟨y, hyS, hty, hyt⟩ := htM htS
      obtain ⟨m, hmU, hmmax⟩ := (S.filter fun z => t < z).exists_maximal
        ⟨y, mem_filter.mpr ⟨hyS, lt_of_le_not_ge hty hyt⟩⟩
      obtain ⟨hmS, htm⟩ := mem_filter.mp hmU
      have hmM : m ∈ M := mem_filter.mpr ⟨hmS, fun z hzS hmz =>
        hmmax (mem_filter.mpr ⟨hzS, htm.trans_le hmz⟩) hmz⟩
      have hmc : m ∉ c := fun h => (mem_sdiff.mp (hcS h)).2 hmM
      have hle : ∀ z ∈ c, z ≤ t := by
        intro z hz
        by_cases hzt : z = t
        · exact hzt.le
        rcases hc hz htc hzt with h | h
        · exact h
        · exact htmax hz h
      have hchain : IsChain (· ≤ ·) ((insert m c : Finset α) : Set α) := by
        rw [coe_insert]
        refine hc.insert fun z hz _ => Or.inr ((hle z hz).trans htm.le)
      have := hk (insert m c) (insert_subset hmS (hcS.trans sdiff_subset)) hchain
      rw [card_insert_of_notMem hmc] at this
      omega
    obtain ⟨C', hC'k, hC'anti, hC'disj, hC'mem⟩ := ih S' hk'
    refine ⟨insert M C', (card_insert_le _ _).trans (by omega), ?_, ?_, ?_⟩
    · intro A hA
      rcases mem_insert.mp hA with rfl | hA
      · exact hManti
      · exact hC'anti A hA
    · rw [coe_insert]
      refine hC'disj.insert fun A hA _ => Finset.disjoint_left.mpr fun x hxM hxA => ?_
      exact (mem_sdiff.mp ((hC'mem x).mpr ⟨A, hA, hxA⟩)).2 hxM
    · intro x
      constructor
      · intro hx
        by_cases hxM : x ∈ M
        · exact ⟨M, mem_insert_self _ _, hxM⟩
        · obtain ⟨A, hA, hxA⟩ := (hC'mem x).mp (mem_sdiff.mpr ⟨hx, hxM⟩)
          exact ⟨A, mem_insert_of_mem hA, hxA⟩
      · rintro ⟨A, hA, hxA⟩
        rcases mem_insert.mp hA with rfl | hA
        · exact (mem_filter.mp hxA).1
        · exact (mem_sdiff.mp ((hC'mem x).mpr ⟨A, hA, hxA⟩)).1

end Dilworth
