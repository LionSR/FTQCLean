/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.Decoder

/-!
# The union-find growth stops after at most `2s` rounds

Delfosse–Nickerson (arXiv:1709.06218v3, proof of Theorem 1) state that the clusters stop growing
after at most `s` rounds of full-edge growth, where `s` is the number of Pauli errors outside the
erasure. With half-edge rounds (`UnionFind.grow`) the bound is `2s`.

The argument: every odd cluster has, by parity, an edge of the error with exactly one end in
the cluster; erased edges are grown from the start, so it is an edge of the error outside the
erasure, and one of its half-edges is grown in this round (`exists_ungrown_of_isOdd`). Hence each
round with an odd cluster grows a new half-edge of the `2s` half-edges of the error outside the
erasure (`grow_iterate_fixed`).

Source: N. Delfosse and N. H. Nickerson, arXiv:1709.06218v3, proof of Theorem 1.
-/

open Finset Peeling

namespace UnionFind

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

omit [DecidableEq E] in
/-- **An odd cluster grows a half-edge of the error.** If the syndrome is the relative boundary
of `z` and a cluster is odd, some half-edge of an edge of the support of `z` at a node of this
cluster is not grown yet. The next round grows it. -/
theorem exists_ungrown_of_isOdd {σ : V → F2} {z : E → F2} (hσ : relBd ends O z = σ)
    {H : Finset (E × Bool)} {p : V ⊕ E} (hodd : IsOdd ends O H σ p) :
    ∃ h : E × Bool, z h.1 ≠ 0 ∧ h ∉ H ∧ ((halfGraph ends H).Reachable p (.inl (endOf ends h)) ∨
      (halfGraph ends H).Reachable p (.inr h.1)) := by
  classical
  by_contra hne
  push Not at hne
  set G := halfGraph ends H
  set W := univ.filter fun v => G.Reachable p (.inl v)
  have hgrown : ∀ h : E × Bool, z h.1 ≠ 0 → (G.Reachable p (.inl (endOf ends h)) ∨
      G.Reachable p (.inr h.1)) → h ∈ H := by
    intro h hz hr
    by_contra hH
    exact hr.elim (hne h hz hH).1 (hne h hz hH).2
  have hclosed : ∀ (e : E) (b : Bool), z e ≠ 0 → endOf ends (e, b) ∈ W →
      endOf ends (e, !b) ∈ W := by
    intro e b hz hb
    have hrb : G.Reachable p (.inl (endOf ends (e, b))) := (mem_filter.1 hb).2
    have h1 : (e, b) ∈ H := hgrown _ hz (Or.inl hrb)
    have hm : G.Reachable p (.inr e) := hrb.trans (adj_of_mem h1).reachable
    have h2 : (e, !b) ∈ H := hgrown _ hz (Or.inr hm)
    exact mem_filter.2 ⟨mem_univ _, hm.trans (adj_of_mem h2).symm.reachable⟩
  have hiff : ∀ e : E, z e ≠ 0 → ((ends e).1 ∈ W ↔ (ends e).2 ∈ W) := fun e hz =>
    ⟨fun h => hclosed e false hz h, fun h => hclosed e true hz h⟩
  have hsum : ∑ v ∈ W, σ v = 0 := by
    rw [← hσ]
    have h1 : ∀ v ∈ W, relBd ends O z v = bd ends z v := fun v hv => by
      rw [relBd_eq_ite]; simp [hodd.1 v (mem_filter.1 hv).2]
    rw [Finset.sum_congr rfl h1]
    simp only [bd_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [← Finset.mul_sum, sum_mark]
    by_cases hz : z e = 0
    · simp [hz]
    by_cases h : (ends e).2 ∈ W
    · simp [(hiff e hz).2 h, h, F2.add_self]
    · simp [mt (hiff e hz).1 h, h]
  have h1 := hodd.2
  change ∑ v ∈ W, σ v = 1 at h1
  rw [hsum] at h1
  exact zero_ne_one h1

/-- The half-edges of the support of `z` not yet grown. -/
def ungrown (z : E → F2) (H : Finset (E × Bool)) : Finset (E × Bool) :=
  (univ.filter (z · ≠ 0)) ×ˢ univ \ H

/-- A round that does not reach a fixed point grows a new half-edge of the error. -/
theorem card_ungrown_grow_lt {σ : V → F2} {z : E → F2} (hσ : relBd ends O z = σ)
    {H : Finset (E × Bool)} (hH : grow ends O σ H ≠ H) :
    #(ungrown z (grow ends O σ H)) < #(ungrown z H) := by
  classical
  have hodd : ∃ p, IsOdd ends O H σ p := by
    by_contra h
    push Not at h
    exact hH (grow_eq_of_forall_not_isOdd h)
  obtain ⟨p, hp⟩ := hodd
  obtain ⟨h, hz, hnot, hr⟩ := exists_ungrown_of_isOdd hσ hp
  have hin : h ∈ grow ends O σ H :=
    Finset.mem_union_right _ (mem_filter.2 ⟨mem_univ _, p, hp, hr⟩)
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, fun heq => ?_⟩)
  · exact Finset.sdiff_subset_sdiff (subset_refl _) (subset_grow σ H)
  · have hmem : h ∈ ungrown z H := by
      simp [ungrown, hz, hnot]
    rw [← heq] at hmem
    exact (Finset.mem_sdiff.1 hmem).2 hin

/-- At most `2 s` half-edges of the error are ungrown at the start, where `s` is the number of
edges of the error outside the erasure. -/
theorem card_ungrown_initHalves_le (z : E → F2) (ε : Finset E) :
    #(ungrown z (initHalves ε)) ≤ 2 * #(univ.filter (z · ≠ 0) \ ε) := by
  have hsub : ungrown z (initHalves ε) ⊆ (univ.filter (z · ≠ 0) \ ε) ×ˢ (univ : Finset Bool) := by
    intro h hh
    simp only [ungrown, initHalves, mem_sdiff, mem_product, mem_filter, mem_univ, true_and,
      and_true] at hh ⊢
    exact ⟨hh.1, hh.2⟩
  calc #(ungrown z (initHalves ε)) ≤ #((univ.filter (z · ≠ 0) \ ε) ×ˢ (univ : Finset Bool)) :=
        Finset.card_le_card hsub
    _ = 2 * #(univ.filter (z · ≠ 0) \ ε) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

theorem iterate_fixed_or_le {σ : V → F2} {z : E → F2} (hσ : relBd ends O z = σ)
    (H : Finset (E × Bool)) (n : ℕ) :
    grow ends O σ ((grow ends O σ)^[n] H) = (grow ends O σ)^[n] H ∨
      #(ungrown z ((grow ends O σ)^[n] H)) + n ≤ #(ungrown z H) := by
  induction n with
  | zero => exact Or.inr (by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · left; rw [h, h]
    · by_cases hfix : grow ends O σ ((grow ends O σ)^[n] H) = (grow ends O σ)^[n] H
      · left; rw [hfix, hfix]
      · right
        have := card_ungrown_grow_lt hσ hfix
        omega

/-- **The growth stops after at most `2 s` rounds** (Delfosse–Nickerson, proof of Theorem 1, in
half-edge rounds): if `z` has `s` edges outside the erasure `ε`, the half-edges after `2 s`
rounds form a fixed point of the growth. -/
theorem grow_iterate_fixed {σ : V → F2} {z : E → F2} (hσ : relBd ends O z = σ) (ε : Finset E) :
    grow ends O σ ((grow ends O σ)^[2 * #(univ.filter (z · ≠ 0) \ ε)] (initHalves ε)) =
      (grow ends O σ)^[2 * #(univ.filter (z · ≠ 0) \ ε)] (initHalves ε) := by
  set n := 2 * #(univ.filter (z · ≠ 0) \ ε)
  rcases iterate_fixed_or_le hσ (initHalves ε) n with h | h
  · exact h
  · by_contra hne
    have h1 := card_ungrown_grow_lt hσ hne
    have h2 := card_ungrown_initHalves_le z ε
    omega

/-- The grown erasure is reached after at most `2 s` rounds. -/
theorem finalHalves_eq_iterate {σ : V → F2} {z : E → F2} (hσ : relBd ends O z = σ)
    (ε : Finset E) :
    finalHalves ends O σ ε =
      (grow ends O σ)^[2 * #(univ.filter (z · ≠ 0) \ ε)] (initHalves ε) := by
  set n := 2 * #(univ.filter (z · ≠ 0) \ ε)
  have hn : n ≤ Fintype.card (E × Bool) := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
    exact Nat.mul_le_mul_left 2 ((Finset.card_le_univ _).trans' (Finset.card_le_card
      Finset.sdiff_subset))
  have hfix : ∀ k, (grow ends O σ)^[k] ((grow ends O σ)^[n] (initHalves ε)) =
      (grow ends O σ)^[n] (initHalves ε) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, grow_iterate_fixed hσ ε]
  unfold finalHalves
  rw [← Nat.sub_add_cancel hn, Function.iterate_add_apply, hfix]

end UnionFind
