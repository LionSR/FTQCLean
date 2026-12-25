/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFindRadius

/-!
# Union-find with a growth schedule: Theorem 1 when only some odd clusters grow

Delfosse–Nickerson (arXiv:1709.06218v3), Section 5, replace step 4 of Algorithm 1 ("grow every
odd cluster") by *weighted growth*, "always growing the cluster with the smallest boundary size".
The source states thresholds for this variant but no correction guarantee. Theorem 1 (`t + 2s < d`)
is `UnionFind.uf_corrects` for the uniform rule.

Here a round grows the odd clusters selected by an arbitrary predicate `C` on the nodes
(`growSome`): the cluster of a node `p` grows when `C p` holds and the cluster is odd. A
*schedule* (`Scheduled`) is a sequence of such rounds from the erased edges. The proof of
`uf_corrects` goes through when no half-edge is grown by two different clusters in one round
(`NoDouble`); this is the only place where the uniform rule enters its proof
(`PhaseInv.not_both_isOdd`).

## Main results

* `uf_corrects_scheduled`: **Theorem 1 for every schedule without double growth** that stops
  (no cluster is odd at the end). Every complete run of the peeling loop on a spanning relative
  forest of the grown erasure returns a correction `C` with `z + C ∈ S`.
* `noDouble_single`: a round that grows a **single** cluster has no double growth. So Theorem 1
  holds for weighted growth when one cluster of smallest key grows per round, for every key and
  every tie rule (`uf_corrects_sequential`).

## What is not proved

The hypothesis `NoDouble` cannot be dropped: on the cycle of length `5` (`d = 5`), weighted
growth with adversarial ties (a round grows any nonempty set of odd clusters of smallest boundary
size) leaves an error of weight `2` uncorrected (`UnionFind.Ring.ring_counterexample`). Weighted
growth with the tie rule "grow every cluster of smallest key" can grow the same half-edge twice in
one round; searches on small graphs find no failure of Theorem 1 for it, but it is not proved
here (`docs/research/uf_halfdistance.md`).
-/

open Finset Peeling ClusterRadius

namespace UnionFind

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} {σ : V → F2} {H : Finset (E × Bool)}
  {C : V ⊕ E → Prop}

variable (ends O σ) in
/-- The node `x` lies in a cluster that grows in the round selected by `C`: an odd cluster with a
node `p` such that `C p`. -/
def Grows (C : V ⊕ E → Prop) (H : Finset (E × Bool)) (x : V ⊕ E) : Prop :=
  ∃ p, C p ∧ IsOdd ends O H σ p ∧ (halfGraph ends H).Reachable p x

variable (ends O σ) in
open Classical in
/-- **One round of selective growth**: every half-edge at a node of a selected odd cluster is
grown. With `C = ⊤` this is `grow`. -/
noncomputable def growSome (C : V ⊕ E → Prop) (H : Finset (E × Bool)) : Finset (E × Bool) :=
  H ∪ univ.filter fun h => Grows ends O σ C H (.inl (endOf ends h)) ∨
    Grows ends O σ C H (.inr h.1)

variable (ends O σ) in
/-- **No double growth**: a half-edge that is not grown and has both ends in growing clusters has
both ends in the same cluster. -/
def NoDouble (C : V ⊕ E → Prop) (H : Finset (E × Bool)) : Prop :=
  ∀ i ∉ H, Grows ends O σ C H (.inl (endOf ends i)) → Grows ends O σ C H (.inr i.1) →
    (halfGraph ends H).Reachable (.inl (endOf ends i)) (.inr i.1)

variable (ends O σ) in
/-- The half-edges reachable from the erasure `ε` by rounds without double growth. -/
inductive Scheduled (ε : Finset E) : Finset (E × Bool) → Prop
  | init : Scheduled ε (initHalves ε)
  | step {H : Finset (E × Bool)} (C : V ⊕ E → Prop) :
      Scheduled ε H → NoDouble ends O σ C H → Scheduled ε (growSome ends O σ C H)

omit [DecidableEq V] in
theorem subset_growSome : H ⊆ growSome ends O σ C H := Finset.subset_union_left

omit [DecidableEq V] in
theorem mem_growSome {h : E × Bool} : h ∈ growSome ends O σ C H ↔
    h ∈ H ∨ Grows ends O σ C H (.inl (endOf ends h)) ∨ Grows ends O σ C H (.inr h.1) := by
  classical
  simp [growSome]

omit [DecidableEq V] in
/-- A new link joins the two ends of a half-edge that was not grown, one of them in a growing
cluster. -/
theorem adj_growSome {x y : V ⊕ E} (h : (halfGraph ends (growSome ends O σ C H)).Adj x y) :
    (halfGraph ends H).Adj x y ∨ ∃ i ∉ H, ((x = .inl (endOf ends i) ∧ y = .inr i.1) ∨
      (y = .inl (endOf ends i) ∧ x = .inr i.1)) ∧
        (Grows ends O σ C H x ∨ Grows ends O σ C H y) := by
  obtain ⟨i, hi, hxy⟩ := h
  by_cases hiH : i ∈ H
  · exact Or.inl ⟨i, hiH, hxy⟩
  refine Or.inr ⟨i, hiH, hxy, ?_⟩
  have := (mem_growSome.1 hi).resolve_left hiH
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact this
  · exact this.symm

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- **A round that grows one cluster has no double growth.** -/
theorem noDouble_single (p₀ : V ⊕ E) : NoDouble ends O σ (· = p₀) H := by
  rintro i - ⟨p, rfl, -, h1⟩ ⟨q, rfl, -, h2⟩
  exact h1.symm.trans h2

variable [DecidablePred O]

/-- **The radius of the clusters along a schedule.** The clusters have radius at most their
charge, and the total charge is at most `t + 2s`, less the half-edges of the error not grown. -/
theorem Scheduled.exists_radiusLE {z : E → F2} (hσ : relBd ends O z = σ) {ε : Finset E}
    (hH : Scheduled ends O σ ε H) :
    ∃ m, RadiusLE (halfGraph ends H) m ∅ ∧
      ∑ x, m x + #(ungrown z H) ≤ #ε + 2 * #(univ.filter (z · ≠ 0) \ ε) := by
  classical
  induction hH with
  | init =>
    refine ⟨Sum.elim 0 (fun e => if e ∈ ε then 1 else 0), ?_, ?_⟩
    · refine (RadiusLE.of_le (G := ⊥) (A := {x | ∃ e ∈ ε, x = .inr e}) ?_ bot_le ?_).empty
      · intro p
        refine ⟨p, .refl _, fun q hq => ?_⟩
        obtain rfl := SimpleGraph.reachable_bot.1 hq
        rw [SimpleGraph.dist_self, zero_add]
        split_ifs with hp
        · obtain ⟨e, he, rfl⟩ := hp
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (mem_filter.2 ⟨mem_univ (Sum.inr e), .refl _⟩))
          simp [he]
        · exact Nat.zero_le _
      · rintro u v ⟨i, hi, ⟨-, h⟩ | ⟨-, h⟩⟩ -
        · exact Or.inr ⟨_, (mem_product.1 hi).1, h⟩
        · exact Or.inl ⟨_, (mem_product.1 hi).1, h⟩
    · have := card_ungrown_initHalves_le z ε
      simpa [Fintype.sum_sum_type] using this
  | @step H C _ hnd ih =>
    obtain ⟨m, hm, hcard⟩ := ih
    obtain ⟨m', hm', hsum⟩ := exists_charge hm (ungrown z H \ ungrown z (growSome ends O σ C H))
      (fun i => if Grows ends O σ C H (.inl (endOf ends i)) then .inl (endOf ends i)
        else .inr i.1)
      (A := {x | Grows ends O σ C H x}) (by
        intro a ha
        obtain ⟨p, hpC, hp, hpa⟩ := ha
        obtain ⟨i, hz, hi, hr⟩ := exists_ungrown_of_isOdd hσ (hp.of_reachable hpa)
        have hg : Grows ends O σ C H (.inl (endOf ends i)) ∨ Grows ends O σ C H (.inr i.1) :=
          hr.imp (fun h => ⟨p, hpC, hp, hpa.trans h⟩) (fun h => ⟨p, hpC, hp, hpa.trans h⟩)
        refine ⟨i, ?_, ?_⟩
        · have : i ∈ growSome ends O σ C H := mem_growSome.2 (Or.inr hg)
          simp [ungrown, hz, hi, this]
        · split_ifs with h1
          · rcases hr with h2 | h2
            · exact h2
            · exact h2.trans (hnd i hi h1 ⟨p, hpC, hp, hpa.trans h2⟩).symm
          · exact hr.resolve_left fun h2 => h1 ⟨p, hpC, hp, hpa.trans h2⟩)
    refine ⟨m', (hm'.of_le (halfGraph_mono subset_growSome) fun u v huv hn => ?_).empty, ?_⟩
    · obtain ⟨-, -, -, h⟩ := (adj_growSome huv).resolve_left hn
      exact h
    · have := Finset.card_sdiff_add_card_eq_card
        (show ungrown z (growSome ends O σ C H) ⊆ ungrown z H from
          Finset.sdiff_subset_sdiff (subset_refl _) subset_growSome)
      omega

/-- When no cluster is odd, the syndrome is realised inside the completely grown edges. -/
theorem realisable_grownEdges {z : E → F2}
    (hstop : ∀ p, ¬ IsOdd ends O H (relBd ends O z) p) :
    ∃ c ∈ supp (grownEdges H), relBd ends O c = relBd ends O z := by
  classical
  set σ := relBd ends O z
  refine realisable_of_components _ σ (fun v hv => relBd_apply_of_open ends O z hv)
    fun u hu => ?_
  have hu' : ∀ w, (halfGraph ends H).Reachable (.inl u) (.inl w) → ¬ O w :=
    fun w hw => hu w (reachable_iff.1 hw)
  have hfilter : univ.filter (fun w => (halfGraph ends H).Reachable (.inl u) (.inl w)) =
      univ.filter ((LabelledCycles.graph ends (grownEdges H)).Reachable u) := by
    ext w; simp only [mem_filter, mem_univ, true_and]; exact reachable_iff
  have : ¬ ∑ w ∈ univ.filter (fun w => (halfGraph ends H).Reachable (.inl u) (.inl w)),
      σ w = 1 := fun h => hstop (.inl u) ⟨hu', h⟩
  rw [hfilter] at this
  rcases F2.eq_zero_or_eq_one (∑ w ∈ univ.filter
    ((LabelledCycles.graph ends (grownEdges H)).Reachable u), σ w) with h | h
  · exact h
  · exact absurd h this

/-- **Theorem 1 of Delfosse–Nickerson for every growth schedule without double growth.** Let every
relative cycle of weight less than `d` lie in `S`, and `t + 2s < d`, where `t = #ε` and `s` is the
number of edges of the error `z` outside the erasure `ε`. Let `H` be reached from `ε` by rounds
that each grow some odd clusters, no half-edge being grown by two clusters in one round, and let
no cluster be odd at the end. Then every complete run of the peeling loop on a spanning relative
forest of the grown edges returns a correction `C` with `z + C ∈ S`. -/
theorem uf_corrects_scheduled {z : E → F2} {ε F : Finset E} {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hts : #ε + 2 * #(univ.filter (z · ≠ 0) \ ε) < d)
    (hH : Scheduled ends O (relBd ends O z) ε H)
    (hstop : ∀ p, ¬ IsOdd ends O H (relBd ends O z) p)
    (hF : IsForest ends O F) (hs : Spans ends O (grownEdges H) F)
    {σ' : V → F2} {C : E → F2} (hrun : Run ends O (F, relBd ends O z, 0) (∅, σ', C)) :
    z + C ∈ S := by
  classical
  obtain ⟨m, hm, hcard⟩ := hH.exists_radiusLE (z := z) rfl
  -- add the half-edges of the error that are not grown
  obtain ⟨m', hm', hsum⟩ := exists_charge hm (ungrown z H) (fun i => .inl (endOf ends i))
    (A := {x | ∃ i ∈ ungrown z H, (halfGraph ends H).Reachable x (.inl (endOf ends i))})
    fun _ h => h
  have hm'' : RadiusLE (halfGraph ends (H ∪ ungrown z H)) m' ∅ := by
    refine (hm'.of_le (halfGraph_mono Finset.subset_union_left) ?_).empty
    rintro u v ⟨i, hi, huv⟩ hn
    have hi' : i ∈ ungrown z H := (mem_union.1 hi).resolve_left fun h => hn ⟨i, h, huv⟩
    rcases huv with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl ⟨i, hi', .refl _⟩
    · exact Or.inr ⟨i, hi', .refl _⟩
  -- the correction
  obtain ⟨c, hc, hcσ⟩ := realisable_grownEdges hstop
  have h := peeling_decoder hF hs hc
  rw [hcσ] at h
  obtain ⟨-, hC, hCσ⟩ := h.2.1 σ' C hrun
  refine mem_of_radiusLE hd hm'' (by omega) (fun e he b => ?_) ?_
  · by_cases hb : (e, b) ∈ H
    · exact mem_union_left _ hb
    refine mem_union_right _ ?_
    by_cases hz : z e = 0
    · have hCe : C e ≠ 0 := by
        intro h0; apply he; simp [hz, h0]
      have := (mem_filter.1 (not_not.1 fun h => hCe (hC e h))).2
      cases b
      · exact absurd this.1 hb
      · exact absurd this.2 hb
    · simp only [ungrown, mem_sdiff, mem_product, mem_filter, mem_univ, true_and, and_true]
      exact ⟨hz, hb⟩
  · rw [map_add, hCσ, ← two_smul F2, show (2 : F2) = 0 from rfl, zero_smul]

variable (ends O σ) in
/-- Growth one cluster at a time: in round `k` the cluster of the node `p k` grows if it is odd. -/
noncomputable def seqHalves (p : ℕ → V ⊕ E) (ε : Finset E) : ℕ → Finset (E × Bool)
  | 0 => initHalves ε
  | k + 1 => growSome ends O σ (· = p k) (seqHalves p ε k)

omit [DecidableEq V] [DecidablePred O] in
theorem scheduled_seqHalves (p : ℕ → V ⊕ E) (ε : Finset E) (n : ℕ) :
    Scheduled ends O σ ε (seqHalves ends O σ p ε n) := by
  induction n with
  | zero => exact .init
  | succ n ih => exact .step _ ih (noDouble_single _)

/-- **Theorem 1 for growth one cluster at a time** (weighted growth of DN Section 5 with any key
and any tie rule that grows a single cluster per round). If round `k` grows the cluster of the node
`p k`, and after `n` rounds no cluster is odd, the decoder corrects `t` erasures and `s` errors when
`t + 2s < d`. -/
theorem uf_corrects_sequential {z : E → F2} {ε F : Finset E} {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hts : #ε + 2 * #(univ.filter (z · ≠ 0) \ ε) < d) (p : ℕ → V ⊕ E) (n : ℕ)
    (hstop : ∀ q, ¬ IsOdd ends O (seqHalves ends O (relBd ends O z) p ε n) (relBd ends O z) q)
    (hF : IsForest ends O F)
    (hs : Spans ends O (grownEdges (seqHalves ends O (relBd ends O z) p ε n)) F)
    {σ' : V → F2} {C : E → F2} (hrun : Run ends O (F, relBd ends O z, 0) (∅, σ', C)) :
    z + C ∈ S :=
  uf_corrects_scheduled hd hts (scheduled_seqHalves p ε n) hstop hF hs hrun

end UnionFind
