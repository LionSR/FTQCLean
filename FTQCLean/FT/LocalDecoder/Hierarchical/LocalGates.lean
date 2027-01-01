/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.Gates
import FTQCLean.FT.LocalDecoder.Hierarchical.SiteDecoder

/-!
# Boolean circuits for one level of the hierarchical decoder

* `halves_near`: after `t` rounds of growth every grown half-edge is within distance `t` of
  a defect.
* `cost_localDecoder`: the local decoder with parameter `R` on one edge, from the syndrome within
  distance `6R`, needs at most `locCost D R` gates, a polynomial in `R`.
* `cost_parities`: so do the parity of a block, and
* `cost_layer`: the total corrections of a level on the edges at a site.
-/

open Finset Peeling UnionFind

namespace UnionFind

open ClusterAutomaton

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

omit [DecidablePred O] [DecidableEq V] in
/-- **The growth stays near the defects.** -/
theorem halves_near {σ : V → F2} (t : ℕ) : ∀ h ∈ halves ends O σ ∅ t,
    ∃ c y, σ y ≠ 0 ∧ Close ends t y (endOf ends (h.1, c)) := by
  classical
  induction t with
  | zero => intro h hh; simp [halves_zero, initHalves] at hh
  | succ t ih =>
    -- an active cluster is near a defect
    have hact : ∀ v, IsActive O σ (cluster ends (grownAt ends O σ ∅ t) v) →
        ∃ y, σ y ≠ 0 ∧ Close ends (t + 1) y v := by
      rintro v ⟨-, hsum⟩
      obtain ⟨y, hy, hne⟩ := exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
      obtain ⟨w⟩ := mem_cluster.1 hy
      cases w with
      | nil => exact ⟨_, hne, .refl _ _⟩
      | cons hadj _ =>
        obtain ⟨g, hg, -, h2⟩ := exists_half_of_adj hadj
        have h3 : (g.1, false) ∈ halves ends O σ ∅ t := (mem_grownAt.1 hg).1
        obtain ⟨c, y', hy', hc⟩ := ih _ h3
        refine ⟨y', hy', hc.trans ?_⟩
        rw [← h2]
        change Close ends 1 (endOf ends (g.1, c)) (endOf ends (g.1, !g.2))
        by_cases hcc : c = !g.2
        · rw [hcc]; exact .refl _ _
        · have : (!g.2) = !c := by
            cases c <;> cases h : g.2 <;> simp_all
          rw [this]
          exact close_mirror (g.1, c)
    rintro ⟨e, b⟩ hh
    rw [mem_halves_succ] at hh
    rcases hh with hh | hh | ⟨-, hh⟩
    · obtain ⟨c, y, hy, hc⟩ := ih _ hh
      exact ⟨c, y, hy, hc.mono (Nat.le_succ t)⟩
    · obtain ⟨y, hy, hc⟩ := hact _ hh
      exact ⟨b, y, hy, hc⟩
    · obtain ⟨y, hy, hc⟩ := hact _ hh
      exact ⟨!b, y, hy, hc⟩

theorem growCost_mono {N N' P P' : ℕ} (hN : N ≤ N') (hP : P ≤ P') :
    growCost N P ≤ growCost N' P' := by unfold growCost; gcongr

theorem readCost_mono {N N' P P' δ : ℕ} (hN : N ≤ N') (hP : P ≤ P') :
    readCost N P δ ≤ readCost N' P' δ := by unfold readCost; gcongr

end UnionFind

namespace LocalDecoder.Memory

open Torus

variable {D L T L' T' b : ℕ} [NeZero L] [NeZero L']
variable {α : Type*} {I : Set (BitFn α)}

/-- The number of vertices within distance `9R + 1`. -/
def ballCard (D R : ℕ) : ℕ := (2 * (9 * R + 1) + 1) ^ (D + 1)

/-- The number of gates for the local decoder on one edge. -/
def locCost (D R : ℕ) : ℕ :=
  3 * R * growCost (ballCard D R) (ballCard D R * (2 * D + 2)) +
    (ballCard D R * (2 * D + 2) + readCost (ballCard D R) (ballCard D R * (2 * D + 2)) (2 * D + 2))

omit [NeZero L] in
theorem card_port (D : ℕ) : Fintype.card (Port D) = 2 * D + 2 := by
  simp; ring

omit [NeZero L] in
theorem stNear_one_ends (e : Fault D L T) (c c' : Bool) :
    StNear 1 (endOf stEnds (e, c)) (endOf stEnds (e, c')) := by
  by_cases hcc : c' = c
  · rw [hcc]; exact ⟨near_refl _ _, Nat.le_succ _, Nat.le_succ _⟩
  · have h : c' = !c := by cases c <;> cases c' <;> first | rfl | exact absurd rfl hcc
    rw [h]
    have h1 := stNear_mirror (e, !c)
    rwa [show ClusterAutomaton.mirror (e, !c) = (e, c) by simp [ClusterAutomaton.mirror]] at h1

/-- **A circuit for the local decoder on one edge.** -/
theorem cost_localDecoder (hD : 0 < D) {R : ℕ} {σ : α → Vert D L T → F2} {e : Fault D L T}
    (hσ : ∀ v, StNear (6 * R) (stEnds e).1 v → (fun a => σ a v) ∈ I) :
    Cost I {fun a => localDecoder D L T R (σ a) e} (locCost D R) := by
  classical
  set ρ : α → Vert D L T → F2 := fun a v =>
    if Close stEnds (6 * R) (stEnds e).1 v then σ a v else 0 with hρ
  set W : Finset (Vert D L T) := univ.filter fun v => StNear (9 * R + 1) (stEnds e).1 v with hW
  have hWcard : #W ≤ ballCard D R := card_stNear_le _ _
  -- the half-edges at a vertex
  have hport : ∀ v, #((inner stEnds W).filter fun h => endOf stEnds h = v) ≤ 2 * D + 2 := by
    intro v
    rw [← card_port D, ← card_univ]
    refine (card_le_card (t := univ.image (port hD v)) fun h hh => ?_).trans card_image_le
    obtain ⟨p, hp⟩ := exists_port hD v h (mem_filter.1 hh).2
    exact mem_image.2 ⟨p, mem_univ _, hp⟩
  have hPcard : #(inner stEnds W) ≤ ballCard D R * (2 * D + 2) := by
    calc #(inner stEnds W) ≤ ∑ v ∈ W, #((inner stEnds W).filter fun h => endOf stEnds h = v) := by
          rw [← card_eq_sum_card_fiberwise fun h hh => (mem_filter.1 hh).2.1]
      _ ≤ ∑ _v ∈ W, (2 * D + 2) := sum_le_sum fun v _ => hport v
      _ = #W * (2 * D + 2) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hWcard
  have hinside : ∀ a, ∀ t ≤ 3 * R, Inside stEnds W (grownAt stEnds stOpen (ρ a) ∅ t) := by
    intro a t ht g hg
    obtain ⟨c, y, hy, hc⟩ := halves_near t _ (mem_grownAt.1 hg).1
    have hy' : Close stEnds (6 * R) (stEnds e).1 y := by
      by_contra h; exact hy (ite_eq_right h)
    have h1 := ((stNear_of_close hy').trans (stNear_of_close hc)).trans
      (stNear_one_ends g.1 c g.2)
    obtain ⟨h2, h3, h4⟩ := h1
    exact mem_filter.2 ⟨mem_univ _, h2.mono (by omega), by
      have : ((endOf stEnds g).2 : ℕ) ≤ _ := h3
      omega, by
      have : ((stEnds e).1.2 : ℕ) ≤ (endOf stEnds g).2 + _ := h4
      omega⟩
  have hin : ∀ v ∈ W, (fun a => ρ a v) ∈ I ∪ {fun _ => 0} := by
    intro v _
    by_cases h : Close stEnds (6 * R) (stEnds e).1 v
    · refine Or.inl ?_
      have : (fun a => ρ a v) = fun a => σ a v := funext fun a => ite_eq_left h
      rw [this]
      exact hσ v (stNear_of_close h)
    · exact Or.inr (Set.mem_singleton_iff.2 (funext fun a => ite_eq_right h))
  have h1 := cost_corrAt (num := stNumber) (O := stOpen) (fun _ => not_false)
    stNumber_injective hport hinside hin e
  have h2 := (Cost.zero (I := I) (n := 0)).comp h1
  refine h2.mono ?_ (subset_of_eq ?_)
  · rw [Nat.zero_add]
    unfold locCost
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (growCost_mono hWcard hPcard))
      (Nat.add_le_add hPcard (readCost_mono hWcard hPcard))
  · rfl

/-- The number of gates for the remaining syndrome at a vertex. -/
def remCost (D R : ℕ) : ℕ := (2 * D + 2) * (locCost D R + 1) + 1

omit [NeZero L] in
/-- The boundary is a sum over the half-edges at the vertex. -/
theorem bd_eq_sum_half [NeZero L] (c : Fault D L T → F2) (v : Vert D L T) :
    bd stEnds c v = ∑ h with endOf stEnds h = v, c h.1 := by
  rw [bd_apply, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  simp only [EndpointPairing.mark, Pi.add_apply, Pi.single_apply, endOf, ite_true,
    Bool.false_eq_true, ite_false, eq_comm (a := v)]
  split_ifs <;> ring

theorem cost_remaining (hD : 0 < D) {R : ℕ} {σ : α → Vert D L T → F2} {v : Vert D L T}
    (hσ : ∀ u, StNear (6 * R + 1) v u → (fun a => σ a u) ∈ I) :
    Cost I {fun a => remaining D L T R (σ a) v} (remCost D R) := by
  classical
  have h1 : Cost I {fun a => ∑ h with endOf stEnds h = v, localDecoder D L T R (σ a) h.1}
      (#(univ.filter fun h : Fault D L T × Bool => endOf stEnds h = v) * (locCost D R + 1)) :=
    Cost.sum _ fun h hh => cost_localDecoder hD fun u hu => hσ u (by
      have h2 := stNear_one_ends h.1 h.2 false
      have h3 : endOf stEnds (h.1, h.2) = v := (mem_filter.1 hh).2
      rw [h3] at h2
      have h4 : StNear (1 + 6 * R) v u := h2.trans hu
      rwa [add_comm] at h4)
  have h2 : #(univ.filter fun h : Fault D L T × Bool => endOf stEnds h = v) ≤ 2 * D + 2 := by
    rw [← card_port D, ← card_univ]
    refine (card_le_card (t := univ.image (port hD v)) fun h hh => ?_).trans card_image_le
    obtain ⟨p, hp⟩ := exists_port hD v h (mem_filter.1 hh).2
    exact mem_image.2 ⟨p, mem_univ _, hp⟩
  have h3 := (Cost.of_mem (n := 0) (hσ v ⟨near_refl _ _, by omega, by omega⟩)).op₂ (· + ·) h1
  refine h3.mono ?_ (subset_of_eq ?_)
  · have := Nat.mul_le_mul_right (locCost D R + 1) h2
    unfold remCost
    omega
  · congr 1
    funext a
    unfold remaining
    rw [Pi.add_apply, bd_eq_sum_half]

/-- The number of vertices of a block, or more. -/
def blockCard (D b : ℕ) : ℕ := (2 * b + 1) ^ (D + 1)

/-- The number of gates for the parity of a block. -/
def parCost (D R b : ℕ) : ℕ := blockCard D b * (remCost D R + 1)

variable {hT : T + 1 = b * (T' + 1)} {hb : 0 < b} {hL : L = b * L'} {R : ℕ}

omit [NeZero L'] in
theorem card_block_le (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L')
    (v' : Vert D L' T') : #(univ.filter fun v : Vert D L T => blockVert hT v = v') ≤
      blockCard D b := by
  classical
  refine (card_le_card fun v hv => ?_).trans (card_stNear_le b (cornerVert hT hb v'))
  rw [← (mem_filter.1 hv).2]
  exact mem_filter.2 ⟨mem_univ _, stNear_corner hT hb hL v⟩

/-- **A circuit for the parity of a block.** -/
theorem cost_parities (hD : 0 < D) (hbR : 6 * R + 1 ≤ b) {σ : α → Vert D L T → F2}
    {x : Site D L} {v' : Vert D L' T'} (hx : ∀ i, blockOf L' b (x i) = v'.1 i)
    (hσ : ∀ u, InWindow b R v'.2 x u → (fun a => σ a u) ∈ I) :
    Cost I {fun a => parities hT hb hL R (σ a) v'} (parCost D R b) := by
  have h1 : Cost I {fun a => ∑ v with blockVert hT v = v', remaining D L T R (σ a) v}
      (#(univ.filter fun v : Vert D L T => blockVert hT v = v') * (remCost D R + 1)) :=
    Cost.sum _ fun v hv => cost_remaining hD fun u hu => hσ u (by
      have h2 := (mem_filter.1 hv).2
      refine inWindow_of_near hb hL hbR ?_ (fun i => ?_) hu
      · rw [← h2]; rfl
      · rw [hx i, ← h2]; rfl)
  exact h1.mono (Nat.mul_le_mul_right _ (card_block_le hT hb hL v')) subset_rfl

/-- The number of gates for the corrections of a level on an edge at a site, in all rounds. -/
def layCost (D R b : ℕ) : ℕ :=
  blockCard D b * (locCost D R + 1) + blockCard D b * (remCost D R + 2) + 1

/-- **A circuit for the corrections inside a block.** -/
theorem cost_layer (hD : 0 < D) (hbR : 6 * R + 1 ≤ b) {k : ℕ} {σ : α → Vert D L T → F2}
    {x : Site D L} (hσ : ∀ u, InWindow b R k x u → (fun a => σ a u) ∈ I) (i : Fin D) :
    Cost I {fun a => ∑ r : Fin (T + 1), layerCorr hT hb hL R k (σ a) (.inl ((x, i), r))}
      (layCost D R b) := by
  classical
  by_cases hk : ∃ s : Fin (T + 1), (s : ℕ) / b = k
  swap
  · -- there is no such block round
    push Not at hk
    refine Cost.zero.mono le_rfl (subset_of_eq ?_)
    congr 1
    funext a
    refine sum_eq_zero fun r _ => ?_
    have h0 : ∀ v : Vert D L T,
        (if (v.2 : ℕ) / b = k then remaining D L T R (σ a) v else 0) = 0 :=
      fun v => ite_eq_right (hk v.2)
    unfold layerCorr
    rw [Pi.add_apply]
    simp only [h0]
    rw [ite_eq_right (hk _), zero_add]
    unfold Coarsening.clean
    rw [Finset.sum_apply]
    exact sum_eq_zero fun v _ => by rw [zero_smul]; rfl
  obtain ⟨s₀, hs₀⟩ := hk
  set v' : Vert D L' T' := blockVert hT (x, s₀) with hv'
  have hv'2 : (v'.2 : ℕ) = k := hs₀
  set P : Vert D L T → F2 := fun v =>
    ∑ r : Fin (T + 1), (coarsen hT hb hL).path v (.inl ((x, i), r)) with hP
  -- the edges of the block round
  let rounds : BitFn α := fun a =>
    ∑ r ∈ univ.filter (fun r : Fin (T + 1) => (r : ℕ) / b = k),
      localDecoder D L T R (σ a) (.inl ((x, i), r))
  have h1 : Cost I {rounds} (blockCard D b * (locCost D R + 1)) := by
    have h2 : #(univ.filter fun r : Fin (T + 1) => (r : ℕ) / b = k) ≤ blockCard D b := by
      refine (card_le_card_of_injOn (fun r => ((x, r) : Vert D L T)) (fun r hr => ?_)
        fun r _ r' _ h => (Prod.mk.inj h).2).trans (card_block_le hT hb hL v')
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, Prod.ext rfl (Fin.ext ?_)⟩)
      change (r : ℕ) / b = v'.2
      rw [hv'2]
      exact (mem_filter.1 hr).2
    refine (Cost.sum _ fun r hr => cost_localDecoder hD fun u hu => hσ u ?_).mono
      (Nat.mul_le_mul_right _ h2) subset_rfl
    exact inWindow_of_near (v := (x, r)) hb hL hbR (mem_filter.1 hr).2 (fun _ => rfl)
      ⟨hu.1.mono (Nat.le_succ _), hu.2.1.trans (Nat.le_succ _), hu.2.2.trans (Nat.le_succ _)⟩
  -- the paths in the block
  let inner : BitFn α := fun a =>
    ∑ v with blockVert hT v = v', remaining D L T R (σ a) v * P v
  have h3 : Cost I {inner}
      (blockCard D b * (remCost D R + 2)) := by
    refine (Cost.sum (n := remCost D R + 1) _ fun v hv => ?_).mono
      (Nat.mul_le_mul_right _ (card_block_le hT hb hL v')) subset_rfl
    have h4 := (mem_filter.1 hv).2
    refine (cost_remaining (σ := σ) hD fun u hu => hσ u ?_).op₁ fun y => y * P v
    refine inWindow_of_near hb hL hbR ?_ (fun j => ?_) hu
    · rw [← hv'2, ← h4]; rfl
    · exact (congrFun (congrArg Prod.fst h4) j).symm
  refine (h1.op₂ (· + ·) h3).mono le_rfl (subset_of_eq ?_)
  congr 1
  funext a
  unfold layerCorr
  simp only [Pi.add_apply, sum_add_distrib]
  congr 1
  · simp only [rounds, sum_filter]; rfl
  · unfold Coarsening.clean
    simp only [inner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_sum]
    change (if (v.2 : ℕ) / b = k then remaining D L T R (σ a) v else 0) * P v = _
    by_cases h5 : P v = 0
    · rw [h5, mul_zero, mul_zero, ite_self]
    · obtain ⟨r, -, hr⟩ := exists_ne_zero_of_sum_ne_zero h5
      have h6 := ((coarsen hT hb hL).path_inside v _ hr).2
      by_cases h7 : (v.2 : ℕ) / b = k
      · have h8 : blockVert hT v = v' :=
          Prod.ext (congrArg Prod.fst h6).symm (Fin.ext (h7.trans hv'2.symm))
        rw [ite_eq_left h7, ite_eq_left h8]
      · have h8 : blockVert hT v ≠ v' := fun h => h7 (by rw [← hv'2, ← h]; rfl)
        rw [ite_eq_right h7, ite_eq_right h8, zero_mul]

end LocalDecoder.Memory
