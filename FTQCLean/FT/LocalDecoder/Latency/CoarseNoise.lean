/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.UnionFind.LocalResidual
import FTQCLean.FT.Counting.Percolation.SeparatedBad
import FTQCLean.FT.LocalDecoder.Latency.LocalMemoryWindow
import FTQCLean.FT.LocalDecoder.Latency.SpaceTimeCoarse

/-!
# After a local decoder the noise is local stochastic on blocks

The memory on `(ℤ/L)^D` with noisy measurements, a local decoder with parameter `R`
(`UnionFind.localCorr`) on the space-time graph, and blocks of side `b ≥ 14R + 3`.

* `coarseFaults`: the edges between blocks whose first block contains a bad vertex.
* `isLocalStochastic_coarse`: if the faults are local stochastic with rate `p ≤ q^10`, where
  `r = 8 e (D+1) q ≤ 1/2`, then the coarse faults are local stochastic with every rate `p'` such
  that `(3b)^(D+1) r^(R+1) ≤ p'^κ`, `κ = (D+1) 3^(D+1)`.

So the rate goes from `p` to about `p^(c R)`, while the distance goes from `L` to `L / b`, with
`b` of order `R`: the product of the distance and the logarithm of the rate loses only a constant
factor.
-/

open Finset Peeling UnionFind

/-! ### The distribution of a function of the faults -/

section PushWeight

variable {Loc Loc' : Type*} [Fintype Loc] [DecidableEq Loc'] [Fintype Loc']

/-- The distribution of the fault path `g Φ`. -/
def pathPushWeight [DecidableEq Loc] (g : Finset Loc → Finset Loc') (w : Finset Loc → ℝ)
    (Φ' : Finset Loc') : ℝ := ∑ Φ, if g Φ = Φ' then w Φ else 0

theorem sum_pathPushWeight [DecidableEq Loc] (g : Finset Loc → Finset Loc') (w : Finset Loc → ℝ)
    (P : Finset Loc' → Prop) [DecidablePred P] [DecidablePred fun Φ => P (g Φ)] :
    ∑ Φ' with P Φ', pathPushWeight g w Φ' = ∑ Φ with P (g Φ), w Φ := by
  unfold pathPushWeight
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun Φ _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and]

end PushWeight

namespace LocalDecoder.Memory

open Torus

variable {D L T L' T' b : ℕ} [NeZero L] [NeZero L']

/-! ### Distances and blocks -/

theorem stNear_of_close {n : ℕ} {u v : Vert D L T} (h : Close stEnds n u v) : StNear n u v := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨h1, h2, h3⟩ := stNear_of_walk w
  exact ⟨h1.mono hw, by omega, by omega⟩

omit [NeZero L] [NeZero L'] in
/-- The block of the class of a natural number. -/
theorem blockOf_natCast (hL : L = b * L') (m : ℕ) :
    blockOf L' b (m : ZMod L) = ((m / b : ℕ) : ZMod L') := by
  unfold blockOf
  rw [ZMod.val_natCast, hL, Nat.mod_mul_right_div_self, ZMod.natCast_mod]

omit [NeZero L'] in
theorem blockOf_near (hb : 0 < b) (hL : L = b * L') {n : ℕ} (hn : n ≤ b) (a : ZMod L) :
    ∃ k : ℕ, k ≤ 1 ∧ blockOf L' b (a + (n : ZMod L)) = blockOf L' b a + (k : ZMod L') := by
  refine ⟨(a.val + n) / b - a.val / b, ?_, ?_⟩
  · have h1 : (a.val + n) / b ≤ a.val / b + 1 := by
      calc (a.val + n) / b ≤ (a.val + b) / b := Nat.div_le_div_right (by omega)
        _ = a.val / b + 1 := Nat.add_div_right _ hb
    omega
  · have h1 : a.val / b ≤ (a.val + n) / b := Nat.div_le_div_right (Nat.le_add_right _ _)
    have h2 : a + (n : ZMod L) = ((a.val + n : ℕ) : ZMod L) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [h2, blockOf_natCast hL]
    unfold blockOf
    rw [← Nat.cast_add, Nat.add_sub_cancel' h1]

omit [NeZero L'] in
/-- Vertices at distance at most `b` lie in the same or in neighbouring blocks. -/
theorem stNear_block (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L')
    {u v : Vert D L T} (h : StNear b u v) :
    StNear 1 (blockVert (L' := L') hT u) (blockVert hT v) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hdiv : ∀ m n : ℕ, m ≤ n + b → m / b ≤ n / b + 1 := fun m n h => by
    calc m / b ≤ (n + b) / b := Nat.div_le_div_right h
      _ = n / b + 1 := Nat.add_div_right _ hb
  refine ⟨fun i => ?_, hdiv _ _ h2, hdiv _ _ h3⟩
  obtain ⟨k, hk, hki⟩ := h1 i
  change ∃ k : ℤ, |k| ≤ (1 : ℕ) ∧ blockOf L' b (v.1 i) = blockOf L' b (u.1 i) + k
  rcases Int.le_total 0 k with h0 | h0
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn : n ≤ b := by rw [abs_of_nonneg h0] at hk; exact_mod_cast hk
    obtain ⟨j, hj, hj'⟩ := blockOf_near (L' := L') hb hL hn (u.1 i)
    refine ⟨j, by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hj, ?_⟩
    rw [hki]; push_cast; exact hj'
  · obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg.2 h0)
    have hkn : k = -(n : ℤ) := by omega
    subst hkn
    have hn : n ≤ b := by rw [abs_neg, abs_of_nonneg (by positivity)] at hk; exact_mod_cast hk
    obtain ⟨j, hj, hj'⟩ := blockOf_near (L' := L') hb hL hn (v.1 i)
    refine ⟨-j, by rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast hj, ?_⟩
    have h4 : v.1 i + (n : ZMod L) = u.1 i := by rw [hki]; push_cast; ring
    rw [h4] at hj'
    rw [hj']; push_cast; ring

omit [NeZero L] in
open Classical in
/-- The number of vertices within distance `n`. -/
theorem card_stNear_le [Fintype (Vert D L T)] (n : ℕ) (u : Vert D L T) :
    #(univ.filter fun v => StNear n u v) ≤ (2 * n + 1) ^ (D + 1) := by
  let f : (Fin D → Fin (2 * n + 1)) × Fin (2 * n + 1) → Vert D L T := fun k =>
    (fun i => u.1 i + (((k.1 i : ℕ) : ℤ) - n : ℤ), Fin.ofNat (T + 1) (u.2 + k.2 - n))
  have hsub : (univ.filter fun v => StNear n u v) ⊆ univ.image f := by
    intro v hv
    obtain ⟨h1, h2, h3⟩ := (mem_filter.1 hv).2
    choose k hk hki using h1
    have hk' : ∀ i, 0 ≤ k i + n ∧ k i + n < 2 * n + 1 := fun i => by
      have := abs_le.1 (hk i); omega
    refine mem_image.2 ⟨(fun i => ⟨(k i + n).toNat, by have := hk' i; omega⟩,
      ⟨v.2 + n - u.2, by omega⟩), mem_univ _, Prod.ext (funext fun i => ?_) (Fin.ext ?_)⟩
    · change u.1 i + ((((k i + n).toNat : ℕ) : ℤ) - n : ℤ) = v.1 i
      rw [Int.toNat_of_nonneg (hk' i).1, add_sub_cancel_right, ← hki i]
    · change ((u.2 : ℕ) + ((v.2 : ℕ) + n - u.2) - n) % (T + 1) = v.2
      rw [show (u.2 : ℕ) + ((v.2 : ℕ) + n - u.2) - n = v.2 by omega,
        Nat.mod_eq_of_lt v.2.isLt]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  simp [pow_succ]

/-! ### The coarse faults -/

open Classical in
/-- The edges between blocks whose first block contains a bad vertex. -/
noncomputable def coarseFaults (hT : T + 1 = b * (T' + 1)) (L' R : ℕ) [NeZero L']
    (Φ : Finset (Fault D L T)) : Finset (Fault D L' T') :=
  univ.filter fun e' => ∃ v, blockVert hT v = (stEnds e').1 ∧ BadAt stEnds stOpen R Φ v

theorem mem_coarseFaults {hT : T + 1 = b * (T' + 1)} {R : ℕ} {Φ : Finset (Fault D L T)}
    {e' : Fault D L' T'} : e' ∈ coarseFaults hT L' R Φ ↔
      ∃ v, blockVert hT v = (stEnds e').1 ∧ BadAt stEnds stOpen R Φ v := by
  simp only [coarseFaults, mem_filter, mem_univ, true_and]

open Classical in
/-- The edges that decide whether a block contains a bad vertex. -/
noncomputable def region (hT : T + 1 = b * (T' + 1)) (R : ℕ) (v' : Vert D L' T') :
    Finset (Fault D L T) :=
  univ.filter fun e => ∃ v, blockVert hT v = v' ∧ e ∈ nearEdges stEnds (7 * R + 1) v

omit [NeZero L'] in
theorem mem_region {hT : T + 1 = b * (T' + 1)} {R : ℕ} {v' : Vert D L' T'} {e : Fault D L T} :
    e ∈ region hT R v' ↔ ∃ v, blockVert hT v = v' ∧ e ∈ nearEdges stEnds (7 * R + 1) v := by
  simp only [region, mem_filter, mem_univ, true_and]

omit [NeZero L'] in
theorem close_ends (e : Fault D L T) (c c' : Bool) :
    Close stEnds 1 (endOf stEnds (e, c)) (endOf stEnds (e, c')) := by
  by_cases hcc : c' = c
  · rw [hcc]; exact .refl _ _
  · have h : c' = !c := by cases c <;> cases c' <;> first | rfl | exact absurd rfl hcc
    rw [h]
    exact close_mirror (e, c)

omit [NeZero L'] in
/-- The regions of blocks that are not neighbours are disjoint. -/
theorem region_disjoint (hT : T + 1 = b * (T' + 1)) (hL : L = b * L') {R : ℕ}
    (hb : 14 * R + 3 ≤ b) {u' v' : Vert D L' T'} (h : ¬ StNear 1 u' v') :
    Disjoint (region (L := L) hT R u') (region hT R v') := by
  rw [disjoint_left]
  intro e hu hv
  obtain ⟨u, hu', hu⟩ := mem_region.1 hu
  obtain ⟨v, hv', hv⟩ := mem_region.1 hv
  obtain ⟨c, hc⟩ := mem_nearEdges.1 hu
  obtain ⟨c', hc'⟩ := mem_nearEdges.1 hv
  have h2 : Close stEnds (7 * R + 1 + 1 + (7 * R + 1)) u v :=
    (hc.trans (close_ends e c c')).trans hc'.symm
  have h3 : Close stEnds b u v := h2.mono (by omega)
  have h4 := stNear_block (L' := L') hT (by omega) hL (stNear_of_close h3)
  rw [hu', hv'] at h4
  exact h h4

omit [NeZero L'] in
/-- A block is contained in the ball of radius `b` around its corner. -/
theorem stNear_corner (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L')
    (v : Vert D L T) : StNear b (cornerVert hT hb (blockVert (L' := L') hT v)) v := by
  refine ⟨fun i => ⟨(((v.1 i).val % b : ℕ) : ℤ), ?_, ?_⟩, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.mod_lt _ hb).le
  · have h1 : (v.1 i).val / b < L' := Nat.div_lt_of_lt_mul (hL ▸ ZMod.val_lt (v.1 i))
    change v.1 i = ((b * (blockOf L' b (v.1 i)).val : ℕ) : ZMod L) + _
    unfold blockOf
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1]
    have h2 := Nat.div_add_mod (v.1 i).val b
    conv_lhs => rw [← ZMod.natCast_zmod_val (v.1 i), ← h2]
    rw [Nat.cast_add, Int.cast_natCast]
  · have h2 := Nat.div_add_mod (v.2 : ℕ) b
    have h3 := Nat.mod_lt (v.2 : ℕ) hb
    change (v.2 : ℕ) ≤ b * ((v.2 : ℕ) / b) + b
    omega
  · have h2 := Nat.div_add_mod (v.2 : ℕ) b
    change b * ((v.2 : ℕ) / b) ≤ (v.2 : ℕ) + b
    omega

omit [NeZero L'] in
/-- The number of edges in a region. -/
theorem card_region_le (hD : 0 < D) (hT : T + 1 = b * (T' + 1)) (hL : L = b * L') {R : ℕ}
    (hb : 14 * R + 3 ≤ b) (v' : Vert D L' T') :
    #(region (L := L) hT R v') ≤ 2 * (D + 1) * (3 * b) ^ (D + 1) := by
  classical
  have hb0 : 0 < b := by omega
  set B : Finset (Vert D L T) := univ.filter fun v => StNear (b + (7 * R + 1))
    (cornerVert hT hb0 v') v with hB
  have hsub : region (L := L) hT R v' ⊆ (B ×ˢ (univ : Finset (Port D))).image fun a =>
      (port hD a.1 a.2).1 := by
    intro e he
    obtain ⟨v, rfl, hv⟩ := mem_region.1 he
    obtain ⟨c, hc⟩ := mem_nearEdges.1 hv
    obtain ⟨π, hπ⟩ := exists_port hD (endOf stEnds (e, c)) (e, c) rfl
    refine mem_image.2 ⟨(endOf stEnds (e, c), π), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩,
      mem_univ _⟩, by rw [hπ]⟩
    exact (stNear_corner hT hb0 hL v).trans (stNear_of_close hc)
  calc #(region (L := L) hT R v') ≤ #(B ×ˢ (univ : Finset (Port D))) :=
        (card_le_card hsub).trans card_image_le
    _ = #B * (2 * (D + 1)) := by
        rw [card_product, card_univ]
        congr 1
        simp; ring
    _ ≤ (3 * b) ^ (D + 1) * (2 * (D + 1)) := by
        refine Nat.mul_le_mul_right _ ((card_stNear_le _ _).trans (Nat.pow_le_pow_left ?_ _))
        omega
    _ = _ := by ring

omit [NeZero L'] in
theorem StNear.symm {n : ℕ} {u v : Vert D L' T'} (h : StNear n u v) : StNear n v u :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- **Separated blocks.** Every set of coarse edges contains edges whose first ends are pairwise not
neighbours, at least one in `(D + 1) 3^(D+1)`. -/
theorem exists_separated (S : Finset (Fault D L' T')) : ∃ A : Finset (Vert D L' T'),
    (∀ a ∈ A, ∃ e ∈ S, (stEnds e).1 = a) ∧
      (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ¬ StNear 1 a a') ∧
      #S ≤ (D + 1) * 3 ^ (D + 1) * #A := by
  classical
  set H := S.image fun e => (stEnds e).1 with hH
  -- a largest separated set of first ends
  obtain ⟨A, hA, hmax⟩ := exists_max_image (H.powerset.filter fun A =>
    ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ¬ StNear 1 a a') card
      ⟨∅, mem_filter.2 ⟨mem_powerset.2 (empty_subset _), by simp⟩⟩
  obtain ⟨hAH, hsep⟩ := mem_filter.1 hA
  rw [mem_powerset] at hAH
  have hcover : H ⊆ A.biUnion fun a => univ.filter fun v => StNear 1 a v := by
    intro v hv
    by_contra hno
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, not_exists, not_and] at hno
    have hvA : v ∉ A := fun h => hno v h ⟨near_refl _ _, Nat.le_succ _, Nat.le_succ _⟩
    have h1 := hmax (insert v A) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hv hAH), ?_⟩)
    · rw [card_insert_of_notMem hvA] at h1; omega
    · intro a ha a' ha' hne
      rcases mem_insert.1 ha with h2 | h2 <;> rcases mem_insert.1 ha' with h3 | h3
      · exact absurd (h2.trans h3.symm) hne
      · rw [h2]; exact fun h => hno a' h3 h.symm
      · rw [h3]; exact hno a h2
      · exact hsep a h2 a' h3 hne
  have h1 : #H ≤ 3 ^ (D + 1) * #A := by
    calc #H ≤ ∑ a ∈ A, #(univ.filter fun v => StNear 1 a v) :=
          (card_le_card hcover).trans card_biUnion_le
      _ ≤ ∑ _a ∈ A, 3 ^ (D + 1) := sum_le_sum fun a _ => card_stNear_le 1 a
      _ = 3 ^ (D + 1) * #A := by rw [sum_const, smul_eq_mul, mul_comm]
  have h2 : #S ≤ (D + 1) * #H := by
    refine card_le_mul_card_image S (D + 1) fun a _ => ?_
    -- an edge is determined by its first end and its direction
    let dir : Fault D L' T' → Option (Fin D) := Sum.elim (fun g => some g.1.2) fun _ => none
    calc #(S.filter fun e => (stEnds e).1 = a) ≤ #(univ : Finset (Option (Fin D))) := by
          refine card_le_card_of_injOn dir (fun _ _ => mem_univ _) fun e he f hf hef => ?_
          have h3 := (mem_filter.1 he).2.trans (mem_filter.1 hf).2.symm
          obtain ⟨⟨x, i⟩, s⟩ | ⟨x, s⟩ := e <;> obtain ⟨⟨y, j⟩, t⟩ | ⟨y, t⟩ := f
          · simp only [dir, Sum.elim_inl, Option.some.injEq] at hef
            have h4 : (x, s) = (y, t) := h3
            rw [(Prod.mk.inj h4).1, (Prod.mk.inj h4).2, hef]
          · simp [dir] at hef
          · simp [dir] at hef
          · have h4 : (x, s.castSucc) = (y, t.castSucc) := h3
            rw [(Prod.mk.inj h4).1, Fin.castSucc_injective _ (Prod.mk.inj h4).2]
      _ = D + 1 := by simp
  refine ⟨A, fun a ha => ?_, hsep, h2.trans ?_⟩
  · obtain ⟨e, he, h⟩ := mem_image.1 (hAH ha)
    exact ⟨e, he, h⟩
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ h1

/-! ### The noise on the blocks -/

open Classical in
/-- **The coarse faults are local stochastic.** -/
theorem isLocalStochastic_coarse (hD : 0 < D) (hT : T + 1 = b * (T' + 1)) (hL : L = b * L')
    {R : ℕ} (hb : 14 * R + 3 ≤ b) {w : Finset (Fault D L T) → ℝ} {p q p' : ℝ}
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hpq : p ≤ q ^ 10)
    (hq : 16 * Real.exp 1 * (D + 1) * q ≤ 1) (hp0' : 0 ≤ p') (hp1' : p' ≤ 1)
    (hrate : (3 * b : ℝ) ^ (D + 1) * (8 * Real.exp 1 * (D + 1) * q) ^ (R + 1) ≤
      p' ^ ((D + 1) * 3 ^ (D + 1))) :
    IsLocalStochastic (pathPushWeight (coarseFaults hT L' R) w) (fun _ => p') where
  nonneg Φ' := sum_nonneg fun Φ _ => by split_ifs; exacts [h.nonneg Φ, le_rfl]
  sum_eq_one := by
    have h1 := sum_pathPushWeight (coarseFaults hT L' R) w fun _ => True
    simp only [filter_true] at h1
    rw [h1, h.sum_eq_one]
  sum_superset_le S := by
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    set r := 8 * Real.exp 1 * (D + 1) * q with hr
    have hr0 : 0 ≤ r := by positivity
    have hr2 : r ≤ 1 / 2 := by rw [hr]; linarith
    have hrr : 2 * Real.exp 1 * ((4 * (D + 1) : ℕ) : ℝ) * q = r := by rw [hr]; push_cast; ring
    have hq1 : q ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 16 * Real.exp 1 * (D + 1) := by nlinarith
      nlinarith
    obtain ⟨A, hAS, hsep, hcard⟩ := exists_separated S
    have h1 := (edgeGraph (stEnds (D := D) (L := L) (T := T)) stOpen).prob_forall_dense_le
      (M := 10) (d := R + 1) (m := 2 * (D + 1) * (3 * b) ^ (D + 1)) (by norm_num)
      (st_card_neighbor_le (L := L) (T := T) hD) (by omega) (Nat.succ_le_succ (Nat.zero_le R)) h
      hp0 hq0 hq1 hpq (by rw [hrr]; linarith) A (region (L := L) hT R)
      (fun a ha a' ha' hne => region_disjoint hT hL hb (hsep a ha a' ha' hne))
      fun a _ => card_region_le hD hT hL hb a
    rw [hrr] at h1
    have hε : ((2 * (D + 1) * (3 * b) ^ (D + 1) : ℕ) : ℝ) /
        (Real.exp 1 * ((4 * (D + 1) : ℕ) : ℝ)) * r ^ (R + 1) / (1 - r) ≤
          p' ^ ((D + 1) * 3 ^ (D + 1)) := by
      refine le_trans ?_ hrate
      have h2 : ((2 * (D + 1) * (3 * b) ^ (D + 1) : ℕ) : ℝ) /
          (Real.exp 1 * ((4 * (D + 1) : ℕ) : ℝ)) ≤ (3 * b : ℝ) ^ (D + 1) / 2 := by
        rw [div_le_iff₀ (by positivity)]
        push_cast
        have h3 : (0 : ℝ) ≤ (3 * b : ℝ) ^ (D + 1) * (D + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left he h3]
      rw [div_le_iff₀ (by linarith)]
      have h4 : (0 : ℝ) ≤ r ^ (R + 1) := by positivity
      have h5 : (0 : ℝ) ≤ (3 * b : ℝ) ^ (D + 1) * r ^ (R + 1) := by positivity
      calc _ ≤ (3 * b : ℝ) ^ (D + 1) / 2 * r ^ (R + 1) := by gcongr
        _ = (3 * b : ℝ) ^ (D + 1) * r ^ (R + 1) * (1 / 2) := by ring
        _ ≤ _ := by gcongr; linarith
    rw [sum_pathPushWeight]
    calc ∑ Φ with S ⊆ coarseFaults hT L' R Φ, w Φ
        ≤ _ := by
          refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_)
            fun Φ _ _ => h.nonneg Φ) h1
          have h2 := (mem_filter.1 hΦ).2
          simp only [mem_filter, mem_univ, true_and]
          intro a ha
          obtain ⟨e, he, rfl⟩ := hAS a ha
          obtain ⟨v, hv, hbad⟩ := mem_coarseFaults.1 (h2 he)
          obtain ⟨C, h3, h4, h5⟩ := hbad
          refine ⟨C, h3, h4, h5.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
          refine inter_subset_inter_left (inter_subset_inter_left fun f hf => ?_)
          exact mem_region.2 ⟨v, hv, hf⟩
      _ ≤ (p' ^ ((D + 1) * 3 ^ (D + 1))) ^ #A := by
          refine pow_le_pow_left₀ ?_ hε _
          have : 0 ≤ 1 - r := by linarith
          positivity
      _ = p' ^ ((D + 1) * 3 ^ (D + 1) * #A) := (pow_mul _ _ _).symm
      _ ≤ p' ^ #S := pow_le_pow_of_le_one hp0' hp1' hcard
      _ = ∏ _l ∈ S, p' := by rw [prod_const]

end LocalDecoder.Memory
