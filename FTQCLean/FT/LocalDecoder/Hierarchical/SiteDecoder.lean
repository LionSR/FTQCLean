/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Hierarchical.FloodRegister

/-!
# Hierarchical decoders with nearest-neighbour signals

A `SiteDecoder` has a state from a finite set at every site of `(ℤ/L)^D`. The new state of a site is
determined by the input at the site and the old states of the site and its neighbours. Corrections
on an edge come from the state of the first end of the edge.

* `floodLocal`: the local decoder with parameter `R`, from the content of `FloodRegister.lean`.
* `composeSite`: the composed decoder. A decoder for the blocks of side `b` is simulated: the state
  of a block after `k` steps is computed at the corner of the block, and passed on from site to
  site. Every site holds the states of the `3^D` nearest blocks, each with a delay equal to the
  distance of the corner. A step for blocks takes `b` rounds, which is the time a signal needs from
  one corner to the next.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Memory

open Torus

/-- A decoder with a finite state at every site and nearest-neighbour signals. -/
structure SiteDecoder (D L T : ℕ) where
  /-- the states of a site -/
  W : Type
  fin : Fintype W
  /-- the state of a site after `t` rounds -/
  state : (Vert D L T → F2) → ℕ → Site D L → W
  /-- the corrections in the round `t`, from the state of the site after this round -/
  out : ℕ → Site D L → W → Fault D L T → F2
  state_zero : ∀ σ σ' x, state σ 0 x = state σ' 0 x
  state_succ : ∀ σ σ' t x, input σ t x = input σ' t x →
    (∀ x', x' = x ∨ SiteAdj x x' → state σ t x' = state σ' t x') →
      state σ (t + 1) x = state σ' (t + 1) x
  out_base : ∀ t x w e, out t x w e ≠ 0 → (stEnds e).1.1 = x

variable {D L T L' T' b : ℕ} [NeZero L] [NeZero L']

/-- The sum of the corrections of all sites up to `ℓ` rounds after the last measurement. -/
def SiteDecoder.Computes (M : SiteDecoder D L T) (ℓ : ℕ) (dec : StDecoder D L T) : Prop :=
  ∀ σ, ∑ t ∈ range (T + 1 + ℓ), ∑ x, M.out t x (M.state σ (t + 1) x) = dec σ

/-! ### Dependence on the syndrome nearby -/

theorem localDecoder_congr_near {R : ℕ} {σ σ' : Vert D L T → F2} {e : Fault D L T}
    (h : ∀ v, StNear (6 * R) (stEnds e).1 v → σ v = σ' v) :
    localDecoder D L T R σ e = localDecoder D L T R σ' e :=
  localCorr_congr fun v hv => h v (stNear_of_close hv)

theorem remaining_congr_near {R : ℕ} {σ σ' : Vert D L T → F2} {v : Vert D L T}
    (h : ∀ u, StNear (6 * R + 1) v u → σ u = σ' u) :
    remaining D L T R σ v = remaining D L T R σ' v := by
  refine congrArg₂ (· + ·) (h v ⟨near_refl _ _, by omega, by omega⟩) ?_
  rw [← relBd_st_eq, ← relBd_st_eq]
  refine relBd_congr_at (fun _ => not_false) fun g hg => localDecoder_congr_near fun u hu => ?_
  have h1 := stNear_of_close (close_ends g.1 g.2 false)
  have h5 : endOf stEnds (g.1, g.2) = v := hg
  rw [h5] at h1
  have h2 : StNear (1 + 6 * R) v u := h1.trans hu
  exact h u (by rwa [add_comm] at h2)

/-! ### One level -/

/-- The delay of the local decoder. -/
def localDelay (D R : ℕ) : ℕ := 6 * R + D * (6 * R) + 1

/-- **The local decoder with nearest-neighbour signals.** -/
noncomputable def floodLocal (D L T R : ℕ) [NeZero L] : SiteDecoder D L T where
  W := (Fin D → Fin (2 * (6 * R) + 1)) → Fin (localDelay D R + 6 * R) → F2
  fin := inferInstance
  state := flood (6 * R) (localDelay D R + 6 * R)
  out t x K e := if (stEnds e).1.1 = x ∧ ((stEnds e).1.2 : ℕ) + localDelay D R = t + 1 then
    localDecoder D L T R (readFlood T (t + 1) x K) e else 0
  state_zero σ σ' x := by rw [flood_zero, flood_zero]
  state_succ _ _ _ _ := flood_succ _ _
  out_base t x w e h := by
    by_contra hne
    exact h (ite_eq_right fun h' => hne h'.1)

theorem floodLocal_computes (R : ℕ) :
    (floodLocal D L T R).Computes (localDelay D R) (localDecoder D L T R) := by
  intro σ
  funext e
  have h1 := (stEnds e).1.2.isLt
  have hout : ∀ t x K, (floodLocal D L T R).out t x K e =
      if (stEnds e).1.1 = x ∧ ((stEnds e).1.2 : ℕ) + localDelay D R = t + 1 then
        localDecoder D L T R (readFlood T (t + 1) x K) e else 0 := fun _ _ _ => rfl
  rw [Finset.sum_apply, sum_eq_single_of_mem (((stEnds e).1.2 : ℕ) + localDelay D R - 1)
    (mem_range.2 (by unfold localDelay; omega)) fun t _ ht => ?_]
  · have h2 : ((stEnds e).1.2 : ℕ) + localDelay D R =
        ((stEnds e).1.2 : ℕ) + localDelay D R - 1 + 1 := by unfold localDelay; omega
    rw [Finset.sum_apply, sum_eq_single_of_mem (stEnds e).1.1 (mem_univ _) fun x _ hx => ?_]
    · rw [hout, ite_eq_left ⟨rfl, h2⟩, ← h2]
      refine localDecoder_congr_near fun v hv => ?_
      refine readFlood_flood σ (known_of_near le_rfl hv.1 ?_ ?_)
      · have := hv.2.1; unfold localDelay; omega
      · have := hv.2.2; omega
    · rw [hout]
      exact ite_eq_right fun h => hx h.1.symm
  · rw [Finset.sum_apply]
    refine sum_eq_zero fun x _ => ?_
    rw [hout]
    exact ite_eq_right fun h => ht (by omega)

/-! ### Blocks and corners -/

omit [NeZero L'] in
/-- The position in the block after one step. -/
theorem val_succ_mod (hL : L = b * L') (a : ZMod L) :
    (a + 1).val % b = (a.val % b + 1) % b := by
  have h1 : a + 1 = ((a.val + 1 : ℕ) : ZMod L) := by simp
  rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ ⟨L', hL⟩, Nat.mod_add_mod]

/-- The block with the index `c` near `x`. -/
def nearBlock (L' b : ℕ) (x : Site D L) (c : Fin D → Fin 3) : Site D L' := fun i =>
  blockOf L' b (x i) + (((c i : ℤ) - 1 : ℤ) : ZMod L')

/-- The displacement from `x` to the corner of this block. -/
def cornerDisp (b : ℕ) (x : Site D L) (c : Fin D → Fin 3) (i : Fin D) : ℤ :=
  b * ((c i : ℤ) - 1) - ((x i).val % b : ℕ)

omit [NeZero L'] in
/-- One step towards a corner, in one coordinate. -/
theorem exists_step (hb : 1 < b) (hL : L = b * L') (a : ZMod L) (c : Fin 3)
    (h : (b : ℤ) * ((c : ℤ) - 1) - (a.val % b : ℕ) ≠ 0) :
    ∃ c' : Fin 3,
      blockOf L' b (a + ((stepSign (b * ((c : ℤ) - 1) - (a.val % b : ℕ)) : ℤ) : ZMod L)) +
          (((c' : ℤ) - 1 : ℤ) : ZMod L') = blockOf L' b a + (((c : ℤ) - 1 : ℤ) : ZMod L') ∧
      (b : ℤ) * ((c' : ℤ) - 1) -
          ((a + ((stepSign (b * ((c : ℤ) - 1) - (a.val % b : ℕ)) : ℤ) : ZMod L)).val % b : ℕ) =
        nearer (b * ((c : ℤ) - 1) - (a.val % b : ℕ)) := by
  have hb0 : 0 < b := by omega
  have hmod := Nat.mod_lt a.val hb0
  by_cases hpos : 0 < (b : ℤ) * ((c : ℤ) - 1) - (a.val % b : ℕ)
  · -- one step up; the corner is in the next block
    have hc : (c : ℕ) = 2 := by
      have := c.isLt
      by_contra hne
      have h1 : (c : ℤ) - 1 ≤ 0 := by omega
      nlinarith
    have hs : stepSign (b * ((c : ℤ) - 1) - (a.val % b : ℕ)) = 1 := ite_eq_left hpos
    have hn : nearer (b * ((c : ℤ) - 1) - (a.val % b : ℕ)) =
        b * ((c : ℤ) - 1) - (a.val % b : ℕ) - 1 := ite_eq_left hpos
    rw [hs, hn, Int.cast_one, blockOf_succ hb0 hL, val_succ_mod hL, hc]
    by_cases hlast : a.val % b + 1 = b
    · refine ⟨1, ?_, ?_⟩
      · rw [ite_eq_left hlast]; norm_num
      · rw [hlast, Nat.mod_self, show ((1 : Fin 3) : ℕ) = 1 from rfl]
        generalize a.val % b = m at hlast ⊢
        norm_num
        omega
    · refine ⟨2, ?_, ?_⟩
      · rw [ite_eq_right hlast]; norm_num
      · rw [Nat.mod_eq_of_lt (by omega : a.val % b + 1 < b)]
        push_cast
        norm_num
        ring
  · -- one step down
    have hs : stepSign (b * ((c : ℤ) - 1) - (a.val % b : ℕ)) = -1 := ite_eq_right hpos
    have hn : nearer (b * ((c : ℤ) - 1) - (a.val % b : ℕ)) =
        b * ((c : ℤ) - 1) - (a.val % b : ℕ) + 1 := ite_eq_right hpos
    rw [hs, hn]
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, (sub_add_cancel a 1).symm⟩
    have h1 : a' + 1 + ((-1 : ℤ) : ZMod L) = a' := by push_cast; ring
    have h2 := val_succ_mod hL a'
    rw [h2] at h hpos
    rw [h1, blockOf_succ hb0 hL, h2]
    have hmod' := Nat.mod_lt a'.val hb0
    by_cases hlast : a'.val % b + 1 = b
    · rw [hlast, Nat.mod_self] at h hpos ⊢
      have hc : (c : ℕ) = 0 := by
        have := c.isLt
        by_contra hne
        have h3 : 0 ≤ (b : ℤ) * ((c : ℤ) - 1) := mul_nonneg (by positivity) (by omega)
        push_cast at h hpos
        omega
      refine ⟨1, ?_, ?_⟩
      · rw [ite_eq_left rfl, hc, show ((1 : Fin 3) : ℕ) = 1 from rfl]; push_cast; ring
      · rw [hc, show ((1 : Fin 3) : ℕ) = 1 from rfl]
        generalize a'.val % b = m at hlast ⊢
        norm_num
        omega
    · refine ⟨c, ?_, ?_⟩
      · rw [ite_eq_right hlast, add_zero]
      · rw [Nat.mod_eq_of_lt (by omega : a'.val % b + 1 < b)]
        push_cast
        ring

omit [NeZero L'] in
/-- The neighbour nearer to the corner sees the same block. -/
theorem exists_nearer (hb : 1 < b) (hL : L = b * L') (x : Site D L) (c : Fin D → Fin 3)
    (h : len1 (cornerDisp b x c) ≠ 0) : ∃ x' c', SiteAdj x x' ∧
      nearBlock L' b x' c' = nearBlock L' b x c ∧
        len1 (cornerDisp b x' c') + 1 = len1 (cornerDisp b x c) := by
  obtain ⟨i, hi⟩ : ∃ i, cornerDisp b x c i ≠ 0 := by
    by_contra hno
    push Not at hno
    exact h (sum_eq_zero fun i _ => by rw [hno i]; rfl)
  obtain ⟨c', h1, h2⟩ := exists_step hb hL (x i) (c i) hi
  refine ⟨stepSite x i (stepSign (cornerDisp b x c i)), Function.update c i c',
    siteAdj_stepSite x i _, funext fun j => ?_, ?_⟩
  · unfold nearBlock stepSite
    by_cases hj : j = i
    · subst hj
      rw [Pi.add_apply, Pi.single_eq_same, Function.update_self]
      exact h1
    · rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero, Function.update_of_ne hj]
  · rw [← len1_update hi]
    congr 2
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      unfold cornerDisp stepSite
      rw [Pi.add_apply, Pi.single_eq_same, Function.update_self]
      exact h2
    · rw [Function.update_of_ne hj]
      unfold cornerDisp stepSite
      rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero, Function.update_of_ne hj]

omit [NeZero L'] in
/-- At a corner, a neighbour of the site knows the states of a neighbouring block with the delay
`b - 1`. -/
theorem exists_corner_neighbour (hb : 1 < b) (hL : L = b * L') {x : Site D L}
    (hx : ∀ i, (x i).val % b = 0) {y : Site D L'}
    (hy : SiteAdj (fun i => blockOf L' b (x i)) y) :
    ∃ x' c, SiteAdj x x' ∧ nearBlock L' b x' c = y ∧ len1 (cornerDisp b x' c) = b - 1 := by
  have hb0 : 0 < b := by omega
  have hsingle : ∀ (d : Fin D → ℤ) (i : Fin D), (∀ j, j ≠ i → d j = 0) →
      len1 d = (d i).natAbs := fun d i h => by
    unfold len1
    exact sum_eq_single_of_mem i (mem_univ _) fun j _ hj => by rw [h j hj]; rfl
  obtain ⟨i, hy | hy⟩ := hy
  · have hlast : ¬ (x i).val % b + 1 = b := by rw [hx i]; omega
    refine ⟨x + Pi.single i 1, Function.update (fun _ => 1) i 2, ⟨i, Or.inl rfl⟩,
      funext fun j => ?_, ?_⟩
    · rw [hy]
      unfold nearBlock
      by_cases hj : j = i
      · subst hj
        rw [Pi.add_apply, Pi.single_eq_same, blockOf_succ hb0 hL, ite_eq_right hlast,
          Function.update_self, Pi.add_apply, Pi.single_eq_same]
        norm_num
      · rw [Pi.add_apply, Pi.single_eq_of_ne hj, Function.update_of_ne hj, Pi.add_apply,
          Pi.single_eq_of_ne hj]
        simp
    · rw [hsingle _ i fun j hj => ?_]
      · unfold cornerDisp
        rw [Pi.add_apply, Pi.single_eq_same, val_succ_mod hL, hx i, Function.update_self,
          Nat.mod_eq_of_lt (by omega : 0 + 1 < b)]
        push_cast
        norm_num
        omega
      · unfold cornerDisp
        rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero, hx j, Function.update_of_ne hj]
        simp
  · -- the block below
    have h1 : ((x i - 1).val % b + 1) % b = 0 := by
      rw [← val_succ_mod hL, sub_add_cancel, hx i]
    have hmod := Nat.mod_lt (x i - 1).val hb0
    have hlast : (x i - 1).val % b + 1 = b := by
      by_contra hne
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      omega
    refine ⟨x - Pi.single i 1, fun _ => 1, ⟨i, Or.inr (sub_add_cancel _ _).symm⟩,
      funext fun j => ?_, ?_⟩
    · have hyj := congrFun hy j
      unfold nearBlock
      by_cases hj : j = i
      · subst hj
        have h2 := blockOf_succ (L' := L') hb0 hL (x j - 1)
        rw [sub_add_cancel, ite_eq_left hlast] at h2
        rw [Pi.add_apply, Pi.single_eq_same, h2] at hyj
        rw [Pi.sub_apply, Pi.single_eq_same, add_right_cancel hyj]
        simp
      · rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero] at hyj
        rw [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero, hyj]
        simp
    · rw [hsingle _ i fun j hj => ?_]
      · unfold cornerDisp
        rw [Pi.sub_apply, Pi.single_eq_same]
        simp only [Fin.val_one, Nat.cast_one, sub_self, mul_zero, zero_sub, Int.natAbs_neg,
          Int.natAbs_natCast]
        omega
      · unfold cornerDisp
        rw [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero, hx j]
        simp

omit [NeZero L] [NeZero L'] in
theorem len1_cornerDisp_le (hb : 0 < b) (x : Site D L) (c : Fin D → Fin 3) :
    len1 (cornerDisp b x c) ≤ D * (2 * b) := by
  calc len1 (cornerDisp b x c) ≤ ∑ _i : Fin D, 2 * b := by
        refine sum_le_sum fun i _ => ?_
        have h1 := Nat.mod_lt (x i).val hb
        have h2 := (c i).isLt
        unfold cornerDisp
        have h3 : (c i : ℕ) = 0 ∨ (c i : ℕ) = 1 ∨ (c i : ℕ) = 2 := by omega
        rcases h3 with h3 | h3 | h3 <;> rw [h3] <;> push_cast <;> omega
    _ = D * (2 * b) := by simp

omit [NeZero L'] in
/-- Two sites of a block are at distance at most `b`. -/
theorem near_of_block (hb : 0 < b) (hL : L = b * L') {x y : Site D L}
    (h : ∀ i, blockOf L' b (x i) = blockOf L' b (y i)) : Near b x y := by
  intro i
  have hx : (x i).val / b < L' := Nat.div_lt_of_lt_mul (hL ▸ ZMod.val_lt (x i))
  have hy : (y i).val / b < L' := Nat.div_lt_of_lt_mul (hL ▸ ZMod.val_lt (y i))
  have h1 : (x i).val / b = (y i).val / b := by
    have h2 := congrArg ZMod.val (h i)
    unfold blockOf at h2
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h2
  have h3 := Nat.div_add_mod (x i).val b
  have h4 := Nat.div_add_mod (y i).val b
  have h5 := Nat.mod_lt (x i).val hb
  have h6 := Nat.mod_lt (y i).val hb
  rw [h1] at h3
  refine ⟨((y i).val : ℤ) - (x i).val, abs_le.2 ⟨by omega, by omega⟩, ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  ring

/-! ### The composed decoder -/

/-- Entries of the syndrome near `x` in space and near the block round `k` in time. -/
def InWindow (b R k : ℕ) (x : Site D L) (u : Vert D L T) : Prop :=
  Near (2 * b) x u.1 ∧ (u.2 : ℕ) < b * (k + 1) + (6 * R + 1) ∧ b * k ≤ u.2 + (6 * R + 1)

variable {hT : T + 1 = b * (T' + 1)} {hb : 0 < b} {hL : L = b * L'} {R : ℕ}

omit [NeZero L'] in
/-- Near a vertex of the block round `k` that lies in the block of `x`. -/
theorem inWindow_of_near (hb : 0 < b) (hL : L = b * L') (hbR : 6 * R + 1 ≤ b) {k : ℕ}
    {x : Site D L} {v u : Vert D L T} (hk : (v.2 : ℕ) / b = k)
    (hx : ∀ i, blockOf L' b (x i) = blockOf L' b (v.1 i)) (h : StNear (6 * R + 1) v u) :
    InWindow b R k x u := by
  have h1 := Nat.div_add_mod (v.2 : ℕ) b
  have h2 := Nat.mod_lt (v.2 : ℕ) hb
  obtain ⟨h3, h4, h5⟩ := h
  rw [hk] at h1
  refine ⟨((near_of_block hb hL hx).trans h3).mono (by omega), ?_, by omega⟩
  rw [mul_add, mul_one]
  omega

/-- The corrections inside the blocks, on an edge at the site `x`, depend on a window. -/
theorem layerCorr_congr_near (hbR : 6 * R + 1 ≤ b) {k : ℕ} {σ σ' : Vert D L T → F2}
    {e : Fault D L T} (h : ∀ u, InWindow b R k (stEnds e).1.1 u → σ u = σ' u) :
    layerCorr hT hb hL R k σ e = layerCorr hT hb hL R k σ' e := by
  refine congrArg₂ (fun a a' : F2 => a + a') ?_ ?_
  · change (if _ then _ else _) = if _ then _ else _
    by_cases h1 : ((stEnds e).1.2 : ℕ) / b = k
    · rw [ite_eq_left h1, ite_eq_left h1]
      refine localDecoder_congr_near fun v hv => h v ?_
      exact inWindow_of_near hb hL hbR h1 (fun _ => rfl)
        ⟨hv.1.mono (Nat.le_succ _), by have := hv.2.1; omega, by have := hv.2.2; omega⟩
    · rw [ite_eq_right h1, ite_eq_right h1]
  · unfold Coarsening.clean
    rw [Finset.sum_apply, Finset.sum_apply]
    refine sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply]
    by_cases h0 : (coarsen hT hb hL).path v e = 0
    · rw [h0, smul_zero, smul_zero]
    · have h2 := ((coarsen hT hb hL).path_inside v e h0).2
      have h3 : ∀ i, blockOf L' b ((stEnds e).1.1 i) = blockOf L' b (v.1 i) := fun i =>
        congrFun (congrArg Prod.fst h2) i
      congr 1
      change (if _ then _ else _) = if _ then _ else _
      by_cases h1 : (v.2 : ℕ) / b = k
      · rw [ite_eq_left h1, ite_eq_left h1]
        exact remaining_congr_near fun u hu => h u (inWindow_of_near hb hL hbR h1 h3 hu)
      · rw [ite_eq_right h1, ite_eq_right h1]

/-- The parity of a block depends on a window. -/
theorem parities_congr_near (hbR : 6 * R + 1 ≤ b) {σ σ' : Vert D L T → F2} {x : Site D L}
    {v' : Vert D L' T'} (hx : ∀ i, blockOf L' b (x i) = v'.1 i)
    (h : ∀ u, InWindow b R v'.2 x u → σ u = σ' u) :
    parities hT hb hL R σ v' = parities hT hb hL R σ' v' := by
  unfold parities
  rw [Coarsening.pushV_apply, Coarsening.pushV_apply]
  refine sum_congr rfl fun v hv => remaining_congr_near fun u hu => h u ?_
  have h1 : blockVert hT v = v' := (mem_filter.1 hv).2
  refine inWindow_of_near hb hL hbR ?_ (fun i => ?_) hu
  · rw [← h1]; rfl
  · rw [hx i, ← h1]; rfl

/-- The corrections for an edge between blocks are on edges of its two blocks. -/
theorem lift_eq_zero {y : Site D L'} {c : Fault D L' T' → F2}
    (hc : ∀ e', c e' ≠ 0 → (stEnds e').1.1 = y) {e : Fault D L T}
    (hy : ∀ k, nearBlock L' b (stEnds e).1.1 k ≠ y) : (coarsen hT hb hL).lift c e = 0 := by
  set Q := coarsen hT hb hL with hQ
  -- the block of the edge is neither end of the coarse edge
  have key : ∀ e' : Fault D L' T', (stEnds e').1.1 = y →
      blockVert hT (stEnds e).1 ≠ (stEnds e').1 ∧ blockVert hT (stEnds e).1 ≠ (stEnds e').2 := by
    intro e' he'
    have h1 : (blockVert (L' := L') hT (stEnds e).1).1 ≠ y := fun h => by
      refine hy (fun _ => 1) (Eq.trans (funext fun i => ?_) h)
      simp [nearBlock, blockVert]
    refine ⟨fun h => h1 (by rw [h, he']), fun h => ?_⟩
    obtain ⟨⟨z, i⟩, s⟩ | ⟨z, s⟩ := e'
    · -- the block is `z + e_i`
      have h2 : (blockVert (L' := L') hT (stEnds e).1).1 = z + Pi.single i 1 := by rw [h]; rfl
      have h3 : z = y := he'
      refine hy (Function.update (fun _ => 1) i 0) (funext fun j => ?_)
      have h4 : blockOf L' b ((stEnds e).1.1 j) = z j + (Pi.single i 1 : Site D L') j :=
        congrFun h2 j
      unfold nearBlock
      rw [h4, ← h3]
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same, Function.update_self]
        simp
      · rw [Pi.single_eq_of_ne hj, Function.update_of_ne hj]
        simp
    · exact h1 (by rw [h]; exact he')
  unfold Coarsening.lift
  rw [Finset.sum_apply]
  refine sum_eq_zero fun e' _ => ?_
  by_cases h0 : c e' = 0
  · rw [h0, zero_smul]; rfl
  obtain ⟨h1, h2⟩ := key e' (hc e' h0)
  have hover := Q.over _ _ (Q.edge_cross e')
  have h3 : ∀ v, blockVert hT (stEnds e).1 ≠ blockVert (L' := L') hT v → Q.path v e = 0 :=
    fun v hv => by
      by_contra hne
      exact hv (Q.path_inside v e hne).2
  have h4 : (Pi.single (Q.cross e') 1 : Fault D L T → F2) e = 0 := by
    refine Pi.single_eq_of_ne (fun he => h1 ?_) 1
    rw [hover, he]; rfl
  rw [hover] at h1 h2
  rw [Pi.smul_apply, Pi.add_apply, Pi.add_apply, h4, h3 _ h1, h3 _ h2, add_zero, add_zero,
    smul_zero]

omit [NeZero L] [NeZero L'] in
/-- The blocks near a site are different, if there are at least three in every direction. -/
theorem nearBlock_injective (hL3 : 3 ≤ L') (x : Site D L) :
    Function.Injective (nearBlock L' b x) := by
  intro c c' h
  funext i
  have h1 := add_left_cancel (congrFun h i)
  have h2 : (((c i : ℤ) - c' i : ℤ) : ZMod L') = 0 := by
    push_cast at h1 ⊢
    linear_combination h1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  have h3 := (c i).isLt
  have h4 := (c' i).isLt
  have h5 : (c i : ℤ) - c' i = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd h2 (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

/-- The delay of the first step for blocks. -/
def blockDelay (D b : ℕ) : ℕ := (2 * D + 2) * b

/-- The number of steps for blocks in the first `t` rounds. -/
def blockSteps (D b t : ℕ) : ℕ := (t - blockDelay D b) / b

theorem blockSteps_eq {D b : ℕ} (hb : 0 < b) (k : ℕ) :
    blockSteps D b (b * k + blockDelay D b) = k := by
  unfold blockSteps
  rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hb]

theorem blockSteps_succ {D b : ℕ} (hb : 0 < b) (t : ℕ) :
    blockSteps D b (t + 1) = blockSteps D b t ∨
      ∃ k, t + 1 = b * (k + 1) + blockDelay D b ∧ blockSteps D b (t + 1 - b) = k := by
  by_cases h : blockDelay D b ≤ t ∧ b ∣ t - blockDelay D b + 1
  · obtain ⟨h1, k, hk⟩ := h
    have hk0 : k ≠ 0 := by rintro rfl; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    refine Or.inr ⟨j, by rw [← Nat.succ_eq_add_one, ← hk]; omega, ?_⟩
    have h2 : t + 1 - b = b * j + blockDelay D b := by
      rw [Nat.succ_eq_add_one, mul_add, mul_one] at hk; omega
    rw [h2, blockSteps_eq hb]
  · left
    unfold blockSteps
    by_cases h1 : blockDelay D b ≤ t
    · rw [show t + 1 - blockDelay D b = t - blockDelay D b + 1 by omega, Nat.succ_div,
        ite_eq_right fun h2 => h ⟨h1, h2⟩, add_zero]
    · rw [show t + 1 - blockDelay D b = 0 by omega, show t - blockDelay D b = 0 by omega]

omit [NeZero L] in
/-- What a step for blocks needs is known. -/
theorem known_of_inWindow (hbR : 6 * R + 1 ≤ b) {k t : ℕ}
    (ht : t = b * (k + 1) + blockDelay D b) {x : Site D L} {u : Vert D L T}
    (h : InWindow b R k x u) : Known (2 * b) (2 * blockDelay D b) t x u := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : blockDelay D b = D * (2 * b) + 2 * b := by unfold blockDelay; ring
  rw [mul_add, mul_one] at ht h2
  exact known_of_near le_rfl h1 (by omega) (by omega)

/-- The state of the composed decoder at a site. -/
noncomputable def composeState (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L') (R : ℕ)
    (M : SiteDecoder D L' T') (σ : Vert D L T → F2) (t : ℕ) (x : Site D L) :
    ((Fin D → Fin (2 * (2 * b) + 1)) → Fin (2 * blockDelay D b) → F2) ×
      ((Fin D → Fin 3) → M.W) :=
  (flood (2 * b) (2 * blockDelay D b) σ t x, fun c =>
    M.state (parities hT hb hL R σ) (blockSteps D b (t - len1 (cornerDisp b x c)))
      (nearBlock L' b x c))

theorem composeState_succ (hb1 : 1 < b) (hbR : 6 * R + 1 ≤ b) (M : SiteDecoder D L' T')
    {σ σ' : Vert D L T → F2} {t : ℕ} {x : Site D L} (hin : input σ t x = input σ' t x)
    (h : ∀ x', x' = x ∨ SiteAdj x x' →
      composeState hT hb hL R M σ t x' = composeState hT hb hL R M σ' t x') :
    composeState hT hb hL R M σ (t + 1) x = composeState hT hb hL R M σ' (t + 1) x := by
  have hflood := flood_succ (2 * b) (2 * blockDelay D b) hin
    fun x' hx' => congrArg Prod.fst (h x' hx')
  refine Prod.ext hflood (funext fun c => ?_)
  change M.state _ _ _ = M.state _ _ _
  by_cases hlen : len1 (cornerDisp b x c) = 0
  · -- a corner
    have hd : ∀ i, cornerDisp b x c i = 0 := fun i => by
      have := single_le_sum (f := fun i => (cornerDisp b x c i).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      unfold len1 at hlen
      omega
    have hc : ∀ i, (c i : ℕ) = 1 ∧ (x i).val % b = 0 := fun i => by
      have h1 := hd i
      have h2 := Nat.mod_lt (x i).val hb
      have h3 := (c i).isLt
      unfold cornerDisp at h1
      have h4 : (c i : ℕ) = 0 ∨ (c i : ℕ) = 1 ∨ (c i : ℕ) = 2 := by omega
      rcases h4 with h4 | h4 | h4 <;> rw [h4] at h1 <;> push_cast at h1 <;> omega
    have hblock : nearBlock L' b x c = fun i => blockOf L' b (x i) := funext fun i => by
      unfold nearBlock; rw [(hc i).1]; simp
    rw [hlen, Nat.sub_zero]
    rcases blockSteps_succ (D := D) hb t with hs | ⟨k, hk, hk'⟩
    · have h1 := congrFun (congrArg Prod.snd (h x (Or.inl rfl))) c
      change M.state _ (blockSteps D b (t - _)) _ = M.state _ (blockSteps D b (t - _)) _ at h1
      rw [hlen, Nat.sub_zero] at h1
      rw [hs, h1]
    · -- a step for blocks
      rw [hk, blockSteps_eq hb]
      refine M.state_succ _ _ k _ ?_ fun y hy => ?_
      · unfold input
        split_ifs with hkT
        · refine parities_congr_near hbR (x := x) (fun i => ?_) fun u hu => ?_
          · rw [hblock]
          · exact eq_of_flood_eq hflood (known_of_inWindow hbR hk hu)
        · rfl
      · rcases hy with rfl | hy
        · -- the state of the block itself does not change for `b` rounds
          have h1 := congrFun (congrArg Prod.snd (h x (Or.inl rfl))) c
          change M.state _ (blockSteps D b (t - _)) _ =
            M.state _ (blockSteps D b (t - _)) _ at h1
          have h2 : blockSteps D b t = k := by
            unfold blockSteps
            rw [mul_add, mul_one] at hk
            rw [show t - blockDelay D b = b * k + (b - 1) by omega, Nat.mul_add_div hb,
              Nat.div_eq_of_lt (by omega), add_zero]
          rwa [hlen, Nat.sub_zero, h2] at h1
        · rw [hblock] at hy
          obtain ⟨x', c', hadj, hy', hlen'⟩ :=
            exists_corner_neighbour hb1 hL (fun i => (hc i).2) hy
          have h1 := congrFun (congrArg Prod.snd (h x' (Or.inr hadj))) c'
          change M.state _ (blockSteps D b (t - _)) _ =
            M.state _ (blockSteps D b (t - _)) _ at h1
          rwa [hlen', hy', show t - (b - 1) = t + 1 - b by omega, hk'] at h1
  · -- the state comes from a neighbour
    obtain ⟨x', c', hadj, hb', hlen'⟩ := exists_nearer hb1 hL x c hlen
    have h1 := congrFun (congrArg Prod.snd (h x' (Or.inr hadj))) c'
    change M.state _ (blockSteps D b (t - _)) _ = M.state _ (blockSteps D b (t - _)) _ at h1
    rw [hb'] at h1
    rwa [← hlen', Nat.add_sub_add_right]

/-- **The composed decoder with nearest-neighbour signals.** Here `ℓ'` is the latency of the decoder
for blocks. -/
noncomputable def composeSite (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L')
    (R : ℕ) (hb1 : 1 < b) (hbR : 6 * R + 1 ≤ b) (M : SiteDecoder D L' T') (ℓ' : ℕ) :
    SiteDecoder D L T where
  W := ((Fin D → Fin (2 * (2 * b) + 1)) → Fin (2 * blockDelay D b) → F2) × ((Fin D → Fin 3) → M.W)
  fin := @instFintypeProd _ _ _ (@Pi.instFintype _ _ _ _ fun _ => M.fin)
  state := composeState hT hb hL R M
  out t x w e := if (stEnds e).1.1 = x then ∑ k ∈ range (T' + 1 + ℓ'),
    ((if t + 1 = b * (k + 1) + blockDelay D b then
      layerCorr hT hb hL R k (readFlood T (t + 1) x w.1) e else 0) +
    ∑ c, if t + 1 = b * (k + 1) + blockDelay D b + len1 (cornerDisp b x c) then
      (coarsen hT hb hL).lift (M.out k (nearBlock L' b x c) (w.2 c)) e else 0) else 0
  state_zero σ σ' x := by
    unfold composeState
    refine Prod.ext (by rw [flood_zero, flood_zero]) (funext fun c => ?_)
    simp only [Nat.zero_sub, blockSteps, Nat.zero_div]
    exact M.state_zero _ _ _
  state_succ _ _ _ _ := composeState_succ hb1 hbR M
  out_base t x w e h := by
    by_contra hne
    exact h (ite_eq_right hne)

/-- The latency of the composed decoder. -/
def siteLatency (D b ℓ' : ℕ) : ℕ := b * ℓ' + blockDelay D b + D * (2 * b)

theorem composeSite_computes {hb1 : 1 < b} {hbR : 6 * R + 1 ≤ b} (hL3 : 3 ≤ L')
    {M : SiteDecoder D L' T'} {ℓ' : ℕ} {dec' : StDecoder D L' T'} (h : M.Computes ℓ' dec') :
    (composeSite hT hb hL R hb1 hbR M ℓ').Computes (siteLatency D b ℓ')
      (compose hT hb hL R dec') := by
  intro σ
  funext e
  set x := (stEnds e).1.1 with hx
  set τ := parities hT hb hL R σ with hτ
  set Q := coarsen hT hb hL with hQ
  -- the site of the edge only
  have h1 : ∀ t, (∑ y, (composeSite hT hb hL R hb1 hbR M ℓ').out t y
      ((composeSite hT hb hL R hb1 hbR M ℓ').state σ (t + 1) y)) e =
      ∑ k ∈ range (T' + 1 + ℓ'), ((if t + 1 = b * (k + 1) + blockDelay D b then
        layerCorr hT hb hL R k (readFlood T (t + 1) x
          (flood (2 * b) (2 * blockDelay D b) σ (t + 1) x)) e else 0) +
      ∑ c, if t + 1 = b * (k + 1) + blockDelay D b + len1 (cornerDisp b x c) then
        Q.lift (M.out k (nearBlock L' b x c) (M.state τ
          (blockSteps D b (t + 1 - len1 (cornerDisp b x c))) (nearBlock L' b x c))) e else 0) := by
    intro t
    rw [Finset.sum_apply, sum_eq_single_of_mem x (mem_univ _) fun y _ hy => ?_]
    · exact ite_eq_left rfl
    · exact ite_eq_right (Ne.symm hy)
  -- every term occurs in exactly one round
  have hround : ∀ k ∈ range (T' + 1 + ℓ'), ∀ d ≤ D * (2 * b), ∀ f : ℕ → F2,
      ∑ t ∈ range (T + 1 + siteLatency D b ℓ'),
        (if t + 1 = b * (k + 1) + blockDelay D b + d then f t else 0) =
          f (b * (k + 1) + blockDelay D b + d - 1) := by
    intro k hk d hd f
    have h2 : b * (k + 1) ≤ b * (T' + 1 + ℓ') := Nat.mul_le_mul_left b (mem_range.1 hk)
    have h3 : 0 < b * (k + 1) := Nat.mul_pos hb (Nat.succ_pos k)
    rw [sum_eq_single_of_mem (b * (k + 1) + blockDelay D b + d - 1) (mem_range.2 ?_)
      fun t _ ht => ite_eq_right fun h => ht (by omega)]
    · exact ite_eq_left (by omega)
    · unfold siteLatency
      rw [hT]
      rw [mul_add b (T' + 1)] at h2
      omega
  have hlift : ∀ k ∈ range (T' + 1 + ℓ'), ∑ t ∈ range (T + 1 + siteLatency D b ℓ'), ∑ c,
      (if t + 1 = b * (k + 1) + blockDelay D b + len1 (cornerDisp b x c) then
        Q.lift (M.out k (nearBlock L' b x c) (M.state τ
          (blockSteps D b (t + 1 - len1 (cornerDisp b x c))) (nearBlock L' b x c))) e else 0) =
      Q.lift (∑ y, M.out k y (M.state τ (k + 1) y)) e := by
    intro k hk
    rw [sum_comm]
    have h2 : ∀ c, ∑ t ∈ range (T + 1 + siteLatency D b ℓ'),
        (if t + 1 = b * (k + 1) + blockDelay D b + len1 (cornerDisp b x c) then
          Q.lift (M.out k (nearBlock L' b x c) (M.state τ
            (blockSteps D b (t + 1 - len1 (cornerDisp b x c))) (nearBlock L' b x c))) e else 0) =
        Q.lift (M.out k (nearBlock L' b x c) (M.state τ (k + 1) (nearBlock L' b x c))) e := by
      intro c
      rw [hround k hk _ (len1_cornerDisp_le hb x c)]
      have h3 : 0 < b * (k + 1) := Nat.mul_pos hb (Nat.succ_pos k)
      rw [Nat.sub_add_cancel (by omega), Nat.add_sub_cancel, blockSteps_eq hb]
    have h4 : Q.lift (∑ y, M.out k y (M.state τ (k + 1) y)) =
        ∑ y, Q.lift (M.out k y (M.state τ (k + 1) y)) := by
      unfold Coarsening.lift
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_smul, Finset.sum_apply]
    rw [sum_congr rfl fun c _ => h2 c, h4, Finset.sum_apply,
      ← sum_image (g := nearBlock L' b x) (f := fun y => Q.lift (M.out k y
        (M.state τ (k + 1) y)) e) (nearBlock_injective hL3 x).injOn]
    refine sum_subset (subset_univ _) fun y _ hy => ?_
    refine lift_eq_zero (y := y) (fun e' he' => M.out_base _ _ _ e' he') fun c hc => hy ?_
    exact mem_image.2 ⟨c, mem_univ _, hc⟩
  have hlayer : ∀ k ∈ range (T' + 1 + ℓ'), ∑ t ∈ range (T + 1 + siteLatency D b ℓ'),
      (if t + 1 = b * (k + 1) + blockDelay D b then layerCorr hT hb hL R k
        (readFlood T (t + 1) x (flood (2 * b) (2 * blockDelay D b) σ (t + 1) x)) e else 0) =
      layerCorr hT hb hL R k σ e := by
    intro k hk
    have h2 := hround k hk 0 (Nat.zero_le _) fun t => layerCorr hT hb hL R k
      (readFlood T (t + 1) x (flood (2 * b) (2 * blockDelay D b) σ (t + 1) x)) e
    simp only [add_zero] at h2
    have h3 : 0 < b * (k + 1) := Nat.mul_pos hb (Nat.succ_pos k)
    rw [h2, Nat.sub_add_cancel (by omega)]
    exact layerCorr_congr_near hbR fun u hu =>
      readFlood_flood σ (known_of_inWindow hbR rfl hu)
  rw [Finset.sum_apply, sum_congr rfl fun t _ => h1 t, sum_comm,
    sum_congr rfl fun k hk => by rw [sum_add_distrib, hlayer k hk, hlift k hk],
    sum_add_distrib, ← Finset.sum_apply, sum_layerCorr, ← Finset.sum_apply, lift_sum, h τ]
  exact add_assoc (localDecoder D L T R σ e) _ _

end LocalDecoder.Memory
