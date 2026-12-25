/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.CoarseGraph
import FTQCLean.FT.LocalMemory

/-!
# Blocks of the space-time graph

The space-time graph of the memory on `(ℤ/L)^D` with `T + 1` rounds, `L = b L'`,
`T + 1 = b (T' + 1)`, is divided into blocks of side `b`. The blocks form the space-time graph of
the memory on `(ℤ/L')^D` with `T' + 1` rounds.

* `coarsen`: the coarse graining as a `Coarsening`.
* `push_mem_stNoWinding`: a cycle has no winding if and only if its coarse chain has none.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Memory

open Torus

variable {D L T L' T' b : ℕ} [NeZero L] [NeZero L']

/-- The block of a coordinate. -/
def blockOf (L' b : ℕ) (a : ZMod L) : ZMod L' := ((a.val / b : ℕ) : ZMod L')

omit [NeZero L'] in
/-- The block changes only when the last position of a block is left. -/
theorem blockOf_succ (hb : 0 < b) (hL : L = b * L') (a : ZMod L) :
    blockOf L' b (a + 1) = blockOf L' b a + if a.val % b + 1 = b then 1 else 0 := by
  unfold blockOf
  have hval := ZMod.val_lt a
  have h1 := Nat.div_add_mod a.val b
  by_cases hlast : a.val + 1 = L
  · -- from the last block to the first
    have h2 : a + 1 = 0 := by
      have : ((a.val + 1 : ℕ) : ZMod L) = 0 := by rw [hlast]; exact ZMod.natCast_self L
      simpa using this
    have h3 : a.val % b + 1 = b ∧ a.val / b + 1 = L' := by
      have h4 : a.val = b * (L' - 1) + (b - 1) := by
        have h5 : 0 < L' := by
          rcases Nat.eq_zero_or_pos L' with h | h
          · rw [h, mul_zero] at hL; omega
          · exact h
        have h6 : b * L' = b * (L' - 1) + b := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h5
          rw [Nat.add_sub_cancel]
          change b * (m + 1) = b * m + b
          ring
        omega
      rw [h4, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mul_add_div hb,
        Nat.div_eq_of_lt (by omega)]
      have h5 : 0 < L' := by
        rcases Nat.eq_zero_or_pos L' with h | h
        · rw [h, mul_zero] at hL; omega
        · exact h
      omega
    have h4 : ((a.val / b + 1 : ℕ) : ZMod L') = 0 := by
      rw [h3.2]; exact ZMod.natCast_self L'
    rw [h2, ite_eq_left h3.1, ZMod.val_zero, Nat.zero_div, Nat.cast_zero]
    push_cast at h4
    exact h4.symm
  · have h2 : (a + 1).val = a.val + 1 := by
      have h3 : ((a.val + 1 : ℕ) : ZMod L) = a + 1 := by simp
      rw [← h3, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [h2]
    split_ifs with h3
    · have h4 : (a.val + 1) / b = a.val / b + 1 := by
        rw [show a.val + 1 = b * (a.val / b + 1) by rw [mul_add, mul_one]; omega,
          Nat.mul_div_cancel_left _ hb]
      rw [h4]; push_cast; rfl
    · have h4 : (a.val + 1) / b = a.val / b := by
        have h5 := Nat.mod_lt a.val hb
        rw [show a.val + 1 = b * (a.val / b) + (a.val % b + 1) by omega, Nat.mul_add_div hb,
          Nat.div_eq_of_lt (by omega : a.val % b + 1 < b), add_zero]
      rw [h4, add_zero]

/-- The block of a vertex. -/
def blockVert (hT : T + 1 = b * (T' + 1)) (v : Vert D L T) : Vert D L' T' :=
  (fun i => blockOf L' b (v.1 i), ⟨(v.2 : ℕ) / b, Nat.div_lt_of_lt_mul (hT ▸ v.2.isLt)⟩)

theorem lt_of_last (hT : T + 1 = b * (T' + 1)) {s : ℕ} (hs : s < T) (h : s % b + 1 = b) :
    s / b < T' := by
  have h1 := Nat.div_add_mod s b
  have h2 : b * (s / b + 1) < b * (T' + 1) := by rw [mul_add, mul_one]; omega
  have := Nat.lt_of_mul_lt_mul_left h2
  omega

/-- The edge between blocks below an edge that joins two blocks. -/
def blockEdge (hT : T + 1 = b * (T' + 1)) : Fault D L T → Option (Fault D L' T')
  | .inl ((x, i), s) => if (x i).val % b + 1 = b then
      some (.inl ((fun j => blockOf L' b (x j), i),
        ⟨(s : ℕ) / b, Nat.div_lt_of_lt_mul (hT ▸ s.isLt)⟩)) else none
  | .inr (x, s) => if h : (s : ℕ) % b + 1 = b then
      some (.inr (fun j => blockOf L' b (x j), ⟨(s : ℕ) / b, lt_of_last hT s.isLt h⟩)) else none

/-- The corner of a block. -/
def cornerVert (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (v : Vert D L' T') : Vert D L T :=
  (fun i => ((b * (v.1 i).val : ℕ) : ZMod L), ⟨b * v.2, by
    have := v.2.isLt
    have h1 : b * (v.2 : ℕ) < b * (T' + 1) := Nat.mul_lt_mul_of_pos_left this hb
    omega⟩)

omit [NeZero L] in
theorem val_corner (hb : 0 < b) (hL : L = b * L') (a : ZMod L') {r : ℕ} (hr : r < b) :
    ((b * a.val + r : ℕ) : ZMod L).val = b * a.val + r := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have h1 : b * a.val + b ≤ b * L' := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left b (ZMod.val_lt a)
  have _ := hb
  omega

omit [NeZero L] in
theorem blockOf_corner (hb : 0 < b) (hL : L = b * L') (a : ZMod L') {r : ℕ} (hr : r < b) :
    blockOf L' b ((b * a.val + r : ℕ) : ZMod L) = a := by
  unfold blockOf
  rw [val_corner hb hL a hr, Nat.mul_add_div hb, Nat.div_eq_of_lt hr, add_zero,
    ZMod.natCast_zmod_val]

omit [NeZero L'] in
theorem corner_blockOf (hL : L = b * L') {a : ZMod L} (h : a.val % b = 0) :
    ((b * (blockOf L' b a).val : ℕ) : ZMod L) = a := by
  have h1 : a.val / b < L' := Nat.div_lt_of_lt_mul (hL ▸ ZMod.val_lt a)
  unfold blockOf
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1]
  have h2 := Nat.div_add_mod a.val b
  rw [show b * (a.val / b) = a.val by omega, ZMod.natCast_zmod_val]

omit [NeZero L'] in
theorem block_inside (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L')
    (e : Fault D L T) (h : blockEdge (L' := L') hT e = none) :
    blockVert (L' := L') hT (stEnds e).1 = blockVert hT (stEnds e).2 := by
  obtain ⟨⟨x, i⟩, s⟩ | ⟨x, s⟩ := e
  · have h1 : ¬ (x i).val % b + 1 = b := fun h1 => by simp [blockEdge, h1] at h
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases hj : j = i
    · subst hj
      simp [blockVert, stEnds, ends, blockOf_succ hb hL, h1]
    · simp [blockVert, stEnds, ends, hj]
  · have h1 : ¬ (s : ℕ) % b + 1 = b := fun h1 => by simp [blockEdge, h1] at h
    refine Prod.ext rfl (Fin.ext ?_)
    have h2 := Nat.div_add_mod (s : ℕ) b
    have h3 := Nat.mod_lt (s : ℕ) hb
    change (s : ℕ) / b = ((s : ℕ) + 1) / b
    rw [show (s : ℕ) + 1 = b * (s / b) + (s % b + 1) by omega, Nat.mul_add_div hb,
      Nat.div_eq_of_lt (by omega : (s : ℕ) % b + 1 < b), add_zero]

omit [NeZero L'] in
theorem block_over (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L')
    (e : Fault D L T) (e' : Fault D L' T') (h : blockEdge (L' := L') hT e = some e') :
    stEnds e' = (blockVert (L' := L') hT (stEnds e).1, blockVert hT (stEnds e).2) := by
  obtain ⟨⟨x, i⟩, s⟩ | ⟨x, s⟩ := e
  · have h1 : (x i).val % b + 1 = b := by by_contra h1; simp [blockEdge, h1] at h
    simp only [blockEdge, h1, ite_true, Option.some.injEq] at h
    subst h
    refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
    by_cases hj : j = i
    · subst hj
      simp [blockVert, stEnds, ends, blockOf_succ hb hL, h1]
    · simp [blockVert, stEnds, ends, hj]
  · have h1 : (s : ℕ) % b + 1 = b := by by_contra h1; simp [blockEdge, h1] at h
    simp only [blockEdge, h1, dite_true, Option.some.injEq] at h
    subst h
    refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
    have h2 := Nat.div_add_mod (s : ℕ) b
    change (s : ℕ) / b + 1 = ((s : ℕ) + 1) / b
    rw [show (s : ℕ) + 1 = b * (s / b + 1) by rw [mul_add, mul_one]; omega,
      Nat.mul_div_cancel_left _ hb]

omit [NeZero L'] in
/-- Every vertex is joined to the corner of its block inside the block. -/
theorem exists_block_path (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L') (n : ℕ) :
    ∀ v : Vert D L T, ∑ i, (v.1 i).val % b + (v.2 : ℕ) % b = n → ∃ c : Fault D L T → F2,
      bd stEnds c = EndpointPairing.mark v (cornerVert hT hb (blockVert (L' := L') hT v)) ∧
      ∀ e, c e ≠ 0 → blockEdge (L' := L') hT e = none ∧
        blockVert (L' := L') hT (stEnds e).1 = blockVert hT v := by
  -- add an edge inside the block at the end
  have step : ∀ (v u : Vert D L T) (e : Fault D L T), stEnds e = (u, v) →
      blockEdge (L' := L') hT e = none →
      (∃ c : Fault D L T → F2,
        bd stEnds c = EndpointPairing.mark u (cornerVert hT hb (blockVert (L' := L') hT u)) ∧
        ∀ e, c e ≠ 0 → blockEdge (L' := L') hT e = none ∧
          blockVert (L' := L') hT (stEnds e).1 = blockVert hT u) →
      ∃ c : Fault D L T → F2,
        bd stEnds c = EndpointPairing.mark v (cornerVert hT hb (blockVert (L' := L') hT v)) ∧
        ∀ e, c e ≠ 0 → blockEdge (L' := L') hT e = none ∧
          blockVert (L' := L') hT (stEnds e).1 = blockVert hT v := by
    rintro v u e he hin ⟨c, hc, hin'⟩
    have huv : blockVert (L' := L') hT u = blockVert hT v := by
      have := block_inside hT hb hL e hin
      rwa [he] at this
    refine ⟨c + Pi.single e 1, ?_, fun f hf => ?_⟩
    · rw [map_add, hc, bd_single, he, huv]
      funext w
      simp only [EndpointPairing.mark, Pi.add_apply]
      generalize (Pi.single u 1 : Vert D L T → F2) w = a
      have h := F2.add_self a
      linear_combination h
    · by_cases hfe : f = e
      · subst hfe; exact ⟨hin, by rw [he, huv]⟩
      · rw [← huv]
        exact hin' f (by simpa [hfe] using hf)
  induction n with
  | zero =>
    intro v hv
    have h1 : ∀ i, (v.1 i).val % b = 0 := fun i => by
      have := single_le_sum (f := fun i => (v.1 i).val % b) (fun _ _ => Nat.zero_le _)
        (mem_univ i)
      omega
    have h2 : cornerVert hT hb (blockVert (L' := L') hT v) = v := by
      refine Prod.ext (funext fun i => corner_blockOf hL (h1 i)) (Fin.ext ?_)
      have := Nat.div_add_mod (v.2 : ℕ) b
      change b * ((v.2 : ℕ) / b) = v.2
      omega
    refine ⟨0, ?_, fun e he => absurd rfl he⟩
    rw [map_zero, h2]
    funext w
    simp [EndpointPairing.mark, F2.add_self]
  | succ n ih =>
    rintro ⟨x, s⟩ hv
    simp only at hv
    by_cases hi : ∃ i, (x i).val % b ≠ 0
    · -- one step back in the direction `i`
      obtain ⟨i, hi⟩ := hi
      have hx0 : x i ≠ 0 := fun h => hi (by rw [h, ZMod.val_zero, Nat.zero_mod])
      have h1 : (x i - 1).val = (x i).val - 1 := by
        have h2 : 1 ≤ (x i).val := Nat.pos_of_ne_zero fun h => hx0 ((ZMod.val_eq_zero _).1 h)
        have h3 : (((x i).val - 1 : ℕ) : ZMod L) = x i - 1 := by
          rw [Nat.cast_sub h2]; simp
        rw [← h3, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt (x i); omega)]
      have h4 : ((x i).val - 1) % b + 1 = (x i).val % b := by
        have h5 := Nat.div_add_mod (x i).val b
        have h6 := Nat.mod_lt (x i).val hb
        rw [show (x i).val - 1 = b * ((x i).val / b) + ((x i).val % b - 1) by omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      refine step (x, s) (x - Pi.single i 1, s) (.inl ((x - Pi.single i 1, i), s))
        (by simp [stEnds, ends]) ?_ (ih _ ?_)
      · have h7 : ¬ ((x - Pi.single i 1 : Site D L) i).val % b + 1 = b := by
          have h6 := Nat.mod_lt (x i).val hb
          simp only [Pi.sub_apply, Pi.single_eq_same, h1]
          omega
        exact ite_eq_right h7
      · simp only
        rw [← add_sum_erase _ _ (mem_univ i)] at hv ⊢
        have h7 : ∑ j ∈ univ.erase i, ((x - Pi.single i 1 : Site D L) j).val % b =
            ∑ j ∈ univ.erase i, (x j).val % b := sum_congr rfl fun j hj => by
          simp [(mem_erase.1 hj).1]
        rw [h7]
        simp only [Pi.sub_apply, Pi.single_eq_same, h1]
        omega
    · -- one round back
      push Not at hi
      have h0 : ∑ i, (x i).val % b = 0 := sum_eq_zero fun i _ => hi i
      rw [h0, zero_add] at hv
      have hs := s.isLt
      have h5 := Nat.div_add_mod (s : ℕ) b
      have h6 := Nat.mod_lt (s : ℕ) hb
      have h4 : ((s : ℕ) - 1) % b + 1 = (s : ℕ) % b := by
        rw [show (s : ℕ) - 1 = b * ((s : ℕ) / b) + ((s : ℕ) % b - 1) by omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      refine step (x, s) (x, ⟨s - 1, by omega⟩) (.inr (x, ⟨s - 1, by omega⟩)) ?_ ?_ (ih _ ?_)
      · refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
        simp only [stEnds, Fin.val_succ]
        omega
      · exact dite_eq_right (by simp only; omega)
      · simp only [h0]
        omega

/-- An edge in the middle of the face between two blocks. -/
def crossEdge (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) : Fault D L' T' → Fault D L T
  | .inl ((x, i), s) => .inl ((fun j => ((b * (x j).val + if j = i then b - 1 else 0 : ℕ) :
      ZMod L), i), (cornerVert (L := L) hT hb (x, s)).2)
  | .inr (x, s) => .inr ((cornerVert hT hb (x, s.castSucc)).1, ⟨b * s + (b - 1), by
      have h1 : b * ((s : ℕ) + 1) ≤ b * T' := Nat.mul_le_mul_left b s.isLt
      rw [mul_add, mul_one] at h1
      rw [mul_add, mul_one] at hT
      omega⟩)

omit [NeZero L] in
theorem blockEdge_cross (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L')
    (e' : Fault D L' T') : blockEdge (L' := L') hT (crossEdge (L := L) hT hb e') = some e' := by
  obtain ⟨⟨x, i⟩, s⟩ | ⟨x, s⟩ := e'
  · have h1 : ((b * (x i).val + (b - 1) : ℕ) : ZMod L).val % b + 1 = b := by
      rw [val_corner hb hL _ (by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [crossEdge, blockEdge, ite_true, h1, Option.some.injEq, Sum.inl.injEq,
      Prod.mk.injEq, and_true]
    refine ⟨funext fun j => ?_, Fin.ext ?_⟩
    · exact blockOf_corner hb hL _ (by split_ifs <;> omega)
    · exact Nat.mul_div_cancel_left _ hb
  · have h1 : (b * (s : ℕ) + (b - 1)) % b + 1 = b := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [crossEdge, blockEdge, dite_true, h1, Option.some.injEq, Sum.inr.injEq,
      Prod.mk.injEq]
    refine ⟨funext fun j => ?_, Fin.ext ?_⟩
    · exact blockOf_corner (r := 0) hb hL _ hb
    · change (b * (s : ℕ) + (b - 1)) / b = s
      rw [Nat.mul_add_div hb, Nat.div_eq_of_lt (by omega), add_zero]

/-- **The coarse graining of the space-time graph.** -/
noncomputable def coarsen (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L') :
    Coarsening (stEnds (D := D) (L := L) (T := T)) (stEnds (D := D) (L := L') (T := T')) where
  vert := blockVert hT
  edge := blockEdge hT
  inside := block_inside hT hb hL
  over := block_over hT hb hL
  center := cornerVert hT hb
  vert_center v' := by
    refine Prod.ext (funext fun i => ?_) (Fin.ext ?_)
    · exact blockOf_corner (r := 0) hb hL _ hb
    · exact Nat.mul_div_cancel_left _ hb
  path v := (exists_block_path hT hb hL _ v rfl).choose
  bd_path v := (exists_block_path hT hb hL _ v rfl).choose_spec.1
  path_inside v := (exists_block_path hT hb hL _ v rfl).choose_spec.2
  cross := crossEdge hT hb
  edge_cross := blockEdge_cross hT hb hL

/-! ### Winding -/

/-- The parity of the edges of all rounds in the direction `i` over the plane `x i = c`. -/
def stFlux (i : Fin D) (c : ZMod L) (w : Fault D L T → F2) : F2 :=
  ∑ e, w e * match e with
    | .inl ((x, j), _) => if j = i ∧ x i = c then 1 else 0
    | .inr _ => 0

theorem flux_proj (i : Fin D) (c : ZMod L) (w : Fault D L T → F2) :
    flux i c (proj D L T w) = stFlux i c w := by
  unfold flux stFlux
  rw [Fintype.sum_sum_type]
  simp only [mul_zero, sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _) fun j _ hj => sum_eq_zero fun s _ => by simp [hj]]
  by_cases h : x i = c
  · simp [proj, h]
  · simp [h]

/-- Cycles cross all planes with the same parity. -/
theorem stFlux_eq {w : Fault D L T → F2} (hw : bd stEnds w = 0) (i : Fin D) (c : ZMod L) :
    stFlux i c w = stFlux i 0 w := by
  have hw' : relBd stEnds stOpen w = 0 := by
    funext v; rw [relBd_eq_ite, ite_eq_right not_false, hw]
  have h1 : relBd ends noOpen (proj D L T w) = 0 := by
    funext x; rw [relBd_proj, hw']; simp
  rw [← flux_proj, ← flux_proj]
  have key : ∀ n : ℕ, flux i (n : ZMod L) (proj D L T w) = flux i 0 (proj D L T w) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih =>
      rw [← ih, ← flux_eq h1 i ((n + 1 : ℕ) : ZMod L)]
      simp
  have := key c.val
  rwa [ZMod.natCast_zmod_val] at this

theorem mem_stNoWinding_iff {w : Fault D L T → F2} :
    w ∈ stNoWinding D L T ↔ ∀ i, stFlux i 0 w = 0 := by
  change (∀ i, flux i 0 (proj D L T w) = 0) ↔ _
  simp only [flux_proj]

/-- The coarse chain crosses the first plane between blocks as often as the chain. -/
theorem stFlux_push (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L')
    (i : Fin D) (w : Fault D L T → F2) :
    stFlux i 0 ((coarsen hT hb hL).push w) = stFlux i ((b - 1 : ℕ) : ZMod L) w := by
  unfold stFlux
  simp only [Coarsening.push_apply, sum_mul]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have hL' : 0 < L' := Nat.pos_of_ne_zero (NeZero.ne L')
  have hbL : b - 1 < L := by
    rw [hL]
    calc b - 1 < b := by omega
      _ ≤ b * L' := Nat.le_mul_of_pos_right b hL'
  change ∑ e', (if blockEdge (L' := L') hT e = some e' then _ else 0) = _
  cases he : blockEdge (L' := L') hT e with
  | none =>
    simp only [reduceCtorEq, ite_false, sum_const_zero]
    obtain ⟨⟨x, j⟩, s⟩ | ⟨x, s⟩ := e
    · have h1 : ¬ (x j).val % b + 1 = b := fun h1 => by simp [blockEdge, h1] at he
      have h2 : ¬ (j = i ∧ x i = ((b - 1 : ℕ) : ZMod L)) := by
        rintro ⟨rfl, h2⟩
        refine h1 ?_
        rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt hbL, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [h2, ite_false, mul_zero]
    · exact (mul_zero _).symm
  | some f =>
    simp only [Option.some.injEq]
    rw [sum_ite_eq]
    simp only [mem_univ, ite_true]
    congr 1
    obtain ⟨⟨x, j⟩, s⟩ | ⟨x, s⟩ := e
    · have h1 : (x j).val % b + 1 = b := by by_contra h1; simp [blockEdge, h1] at he
      simp only [blockEdge, h1, ite_true, Option.some.injEq] at he
      subst he
      simp only
      refine ite_congr (propext (and_congr_right fun hj => ?_)) (fun _ => rfl) fun _ => rfl
      subst hj
      have h3 := Nat.div_add_mod (x j).val b
      have h4 : (x j).val / b < L' := Nat.div_lt_of_lt_mul (hL ▸ ZMod.val_lt (x j))
      constructor
      · intro h2
        have h5 : (x j).val / b = 0 := by
          have := congrArg ZMod.val h2
          unfold blockOf at this
          rwa [ZMod.val_natCast, Nat.mod_eq_of_lt h4, ZMod.val_zero] at this
        rw [h5, mul_zero] at h3
        rw [show b - 1 = (x j).val by omega, ZMod.natCast_zmod_val]
      · intro h2
        have h5 : (x j).val = b - 1 := by
          rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt hbL]
        unfold blockOf
        rw [h5, Nat.div_eq_of_lt (by omega), Nat.cast_zero]
    · have h1 : (s : ℕ) % b + 1 = b := by by_contra h1; simp [blockEdge, h1] at he
      simp only [blockEdge, h1, dite_true, Option.some.injEq] at he
      subst he
      rfl

/-- **A cycle has no winding if and only if its coarse chain has none.** -/
theorem push_mem_stNoWinding (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L')
    {w : Fault D L T → F2} (hw : bd stEnds w = 0) :
    (coarsen hT hb hL).push w ∈ stNoWinding D L' T' ↔ w ∈ stNoWinding D L T := by
  rw [mem_stNoWinding_iff, mem_stNoWinding_iff]
  refine forall_congr' fun i => ?_
  rw [stFlux_push, stFlux_eq hw]

end LocalDecoder.Memory
