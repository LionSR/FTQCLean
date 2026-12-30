/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.BlossomRun
import FTQCLean.Binary.BoundaryMatchingRun
import FTQCLean.Codes.Quantum.BoundedSurfaceMatching
import FTQCLean.Codes.Quantum.ToricMatchingReduction

/-!
# Matching decoders in `O(L⁶)` elementary operations

Gottesman L16911–16915: Edmonds' algorithm runs in polynomial time, `O(m³)` for `m` defects in
its best general version; at a constant error rate `m = O(L²)` on a surface of linear size `L`,
so decoding takes time `O(L⁶)`.

Here the decoders of §17.2.1 run Algorithm 17.6 as the computable function
`Edmonds.Blossom.Impl.run`, whose code counts its elementary operations under the cost model of
`FTQCLean.Binary.BlossomRun`, and route the pairs of the matching found. The count is that of the
matching, given the list of defects and the weights of the graph.

## Main statements

* `Toric.pairCost_eq_cycDist`: the toric pair cost equals the closed-form periodic Manhattan
  distance `cycDist u.1 v.1 + cycDist u.2 v.2`.
* `Toric.decode_via_run`: on the `L × L` torus the routed chain has the measured syndrome and
  minimum weight, and the matching takes at most `20000 L⁶` operations.
* `Toric.decodeFullC`, `Toric.decodeFullC_spec`: **end-to-end computable toric decoder in the
  `Costed` RAM model** (DKLP §5.1; Gottesman §17.2.2), taking only the raw syndrome `s`, counting
  defect extraction (`≤ 2 L²`), periodic Manhattan distance / weight-table construction (`≤ 9 L⁴`),
  Edmonds' blossom matching (`≤ 20000 L⁶`), partner extraction (`≤ 2 L⁴ + 4 L²`), and shortest-path
  routing (`≤ 3 L³ + 7 L²`), returning a minimum-weight chain of syndrome `s` in at most
  `20005 L⁶` elementary operations total.
* `BoundedSurface.Cellulation.defects_runDecoder`,
  `BoundedSurface.Cellulation.hammingNorm_runDecoder_le`: on a surface with rough boundaries the
  decoder removes every defect with a chain of least weight;
  `BoundedSurface.Cellulation.runDecoder_cost_le`: the matching on the boundary graph of the `2 m`
  copies of `m` defects takes at most `160000 m³` operations.
* `BoundedSurface.Cellulation.runCost_le`: if the surface has at most `c L²` vertices, the count
  `160000 m³` is at most `160000 c³ L⁶`.
* `BoundedSurface.Cellulation.runDecoderFullC`,
  `BoundedSurface.Cellulation.runDecoderFullC_spec`,
  `BoundedSurface.Cellulation.runDecoderFullC_cost_le_L6`: **end-to-end computable `Costed`
  bounded-surface decoder** (Gottesman §17.2.1–§17.2.2) counting defect extraction, Bellman–Ford
  shortest paths, Edmonds' blossom matching, and parent-pointer routing, returning a minimum-weight
  chain with exact defects `D` in `O(L⁶)` total elementary RAM operations.
-/

open Finset Edmonds

namespace Toric

variable {L : ℕ}

/-- Edmonds' algorithm on the complete graph of the defects of `s`, listed by `vs`, with weights
`2 L² + 1 - d` and root `r`: the final arrays and the operations taken. -/
noncomputable def matchRun (hL : 2 ≤ L) (s : Site L → F2) (vs : List (Defect s)) (r : Defect s) :
    Costed (Blossom.Impl.Conc (Defect s)) :=
  Blossom.Impl.run completeEdges (fun e ↦ (2 * L ^ 2 + 1 : ℚ) - defectDist hL s e) vs r

/-- **Toric decoding in `20000 L⁶` operations** (Gottesman L16911–16914). For an even syndrome `s`
with a defect `r` and a list `vs` of its defects, run Algorithm 17.6 on the complete graph of the
defects with weights `2 L² + 1 - d` and route the pairs of the matching found: the chain has
syndrome `s` and minimum Hamming weight, and the matching takes at most `20000 L⁶` elementary
operations. There are at most `L²` defects, so the cubic bound `20000 m³` of
`Edmonds.Blossom.Impl.run_cost_le` gives `20000 L⁶`. -/
theorem decode_via_run (hL : 2 ≤ L) {s : Site L → F2} (hs : ∑ v, s v = 0) (r : Defect s)
    {vs : List (Defect s)} (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) :
    boundary (correctionOfPairs (pairsOf (matchRun hL s vs r).val.abs.M)) = s ∧
      (∀ e, boundary e = s →
        hammingNorm (correctionOfPairs (pairsOf (matchRun hL s vs r).val.abs.M)) ≤
          hammingNorm e) ∧
      (matchRun hL s vs r).cost ≤ 20000 * L ^ 6 := by
  have h2 : Fintype.card (Defect s) ≤ L ^ 2 :=
    (Fintype.card_subtype_le _).trans (by simp [Site, sq])
  have hd := decode_via_maxWeight hL hs (Blossom.Impl.run_isMaxWeight
    (w := fun e ↦ (2 * L ^ 2 + 1 : ℚ) - defectDist hL s e) completeEdges_loopless hvs hnd r)
  refine ⟨hd.1, hd.2, ?_⟩
  calc (matchRun hL s vs r).cost ≤ 20000 * Fintype.card (Defect s) ^ 3 :=
        Blossom.Impl.run_cost_le completeEdges_loopless hvs hnd r
    _ ≤ 20000 * (L ^ 2) ^ 3 := by gcongr
    _ = 20000 * L ^ 6 := by ring

/-! ### Closed-form periodic Manhattan distance and end-to-end `Costed` toric decoding -/

/-- Periodic cyclic distance on `Fin L`. -/
def cycDist (a b : Fin L) : ℕ := min (b - a).val (a - b).val

theorem cycDist_comm (a b : Fin L) : cycDist a b = cycDist b a := min_comm _ _

private theorem val_sub_add_val_sub_eq (a b : Fin L) :
    (b - a).val + (a - b).val = if a = b then 0 else L := by
  have := a.neZero
  by_cases h : a = b
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hne : (b - a : Fin L) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hpos : 0 < (b - a).val := Nat.pos_of_ne_zero (fun hv => hne (Fin.ext hv))
    have hneg : a - b = -(b - a) := (neg_sub b a).symm
    rw [hneg, Fin.val_neg']
    have hlt : (b - a).val < L := (b - a).isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem two_mul_cycDist_le (a b : Fin L) : 2 * cycDist a b ≤ L := by
  have h := val_sub_add_val_sub_eq a b
  unfold cycDist
  split_ifs at h <;> omega

/-- Shortest segment along one periodic coordinate between `u` and `v`. -/
def shortSegment (a : Axis) (fixed u v : Fin L) : Edge L → F2 :=
  if (v - u).val ≤ (u - v).val then
    segment a fixed u (v - u).val
  else
    segment a fixed v (u - v).val

/-- Shortest L-shaped periodic chain between `u` and `v`. -/
def shortPath (u v : Site L) : Edge L → F2 :=
  shortSegment .horizontal u.2 u.1 v.1 + shortSegment .vertical v.1 u.2 v.2

theorem boundary_shortSegment (a : Axis) (fixed u v : Fin L) :
    boundary (shortSegment a fixed u v) =
      Pi.single (a.site fixed u) 1 + Pi.single (a.site fixed v) 1 := by
  have := u.neZero
  unfold shortSegment
  split_ifs
  · have hx : u + (v - u) = v := by abel
    simp only [boundary_segment, ← finCycle_eq_finRotate_iterate, finCycle_apply, hx]
  · have hx : v + (u - v) = u := by abel
    simp only [boundary_segment, ← finCycle_eq_finRotate_iterate, finCycle_apply, hx, add_comm]

theorem boundary_shortPath (u v : Site L) : boundary (shortPath u v) = pairSyndrome u v := by
  simp only [shortPath, map_add, boundary_shortSegment, Axis.site]
  exact pairSyndrome_add u (v.1, u.2) v

private theorem hammingNorm_segment_le (a : Axis) (fixed start : Fin L) (n : ℕ) :
    hammingNorm (segment a fixed start n) ≤ n := by
  induction n with
  | zero => simp [segment, hammingNorm]
  | succ n ih =>
    rw [segment]
    refine (hammingNorm_add_le _ _).trans ?_
    rw [hammingNorm_single _ one_ne_zero]
    omega

theorem hammingNorm_shortSegment_le (a : Axis) (fixed u v : Fin L) :
    hammingNorm (shortSegment a fixed u v) ≤ cycDist u v := by
  unfold shortSegment cycDist
  split_ifs with h
  · rw [min_eq_left h]; exact hammingNorm_segment_le _ _ _ _
  · rw [min_eq_right (by omega)]; exact hammingNorm_segment_le _ _ _ _

theorem hammingNorm_shortPath_le (u v : Site L) :
    hammingNorm (shortPath u v) ≤ cycDist u.1 v.1 + cycDist u.2 v.2 :=
  (hammingNorm_add_le _ _).trans
    (Nat.add_le_add (hammingNorm_shortSegment_le _ _ _ _) (hammingNorm_shortSegment_le _ _ _ _))

private theorem segment_eq_sum (a : Axis) (fixed start : Fin L) (n : ℕ) :
    segment a fixed start n =
      ∑ k ∈ Finset.range n, Pi.single (a.edge fixed ((finRotate L)^[k] start)) (1 : F2) := by
  induction n with
  | zero => simp [segment]
  | succ n ih => rw [segment, ih, Finset.sum_range_succ]

private theorem iterate_finRotate_injOn [NeZero L] (start : Fin L) {n : ℕ} (hn : n ≤ L) :
    Set.InjOn (fun k : ℕ => (finRotate L)^[k] start) (Finset.range n : Set ℕ) := by
  intro k₁ hk₁ k₂ hk₂ heq
  dsimp only at heq
  simp only [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
  let f1 : Fin L := ⟨k₁, lt_of_lt_of_le hk₁ hn⟩
  let f2 : Fin L := ⟨k₂, lt_of_lt_of_le hk₂ hn⟩
  change (finRotate L)^[f1.val] start = (finRotate L)^[f2.val] start at heq
  rw [← finCycle_eq_finRotate_iterate, ← finCycle_eq_finRotate_iterate] at heq
  have hsub := congrArg (· - start) heq
  simp only [finCycle_apply, add_sub_cancel_left] at hsub
  exact congrArg Fin.val hsub

private theorem segment_horizontal_apply [NeZero L] (j₀ start : Fin L) {n : ℕ} (hn : n ≤ L)
    (i j : Fin L) :
    segment .horizontal j₀ start n (.inl (i, j)) =
      if j = j₀ ∧ i ∈ (Finset.range n).image (fun k => (finRotate L)^[k + 1] start) then 1
      else 0 := by
  rw [segment_eq_sum, Finset.sum_apply]
  have hinj : Set.InjOn (fun k => (finRotate L)^[k + 1] start) (Finset.range n : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    apply iterate_finRotate_injOn start hn hk₁ hk₂
    exact (finRotate L).injective (by simpa [Function.iterate_succ_apply'] using heq)
  by_cases hj : j = j₀
  · subst hj
    simp only [Axis.edge, Pi.single_apply, Sum.inl.injEq, Prod.mk.injEq, and_true, true_and,
      ← Function.iterate_succ_apply']
    by_cases hi : i ∈ (Finset.range n).image (fun k => (finRotate L)^[k + 1] start)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
      · intro k' hk' hne
        have hne' : (finRotate L)^[k' + 1] start ≠ (finRotate L)^[k + 1] start :=
          fun h => hne (hinj hk' hk h)
        simp only [Ne.symm hne', ↓reduceIte]
      · intro h; exact absurd hk h
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : (finRotate L)^[k + 1] start ≠ i := fun h => hi (Finset.mem_image.mpr ⟨k, hk, h⟩)
      simp only [Ne.symm hne, ↓reduceIte]
  · simp only [hj, false_and, ↓reduceIte, Axis.edge, Pi.single_apply, Sum.inl.injEq, Prod.mk.injEq,
      and_false]
    simp

private theorem segment_horizontal_apply_inr (j₀ start : Fin L) (n : ℕ) (p : Fin L × Fin L) :
    segment .horizontal j₀ start n (.inr p) = 0 := by
  rw [segment_eq_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ => by simp [Axis.edge]

private theorem segment_vertical_apply [NeZero L] (i₀ start : Fin L) {n : ℕ} (hn : n ≤ L)
    (i j : Fin L) :
    segment .vertical i₀ start n (.inr (i, j)) =
      if i = i₀ ∧ j ∈ (Finset.range n).image (fun k => (finRotate L)^[k] start) then 1 else 0 := by
  rw [segment_eq_sum, Finset.sum_apply]
  have hinj := iterate_finRotate_injOn start hn
  by_cases hi : i = i₀
  · subst hi
    simp only [Axis.edge, Pi.single_apply, Sum.inr.injEq, Prod.mk.injEq, true_and]
    by_cases hj : j ∈ (Finset.range n).image (fun k => (finRotate L)^[k] start)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
      · intro k' hk' hne
        have hne' : (finRotate L)^[k'] start ≠ (finRotate L)^[k] start :=
          fun h => hne (hinj hk' hk h)
        simp only [Ne.symm hne', ↓reduceIte]
      · intro h; exact absurd hk h
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : (finRotate L)^[k] start ≠ j := fun h => hj (Finset.mem_image.mpr ⟨k, hk, h⟩)
      simp only [Ne.symm hne, ↓reduceIte]
  · simp only [hi, false_and, ↓reduceIte, Axis.edge, Pi.single_apply, Sum.inr.injEq, Prod.mk.injEq,
      false_and]
    simp

private theorem segment_vertical_apply_inl (i₀ start : Fin L) (n : ℕ) (p : Fin L × Fin L) :
    segment .vertical i₀ start n (.inl p) = 0 := by
  rw [segment_eq_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ => by simp [Axis.edge]

private theorem cycDist_le_card_line {S : Finset (Fin L)} {a b : Fin L}
    (hS : S.card = (b - a).val) (c : F2) :
    cycDist a b ≤ (univ.filter fun i : Fin L => (if i ∈ S then (1 : F2) else 0) + c ≠ 0).card := by
  have := a.neZero
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · have hfilt : (univ.filter fun i : Fin L => (if i ∈ S then (1 : F2) else 0) + 0 ≠ 0) = S := by
      ext i; by_cases hi : i ∈ S <;> simp [hi]
    rw [hfilt, hS]
    exact min_le_left _ _
  · have hfilt : (univ.filter fun i : Fin L => (if i ∈ S then (1 : F2) else 0) + 1 ≠ 0) = Sᶜ := by
      ext i; by_cases hi : i ∈ S <;> simp [hi, F2.add_self]
    rw [hfilt, card_compl, Fintype.card_fin, hS]
    have hsum := val_sub_add_val_sub_eq a b
    unfold cycDist
    split_ifs at hsum with hab
    · subst hab; simp
    · omega

private theorem cycDist_add_le_hammingNorm_pairCandidate (u v : Site L)
    (w : F2 × F2) : cycDist u.1 v.1 + cycDist u.2 v.2 ≤ hammingNorm (pairCandidate u v w) := by
  have := u.1.neZero
  set Sx : Finset (Fin L) :=
    (Finset.range (v.1 - u.1).val).image (fun k => (finRotate L)^[k + 1] u.1)
  set Sy : Finset (Fin L) :=
    (Finset.range (v.2 - u.2).val).image (fun k => (finRotate L)^[k] u.2)
  have hSx_card : Sx.card = (v.1 - u.1).val := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k₁ hk₁ k₂ hk₂ heq
    apply iterate_finRotate_injOn u.1 (le_of_lt (v.1 - u.1).isLt) hk₁ hk₂
    exact (finRotate L).injective (by simpa [Function.iterate_succ_apply'] using heq)
  have hSy_card : Sy.card = (v.2 - u.2).val := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact iterate_finRotate_injOn u.2 (le_of_lt (v.2 - u.2).isLt)
  set Ax : Finset (Edge L) :=
    (univ.filter fun i : Fin L => (if i ∈ Sx then (1 : F2) else 0) + w.1 ≠ 0).map
      ⟨fun i => .inl (i, u.2), fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).1⟩
  set Ay : Finset (Edge L) :=
    (univ.filter fun j : Fin L => (if j ∈ Sy then (1 : F2) else 0) + w.2 ≠ 0).map
      ⟨fun j => .inr (v.1, j), fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2⟩
  have hdisj : Disjoint Ax Ay := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Ax, Ay, Finset.mem_map] at he₁ he₂
    rcases he₁ with ⟨_, _, rfl⟩
    rcases he₂ with ⟨_, _, h⟩
    cases h
  have hsub : Ax ∪ Ay ⊆ univ.filter fun e => pairCandidate u v w e ≠ 0 := by
    intro e he
    rw [Finset.mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases Finset.mem_union.mp he with he | he
    · simp only [Ax, Finset.mem_map, Finset.mem_filter, mem_univ, true_and] at he
      rcases he with ⟨i, hi, rfl⟩
      change pairCandidate u v w (.inl (i, u.2)) ≠ 0
      simp only [pairCandidate, pairPath, Pi.add_apply,
        segment_horizontal_apply u.2 u.1 (le_of_lt (v.1 - u.1).isLt),
        segment_vertical_apply_inl, add_zero, loops, ↓reduceIte, true_and]
      exact hi
    · simp only [Ay, Finset.mem_map, Finset.mem_filter, mem_univ, true_and] at he
      rcases he with ⟨j, hj, rfl⟩
      change pairCandidate u v w (.inr (v.1, j)) ≠ 0
      simp only [pairCandidate, pairPath, Pi.add_apply,
        segment_horizontal_apply_inr, zero_add,
        segment_vertical_apply v.1 u.2 (le_of_lt (v.2 - u.2).isLt),
        loops, ↓reduceIte, true_and]
      exact hj
  calc cycDist u.1 v.1 + cycDist u.2 v.2
      ≤ Ax.card + Ay.card := by
        simp only [Ax, Ay, Finset.card_map]
        exact Nat.add_le_add (cycDist_le_card_line hSx_card w.1)
          (cycDist_le_card_line hSy_card w.2)
    _ = (Ax ∪ Ay).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ hammingNorm (pairCandidate u v w) := Finset.card_le_card hsub

/-- **Closed-form periodic Manhattan distance**: `pairCost u v = cycDist u.1 v.1 + cycDist u.2 v.2`.
-/
theorem pairCost_eq_cycDist (hL : 2 ≤ L) (u v : Site L) :
    pairCost u v = cycDist u.1 v.1 + cycDist u.2 v.2 := by
  apply le_antisymm
  · exact (pairCorrection_minimal hL u v (boundary_shortPath u v)).trans
      (hammingNorm_shortPath_le u v)
  · exact cycDist_add_le_hammingNorm_pairCandidate u v _

/-- Explicit closed-form matching weights on the defect graph (no `noncomputable` search). -/
def toricWeight (s : Site L → F2) : Sym2 (Defect s) → ℚ :=
  Sym2.lift ⟨fun a b =>
      (2 * L ^ 2 + 1 : ℚ) - (cycDist a.val.1 b.val.1 + cycDist a.val.2 b.val.2 : ℚ),
    fun a b => by dsimp only; rw [cycDist_comm a.val.1, cycDist_comm a.val.2]⟩

theorem toricWeight_eq (hL : 2 ≤ L) (s : Site L → F2) :
    toricWeight s = fun e => (2 * L ^ 2 + 1 : ℚ) - defectDist hL s e := by
  funext e
  induction e using Sym2.ind with
  | mk a b =>
    simp only [toricWeight, Sym2.lift_mk, defectDist_mk, pairCost_eq_cycDist hL, Nat.cast_add]

/-- Scan a list of sites and collect the defects in `Costed`, charging 2 operations per site. -/
def defectsOfSitesC (s : Site L → F2) : List (Site L) → Costed (List (Defect s))
  | [] => pure []
  | v :: l => do
    let _ ← Costed.op (s v)
    let rest ← defectsOfSitesC s l
    if h : s v ≠ 0 then
      Costed.op ((⟨v, h⟩ : Defect s) :: rest)
    else
      Costed.op rest

private theorem mem_defectsOfSitesC (s : Site L → F2) (l : List (Site L)) (d : Defect s) :
    d ∈ (defectsOfSitesC s l).val ↔ d.val ∈ l := by
  induction l with
  | nil => simp [defectsOfSitesC]
  | cons v l ih =>
    simp only [defectsOfSitesC, Costed.bind_val]
    split_ifs with h
    · simp only [Costed.op_val, List.mem_cons, ih]
      exact ⟨fun h' => h'.imp (fun h1 => congrArg Subtype.val h1) id,
        fun h' => h'.imp (fun h1 => Subtype.ext h1) id⟩
    · simp only [Costed.op_val, ih, List.mem_cons]
      refine ⟨Or.inr, fun h' => h'.elim (fun hv => absurd (hv ▸ d.property) h) id⟩

private theorem nodup_defectsOfSitesC (s : Site L → F2) {l : List (Site L)} (hnd : l.Nodup) :
    (defectsOfSitesC s l).val.Nodup := by
  induction l with
  | nil => simp [defectsOfSitesC]
  | cons v l ih =>
    rcases List.nodup_cons.mp hnd with ⟨hvl, hndl⟩
    simp only [defectsOfSitesC, Costed.bind_val]
    split_ifs with h
    · simp only [Costed.op_val, List.nodup_cons]
      exact ⟨fun hmem => hvl ((mem_defectsOfSitesC s l _).mp hmem), ih hndl⟩
    · simp only [Costed.op_val]
      exact ih hndl

private theorem defectsOfSitesC_cost (s : Site L → F2) (l : List (Site L)) :
    (defectsOfSitesC s l).cost = 2 * l.length := by
  induction l with
  | nil => simp [defectsOfSitesC]
  | cons v l ih =>
    simp only [defectsOfSitesC, Costed.bind_cost, Costed.op_cost, List.length_cons]
    split_ifs <;> simp only [Costed.op_cost] <;> omega

private def weightTableStep (s : Site L → F2) (_ : Unit) (p : Defect s × Defect s) : Costed Unit :=
  do
    let d1 ← Costed.op (p.2.val.1 - p.1.val.1).val
    let d2 ← Costed.op (p.1.val.1 - p.2.val.1).val
    let dx ← Costed.op (min d1 d2)
    let e1 ← Costed.op (p.2.val.2 - p.1.val.2).val
    let e2 ← Costed.op (p.1.val.2 - p.2.val.2).val
    let dy ← Costed.op (min e1 e2)
    let dist : ℕ ← Costed.op (dx + dy)
    let _ ← Costed.op ((2 * L ^ 2 + 1 : ℚ) - (dist : ℚ))
    pure ()

/-- Charge precomputing the `m × m` periodic Manhattan weight table on `vs`: 8 arithmetic
operations per pair `(u, v)`. -/
def weightTableC (s : Site L → F2) (vs : List (Defect s)) : Costed Unit :=
  Costed.foldlC (weightTableStep s) (vs ×ˢ vs) ()

private theorem weightTableC_cost_le (s : Site L → F2) (vs : List (Defect s)) :
    (weightTableC s vs).cost ≤ 9 * vs.length ^ 2 := by
  unfold weightTableC
  have h := Costed.foldlC_cost_le (weightTableStep s) (l := vs ×ˢ vs) (k := 8)
    (fun _ _ _ => by simp [weightTableStep]) ()
  rw [List.length_product] at h
  calc _ ≤ vs.length * vs.length * 9 := h
    _ = 9 * vs.length ^ 2 := by ring

/-- One step of partner extraction from `mate`: skip visited vertices, otherwise emit `(u, v)`. -/
def extractStepC {V : Type} [DecidableEq V] (mate : V → Option V)
    (st : List V × List (V × V)) (u : V) : Costed (List V × List (V × V)) := do
  let b ← Costed.memL u st.1
  if b then
    pure st
  else
    let om ← Costed.op (mate u)
    match om with
    | none => pure st
    | some v => Costed.op (u :: v :: st.1, (u, v) :: st.2)

/-- Extract the disjoint list of matched pairs from a partner array `mate` in `Costed`. -/
def extractPairsC {V : Type} [DecidableEq V] (mate : V → Option V) (vs : List V) :
    Costed (List (V × V)) := do
  let res ← Costed.foldlC (extractStepC mate) vs ([], [])
  pure res.2

private structure ExtractInv {V : Type} (mate : V → Option V)
    (seen : List V) (ps : List (V × V)) : Prop where
  seen_nodup : seen.Nodup
  mem_iff : ∀ x, x ∈ seen ↔ x ∈ endpoints ps
  end_nodup : (endpoints ps).Nodup
  is_mate : ∀ p ∈ ps, mate p.1 = some p.2
  closed : ∀ u ∈ seen, ∀ v, mate u = some v → v ∈ seen

private theorem extractStepC_inv {V : Type} [DecidableEq V] {mate : V → Option V}
    (hsymm : ∀ u v, mate u = some v → mate v = some u)
    (hirr : ∀ u, mate u ≠ some u)
    (htot : ∀ u, (mate u).isSome)
    {seen : List V} {ps : List (V × V)} (hI : ExtractInv mate seen ps) (u : V) :
    let st' := (extractStepC mate (seen, ps) u).val
    ExtractInv mate st'.1 st'.2 ∧ u ∈ st'.1 ∧ ∀ x ∈ seen, x ∈ st'.1 := by
  dsimp only [extractStepC, Costed.bind_val, Costed.memL_val, Costed.op_val]
  by_cases hu : u ∈ seen
  · simp only [decide_eq_true hu, ↓reduceIte, Costed.pure_val]
    exact ⟨hI, hu, fun _ hx => hx⟩
  · simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte]
    cases hm : mate u with
    | none => exact absurd (hm ▸ htot u) (by simp)
    | some v =>
      simp only [Costed.bind_val, Costed.op_val]
      have huv : u ≠ v := fun h => hirr u (h ▸ hm)
      have hv : v ∉ seen := fun hvs => hu (hI.closed v hvs u (hsymm u v hm))
      have hv_end : v ∉ endpoints ps := fun h => hv ((hI.mem_iff v).mpr h)
      have hu_end : u ∉ endpoints ps := fun h => hu ((hI.mem_iff u).mpr h)
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, List.mem_cons_self,
        fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)⟩
      · exact List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with rfl | h'
          · exact huv rfl
          · exact hu h', List.nodup_cons.mpr ⟨hv, hI.seen_nodup⟩⟩
      · intro x
        simp only [endpoints, List.flatMap_cons, List.cons_append, List.nil_append,
          List.mem_cons, hI.mem_iff]
      · change (u :: v :: endpoints ps).Nodup
        exact List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with rfl | h'
          · exact huv rfl
          · exact hu_end h', List.nodup_cons.mpr ⟨hv_end, hI.end_nodup⟩⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hm
        · exact hI.is_mate p hp'
      · intro x hx y hxy
        rcases List.mem_cons.mp hx with hxu | hx'
        · rw [hxu, hm] at hxy; cases hxy; exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hx' with hxv | hx''
          · rw [hxv, hsymm u v hm] at hxy; cases hxy; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hI.closed x hx'' y hxy))

private theorem extractPairsC_spec {V : Type} [DecidableEq V] {mate : V → Option V}
    (hsymm : ∀ u v, mate u = some v → mate v = some u)
    (hirr : ∀ u, mate u ≠ some u)
    (htot : ∀ u, (mate u).isSome)
    {vs : List V} (hvs : ∀ u, u ∈ vs) :
    let ps := (extractPairsC mate vs).val
    (endpoints ps).Nodup ∧ (∀ u, u ∈ endpoints ps) ∧ (∀ p ∈ ps, mate p.1 = some p.2) := by
  have hfold : ∀ (l : List V) (seen : List V) (ps : List (V × V)),
      ExtractInv mate seen ps →
      let res := (Costed.foldlC (extractStepC mate) l (seen, ps)).val
      ExtractInv mate res.1 res.2 ∧ (∀ u ∈ l, u ∈ res.1) ∧ (∀ x ∈ seen, x ∈ res.1) := by
    intro l
    induction l with
    | nil =>
      intro seen ps hI
      exact ⟨hI, fun _ h => by simp at h, fun _ hx => hx⟩
    | cons u l ih =>
      intro seen ps hI
      obtain ⟨hI1, hu1, hsub1⟩ := extractStepC_inv hsymm hirr htot hI u
      obtain ⟨hI2, hl2, hsub2⟩ := ih _ _ hI1
      refine ⟨hI2, fun x hx => ?_, fun x hx => hsub2 x (hsub1 x hx)⟩
      rcases List.mem_cons.mp hx with hxu | hx'
      · exact hxu ▸ hsub2 u hu1
      · exact hl2 x hx'
  have h0 : ExtractInv mate ([] : List V) [] :=
    ⟨List.nodup_nil, fun _ => by simp [endpoints], List.nodup_nil,
      fun _ h => by simp at h, fun _ h => by simp at h⟩
  obtain ⟨hI, hall, _⟩ := hfold vs [] [] h0
  exact ⟨hI.end_nodup, fun u => (hI.mem_iff u).mp (hall u (hvs u)), hI.is_mate⟩

private theorem extractPairsC_cost_le {V : Type} [DecidableEq V] (mate : V → Option V)
    (vs : List V) : (extractPairsC mate vs).cost ≤ 2 * vs.length ^ 2 + 4 * vs.length := by
  have haux : ∀ (l : List V) (st : List V × List (V × V)),
      (Costed.foldlC (extractStepC mate) l st).cost ≤
        l.length * (st.1.length + 2 * l.length + 4) := by
    intro l
    induction l with
    | nil => intro st; simp [Costed.foldlC]
    | cons u l ih =>
      intro st
      have hstep_len : (extractStepC mate st u).val.1.length ≤ st.1.length + 2 := by
        unfold extractStepC
        by_cases hu : u ∈ st.1
        · simp [hu]
        · cases mate u with
          | none => simp [hu]
          | some v => simp [hu]
      have hstep_cost : (extractStepC mate st u).cost ≤ st.1.length + 3 := by
        unfold extractStepC
        by_cases hu : u ∈ st.1
        · simp [hu]
        · cases mate u with
          | none => simp [hu]
          | some v => simp [hu]
      have hrec := ih (extractStepC mate st u).val
      have hrec' : (Costed.foldlC (extractStepC mate) l (extractStepC mate st u).val).cost ≤
          l.length * (st.1.length + 2 + 2 * l.length + 4) :=
        hrec.trans (Nat.mul_le_mul_left _ (by omega))
      simp only [Costed.foldlC, List.length_cons]
      have hcalc : (l.length + 1) * (st.1.length + 2 * (l.length + 1) + 4) =
          (st.1.length + 4) + l.length * (st.1.length + 2 + 2 * l.length + 4) +
            (2 * l.length + 2) := by ring
      omega
  have h := haux vs ([], [])
  simp only [extractPairsC, Costed.bind_cost, Costed.pure_cost, add_zero, List.length_nil,
    zero_add] at h ⊢
  calc (Costed.foldlC (extractStepC mate) vs ([], [])).cost
      ≤ vs.length * (2 * vs.length + 4) := h
    _ = 2 * vs.length ^ 2 + 4 * vs.length := by ring

/-- Toggle a segment of length `n` in a chain array in `3 n` elementary operations. -/
def toggleSegmentC (a : Axis) (fixed start : Fin L) :
    ℕ → (Edge L → F2) → Costed (Edge L → F2)
  | 0, ch => pure ch
  | n + 1, ch => do
    let ch1 ← toggleSegmentC a fixed start n ch
    let e ← Costed.op (a.edge fixed ((finRotate L)^[n] start))
    let cur ← Costed.op (ch1 e)
    Costed.op (Function.update ch1 e (cur + 1))

private theorem toggleSegmentC_val (a : Axis) (fixed start : Fin L) (n : ℕ) (ch : Edge L → F2) :
    (toggleSegmentC a fixed start n ch).val = ch + segment a fixed start n := by
  induction n with
  | zero => simp [toggleSegmentC, segment]
  | succ n ih =>
    simp only [toggleSegmentC, Costed.bind_val, Costed.op_val, ih, segment, ← add_assoc]
    funext q
    by_cases hq : q = a.edge fixed ((finRotate L)^[n] start)
    · subst hq; simp [Function.update_self, Pi.single_eq_same]
    · simp [Function.update_of_ne hq, Pi.single_eq_of_ne hq]

private theorem toggleSegmentC_cost (a : Axis) (fixed start : Fin L) (n : ℕ) (ch : Edge L → F2) :
    (toggleSegmentC a fixed start n ch).cost = 3 * n := by
  induction n with
  | zero => simp [toggleSegmentC]
  | succ n ih =>
    simp only [toggleSegmentC, Costed.bind_cost, Costed.op_cost, ih]
    omega

/-- Toggle the shortest L-shaped path between `u` and `v` in `≤ 3 (cycDist_x + cycDist_y) + 6`
operations. -/
def toggleShortPathC (u v : Site L) (ch : Edge L → F2) : Costed (Edge L → F2) := do
  let dx1 ← Costed.op (v.1 - u.1).val
  let dx2 ← Costed.op (u.1 - v.1).val
  let bx ← Costed.op (decide (dx1 ≤ dx2))
  let ch1 ← if bx then toggleSegmentC .horizontal u.2 u.1 dx1 ch
            else toggleSegmentC .horizontal u.2 v.1 dx2 ch
  let dy1 ← Costed.op (v.2 - u.2).val
  let dy2 ← Costed.op (u.2 - v.2).val
  let by_ ← Costed.op (decide (dy1 ≤ dy2))
  if by_ then toggleSegmentC .vertical v.1 u.2 dy1 ch1
  else toggleSegmentC .vertical v.1 v.2 dy2 ch1

private theorem toggleShortPathC_val (u v : Site L) (ch : Edge L → F2) :
    (toggleShortPathC u v ch).val = ch + shortPath u v := by
  unfold toggleShortPathC shortPath shortSegment
  by_cases hx : (v.1 - u.1).val ≤ (u.1 - v.1).val <;>
    by_cases hy : (v.2 - u.2).val ≤ (u.2 - v.2).val <;>
    simp [hx, hy, toggleSegmentC_val, add_assoc]

private theorem toggleShortPathC_cost (u v : Site L) (ch : Edge L → F2) :
    (toggleShortPathC u v ch).cost ≤ 3 * (cycDist u.1 v.1 + cycDist u.2 v.2) + 6 := by
  unfold toggleShortPathC cycDist
  by_cases hx : (v.1 - u.1).val ≤ (u.1 - v.1).val <;>
    by_cases hy : (v.2 - u.2).val ≤ (u.2 - v.2).val <;>
    simp [hx, hy, toggleSegmentC_cost] <;> omega

/-- Route a list of defect pairs by toggling their shortest periodic paths in `Costed`. -/
def routePairsC (ps : List (Site L × Site L)) : Costed (Edge L → F2) :=
  Costed.foldlC (fun ch p => toggleShortPathC p.1 p.2 ch) ps 0

private theorem routePairsC_val (ps : List (Site L × Site L)) :
    (routePairsC ps).val = (ps.map fun p => shortPath p.1 p.2).sum := by
  have haux : ∀ (l : List (Site L × Site L)) (ch : Edge L → F2),
      (Costed.foldlC (fun c p => toggleShortPathC p.1 p.2 c) l ch).val =
        ch + (l.map fun p => shortPath p.1 p.2).sum := by
    intro l
    induction l with
    | nil => intro ch; simp [Costed.foldlC]
    | cons p l ih =>
      intro ch
      simp only [Costed.foldlC, ih, toggleShortPathC_val, List.map_cons, List.sum_cons, add_assoc]
  simpa [routePairsC] using haux ps 0

private theorem routePairsC_cost_le (ps : List (Site L × Site L)) :
    (routePairsC ps).cost ≤ ps.length * (3 * L + 7) := by
  have h := Costed.foldlC_cost_le (fun ch (p : Site L × Site L) => toggleShortPathC p.1 p.2 ch)
    (l := ps) (k := 3 * L + 6) (fun ch p _ => by
      have hx := two_mul_cycDist_le p.1.1 p.2.1
      have hy := two_mul_cycDist_le p.1.2 p.2.2
      have hc := toggleShortPathC_cost p.1 p.2 ch
      omega) 0
  exact h

/-- **End-to-end computable toric decoder in the `Costed` RAM model** (DKLP §5.1; Gottesman
§17.2.2): starting only from the raw syndrome `s : Site L → F2`, enumerates the defects,
precomputes the periodic Manhattan weight table, runs Edmonds' blossom algorithm, extracts the
matched pairs, and routes every pair along a shortest periodic chain. -/
def decodeFullC (s : Site L → F2) : Costed (Edge L → F2) := do
  let vs ← defectsOfSitesC s ((List.finRange L) ×ˢ (List.finRange L))
  match vs with
  | [] => pure 0
  | r :: rest =>
    let all := r :: rest
    let _ ← weightTableC s all
    let c ← Blossom.Impl.run completeEdges (toricWeight s) all r
    let pairs ← extractPairsC c.mate all
    routePairsC (pairs.map fun p => (p.1.val, p.2.val))

private theorem routePairsC_extracted_correct (hL : 2 ≤ L) {s : Site L → F2} (hs : ∑ v, s v = 0)
    {all : List (Defect s)} (hall_mem : ∀ v : Defect s, v ∈ all)
    {c : Blossom.Impl.Conc (Defect s)}
    (hrel : Blossom.Impl.Rel completeEdges (toricWeight s) c)
    (hmax : IsMaxWeight completeEdges (toricWeight s) c.abs.M) :
    let pairs := (extractPairsC c.mate all).val
    let sitePairs := pairs.map fun p => (p.1.val, p.2.val)
    boundary (routePairsC sitePairs).val = s ∧
      (∀ e, boundary e = s → hammingNorm (routePairsC sitePairs).val ≤ hammingNorm e) ∧
      sitePairs.length ≤ L ^ 2 := by
  rw [toricWeight_eq hL s] at hmax
  have hcard_le : Fintype.card (Defect s) ≤ L ^ 2 :=
    (Fintype.card_subtype_le _).trans (by simp [Site, sq])
  have hd_lt : ∀ e ∈ (completeEdges : Finset (Sym2 (Defect s))),
      defectDist hL s e < (2 * L ^ 2 + 1 : ℚ) := fun e _ => by
    induction e using Sym2.ind with | mk a b => exact pairCost_lt a.val b.val
  obtain ⟨hperf, hminM⟩ :=
    (isMaxWeight_complete_iff_minCost (even_card_defect hL hs) hd_lt c.abs.M).mp hmax
  have hsymm : ∀ u v : Defect s, c.mate u = some v → c.mate v = some u := hrel.mate_symm
  have hirr : ∀ u : Defect s, c.mate u ≠ some u := fun u hu => by
    have hmem : s(u, u) ∈ c.abs.M := (Blossom.Impl.Conc.mk_mem_Medges hsymm).mpr hu
    exact completeEdges_loopless s(u, u) (hperf.1.subset hmem) (Sym2.mk_isDiag_iff.mpr rfl)
  have htot : ∀ u : Defect s, (c.mate u).isSome := fun u => by
    have hu : u ∈ cover c.abs.M := hperf.2 ▸ mem_univ u
    obtain ⟨e, he, hue⟩ := Edmonds.mem_cover.mp hu
    obtain ⟨a, b, hab, rfl⟩ := Blossom.Impl.Conc.mem_Medges.mp he
    rcases Sym2.mem_iff.mp hue with h1 | h2
    · rw [h1]; simp [hab]
    · rw [h2]; simp [hsymm a b hab]
  obtain ⟨hps_nd, hps_all, hps_mate⟩ := extractPairsC_spec hsymm hirr htot hall_mem
  set pairs := (extractPairsC c.mate all).val
  set sitePairs := pairs.map fun p => (p.1.val, p.2.val)
  have hend_eq : endpoints sitePairs = (endpoints pairs).map Subtype.val := by
    simp [sitePairs, endpoints, List.flatMap_map, List.map_flatMap]
  have hsp_nd : (endpoints sitePairs).Nodup := by
    rw [hend_eq]
    exact hps_nd.map Subtype.val_injective
  have hsp_perm : IsPerfectPairing s sitePairs := by
    refine (List.perm_ext_iff_of_nodup hsp_nd (nodup_defects s)).mpr fun v => ?_
    rw [mem_defects, hend_eq, List.mem_map]
    exact ⟨fun ⟨d, _, hd⟩ => hd ▸ d.property, fun hv => ⟨⟨v, hv⟩, hps_all ⟨v, hv⟩, rfl⟩⟩
  have hmatch_eq : matchingOf sitePairs (endpoints_defects hsp_perm) = c.abs.M := by
    ext e
    simp only [matchingOf, List.mem_toFinset, List.mem_pmap, sitePairs, List.mem_map]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact (Blossom.Impl.Conc.mk_mem_Medges hsymm).mpr (hps_mate p hp)
    · intro he
      obtain ⟨u, v, huv, rfl⟩ := Blossom.Impl.Conc.mem_Medges.mp he
      have hu_ep : u ∈ endpoints pairs := hps_all u
      obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp hu_ep
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hup
      have hpm := hps_mate p hp
      refine ⟨(p.1.val, p.2.val), ⟨p, hp, rfl⟩, ?_⟩
      rcases hup with h1 | h2
      · rw [h1] at huv; rw [huv] at hpm; cases hpm; rw [h1]
      · rw [h2] at huv; rw [hsymm p.1 p.2 hpm] at huv; cases huv; rw [h2, Sym2.eq_swap]
  have hsp_min : IsMinimumPairing s sitePairs := by
    refine ⟨hsp_perm, fun qs hqs => ?_⟩
    have h := hminM _ (isPerfect_matchingOf hqs)
    rw [weight_matchingOf hL hqs, ← hmatch_eq, weight_matchingOf hL hsp_perm] at h
    exact_mod_cast h
  have hbd : boundary (routePairsC sitePairs).val = s := by
    rw [routePairsC_val]
    have hmap : ∀ l : List (Site L × Site L),
        boundary (l.map fun p => shortPath p.1 p.2).sum = matchingSyndrome l := by
      intro l
      induction l with
      | nil => simp [matchingSyndrome]
      | cons p l ih =>
        simp only [List.map_cons, List.sum_cons, map_add, boundary_shortPath, ih, matchingSyndrome]
    rw [hmap, ((isPerfectPairing_iff s sitePairs).mp hsp_perm).2]
  have hwt :
      ∀ e, boundary e = s → hammingNorm (routePairsC sitePairs).val ≤ hammingNorm e := by
    intro e he
    rw [routePairsC_val]
    have hle : hammingNorm (sitePairs.map fun p => shortPath p.1 p.2).sum ≤
        matchingCost sitePairs := by
      induction sitePairs with
      | nil => simp [hammingNorm, matchingCost]
      | cons p l ih =>
        simp only [List.map_cons, List.sum_cons, matchingCost]
        refine (hammingNorm_add_le _ _).trans ?_
        exact Nat.add_le_add ((hammingNorm_shortPath_le p.1 p.2).trans
          (pairCost_eq_cycDist hL p.1 p.2).ge) ih
    exact hle.trans ((correctionOfPairs_minimum hL hsp_min).2 e he)
  have hps_len : sitePairs.length ≤ L ^ 2 := by
    have h2 : 2 * sitePairs.length = (endpoints sitePairs).length := by
      simp [endpoints, List.length_flatMap, List.map_const', List.sum_replicate, mul_comm]
    have h3 : (endpoints sitePairs).length = Fintype.card (Defect s) := by
      rw [hend_eq, List.length_map, ← List.toFinset_card_of_nodup hps_nd]
      have : (endpoints pairs).toFinset = univ := by ext v; simp [hps_all v]
      rw [this, Finset.card_univ]
    omega
  exact ⟨hbd, hwt, hps_len⟩

/-- **End-to-end polynomial-time toric decoding** (DKLP §5.1, toric.tex L773–775; Gottesman
§17.2.2): for every even syndrome `s` on the `L × L` torus (`L ≥ 2`), `decodeFullC s` produces a
chain of syndrome `s` and globally minimum Hamming weight in at most `20005 L⁶` elementary RAM
operations (counting defect extraction, weight-table construction, Edmonds' blossom matching,
partner extraction, and shortest-path routing). -/
theorem decodeFullC_spec (hL : 2 ≤ L) {s : Site L → F2} (hs : ∑ v, s v = 0) :
    boundary (decodeFullC s).val = s ∧
      (∀ e, boundary e = s → hammingNorm (decodeFullC s).val ≤ hammingNorm e) ∧
      (decodeFullC s).cost ≤ 20005 * L ^ 6 := by
  have hsites_len : ((List.finRange L) ×ˢ (List.finRange L)).length = L ^ 2 := by
    simp [List.length_product, List.length_finRange, sq]
  have hsites_nd : ((List.finRange L) ×ˢ (List.finRange L)).Nodup :=
    (List.nodup_finRange L).product (List.nodup_finRange L)
  have hvs_mem : ∀ v : Defect s,
      v ∈ (defectsOfSitesC s ((List.finRange L) ×ˢ (List.finRange L))).val := fun v =>
    (mem_defectsOfSitesC s _ v).mpr (by rcases v with ⟨⟨i, j⟩, _⟩; simp)
  have hvs_nd : (defectsOfSitesC s ((List.finRange L) ×ˢ (List.finRange L))).val.Nodup :=
    nodup_defectsOfSitesC s hsites_nd
  have hdef_cost : (defectsOfSitesC s ((List.finRange L) ×ˢ (List.finRange L))).cost = 2 * L ^ 2 :=
    by rw [defectsOfSitesC_cost, hsites_len]
  unfold decodeFullC
  simp only [Costed.bind_val, Costed.bind_cost]
  cases hvs_eq : (defectsOfSitesC s ((List.finRange L) ×ˢ (List.finRange L))).val with
  | nil =>
    have hs0 : s = 0 := by
      funext v
      by_contra hv
      have := hvs_mem ⟨v, hv⟩
      rw [hvs_eq] at this
      simp at this
    refine ⟨by simp [hs0], fun e _ => by simp [hammingNorm], ?_⟩
    simp only [Costed.pure_cost, add_zero]
    rw [hdef_cost]
    have hL2 : 1 ≤ L ^ 4 := one_le_pow₀ (by omega : 1 ≤ L)
    calc 2 * L ^ 2 ≤ 20005 * L ^ 2 := by omega
      _ = 20005 * L ^ 2 * 1 := (mul_one _).symm
      _ ≤ 20005 * L ^ 2 * L ^ 4 := Nat.mul_le_mul_left _ hL2
      _ = 20005 * L ^ 6 := by ring
  | cons r rest =>
    simp only [Costed.bind_val, Costed.bind_cost]
    set all := r :: rest
    have hall_mem : ∀ v : Defect s, v ∈ all := fun v => hvs_eq ▸ hvs_mem v
    have hall_nd : all.Nodup := hvs_eq ▸ hvs_nd
    have hall_len : all.length = Fintype.card (Defect s) := by
      rw [← List.toFinset_card_of_nodup hall_nd]
      have : all.toFinset = univ := by ext v; simp [hall_mem v]
      rw [this, Finset.card_univ]
    have hcard_le : Fintype.card (Defect s) ≤ L ^ 2 :=
      (Fintype.card_subtype_le _).trans (by simp [Site, sq])
    have hall_le : all.length ≤ L ^ 2 := hall_len ▸ hcard_le
    have hrel := Blossom.Impl.run_rel (w := toricWeight s) completeEdges_loopless hall_mem hall_nd r
    have hmax := Blossom.Impl.run_isMaxWeight (w := toricWeight s)
      completeEdges_loopless hall_mem hall_nd r
    obtain ⟨hbd, hwt, hps_len⟩ := routePairsC_extracted_correct hL hs hall_mem hrel hmax
    have hwt_cost : (weightTableC s all).cost ≤ 9 * L ^ 4 := by
      refine (weightTableC_cost_le s all).trans ?_
      calc 9 * all.length ^ 2 ≤ 9 * (L ^ 2) ^ 2 := by gcongr
        _ = 9 * L ^ 4 := by ring
    have hrun_cost : (Blossom.Impl.run completeEdges (toricWeight s) all r).cost ≤ 20000 * L ^ 6 :=
      calc _ ≤ 20000 * Fintype.card (Defect s) ^ 3 :=
            Blossom.Impl.run_cost_le completeEdges_loopless hall_mem hall_nd r
        _ ≤ 20000 * (L ^ 2) ^ 3 := by gcongr
        _ = 20000 * L ^ 6 := by ring
    have hext_cost :
        (extractPairsC (Blossom.Impl.run completeEdges (toricWeight s) all r).val.mate all).cost ≤
          2 * L ^ 4 + 4 * L ^ 2 := by
      refine (extractPairsC_cost_le _ all).trans ?_
      have hsq : all.length ^ 2 ≤ L ^ 4 := by
        calc all.length ^ 2 ≤ (L ^ 2) ^ 2 := by gcongr
          _ = L ^ 4 := by ring
      omega
    have hrt_cost :
        (routePairsC ((extractPairsC
          (Blossom.Impl.run completeEdges (toricWeight s) all r).val.mate all).val.map
            fun p => (p.1.val, p.2.val))).cost ≤ 3 * L ^ 3 + 7 * L ^ 2 := by
      refine (routePairsC_cost_le _).trans ?_
      calc _ ≤ L ^ 2 * (3 * L + 7) := Nat.mul_le_mul_right _ hps_len
        _ = 3 * L ^ 3 + 7 * L ^ 2 := by ring
    have htail : 11 * L ^ 4 + 3 * L ^ 3 + 13 * L ^ 2 ≤ 5 * L ^ 6 := by
      have hL2 : 4 ≤ L ^ 2 := by nlinarith
      have hL3 : 2 * L ^ 2 ≤ L ^ 3 := by nlinarith
      have hL4 : 4 * L ^ 2 ≤ L ^ 4 := by nlinarith
      have hL4' : 2 * L ^ 3 ≤ L ^ 4 := by nlinarith
      have hL6 : 4 * L ^ 4 ≤ L ^ 6 := by
        calc 4 * L ^ 4 ≤ L ^ 2 * L ^ 4 := Nat.mul_le_mul_right _ hL2
          _ = L ^ 6 := by ring
      omega
    refine ⟨hbd, hwt, ?_⟩
    rw [hdef_cost]
    omega

end Toric

namespace BoundedSurface

namespace Cellulation

variable {V : Type} {E F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq F]
  (K : Cellulation V E F)

/-- The weights of the boundary graph of §17.2.1 (Gottesman L16901–16908): `C = |E| + 2` minus
the distance between two defects, or between a defect and the rough boundaries `R`, with unit
edge costs. -/
noncomputable def boundaryWeight (R D : Finset V) : Sym2 ({v // v ∈ D} ⊕ {v // v ∈ D}) → ℚ :=
  fun e ↦ ((Fintype.card E : ℚ) + 2) -
    boundaryCost (defectDist K.ends 1 D) (defectRoughDist K.ends 1 R D) e

/-- **The matching decoder with Edmonds' algorithm** (Gottesman L16901–16912): run Algorithm
17.6 with root `r` on the boundary graph of the `m` defects `D`, its nodes listed by `vs`, then
route the pairs of the matching found and send the other defects to the nearest rough boundary.
The operations counted are those of the matching. -/
noncomputable def runDecoder (R D : Finset V) (vs : List ({v // v ∈ D} ⊕ {v // v ∈ D}))
    (r : {v // v ∈ D} ⊕ {v // v ∈ D}) : Costed (E → F2) :=
  ⟨routePairing K.ends (1 : E → ℚ) R D
      (pullPairing (Blossom.Impl.run boundaryGraph (K.boundaryWeight R D) vs r).val.abs.M),
    (Blossom.Impl.run boundaryGraph (K.boundaryWeight R D) vs r).cost⟩

variable {K} {R : Finset V}

/-- **The decoder removes every defect** (Gottesman L16908–16912). -/
theorem defects_runDecoder {z : E → F2} {D : Finset V} (hz : K.defects R z = D)
    {vs : List ({v // v ∈ D} ⊕ {v // v ∈ D})} (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup)
    (r : {v // v ∈ D} ⊕ {v // v ∈ D}) : K.defects R (K.runDecoder R D vs r).val = D :=
  (K.decode_via_boundary_maxWeight_card hz
    (Blossom.Impl.run_isMaxWeight boundaryGraph_loopless hvs hnd r)).1

/-- **The decoder finds a lowest-weight correction** (Gottesman L16908–16912): the routed chain
has least Hamming weight among all chains with the measured defects. -/
theorem hammingNorm_runDecoder_le {z : E → F2} {D : Finset V} (hz : K.defects R z = D)
    {vs : List ({v // v ∈ D} ⊕ {v // v ∈ D})} (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup)
    (r : {v // v ∈ D} ⊕ {v // v ∈ D}) {z' : E → F2} (hz' : K.defects R z' = D) :
    hammingNorm (K.runDecoder R D vs r).val ≤ hammingNorm z' :=
  (K.decode_via_boundary_maxWeight_card hz
    (Blossom.Impl.run_isMaxWeight boundaryGraph_loopless hvs hnd r)).2 z' hz'

omit [Fintype V] in
/-- **`O(m³)` operations** (Gottesman L16911–16912): the matching of the decoder on the boundary
graph of the `2 m` copies of `m` defects takes at most `20000 (2 m)³ = 160000 m³` elementary
operations. -/
theorem runDecoder_cost_le {D : Finset V} {vs : List ({v // v ∈ D} ⊕ {v // v ∈ D})}
    (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) (r : {v // v ∈ D} ⊕ {v // v ∈ D}) :
    (K.runDecoder R D vs r).cost ≤ 160000 * D.card ^ 3 := by
  calc (K.runDecoder R D vs r).cost
      ≤ 20000 * Fintype.card ({v // v ∈ D} ⊕ {v // v ∈ D}) ^ 3 :=
        Blossom.Impl.run_cost_le boundaryGraph_loopless hvs hnd r
    _ = 160000 * D.card ^ 3 := by rw [Fintype.card_sum, Fintype.card_coe]; ring

omit [DecidableEq V] in
/-- **`O(L⁶)` operations at linear size `L`** (Gottesman L16912–16914): the defects are vertices,
so if the surface has at most `c L²` vertices, the `160000 m³` operations of the matching number
at most `160000 c³ L⁶`. -/
theorem runCost_le (D : Finset V) {c L : ℕ} (hV : Fintype.card V ≤ c * L ^ 2) :
    160000 * D.card ^ 3 ≤ 160000 * c ^ 3 * L ^ 6 := by
  have h : D.card ≤ c * L ^ 2 := (Finset.card_le_univ D).trans hV
  calc 160000 * D.card ^ 3 ≤ 160000 * (c * L ^ 2) ^ 3 := by gcongr
    _ = 160000 * c ^ 3 * L ^ 6 := by ring

section FullCosted

variable {V E : Type} {F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [DecidableEq F] (K : Cellulation V E F)

/-- **End-to-end computable `Costed` bounded-surface matching decoder** (Gottesman
§17.2.1–§17.2.2): given rough boundaries `R`, exhaustive nodup lists `vList`, `eList`, and
measured defects `D`, runs `BoundaryMatching.decodeFullC` (defect extraction, Bellman–Ford
shortest paths, Edmonds' primal-dual blossom algorithm, and parent-pointer routing). -/
def runDecoderFullC (R : Finset V) (vList : List V) (eList : List E) (D : Finset V) :
    Costed (E → F2) :=
  BoundaryMatching.decodeFullC K.ends (· ∈ R) vList eList fun v => if v ∈ D then 1 else 0

omit [DecidableEq E] in
private theorem relBd_eq_defects_indicator (R : Finset V) (z : E → F2) :
    Peeling.relBd K.ends (· ∈ R) z = fun v => if v ∈ K.defects R z then 1 else 0 := by
  funext v
  simp only [Peeling.relBd_apply, mem_defects]
  have hbd : (∑ e : E, z e * EndpointPairing.mark (K.ends e).1 (K.ends e).2 v) =
      BoundedSurface.bd K.ends z v := by
    simp only [BoundedSurface.bd, BoundedSurface.incid, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hbd]
  by_cases hvR : v ∈ R
  · simp [hvR]
  · simp only [hvR, not_false_eq_true, true_and, ↓reduceIte]
    rcases F2.eq_zero_or_eq_one (BoundedSurface.bd K.ends z v) with h0 | h1
    · simp [h0]
    · simp [h1]

omit [DecidableEq E] in
private theorem defects_eq_of_relBd {R D : Finset V} {z : E → F2}
    (h : Peeling.relBd K.ends (· ∈ R) z = fun v => if v ∈ D then 1 else 0) :
    K.defects R z = D := by
  rw [K.relBd_eq_defects_indicator R z] at h
  ext v
  have hv := congrFun h v
  by_cases h1 : v ∈ K.defects R z <;> by_cases h2 : v ∈ D <;> simp [h1, h2] at hv ⊢

private theorem card_defect_indicator_eq (D : Finset V) :
    Fintype.card (MatchingDecoder.Defect fun v : V => if v ∈ D then (1 : F2) else 0) = D.card := by
  rw [Fintype.card_subtype]
  congr 1
  ext v
  by_cases h : v ∈ D <;> simp [h]

/-- **End-to-end correctness and polynomial RAM step count of `Cellulation.runDecoderFullC`**
(Gottesman §17.2.1–§17.2.2, Algorithm 17.6): removes every defect `D`, achieves globally minimum
Hamming weight, and runs in at most
`160000 m³ + 12 (m + 1) |V| |E| + 2 m² + 8 (m + 1) |V| + 11 m + |E| + 5` elementary RAM
operations (`m = D.card`), counting defect extraction, shortest paths, matching, and routing. -/
theorem runDecoderFullC_spec {R D : Finset V} {z : E → F2} (hz : K.defects R z = D)
    {vList : List V} (hv_all : ∀ v, v ∈ vList) (hv_nd : vList.Nodup)
    {eList : List E} (he_all : ∀ e, e ∈ eList) (he_nd : eList.Nodup) :
    let m := D.card
    let nV := Fintype.card V
    let nE := Fintype.card E
    K.defects R (K.runDecoderFullC R vList eList D).val = D ∧
      (∀ z', K.defects R z' = D →
        hammingNorm (K.runDecoderFullC R vList eList D).val ≤ hammingNorm z') ∧
      (K.runDecoderFullC R vList eList D).cost ≤
        160000 * m ^ 3 + 12 * (m + 1) * nV * nE + 2 * m ^ 2 +
          8 * (m + 1) * nV + 11 * m + nE + 5 := by
  have hrel : Peeling.relBd K.ends (· ∈ R) z = fun v => if v ∈ D then 1 else 0 :=
    hz ▸ K.relBd_eq_defects_indicator R z
  obtain ⟨hbd, hmin, hcost⟩ :=
    BoundaryMatching.decodeFullC_spec hv_all hv_nd he_all he_nd hrel
  rw [card_defect_indicator_eq D] at hcost
  refine ⟨K.defects_eq_of_relBd hbd, fun z' hz' => ?_, hcost⟩
  exact hmin z' (hz' ▸ K.relBd_eq_defects_indicator R z')

/-- **End-to-end `O(L⁶)` RAM complexity on a bounded surface of linear size `L`**
(Gottesman L16912–16915): if `|V| ≤ c L²` and `|E| ≤ cE L²` (`L ≥ 1`, `c ≥ 1`), the full
end-to-end decoder `runDecoderFullC` (including defect extraction, Bellman–Ford shortest paths,
Edmonds' blossom matching, and parent-pointer routing) takes at most
`(160000 c³ + 24 c² cE + 18 c² + 12 c + cE + 5) L⁶` elementary operations. -/
theorem runDecoderFullC_cost_le_L6 {R D : Finset V} {vList : List V} (hv_all : ∀ v, v ∈ vList)
    (hv_nd : vList.Nodup) {eList : List E} (he_all : ∀ e, e ∈ eList) (he_nd : eList.Nodup)
    {c cE L : ℕ} (hL : 1 ≤ L) (hc : 1 ≤ c)
    (hV : Fintype.card V ≤ c * L ^ 2) (hE : Fintype.card E ≤ cE * L ^ 2) :
    (K.runDecoderFullC R vList eList D).cost ≤
      (160000 * c ^ 3 + 24 * c ^ 2 * cE + 18 * c ^ 2 + 12 * c + cE + 5) * L ^ 6 := by
  have hcost := BoundaryMatching.decodeFullC_cost_le (ends := K.ends) (O := (· ∈ R))
    hv_all hv_nd he_all he_nd (fun v => if v ∈ D then 1 else 0)
  dsimp only at hcost
  rw [card_defect_indicator_eq D] at hcost
  set m := D.card
  set nV := Fintype.card V
  set nE := Fintype.card E
  have hm : m ≤ c * L ^ 2 := (Finset.card_le_univ D).trans hV
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hL4 : L ^ 2 ≤ L ^ 6 := Nat.pow_le_pow_right hL (by decide)
  have hL4' : L ^ 4 ≤ L ^ 6 := Nat.pow_le_pow_right hL (by decide)
  have hL6 : 1 ≤ L ^ 6 := one_le_pow₀ hL
  have hcL2 : 1 ≤ c * L ^ 2 := Nat.mul_pos hc hL2
  have hm1 : m + 1 ≤ 2 * (c * L ^ 2) := by omega
  have t1 : 160000 * m ^ 3 ≤ 160000 * c ^ 3 * L ^ 6 := by
    calc 160000 * m ^ 3 ≤ 160000 * (c * L ^ 2) ^ 3 := by gcongr
      _ = 160000 * c ^ 3 * L ^ 6 := by ring
  have t2 : 12 * (m + 1) * nV * nE ≤ 24 * c ^ 2 * cE * L ^ 6 := by
    calc 12 * (m + 1) * nV * nE ≤ 12 * (2 * (c * L ^ 2)) * (c * L ^ 2) * (cE * L ^ 2) := by
          gcongr
      _ = 24 * c ^ 2 * cE * L ^ 6 := by ring
  have t3 : 2 * m ^ 2 ≤ 2 * c ^ 2 * L ^ 6 := by
    calc 2 * m ^ 2 ≤ 2 * (c * L ^ 2) ^ 2 := by gcongr
      _ = 2 * c ^ 2 * L ^ 4 := by ring
      _ ≤ 2 * c ^ 2 * L ^ 6 := by gcongr
  have t4 : 8 * (m + 1) * nV ≤ 16 * c ^ 2 * L ^ 6 := by
    calc 8 * (m + 1) * nV ≤ 8 * (2 * (c * L ^ 2)) * (c * L ^ 2) := by gcongr
      _ = 16 * c ^ 2 * L ^ 4 := by ring
      _ ≤ 16 * c ^ 2 * L ^ 6 := by gcongr
  have t5 : 11 * m ≤ 12 * c * L ^ 6 := by
    calc 11 * m ≤ 12 * (c * L ^ 2) := by omega
      _ = 12 * c * L ^ 2 := by ring
      _ ≤ 12 * c * L ^ 6 := by gcongr
  have t6 : nE ≤ cE * L ^ 6 := by
    calc nE ≤ cE * L ^ 2 := hE
      _ ≤ cE * L ^ 6 := by gcongr
  have t7 : 5 ≤ 5 * L ^ 6 := by omega
  have hsum : (160000 * c ^ 3 + 24 * c ^ 2 * cE + 18 * c ^ 2 + 12 * c + cE + 5) * L ^ 6 =
      160000 * c ^ 3 * L ^ 6 + 24 * c ^ 2 * cE * L ^ 6 + 2 * c ^ 2 * L ^ 6 +
        16 * c ^ 2 * L ^ 6 + 12 * c * L ^ 6 + cE * L ^ 6 + 5 * L ^ 6 := by ring
  change (BoundaryMatching.decodeFullC K.ends (· ∈ R) vList eList
    fun v => if v ∈ D then 1 else 0).cost ≤ _
  omega

end FullCosted

end Cellulation

end BoundedSurface
