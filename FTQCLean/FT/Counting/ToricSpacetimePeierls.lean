/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricSpacetimeWitness

/-!
# Connected witnesses for repeated toric readout

The vertices of the counting graph are labelled data and readout faults. Two vertices are
adjacent when their columns share a detector. This retains parallel spatial edges at side
length two and includes the perfect terminal measurement in the parity constraints.
-/

open Matrix Finset
open scoped symmDiff

namespace Toric.Spacetime

variable {L T : ℕ}

/-- Restricting a word to one time slice, possibly outside the image of an embedding,
does not increase its weight. -/
private theorem slice_weight {α β γ : Type*} [Fintype α] [Fintype γ] [DecidableEq β]
    (e : α ↪ β) (k : β) (f : γ → F2) :
    hammingNorm (fun i : α × γ => if k = e i.1 then f i.2 else 0) ≤ hammingNorm f := by
  classical
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨t, u⟩ hi
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
    split at hi <;> simp_all
  · rintro ⟨t, u⟩ ha ⟨s, v⟩ hb huv
    simp only [mem_coe, mem_filter, mem_univ, true_and] at ha hb
    split at ha <;> split at hb <;> simp_all [e.injective.eq_iff]

private def spike (v : Site L) (u : Site L) : F2 := if v = u then 1 else 0

private theorem weight_spike (v : Site L) : hammingNorm (spike v) = 1 := by
  simp [hammingNorm, spike, card_filter, eq_comm]

/-- At most four spatial edges and two time edges meet a detector, including the terminal slice. -/
theorem checkMatrix_rowWeight (hL : 2 ≤ L) : (checkMatrix hL T).RowWeightLe 6 := by
  rintro ⟨k,u⟩
  let H := hgpHX (ringRepCheck L hL) (ringRepCheck L hL)
  let space (i : Fin T × Edge L) : F2 := if k = i.1.castSucc then H u i.2 else 0
  let time (e : Fin T ↪ Fin (T + 1)) (i : Fin T × Site L) : F2 :=
    if k = e i.1 then spike u i.2 else 0
  have hs : hammingNorm space ≤ 4 :=
    (slice_weight Fin.castSuccEmb k (H.row u)).trans (rowWeightLe_hgpHX_ringRepCheck L hL u)
  have ht (e : Fin T ↪ Fin (T + 1)) : hammingNorm (time e) ≤ 1 :=
    (slice_weight e k (spike u)).trans (weight_spike u).le
  have eqn : (checkMatrix hL T).row (k,u) =
      Sum.elim space (time Fin.castSuccEmb + time (Fin.succEmb T)) := by
    funext i
    rcases i with ⟨t,q⟩ | ⟨t,w⟩
    · exact checkMatrix_data hL t q k u
    · exact checkMatrix_readout hL t w k u
  rw [eqn]
  have splitNorm (f : Fin T × Edge L → F2) (g : Fin T × Site L → F2) :
      hammingNorm (Sum.elim f g) = hammingNorm f + hammingNorm g := by
    simp only [hammingNorm, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rfl
  exact (splitNorm _ _).le.trans (Nat.add_le_add hs
    ((hammingNorm_add_le _ _).trans (Nat.add_le_add (ht _) (ht _))))

/-- Every fault column has at most two endpoints. -/
theorem checkMatrix_colWeight (hL : 2 ≤ L) : (checkMatrix hL T).ColWeightLe 2 := by
  rintro (⟨t,q⟩ | ⟨t,w⟩)
  · let H := hgpHX (ringRepCheck L hL) (ringRepCheck L hL)
    have eqn : (checkMatrix hL T).col (.inl (t,q)) = fun kv =>
        if t.castSucc = kv.1 then H kv.2 q else 0 := by
      funext ⟨k,u⟩
      simp only [col_apply, checkMatrix_data, H,
        eq_comm (a := k) (b := t.castSucc)]
    rw [eqn]
    exact (slice_weight (Function.Embedding.refl _) t.castSucc (H.col q)).trans
      (colWeightLe_hgpHX_ringRepCheck L hL q)
  · let atTime (k : Fin (T + 1)) (i : Fin (T + 1) × Site L) : F2 :=
      if k = i.1 then spike w i.2 else 0
    have ht (k) : hammingNorm (atTime k) ≤ 1 :=
      (slice_weight (Function.Embedding.refl _) k (spike w)).trans (weight_spike w).le
    have eqn : (checkMatrix hL T).col (.inr (t,w)) = atTime t.castSucc + atTime t.succ := by
      funext ⟨k,u⟩
      simp only [col_apply, checkMatrix_readout, atTime, spike, Pi.add_apply,
        eq_comm (a := k) (b := t.castSucc), eq_comm (a := k) (b := t.succ),
        eq_comm (a := u) (b := w)]
    rw [eqn]
    exact (hammingNorm_add_le _ _).trans (Nat.add_le_add (ht _) (ht _))

private def projectMap : (Location L T → F2) →ₗ[F2] Edge L → F2 where
  toFun f := ∑ t : Fin T, fun q => f (.inl (t,q))
  map_add' f g := by funext q; simp [Finset.sum_apply, sum_add_distrib]
  map_smul' a f := by funext q; simp [Finset.sum_apply, smul_eq_mul, mul_sum]

private def windingMap (cut : Site L) : (Location L T → F2) →ₗ[F2] Bool → F2 :=
  let bits : (F2 × F2) →ₗ[F2] Bool → F2 := {
    toFun := fun w b => if b then w.1 else w.2
    map_add' := fun _ _ => funext fun b => by cases b <;> rfl
    map_smul' := fun _ _ => funext fun b => by cases b <;> rfl }
  bits.comp ((winding cut).comp projectMap)

/-- Detector parity and projected spatial winding as a binary distance problem. -/
noncomputable def windingProblem (hL : 2 ≤ L) (cut : Site L) :
    DistProblem (Fin (T + 1) × Site L) Bool (Location L T) :=
  ⟨checkMatrix hL T, LinearMap.toMatrix' (windingMap cut)⟩

theorem windingProblem_logical_iff (hL : 2 ≤ L) (cut : Site L) (S : Finset (Location L T)) :
    (windingProblem hL cut).IsLogical (F2.indicator S) ↔
      chainBoundary (ofSet S) = 0 ∧ winding cut (project (ofSet S)) ≠ 0 := by
  have hH : (checkMatrix hL T *ᵥ F2.indicator S) =
      fun kv => chainBoundary (ofSet S) kv.1 kv.2 := by
    funext ⟨k,u⟩
    rw [← faultVector_ofSet, checkMatrix_mulVec]
  have hzero : (fun kv : Fin (T + 1) × Site L => chainBoundary (ofSet S) kv.1 kv.2) = 0 ↔
      chainBoundary (ofSet S) = 0 := by
    constructor
    · intro h; exact funext fun k => funext fun u => congrFun h (k,u)
    · intro h; rw [h]; rfl
  unfold DistProblem.IsLogical windingProblem
  rw [hH, hzero, LinearMap.toMatrix'_mulVec]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · intro h
    exact Prod.ext (congrFun h true) (congrFun h false)
  · intro h
    funext b
    change (if b then (winding cut (project (ofSet S))).1 else
      (winding cut (project (ofSet S))).2) = 0
    rw [h]
    cases b <;> rfl

/-- A failed fit supplies a connected closed set with a winding, at least one period of
spatial edges and at least half its cost contributed by actual faults. -/
theorem exists_connected_witness (hL : 2 ≤ L) (cut : Site L) (h v : ℕ)
    {F : Finset (Location L T)} (bad : logicalFailure cut h v F) :
    ∃ S, (windingProblem hL cut).adjGraph.IsConnectedFinset S ∧
      chainBoundary (ofSet S) = 0 ∧ winding cut (project (ofSet S)) ≠ 0 ∧
      L ≤ setCost 1 0 S ∧ setCost h v S ≤ 2 * setCost h v (S ∩ F) := by
  cases hc : decode h v (chainBoundary (ofSet F)) with
  | none => simp [logicalFailure, hc] at bad
  | some c =>
    have mismatch : winding cut (project (ofSet F)) ≠ winding cut (project c) := by
      simpa [logicalFailure, hc] using bad
    have fail := mt (recovery_iff hL cut (decode_spec hL hc).1.symm).mp mismatch
    obtain ⟨R, hR, closed, logical, _, _⟩ := exists_witness_of_failure hL cut h v hc fail
    let P := windingProblem (T := T) hL cut
    obtain ⟨S, sub, conn, _, nontriv⟩ := P.exists_connected_logical_component
      ((windingProblem_logical_iff hL cut R).mpr ⟨closed, logical⟩)
    rw [F2.restrict_eq_indicator_of_subset sub] at nontriv
    obtain ⟨cs, ws⟩ := (windingProblem_logical_iff hL cut S).mp nontriv
    rw [F2.support_indicator] at sub
    have heavy := (decode_half_weight hL h v hc (sub.trans hR) cs).2
    rw [faultVector_ofSet, F2.support_indicator] at heavy
    exact ⟨S, conn, cs, ws, spatial_length_of_winding hL cut cs ws, heavy⟩

/-- The (coarse) connected-set Peierls bound for one sector. Each of the `T` noisy
rounds has two data locations and one readout location per site. -/
noncomputable def clusterTail (L T : ℕ) (u : ℝ) : ℝ :=
  (3 * T * (L : ℝ) ^ 2) / (Real.exp 1 * 10) *
    (Real.exp 1 * 10 * u) ^ L / (1 - Real.exp 1 * 10 * u)

private theorem cardinal_locations : Fintype.card (Location L T) = 3 * T * L ^ 2 := by
  simp [Location, Edge, Site, Fintype.card_prod]
  ring

private theorem spatial_count_le_card (S : Finset (Location L T)) : setCost 1 0 S ≤ S.card := by
  calc
    _ ≤ ∑ _i ∈ S, 1 := sum_le_sum fun i _ => by cases i <;> simp [edgeCost]
    _ = _ := by simp

/-- Convert a per-connected-set probability estimate to a bound for the actual decoder. -/
private theorem bound_of_fixed {w : Finset (Location L T) → ℝ}
    (hw : ∀ F, 0 ≤ w F) (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {u : ℝ}
    (hu : 0 ≤ u) (hr : Real.exp 1 * 10 * u < 1)
    (fixed : ∀ S, (∑ F with setCost h v S ≤ 2 * setCost h v (S ∩ F), w F) ≤ u ^ S.card) :
    ∑ F with logicalFailure cut h v F, w F ≤ clusterTail L T u := by
  classical
  let P := windingProblem (T := T) hL cut
  let sets := P.adjGraph.connectedClustersGE L
  have unionBound : (∑ F with logicalFailure cut h v F, w F) ≤
      ∑ S ∈ sets, ∑ F with setCost h v S ≤ 2 * setCost h v (S ∩ F), w F := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro F _
    split
    next bad =>
      obtain ⟨S, conn, _, _, long, heavy⟩ := exists_connected_witness hL cut h v bad
      have mem : S ∈ sets := SimpleGraph.mem_connectedClustersGE.mpr
        ⟨long.trans (spatial_count_le_card S), conn⟩
      simpa only [ite_eq_left heavy] using
        single_le_sum (f := fun C => if setCost h v C ≤ 2 * setCost h v (C ∩ F) then w F else 0)
          (fun _ _ => by split <;> first | exact hw _ | rfl) mem
    next => exact sum_nonneg fun _ _ => by split <;> first | exact hw _ | rfl
  have degree (e : Location L T) : (P.adjGraph.neighborFinset e).card ≤ 10 :=
    P.degree_adjGraph_le (checkMatrix_rowWeight hL) (checkMatrix_colWeight hL) e
  have tail := P.adjGraph.sum_connectedClustersGE_le (d := L) degree (by decide) (by omega)
    hu hr (fun C _ => fixed C)
  rw [cardinal_locations] at tail
  exact unionBound.trans (by simpa only [clusterTail, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat] using tail)

/-- Finite-size failure bound for the weighted decoder with arbitrary correlated
local-stochastic data and readout faults. Any common upper bound `u` on the location
factors works, allowing unequal integer costs even when odds are not exactly matched. -/
theorem prob_logicalFailure_le_clusterTail {w : Finset (Location L T) → ℝ}
    {p : Location L T → ℝ} (noise : IsLocalStochastic w p) (hL : 2 ≤ L)
    (cut : Site L) (h v : ℕ) {b u : ℝ} (hb : 1 ≤ b) (hu : 0 ≤ u)
    (hp : ∀ i, p i ≤ 1) (factor : ∀ i, momentFactor b (edgeCost h v i) (p i) ≤ u)
    (hr : Real.exp 1 * 10 * u < 1) :
    ∑ F with logicalFailure cut h v F, w F ≤ clusterTail L T u := by
  apply bound_of_fixed noise.nonneg hL cut h v hu hr
  intro S
  apply (half_weight_product_bound noise h v S hb).trans
  calc
    _ ≤ ∏ _i ∈ S, u := prod_le_prod₀ (fun i _ => by
      have hbi : 0 ≤ b ^ edgeCost h v i := pow_nonneg (by linarith) _
      exact add_nonneg (div_nonneg (sub_nonneg.mpr (hp i)) hbi)
        (mul_nonneg (noise.rate_nonneg i) hbi)) (fun i _ => factor i)
    _ = _ := by simp

/-- For matched integer log-odds costs the exponent uses the larger of the horizontal
and vertical factors. The local-stochastic law need not factor across edges. -/
theorem prob_logicalFailure_le_oddsTail {w : Finset (Location L T) → ℝ}
    {p q : ℝ} (noise : IsLocalStochastic w (Sum.elim (fun _ => p) (fun _ => q)))
    (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q)
    (hr : Real.exp 1 * 10 * max (2 * Real.sqrt (p * (1 - p))) (2 * Real.sqrt (q * (1 - q))) < 1) :
    ∑ F with logicalFailure cut h v F, w F ≤
      clusterTail L T (max (2 * Real.sqrt (p * (1 - p))) (2 * Real.sqrt (q * (1 - q)))) := by
  apply bound_of_fixed noise.nonneg hL cut h v (le_max_of_le_left (by positivity)) hr
  intro S
  apply (half_weight_odds_bound noise h v S hb (fun i _ => noise.rate_nonneg i)
    (fun i _ => by cases i <;> assumption)).trans
  calc
    _ ≤ ∏ _i ∈ S, max (2 * Real.sqrt (p * (1 - p))) (2 * Real.sqrt (q * (1 - q))) :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => by
        cases i <;> first | exact le_max_left _ _ | exact le_max_right _ _)
    _ = _ := by simp


end Toric.Spacetime
