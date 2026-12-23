/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSplitCore
import FTQCLean.FT.PatchRotationStages

/-!
# Cluster witnesses for lattice-surgery splits and for the stages of the patch rotation

This file gives bounded-degree spacetime decoding problems with distance, and hence cluster
witnesses (`SurfaceComputation.witnessed_decoder`), for two families of lattice-surgery gadgets
that the audit lists as unwitnessed: the `Z` frame of a smooth split, and the rounds of the
stages of the patch rotation of Fig. 17.24.

## Main results

* `CSSCode.zLogicalMatrix`, `CSSCode.protects_x`, `CSSCode.protects_z`: for a CSS code given by
  check matrices, the `Z` checks protect the `X`-type logical class to the `X`-distance and the
  `X` checks the `Z`-type class to the `Z`-distance (`FrameDem.Protects`).
* **Split.** `SurfaceComputation.splitProblem m T`: the frame problem of the merged `X` checks
  of a smooth `Z̄ Z̄` merge (`T + 1` noisy rounds, then the `X` readout of the bridges and a
  perfect readout of the `X` checks of the two outgoing patches), observable `X̄_L X̄_R`.
  `splitProblem_distGE` (distance `m + 1`, from `surfaceMerge_zDistance`),
  `splitProblem_degree_le` (`≤ 10`), `witnessed_split`, `witnessed_split_uniform`
  (`m = T = d - 1`, `uniformBound c Δ p d`, `Δ ≥ 10`, `c ≥ 12`).
  The meaning of the problem (`split_residual`): relative to the recorded frame of Fig. 17.22
  (`Split.frameMask`), the `Z` residual of the faults and the decoder's correction on the two
  outgoing patches has zero syndrome on all their `X` checks, and it commutes with the
  surviving `X̄_L X̄_R` exactly when the decoder does not fail. The key identities are
  `mergePatchHX_frameMask` (the frame of the bridge outcomes `t` has the patch syndrome of `t`)
  and `frameMask_dot_xlog` (the frame commutes with `X̄_L X̄_R`).
* **Rotation.** `PatchRotation.RegionCode.hm_rowWeightLe`, `hm_colWeightLe`: the region checks
  have weight `≤ 4`. `xStageProblem`, `zStageProblem`: the frame problems of a stage region
  for both error types. `stage_distGE`: a region encoding one qubit with distance `d` gives
  frame distance `d` for every `T`; `stage_degree_le` (`≤ 20`); `stages_distGE`: all nine stage
  codes of the rotation (`stages L`) have frame distance `L` for every `L ≥ 2`;
  `witnessed_xStage`, `witnessed_zStage`.

## Restrictions

These are statements about decoding problems with explicit meaning (`split_residual`,
`FrameDem.obs_residual`), not Hilbert-space `Step`s: the `Seam` Hilbert-space model has only `X`
errors, so the `Z` frame of the split is not part of its Kraus operators. The rotation witnesses
cover the noisy rounds **within** each of the nine stage codes; the transitions between stages
(merging in an ancilla region whose new checks have random first outcomes, and the splits) are
not witnessed here: they need detectors that skip the first round of the new checks (a gauge
treatment), as in `LatticeSurgery.ReadoutDem`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.3, §17.3.3 (Figs. 17.20–17.22, lattice merging and splitting), §17.3.4 (Fig. 17.24,
patch rotation).
-/

open Finset Matrix

/-! ### The stages of the patch rotation -/

namespace PatchRotation.RegionCode

open SurfaceComputation

variable {Wb Hb : ℕ}

/-- The four lattice neighbours of a site. -/
def nbrFinset (p : Site) : Finset Site :=
  {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)}

theorem card_nbrFinset_le (p : Site) : #(nbrFinset p) ≤ 4 := by
  unfold nbrFinset
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))

theorem mem_nbrFinset_of_adj {p q : Site} (h : adj q p = true) : q ∈ nbrFinset p := by
  obtain ⟨q1, q2⟩ := q
  obtain ⟨p1, p2⟩ := p
  rw [adj_iff] at h
  simp only [nbrFinset, mem_insert, mem_singleton, Prod.mk.injEq]
  omega

theorem adj_comm (p q : Site) : adj p q = adj q p := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  rw [Bool.eq_iff_iff, adj_iff, adj_iff]
  omega

/-- A site has at most four neighbours in any set of sites. -/
theorem card_adj_le (S : Finset Site) (p : Site) :
    #(univ.filter fun q : S => adj q.val p = true) ≤ 4 := by
  calc #(univ.filter fun q : S => adj q.val p = true)
      = #((univ.filter fun q : S => adj q.val p = true).map (Function.Embedding.subtype _)) :=
        (card_map _).symm
    _ ≤ #(nbrFinset p) := by
        apply card_le_card
        intro q hq
        obtain ⟨q', hq', rfl⟩ := mem_map.mp hq
        exact mem_nbrFinset_of_adj (mem_filter.mp hq').2
    _ ≤ 4 := card_nbrFinset_le p

theorem ind_ne_zero_iff (b : Bool) : ind b ≠ 0 ↔ b = true := by
  cases b <;> decide

/-- Every check of a region acts on at most four qubits. -/
theorem hm_rowWeightLe (R : Region) (t : Bool) : (hm Wb Hb R t).RowWeightLe 4 := by
  intro c
  unfold hammingNorm
  simpa [hm, Matrix.row, ind_ne_zero_iff] using card_adj_le (qs Wb Hb R) c.val

/-- Every qubit of a region lies in at most four checks of a type. -/
theorem hm_colWeightLe (R : Region) (t : Bool) : (hm Wb Hb R t).ColWeightLe 4 := by
  intro q
  unfold hammingNorm
  simpa [hm, Matrix.col, ind_ne_zero_iff, adj_comm q.val] using card_adj_le (cs Wb Hb R t) q.val

/-- **The `X` frame of a stage**: the `Z` checks of the region measured in `T + 1` noisy rounds
and then perfectly, with the `X`-type logical class of the region code as observable. -/
noncomputable abbrev xStageProblem (R : Region) (hc : hm Wb Hb R true * (hm Wb Hb R false)ᵀ = 0)
    (T : ℕ) :=
  FrameDem.problem (hm Wb Hb R false) (CSSCode.ofCheck _ _ hc).xLogicalMatrix T

/-- **The `Z` frame of a stage**: the `X` checks of the region, with the `Z`-type logical
class as observable. -/
noncomputable abbrev zStageProblem (R : Region) (hc : hm Wb Hb R true * (hm Wb Hb R false)ᵀ = 0)
    (T : ℕ) :=
  FrameDem.problem (hm Wb Hb R true) (CSSCode.ofCheck _ _ hc).zLogicalMatrix T

/-- **A stage encoding one qubit at distance `d` has frame distance `d`** for both error types,
whatever the number of rounds. -/
theorem stage_distGE {R : Region} {d : ℕ} (hE : EncodesOneIn Wb Hb R d)
    (hc : hm Wb Hb R true * (hm Wb Hb R false)ᵀ = 0) (T : ℕ) :
    (xStageProblem R hc T).DistGE d ∧ (zStageProblem R hc T).DistGE d := by
  obtain ⟨_, -, hx, hz⟩ := hE
  exact ⟨FrameDem.distGE (CSSCode.protects_x hc hx), FrameDem.distGE (CSSCode.protects_z hc hz)⟩

/-- **The frame problems of a stage have degree at most `20`.** -/
theorem stage_degree_le (R : Region) (hc : hm Wb Hb R true * (hm Wb Hb R false)ᵀ = 0) (T : ℕ) :
    (∀ f, ((xStageProblem R hc T).adjGraph.neighborFinset f).card ≤ 20) ∧
      ∀ f, ((zStageProblem R hc T).adjGraph.neighborFinset f).card ≤ 20 := by
  refine ⟨fun f => ?_, fun f => ?_⟩
  · convert (FrameDem.degree_le (Lo := (CSSCode.ofCheck _ _ hc).xLogicalMatrix) (T := T)
      (hm_rowWeightLe (Wb := Wb) (Hb := Hb) R false) (hm_colWeightLe R false) f).trans
      (by norm_num : (4 + 1) * max 4 2 ≤ 20)
  · convert (FrameDem.degree_le (Lo := (CSSCode.ofCheck _ _ hc).zLogicalMatrix) (T := T)
      (hm_rowWeightLe (Wb := Wb) (Hb := Hb) R true) (hm_colWeightLe R true) f).trans
      (by norm_num : (4 + 1) * max 4 2 ≤ 20)

/-- The nine code regions of the rotation of Fig. 17.24: the data patch, the four merged
patches, the data part after the first three splits and the rotated patch. -/
def stages (L : ℕ) : List Region :=
  [patchD L, merged1 L, merged2 L, merged3 L, merged4 L, data1 L, data2 L, data3 L, data4 L]

/-- **Every stage of the patch rotation has frame distance `L`**, for both error types and every
number of rounds, for every `L ≥ 2`. -/
theorem stages_distGE {L : ℕ} (hL : 2 ≤ L) (T : ℕ) :
    ∀ R ∈ stages L, ∀ hc : hm (W L) (H L) R true * (hm (W L) (H L) R false)ᵀ = 0,
      (xStageProblem R hc T).DistGE L ∧ (zStageProblem R hc T).DistGE L := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := encodesOne_stages_allL hL
  intro R hR hc
  simp only [stages, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stage_distGE h0 hc T
  · exact stage_distGE h1 hc T
  · exact stage_distGE h2 hc T
  · exact stage_distGE h3 hc T
  · exact stage_distGE h4 hc T
  · exact stage_distGE h5 hc T
  · exact stage_distGE h6 hc T
  · exact stage_distGE h7 hc T
  · exact stage_distGE h8 hc T

variable {Ω Loc : Type*} {path : Ω → Finset Loc}

/-- **The rounds of a rotation stage have cluster witnesses.** For a region encoding one qubit
at distance `d ≥ 1` (e.g. any of the nine `stages` at `d = L`), `T + 1` noisy rounds of its
`Z` checks followed by a perfect readout, decoded by a cluster-halving decoder, leave a wrong
`X` frame with weight `clusterBound V 20 d p`; the same holds for the `Z` frame. -/
theorem witnessed_xStage {R : Region} {d : ℕ} (hE : EncodesOneIn Wb Hb R d) (hd : 1 ≤ d)
    (hc : hm Wb Hb R true * (hm Wb Hb R false)ᵀ = 0) (T : ℕ)
    {dec : Decoder (xStageProblem R hc T)} (hdec : dec.IsClusterHalving)
    (emb : FrameDem.Fault (qs Wb Hb R) (cs Wb Hb R false) T ↪ Loc) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 20 * Real.sqrt p < 1)
    (loc : Ω → Finset (FrameDem.Fault (qs Wb Hb R) (cs Wb Hb R false) T))
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb)
      (fun ω => (xStageProblem R hc T).L *ᵥ (F2.indicator (loc ω) +
        dec.decode ((xStageProblem R hc T).H *ᵥ F2.indicator (loc ω))) ≠ 0)
      (clusterBound (Fintype.card (FrameDem.Fault (qs Wb Hb R) (cs Wb Hb R false) T)) 20 d p) :=
  witnessed_decoder _ hdec (stage_degree_le R hc T).1 (by norm_num) (stage_distGE hE hc T).1 hd
    emb hp (by exact_mod_cast hr) loc hloc

theorem witnessed_zStage {R : Region} {d : ℕ} (hE : EncodesOneIn Wb Hb R d) (hd : 1 ≤ d)
    (hc : hm Wb Hb R true * (hm Wb Hb R false)ᵀ = 0) (T : ℕ)
    {dec : Decoder (zStageProblem R hc T)} (hdec : dec.IsClusterHalving)
    (emb : FrameDem.Fault (qs Wb Hb R) (cs Wb Hb R true) T ↪ Loc) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 20 * Real.sqrt p < 1)
    (loc : Ω → Finset (FrameDem.Fault (qs Wb Hb R) (cs Wb Hb R true) T))
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb)
      (fun ω => (zStageProblem R hc T).L *ᵥ (F2.indicator (loc ω) +
        dec.decode ((zStageProblem R hc T).H *ᵥ F2.indicator (loc ω))) ≠ 0)
      (clusterBound (Fintype.card (FrameDem.Fault (qs Wb Hb R) (cs Wb Hb R true) T)) 20 d p) :=
  witnessed_decoder _ hdec (stage_degree_le R hc T).2 (by norm_num) (stage_distGE hE hc T).2 hd
    emb hp (by exact_mod_cast hr) loc hloc

end PatchRotation.RegionCode
