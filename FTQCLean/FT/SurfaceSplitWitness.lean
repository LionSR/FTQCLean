/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceFrameWitness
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
open ComposableFT (clusterBound)

/-! ### `Z`-type logical observables of a CSS code -/

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- A generator matrix of `C_Z.dual`: its kernel is `C_Z`, so it reads the `Z`-type logical
class (together with the `X`-syndrome) of a `Z`-type error. -/
noncomputable def zLogicalMatrix (C : CSSCode ι) :
    Matrix (Fin (Module.finrank F2 C.C_Z.dual)) ι F2 :=
  (LinearCode.exists_generator C.C_Z.dual).choose

/-- A vector is annihilated by `C.zLogicalMatrix` if and only if it is a `Z`-stabilizer. -/
theorem zLogicalMatrix_mulVec_eq_zero_iff (C : CSSCode ι) (z : ι → F2) :
    C.zLogicalMatrix *ᵥ z = 0 ↔ z ∈ C.C_Z := by
  have hgen : LinearCode.ofGenerator C.zLogicalMatrix = C.C_Z.dual :=
    (LinearCode.exists_generator C.C_Z.dual).choose_spec.2
  have hchk : LinearCode.ofCheck C.zLogicalMatrix = C.C_Z := by
    rw [← LinearCode.dual_ofGenerator, hgen, LinearCode.dual_dual]
  rw [← LinearCode.mem_ofCheck, hchk]

variable {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ] {HX : Matrix ρX ι F2} {HZ : Matrix ρZ ι F2}

/-- **The `Z` checks protect the `X`-type logical class to the `X`-distance.** -/
theorem protects_x (hc : HX * HZᵀ = 0) {d : ℕ} (hd : (ofCheck HX HZ hc).XDistGE d) :
    FrameDem.Protects HZ (ofCheck HX HZ hc).xLogicalMatrix d := by
  intro v hv hw
  rw [xLogicalMatrix_mulVec_eq_zero_iff]
  refine hd v ?_ hw
  rw [ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  exact hv

/-- **The `X` checks protect the `Z`-type logical class to the `Z`-distance.** -/
theorem protects_z (hc : HX * HZᵀ = 0) {d : ℕ} (hd : (ofCheck HX HZ hc).ZDistGE d) :
    FrameDem.Protects HX (ofCheck HX HZ hc).zLogicalMatrix d := by
  intro v hv hw
  rw [zLogicalMatrix_mulVec_eq_zero_iff]
  refine hd v ?_ hw
  rw [ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  exact hv

end CSSCode

/-! ### The `Z` frame of a lattice-surgery split -/

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise

variable {m T : ℕ}

/-- The logical operator `X̄_L X̄_R` of the two patches (zero on the bridges), the surviving
logical operator of the `Z̄ Z̄` merge (`surfaceMerge_logicalX_eq_XX`), as a one-row matrix. -/
def xMergedMat (m : ℕ) : Matrix Unit (SurfaceMergeQubit m) F2 :=
  fun _ => Sum.elim (Sum.elim (surfaceXLog m) (surfaceXLog m)) 0

/-- The `X` checks of the merged patch protect `X̄_L X̄_R` to distance `m + 1`: a `Z` error
invisible to every merged `X` check that anticommutes with `X̄_L X̄_R` is a nontrivial `Z`
logical of the merged code, of weight at least its `Z`-distance `m + 1`
(`surfaceMerge_zDistance`). -/
theorem merge_protects_z (m : ℕ) :
    FrameDem.Protects (surfaceMergeHX m) (xMergedMat m) (m + 1) := by
  intro v hv hw
  have hd : (surfaceMergeCode m).ZDistGE (m + 1) :=
    CSSCode.le_zDistance_iff.mp (by rw [surfaceMerge_zDistance])
  have hvX : v ∈ (surfaceMergeCode m).C_X.dual := by
    rw [surfaceMergeCode, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck]
    exact hv
  have hvZ := hd v hvX hw
  have hx := (surfaceMerge_logicalX_eq_XX m).1
  funext u
  have := LinearCode.mem_dual.1 hx v hvZ
  simpa [xMergedMat, Matrix.mulVec, dotProduct_comm] using this

/-- The fault locations of a smooth merge and split for `Z` errors: a `Z` error on a merged site
(patch or bridge) before noisy round `j ≤ T` of the merged `X` checks; at `j = T + 1`, a `Z`
error on an outgoing patch qubit after the split (`.inl q`) or a flip of the `X` readout of
bridge `b` (`.inr b`, equivalent to a `Z` error on the bridge just before it is read); a flip of
a merged `X` report. -/
abbrev SplitSlot (m T : ℕ) := FrameDem.Fault (SurfaceMergeQubit m) (SurfaceMergeXCheck m) T

/-- **The decoding problem of the `Z` frame of a smooth merge and split.** The merged `X` checks
are measured in `T + 1` noisy rounds (their first values are fixed: the patches are encoded and
the bridges are prepared in `|+⟩`), then the bridges are read in `X` and the `X` checks of the two
outgoing patches are read perfectly. The perfect readout plus the bridge readouts is a perfect
readout of the merged `X` checks (`mergeHX_mulVec`), so this is the frame problem of the merged
`X` checks with observable `X̄_L X̄_R`. -/
noncomputable abbrev splitProblem (m T : ℕ) :=
  FrameDem.problem (surfaceMergeHX m) (xMergedMat m) T

/-- **Distance of the split frame**: `m + 1`. -/
theorem splitProblem_distGE (m T : ℕ) : (splitProblem m T).DistGE (m + 1) :=
  FrameDem.distGE (merge_protects_z m)

/-- **Degree of the split frame**: at most `10`. -/
theorem splitProblem_degree_le (m T : ℕ) (f : SplitSlot m T) :
    ((splitProblem m T).adjGraph.neighborFinset f).card ≤ 10 := by
  simpa using FrameDem.degree_le (Lo := xMergedMat m) (T := T) (surfaceMerge_rowWeightLe_X m)
    (surfaceMerge_colWeightLe_X m) f

/-- The `X` checks of the two outgoing patches (the merged checks restricted to the patches). -/
def mergePatchHX (m : ℕ) : Matrix (SurfaceMergeXCheck m) (Patches m) F2 :=
  (surfaceMergeHX m).submatrix id Sum.inl

/-- The coupling of the merged `X` checks to the bridges. -/
def mergeBridgeHX (m : ℕ) : Matrix (SurfaceMergeXCheck m) (Fin m) F2 :=
  (surfaceMergeHX m).submatrix id Sum.inr

/-- A merged `X` check is the patch check times the `X` of its bridges: the perfect readout of
the patches plus the bridge readouts is a readout of the merged checks. -/
theorem mergeHX_mulVec (v : SurfaceMergeQubit m → F2) :
    surfaceMergeHX m *ᵥ v = mergePatchHX m *ᵥ (v ∘ Sum.inl) + mergeBridgeHX m *ᵥ (v ∘ Sum.inr) := by
  funext c
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mergePatchHX, mergeBridgeHX]

/-- **The recorded frame fixes the patch checks** (Fig. 17.22): the `Z` frame of the bridge
readout `t` has, on the `X` checks of the two patches, the syndrome of the bridge outcomes. -/
theorem mergePatchHX_frameMask (t : Fin m → F2) :
    mergePatchHX m *ᵥ Split.frameMask t = mergeBridgeHX m *ᵥ t := by
  have hmem := Time.pairing_mem_C_Z t
  have hdual : Sum.elim (Split.frameMask t) t ∈ (surfaceMergeCode m).C_X.dual :=
    (surfaceMergeCode m).C_Z_le_C_X_dual hmem
  rw [surfaceMergeCode, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck, mergeHX_mulVec] at hdual
  have e1 : (Sum.elim (Split.frameMask t) t : SurfaceMergeQubit m → F2) ∘ Sum.inl =
      Split.frameMask t := rfl
  have e2 : (Sum.elim (Split.frameMask t) t : SurfaceMergeQubit m → F2) ∘ Sum.inr = t := rfl
  rw [e1, e2] at hdual
  funext c
  have := congrFun hdual c
  simp only [Pi.add_apply, Pi.zero_apply] at this
  exact CharTwo.add_eq_zero.mp this

/-- **The recorded frame commutes with `X̄_L X̄_R`**: it applies the same prefix on the two facing
columns, and the prefix is empty on the row of `X̄`. -/
theorem frameMask_dot_xlog (t : Fin m → F2) :
    Split.frameMask t ⬝ᵥ Sum.elim (surfaceXLog m) (surfaceXLog m) = 0 := by
  rw [Split.frame_geometry]
  simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, surfaceXLog]

/-- The `Z` error left on the two outgoing patches, relative to the recorded frame, by the
merged `Z` error `g` (on the bridges: the errors of their readouts): the patch part of `g` and the
frame of the wrong bridge outcomes. -/
def splitResidual (g : SurfaceMergeQubit m → F2) : Patches m → F2 :=
  g ∘ Sum.inl + Split.frameMask (g ∘ Sum.inr)

/-- The syndrome of the residual on the `X` checks of the outgoing patches is the merged
syndrome of `g`. -/
theorem mergePatchHX_splitResidual (g : SurfaceMergeQubit m → F2) :
    mergePatchHX m *ᵥ splitResidual g = surfaceMergeHX m *ᵥ g := by
  rw [splitResidual, Matrix.mulVec_add, mergePatchHX_frameMask, mergeHX_mulVec]

/-- The residual anticommutes with `X̄_L X̄_R` exactly when the merged error does. -/
theorem splitResidual_dot_xlog (g : SurfaceMergeQubit m → F2) :
    splitResidual g ⬝ᵥ Sum.elim (surfaceXLog m) (surfaceXLog m) = (xMergedMat m *ᵥ g) () := by
  rw [splitResidual, add_dotProduct, frameMask_dot_xlog, add_zero]
  simp [xMergedMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]

/-- **Meaning of the split frame problem.** For a consistent decoder and any fault history `f`,
the `Z` error left on the two outgoing patches by the faults and the decoder's correction
(both relative to the recorded frame) commutes with every `X` check of both patches, and it
commutes with the surviving logical `X̄_L X̄_R` exactly when the decoder does not fail. -/
theorem split_residual {dec : Decoder (splitProblem m T)} (hdec : dec.IsConsistent)
    (f : SplitSlot m T → F2) :
    mergePatchHX m *ᵥ
        splitResidual (FrameDem.final (f + dec.decode ((splitProblem m T).H *ᵥ f))) = 0 ∧
      ((splitProblem m T).L *ᵥ (f + dec.decode ((splitProblem m T).H *ᵥ f)) = 0 ↔
        splitResidual (FrameDem.final (f + dec.decode ((splitProblem m T).H *ᵥ f))) ⬝ᵥ
          Sum.elim (surfaceXLog m) (surfaceXLog m) = 0) := by
  refine ⟨by rw [mergePatchHX_splitResidual]; exact FrameDem.syndrome_residual hdec f, ?_⟩
  rw [FrameDem.obs_residual, splitResidual_dot_xlog]
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    funext u
    exact h

variable {Ω Loc : Type*} {path : Ω → Finset Loc}

/-- **The split has a cluster witness.** With `T + 1` noisy rounds of the merged `X` checks, a
noisy `X` readout of the bridges, `Z` errors and report flips at the locations `emb`, and a
cluster-halving (e.g. minimum-weight) decoder, the `Z` frame left on the two outgoing patches
is wrong with weight `clusterBound |SplitSlot m T| 10 (m + 1) p`. -/
theorem witnessed_split (dec : Decoder (splitProblem m T)) (hdec : dec.IsClusterHalving)
    (emb : SplitSlot m T ↪ Loc) {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 10 * Real.sqrt p < 1)
    (loc : Ω → Finset (SplitSlot m T)) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb)
      (fun ω => (splitProblem m T).L *ᵥ (F2.indicator (loc ω) +
        dec.decode ((splitProblem m T).H *ᵥ F2.indicator (loc ω))) ≠ 0)
      (clusterBound (Fintype.card (SplitSlot m T)) 10 (m + 1) p) :=
  witnessed_decoder (splitProblem m T) hdec (splitProblem_degree_le m T) (by norm_num)
    (splitProblem_distGE m T) (by omega) emb hp (by exact_mod_cast hr) loc hloc

theorem card_splitSlot (m T : ℕ) :
    Fintype.card (SplitSlot m T) =
      (T + 2) * (2 * ((m + 1) ^ 2 + m ^ 2) + m) + (T + 1) * (2 * (m * (m + 1))) := by
  simp [SplitSlot, FrameDem.Fault, SurfaceMergeQubit, SurfaceMergeXCheck, SurfaceQubit,
    Fintype.card_sum, Fintype.card_prod]
  ring

theorem card_splitSlot_le (d : ℕ) (hd : 1 ≤ d) :
    (Fintype.card (SplitSlot (d - 1) (d - 1)) : ℝ) ≤ 12 * (d : ℝ) ^ 3 := by
  rw [card_splitSlot]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [add_tsub_cancel_right]
  push_cast
  nlinarith [sq_nonneg (k : ℝ), mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sq_nonneg (k : ℝ))]

/-- **The split at distance `d` has the uniform bound** (`m = T = d - 1`, `Δ ≥ 10`, `c ≥ 12`). -/
theorem witnessed_split_uniform {d : ℕ} (hd : 1 ≤ d) (dec : Decoder (splitProblem (d - 1) (d - 1)))
    (hdec : dec.IsClusterHalving) (emb : SplitSlot (d - 1) (d - 1) ↪ Loc) {Δ : ℕ} (hΔ : 10 ≤ Δ)
    {c : ℝ} (hc : 12 ≤ c) {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (loc : Ω → Finset (SplitSlot (d - 1) (d - 1))) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb)
      (fun ω => (splitProblem (d - 1) (d - 1)).L *ᵥ (F2.indicator (loc ω) +
        dec.decode ((splitProblem (d - 1) (d - 1)).H *ᵥ F2.indicator (loc ω))) ≠ 0)
      (uniformBound c Δ p d) := by
  have h := witnessed_split (path := path) dec hdec emb hp
    (by exact_mod_cast rate_le_of_le hΔ hr) loc hloc
  refine h.mono subset_rfl (fun _ h => h) ?_
  exact clusterBound_le_uniform (by positivity) ((card_splitSlot_le d hd).trans (by gcongr))
    (by norm_num) hΔ hd (by omega) hp hr

end SurfaceComputation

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

theorem ind_ne_zero_iff (b : Bool) : F2.ofBool b ≠ 0 ↔ b = true := by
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
