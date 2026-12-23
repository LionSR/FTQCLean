/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceFrameWitness

/-!
# Cluster witnesses for the Z frame of a smooth split

For the decoder and the register, the split needs only the merged checks,
the inherited checks and the frame decoder. Rotation-stage certificates
are separate and remain available from SurfaceSplitWitness.
-/

open Finset Matrix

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
  exact clusterBound_mono (by positivity) ((card_splitSlot_le d hd).trans (by gcongr))
    (by norm_num) hΔ hd (by omega) hr

end SurfaceComputation
