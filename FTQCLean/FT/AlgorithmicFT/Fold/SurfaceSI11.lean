/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Adaptive.SurfaceCircuits

/-!
# SI Theorem 11 with the printed constants for surface-code circuits of fold layers

Zhou et al., arXiv:2406.17653v2, SI Theorem 11: for the surface code, with partition size
`t = 2`, check weights `c = r = 4` and `p < (121/144) p₀`, `p₀ = (1536 e)^{-2}`, the logical error
is at most `C (p/p₀)^{d/4}` with `C` the number of fault locations over `64 e`.

The bound `AFT.FoldCode.surface_tvDist_born_le` is stated with the virtual coordinates of the joint
frame (`t = 1`, the degree `18` of its decoding problem, `p₀ = (1728 e)^{-2}`). Here the printed
constants are obtained from the same decoding problem: the distance property holds with `t = 2`
(`AFT.JointCircuit.dist_spread_two`), the degree `18` is at most `48 · 4 · 4 = 768`, and
`⌈d/2⌉/2 ≥ d/4`, so SI Theorem 10 with `(c, r, t) = (4, 4, 2)` gives the printed form on the whole
printed range of `p`.

## Main results

* `AFT.FoldCode.surface_tvDist_born_le_si11`: for every list of transversal `CNOT`, fold `H` and
  fold `S` layers on `surfaceCode m` (`d = m + 1`), and `0 ≤ p < (121/144) (1536 e)^{-2}`, the
  decoded output law is within `|faults| / (64 e) · (p/p₀)^{d/4}`, `p₀ = (1536 e)^{-2}`, of the
  ideal one.
* `AFT.SurfaceProgram.tvDist_le_si11`: the same constants for surface-code programs with
  feed-forward.

**Scope restriction (noise model, segments measured completely):** as for
`AFT.FoldCode.surface_tvDist_born_le` and `AFT.SurfaceProgram.tvDist_le`; the number of fault
locations is that of the joint-frame noise model (`AFT.FoldCode.mechCount`), not the printed
`M_sub B T (4n − k)`. See `docs/paper-gaps/zhou24_aft_frame_model.tex`.
-/

open Matrix Finset
open ComposableFT (tvDist)

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

/-- The printed threshold of SI Theorem 11, `p₀ = (1536 e)^{-2}`, is positive. -/
theorem si11Threshold_pos : 0 < ((1536 * Real.exp 1) ^ 2)⁻¹ := by positivity

/-- **The rpow comparison behind the printed exponent**: for `0 ≤ x ≤ 1`,
`x ^ (⌈(m+1)/2⌉/2) ≤ x ^ ((m+1)/4)`. (2406.17653 SI Thm 11, exponent `d/4`) -/
theorem rpow_ceil_half_le (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ (((((m + 1) + 2 - 1) / 2 : ℕ) : ℝ) / 2) ≤ x ^ (((m + 1 : ℕ) : ℝ) / 4) := by
  refine Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 (by positivity) ?_
  have h : ((m + 1 : ℕ) : ℝ) ≤ 2 * (((m + 1 + 2 - 1) / 2 : ℕ) : ℝ) := by
    have : m + 1 ≤ 2 * ((m + 1 + 2 - 1) / 2) := by omega
    exact_mod_cast this
  linarith

namespace FoldCode

variable {B : ℕ}

/-- **Zhou et al., arXiv:2406.17653v2, SI Theorem 11 with the printed constants, for
surface-code circuits of transversal `CNOT`, fold `H` and fold `S` layers** (Born-rule form,
`d = m + 1`, `t = 2`, `c = r = 4`): for any list of layers on `B` blocks of `surfaceCode m`, any
initialization and final measurement bases, any Born-rule outcome law `L`, a minimum-weight
decoder and local stochastic noise of rate `0 ≤ p < (121/144) p₀`, `p₀ = (1536 e)^{-2}`, the
decoded output law is within `|faults| / (64 e) · (p/p₀)^{d/4}` of the ideal Born-rule output
law. No layer hypothesis remains.

**Scope restriction (noise model):** single-qubit faults between layers, pivot readout errors and
ideal syndrome extraction, as in `FT/AlgorithmicFT/Fold/Joint.lean`; `|faults|` is the number of
mechanisms of that model. Documented in `docs/paper-gaps/zhou24_aft_frame_model.tex`. -/
theorem surface_tvDist_born_le_si11 (m : ℕ) (ls : List (JLayer B)) (pb xb : Fin B → Bool)
    (L : FOp.StabLaw (LOp.circ ((surfaceFoldCode m).circuit ls pb xb).ops)
      (LOp.zeroStab (Fin B × SurfaceQubit m)))
    {dec : Decoder (L.recordModel ((surfaceFoldCode m).circuit ls pb xb).detP
      (surface_detOK m ls pb xb) ((surfaceFoldCode m).circuit ls pb xb).outP).problem}
    (hdec : dec.IsMinWeight) {w : Finset ((surfaceFoldCode m).circuit ls pb xb).Mech → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < (121 / 144 : ℝ) * ((1536 * Real.exp 1) ^ 2)⁻¹) :
    tvDist (L.bornDecodedDist (L.recordModel ((surfaceFoldCode m).circuit ls pb xb).detP
        (surface_detOK m ls pb xb) ((surfaceFoldCode m).circuit ls pb xb).outP) w dec.decode)
      (FOp.bornIdealDist (LOp.circ ((surfaceFoldCode m).circuit ls pb xb).ops)
        (LOp.zeroStab (Fin B × SurfaceQubit m)) ((surfaceFoldCode m).circuit ls pb xb).outP) ≤
      (Fintype.card ((surfaceFoldCode m).circuit ls pb xb).Mech : ℝ) / (64 * Real.exp 1) *
        (p / ((1536 * Real.exp 1) ^ 2)⁻¹) ^ (((m + 1 : ℕ) : ℝ) / 4) := by
  have hdet := surface_detOK m ls pb xb
  have hspread := JointCircuit.dist_spread_two L hdet (d := m + 1)
    (fun x hx _ hl => surfaceCode_xDistance_of_zLog_dotProduct_ne_zero m hx hl)
    (linearIndependent_unit (surfaceCodeZLog_ne_zero m))
  have hdeg : ∀ μ, ((L.recordModel ((surfaceFoldCode m).circuit ls pb xb).detP hdet
      ((surfaceFoldCode m).circuit ls pb xb).outP).problem.adjGraph.neighborFinset μ).card ≤
      48 * 4 * 4 := fun μ =>
    (JointCircuit.degree_le L hdet (r := 4) (c := 2) (a := 2) (by norm_num)
      (rowWeightLe_surfaceCodeHZ m) (colWeightLe_surfaceCodeHZ m) circuit_rowWeightLe
      circuit_colWeightLe μ).trans (by norm_num)
  have h := L.tvDist_born_le_zhou ((surfaceFoldCode m).circuit ls pb xb).detP hdet
    ((surfaceFoldCode m).circuit ls pb xb).outP (t := 2) (c := 4) (r := 4) (by norm_num)
    (by norm_num) (Nat.succ_pos m) (by norm_num) hspread hdeg hdec hw hp0
    (by rwa [zhouThreshold_four_four])
  rw [zhouThreshold_four_four] at h
  refine h.trans ?_
  have hc : (4 : ℝ) * Real.exp 1 * ((4 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) = 64 * Real.exp 1 := by
    push_cast; ring
  rw [hc]
  have hx0 : 0 ≤ p / ((1536 * Real.exp 1) ^ 2)⁻¹ := div_nonneg hp0 si11Threshold_pos.le
  have hx1 : p / ((1536 * Real.exp 1) ^ 2)⁻¹ ≤ 1 := by
    rw [div_le_one si11Threshold_pos]
    nlinarith [si11Threshold_pos]
  have hM : 0 ≤ (Fintype.card ((surfaceFoldCode m).circuit ls pb xb).Mech : ℝ) /
      (64 * Real.exp 1) := by positivity
  exact mul_le_mul_of_nonneg_left (rpow_ceil_half_le m hx0 hx1) hM

end FoldCode

namespace SurfaceProgram

variable {m B : ℕ} {P : SurfaceProgram m B}

/-- The per-segment bound of SI Theorem 11 with the printed constants, for a segment of at most
`T` layers: `mechCount / (64 e) · (p/p₀)^{d/4}`, `p₀ = (1536 e)^{-2}`. -/
noncomputable def segBound11 (m B T : ℕ) (p : ℝ) : ℝ :=
  (FoldCode.mechCount B (Fintype.card (SurfaceQubit m)) (surfaceNumZ m) T : ℝ) /
      (64 * Real.exp 1) * (p / ((1536 * Real.exp 1) ^ 2)⁻¹) ^ (((m + 1 : ℕ) : ℝ) / 4)

/-- The branch-wise bound with the printed constants of SI Theorem 11, uniformly over the
branches. (2406.17653 SI Thm 11) -/
theorem tvDist_seg_le_si11 (D : P.Decoding) {k : ℕ} {h : Fin k → SegOut B}
    (hdec : (D.dec k h).IsMinWeight) {p : ℝ} (hw : IsLocalStochastic (D.w k h) fun _ => p)
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * ((1536 * Real.exp 1) ^ 2)⁻¹) {T : ℕ}
    (hT : (P.layers k h).length ≤ T) :
    tvDist (noisyKernel D k h) (P.idealKernel k h) ≤ segBound11 m B T p := by
  have h1 := FoldCode.surface_tvDist_born_le_si11 m (P.layers k h) (P.plusBlk k h)
    (P.xMeasBlk k h) (D.law k h) hdec hw hp0 hp
  refine h1.trans ?_
  rw [FoldCode.card_mech_circuit]
  unfold segBound11
  have hX : 0 ≤ (p / ((1536 * Real.exp 1) ^ 2)⁻¹) ^ (((m + 1 : ℕ) : ℝ) / 4) :=
    Real.rpow_nonneg (div_nonneg hp0 si11Threshold_pos.le) _
  have hc : (FoldCode.mechCount B (Fintype.card (SurfaceQubit m)) (Fintype.card
      (Fin (surfaceNumZ m))) (P.layers k h).length : ℝ) ≤
      (FoldCode.mechCount B (Fintype.card (SurfaceQubit m)) (surfaceNumZ m) T : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast FoldCode.mechCount_mono _ _ _ hT
  gcongr

/-- **Zhou et al., arXiv:2406.17653v2, SI Theorems 10 and 11 with the printed constants, for
surface-code circuits with feed-forward** (`t = 2`, `p₀ = (1536 e)^{-2}`, exponent `d/4`): the
joint law of the decoded logical outputs of the first `N` segments is within
`∑_{k < N} segBound11 m B (T k) p` of the ideal joint law, for `0 ≤ p < (121/144) p₀`, with no
branch-wise hypothesis.

**Scope restriction (segments measured completely):** as for `AFT.SurfaceProgram.tvDist_le`;
see `docs/paper-gaps/zhou24_aft_adaptivity.tex`. -/
theorem tvDist_le_si11 (D : P.Decoding) (hdec : ∀ k h, (D.dec k h).IsMinWeight) {p : ℝ}
    (hw : ∀ k h, IsLocalStochastic (D.w k h) fun _ => p) (hp0 : 0 ≤ p)
    (hp : p < (121 / 144 : ℝ) * ((1536 * Real.exp 1) ^ 2)⁻¹)
    {T : ℕ → ℕ} (hT : ∀ k h, (P.layers k h).length ≤ T k) (N : ℕ) :
    tvDist (seqLaw (noisyKernel D) N) (seqLaw P.idealKernel N) ≤
      ∑ k ∈ range N, segBound11 m B (T k) p := by
  have h0 : ∀ k (h : Fin k → SegOut B) o, 0 ≤ noisyKernel D k h o :=
    fun k h o => noisyKernel_nonneg D (hw k h).nonneg o
  have h1 : ∀ k (h : Fin k → SegOut B), ∑ o, noisyKernel D k h o = 1 :=
    fun k h => sum_noisyKernel D (hw k h).sum_eq_one
  have h2 : ∀ k (h : Fin k → SegOut B), tvDist (noisyKernel D k h) (P.idealKernel k h) ≤
      segBound11 m B (T k) p :=
    fun k h => tvDist_seg_le_si11 D (hdec k h) (hw k h) hp0 hp (hT k h)
  exact tvDist_seqLaw_le h0 h1 P.idealKernel_nonneg P.sum_idealKernel h2 N

end SurfaceProgram

end AFT
