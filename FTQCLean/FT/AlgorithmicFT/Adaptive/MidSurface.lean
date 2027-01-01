/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Adaptive.MidStages
import FTQCLean.FT.AlgorithmicFT.Fold.JointSurface
import FTQCLean.FT.AlgorithmicFT.Fold.JointLayers

/-!
# Adaptive surface-code circuits with mid-circuit transversal measurements

Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with feed-forward and SI Theorem 11, for surface
code blocks acted on by the three layer types of `FT/AlgorithmicFT/Fold/JointLayers.lean`
(transversal `CNOT`, fold `H`, fold `S`). Every block `b` is prepared at time `birth b` and measured
transversally at time `death b`; blocks not yet measured carry their state, and the layer at time
`n` may be chosen from the logical outcomes measured before `n` (`AFT.SurfaceMidProgram`). Each
block has two virtual blocks `(b, false)` and `(b, true)`, the two fold coordinates of its Pauli
frame (module docstring of `FT/AlgorithmicFT/Fold/Joint.lean`).

## Main results

* `AFT.JLayer.mem_blocks_of_lay_ne`: a layer acts only on its blocks.
* `AFT.SurfaceMidProgram.tvDist_le`: **SI Theorem 10 with feed-forward for adaptive surface-code
  circuits with mid-circuit measurements**: for local stochastic noise of rate `p ≤ 3.8 · 10⁻⁸`,
  the law of the `N` outcomes committed by the staged decoder is within
  `N · |faults| / (72 e) · (p / p₀(3, 6))^{(m + 1)/2}` of the ideal law in total variation, with no
  hypothesis on the branch runs.

**Scope restriction (frame model, noise model):** the outcome law of each branch is the affine
record model of `FT/AlgorithmicFT/Adaptive/MidCircuit.lean` (one sector of Pauli errors in the fold
coordinates, propagated by the layers), not yet identified with the Born law of the concatenated
stabilizer circuit. See `docs/paper-gaps/zhou24_aft_frame_model.tex` and
`docs/paper-gaps/zhou24_aft_adaptivity.tex`.
-/

open Finset Matrix
open ComposableFT (tvDist)

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

namespace JLayer

variable {B : ℕ}

/-- The blocks a layer acts on. (2406.17653, transversal and surface-code realizations) -/
def blocks : JLayer B → Finset (Fin B)
  | cnot c t _ => {c, t}
  | foldH b => {b}
  | foldS b => {b}

/-- **A layer acts only on its blocks**: an entry of its block matrix that differs from the
identity has both virtual blocks in blocks of the layer. (2406.17653, transversal and
surface-code realizations) -/
theorem mem_blocks_of_lay_ne (L : JLayer B) {v w : Fin B × Bool}
    (h : L.lay v w ≠ (1 : Matrix (Fin B × Bool) (Fin B × Bool) F2) v w) :
    v.1 ∈ L.blocks ∧ w.1 ∈ L.blocks := by
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  cases L with
  | cnot c t hct =>
    simp only [lay, act, Matrix.of_apply, Matrix.one_apply, blocks, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] at h ⊢
    split_ifs at h <;> simp_all
  | foldH b =>
    simp only [lay, act, Matrix.of_apply, Matrix.one_apply, blocks, Finset.mem_singleton,
      Prod.mk.injEq] at h ⊢
    split_ifs at h <;> simp_all
  | foldS b =>
    simp only [lay, act, Matrix.of_apply, Matrix.one_apply, blocks, Finset.mem_singleton,
      Prod.mk.injEq] at h ⊢
    split_ifs at h <;> simp_all

end JLayer

/-- **An adaptive surface-code program with mid-circuit measurements** (Zhou et al.,
arXiv:2406.17653v2, SI Theorem 10 with feed-forward and SI Theorem 11): `B` blocks of the
surface code of distance `m + 1`; block `b` is prepared at time `birth b` (in `|+̄⟩` if
`plusBlk b`, else in `|0̄⟩`) and measured transversally at time `death b ≤ T` (in the `X` basis
if `xMeasBlk b`, else in the `Z` basis). The `N` logical outcomes are fold coordinates
`sel i` of measured blocks, listed in the order of their measurement times. For every outcome
sequence `h`, the layer at time `n` is `layer h n`; it acts on blocks alive at `n` and is
determined by the outcomes measured before `n`. -/
structure SurfaceMidProgram (m B N : ℕ) where
  /-- The number of layers. -/
  T : ℕ
  /-- The preparation time of a block. -/
  birth : Fin B → ℕ
  /-- The transversal measurement time of a block. -/
  death : Fin B → ℕ
  birth_le_death : ∀ b, birth b ≤ death b
  death_le : ∀ b, death b ≤ T
  /-- The blocks prepared in `|+̄⟩`. -/
  plusBlk : Fin B → Bool
  /-- The blocks measured in the `X` basis. -/
  xMeasBlk : Fin B → Bool
  /-- The logical outcomes, in the order of their measurement times. -/
  sel : Fin N → Fin B × Bool
  death_mono : Monotone fun i => death (sel i).1
  /-- The layers of the circuit of branch `h`. -/
  layer : (Fin N → F2) → Fin T → JLayer B
  /-- A layer acts on live blocks only. -/
  live : ∀ h n, ∀ b ∈ (layer h n).blocks, birth b ≤ n ∧ (n : ℕ) < death b
  /-- The layer at time `n` is determined by the outcomes measured before `n`. -/
  causal : ∀ h h' (n : Fin T), (∀ i, death (sel i).1 < n → h i = h' i) → layer h n = layer h' n

namespace SurfaceMidProgram

variable {m B N : ℕ} (P : SurfaceMidProgram m B N)

/-- The schedule of the virtual blocks: the surface-code checks of `Z` type and the
representative `Z̄` in both fold coordinates; frame blocks are the coordinates prepared in an
eigenstate of the other basis, measured coordinates those of the measurement basis.
(2406.17653 SI §B and the fold coordinates of `FT/AlgorithmicFT/Fold/Joint.lean`) -/
def schedule : MidSchedule (Fin B × Bool) (SurfaceQubit m) (Fin (surfaceNumZ m)) Unit where
  T := P.T
  check := surfaceCodeHZ m
  logical _ := surfaceCodeZLog m
  frameBlk v := if v.2 then !P.plusBlk v.1 else P.plusBlk v.1
  measBlk v := if v.2 then P.xMeasBlk v.1 else !P.xMeasBlk v.1
  birth v := P.birth v.1
  death v := P.death v.1
  birth_le_death v := P.birth_le_death v.1
  death_le v := P.death_le v.1

/-- The adaptive program on the virtual blocks. (2406.17653 SI Theorem 10 with feed-forward) -/
def program : P.schedule.MidProgram N where
  sel i := (P.sel i, ())
  death_mono := P.death_mono
  lay h n := (P.layer h n).lay
  live h n v w hvw := by
    obtain ⟨h1, h2⟩ := (P.layer h n).mem_blocks_of_lay_ne hvw
    exact ⟨P.live h n _ h1, P.live h n _ h2⟩
  causal h h' n H := by
    rw [P.causal h h' n H]

/-- **SI Theorem 10 with feed-forward for adaptive surface-code circuits with mid-circuit
measurements** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with SI Definition *decoding
strategy* and SI Theorem 11, with `t = 1`, `d = m + 1`, checks of row weight `4` and column weight
`2` and layers of row and column weight `2`): for local stochastic noise of rate
`p ≤ 3.8 · 10⁻⁸`, the law of the outcomes committed by the staged decoder of the adaptive circuit
is within `N · |faults| / (72 e) · (p / p₀)^{(m + 1)/2}`, `p₀ = zhouThreshold 3 6`, of the ideal
law in total variation. Stage `k` contributes `ε_k = |faults| / (72 e) · (p / p₀)^{(m + 1)/2}`. -/
theorem tvDist_le {w : Finset P.schedule.Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p ≤ 38 / 10 ^ 9) :
    tvDist (P.program.stagedBranches.branchRuns.noisyLaw w)
        P.program.stagedBranches.branchRuns.idealLaw ≤
      N * ((Fintype.card P.schedule.Mech : ℝ) / (72 * Real.exp 1) *
        (p / zhouThreshold 3 6) ^ (((m + 1 : ℕ) : ℝ) / 2)) := by
  have hp' : p < (121 / 144 : ℝ) * zhouThreshold 3 6 := hp.trans_lt lt_zhouThreshold_three_six
  have h := P.program.tvDist_le (d := m + 1) (r := 4) (c := 2) (a := 2) (c' := 3) (r' := 6)
    (Nat.succ_pos m)
    (fun x hx _ hl => surfaceCode_xDistance_of_zLog_dotProduct_ne_zero m hx hl)
    (linearIndependent_unit (surfaceCodeZLog_ne_zero m)) (by norm_num)
    (rowWeightLe_surfaceCodeHZ m) (colWeightLe_surfaceCodeHZ m)
    (fun h n => (P.layer h n).lay_rowWeightLe) (fun h n => (P.layer h n).lay_colWeightLe)
    (by norm_num) (by norm_num) (by norm_num) hw hp0 hp'
  have hc : (4 * Real.exp 1 * ((3 : ℕ) : ℝ) * ((6 : ℕ) : ℝ)) = 72 * Real.exp 1 := by
    norm_num; ring
  rw [hc] at h
  exact h

end SurfaceMidProgram

end AFT
