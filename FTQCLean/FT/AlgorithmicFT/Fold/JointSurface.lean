/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Fold.JointDet
import FTQCLean.FT.AlgorithmicFT.CNOT.BornTV
import FTQCLean.FT.AlgorithmicFT.Fold.LogicalAction

/-!
# Joint-frame transversal Clifford circuits on the surface code

Zhou et al., arXiv:2406.17653v2, SI Theorems 10 and 11 for transversal Clifford circuits with
fold-transversal gates, on the unrotated surface code `surfaceCode m` with its diagonal reflection
`surfaceFold m`.

The surface code is fold-symmetric: its `X` checks are its `Z` checks composed with the reflection
(`AFT.hgpHZ_eq_submatrix_fold`), so the `Z` check rows `h_j` satisfy the fold CSS condition
`∑_q h_j(q) h_{j'}(σ q) = 0` (`AFT.surfaceCodeHZ_isFoldCSS`), and `X̄ = Z̄ ∘ σ`
(`AFT.surfaceCodeZLog_comp_fold`).

## Main results

* `AFT.JointCircuit.tvDist_born_le_of_layers`: SI Theorem 10 in Born-rule form for a joint-frame
  circuit whose layers preserve the stabilizer group and act by involutions on the fold
  coordinates; the detectors are deterministic by `AFT.JointCircuit.detOK`.
* `AFT.JointCircuit.surface_tvDist_born_le`: on `surfaceCode m`, for `0 ≤ p ≤ 3.8 · 10⁻⁸`, the
  decoded output distribution is within `|faults| / (72 e) · (p/p₀)^{(m+1)/2}`,
  `p₀ = (1728 e)^{-2}`, of the ideal one.

**Scope restriction (noise model, layer hypotheses):** the noise model is that of
`FT/AlgorithmicFT/Fold/Joint.lean`; that each layer maps the products of checks to products of
checks with trivial phase and acts on the fold coordinates by an involution of row and column weight
at most `2` is a hypothesis here, discharged for concrete layers in
`FT/AlgorithmicFT/Fold/JointLayers.lean`. Documented in
`docs/paper-gaps/zhou24_aft_frame_model.tex`.
-/

open Matrix Pauli Finset
open ComposableFT (tvDist)

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

/-- **The surface code is fold-symmetric** (Zhou et al., arXiv:2406.17653v2, surface-code
realization): the `Z` check `j` and the `Z` check `j'` composed with the reflection overlap evenly,
because the latter is an `X` check (`AFT.hgpHZ_eq_submatrix_fold`). -/
theorem surfaceCodeHZ_isFoldCSS (m : ℕ) (j j' : Fin (surfaceNumZ m)) :
    ∑ q, surfaceCodeHZ m j q * surfaceCodeHZ m j' (surfaceFold m q) = 0 := by
  have h := congrFun (congrFun (hgpHX_mul_hgpHZ_transpose (openRepCheck m) (openRepCheck m))
    (finProdFinEquiv.symm j').swap) (finProdFinEquiv.symm j)
  have hf : ∀ q, surfaceCodeHZ m j' (surfaceFold m q) =
      hgpHX (openRepCheck m) (openRepCheck m) (finProdFinEquiv.symm j').swap q := by
    intro q
    simp only [surfaceCodeHZ, Matrix.submatrix_apply, id_eq]
    rw [hgpHZ_eq_submatrix_fold]
    simp
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hf, mul_comm]
  rfl

/-- The readout pivot of the `Z` check of row `(i, j)` of `surfaceCode m`: the horizontal qubit
`(i, j)`. -/
def surfaceZPiv (m : ℕ) (j : Fin (surfaceNumZ m)) : SurfaceQubit m :=
  Sum.inl ((finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2.castSucc)

/-- The chosen pivot qubit lies in the support of its surface-code `Z` check. (2406.17653 SI §B) -/
theorem surfaceCodeHZ_surfaceZPiv (m : ℕ) (j : Fin (surfaceNumZ m)) :
    surfaceCodeHZ m j (surfaceZPiv m j) = 1 := by
  simp [surfaceCodeHZ, surfaceZPiv, openRepCheck]

namespace JointCircuit

variable {B : ℕ} {ι κ Lg : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] (C : JointCircuit B ι κ Lg)

/-- The Born-rule outcome law of the circuit exists. -/
theorem nonempty_stabLaw :
    Nonempty (FOp.StabLaw (LOp.circ C.ops) (LOp.zeroStab (Fin B × ι))) :=
  FOp.nonempty_stabLaw _ C.measHerm_ops LOp.isStabState_zeroStab

/-- **Zhou et al., arXiv:2406.17653v2, SI Theorem 10 for joint-frame transversal Clifford
circuits, Born-rule form, with deterministic detectors**: for a fold-symmetric CSS code
(`hC`) of distance `d`, layers that map products of checks to products of checks (`hstab`) and
act on the fold coordinates by involutions (`hinv`) of row and column weight `≤ 2`, checks of row
weight `≤ r` and column weight `≤ c`, local stochastic noise of rate
`p < (121/144) zhouThreshold (max c 3) (r + 2)` and a minimum-weight decoder, the decoded output
distribution computed from the Born rule is within
`|faults| / (4 e · max c 3 · (r + 2)) · (p/p₀)^{d/2}` of the ideal one. -/
theorem tvDist_born_le_of_layers (hC : C.IsCSS) (hinv : ∀ n, C.lay n * C.lay n = 1)
    (hstab : ∀ n K, ∃ K', CliffordCircuit.apply (C.gates n) (C.checkOp K) = C.checkOp K')
    (L : FOp.StabLaw (LOp.circ C.ops) (LOp.zeroStab (Fin B × ι))) {d r c : ℕ} (hd : 0 < d)
    (hrow : C.H.RowWeightLe r) (hcol : C.H.ColWeightLe c)
    (hlr : ∀ n, (C.lay n).RowWeightLe 2) (hlc : ∀ n, (C.lay n).ColWeightLe 2)
    (hdist : ∀ x : ι → F2, C.H *ᵥ x = 0 → ∀ ℓ, C.zLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => C.zLog ℓ)
    {dec : Decoder (L.recordModel C.detP (C.detOK hC hinv hstab) C.outP).problem}
    (hdec : dec.IsMinWeight) {w : Finset C.Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < (121 / 144 : ℝ) * zhouThreshold (max c 3) (r + 2)) :
    tvDist (L.bornDecodedDist (L.recordModel C.detP (C.detOK hC hinv hstab) C.outP) w
        dec.decode)
      (FOp.bornIdealDist (LOp.circ C.ops) (LOp.zeroStab (Fin B × ι)) C.outP) ≤
      (Fintype.card C.Mech : ℝ) / (4 * Real.exp 1 * ((max c 3 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)) *
        (p / zhouThreshold (max c 3) (r + 2)) ^ ((d : ℝ) / 2) :=
  tvDist_born_le L (C.detOK hC hinv hstab) (a := 2) hd (by norm_num) hrow hcol hlr hlc hdist hind
    hdec hw hp0 hp

/-- A joint-frame circuit is **on the surface code** `surfaceCode m` when its `Z` checks, fold
and logical representative are those of `surfaceCode m`. -/
structure IsSurface (m : ℕ)
    (C : JointCircuit B (SurfaceQubit m) (Fin (surfaceNumZ m)) Unit) : Prop where
  H_eq : C.H = surfaceCodeHZ m
  σ_eq : C.σ = surfaceFold m
  zLog_eq : C.zLog = fun _ => surfaceCodeZLog m

/-- A joint-frame circuit on the surface code satisfies the fold-CSS condition. (2406.17653 SI
§B) -/
theorem IsSurface.isCSS {m : ℕ} {C : JointCircuit B (SurfaceQubit m) (Fin (surfaceNumZ m)) Unit}
    (hS : C.IsSurface m) : C.IsCSS := by
  intro j j'
  rw [hS.H_eq, hS.σ_eq]
  exact surfaceCodeHZ_isFoldCSS m j j'

/-- **Surface-code instance, Born-rule form** (Zhou et al., arXiv:2406.17653v2, SI Theorems 10
and 11, joint frame, `d = m + 1`): for a joint-frame transversal Clifford circuit on
`surfaceCode m` whose layers map products of checks to products of checks (`hstab`) and act on
the fold coordinates by involutions (`hinv`) of row and column weight `≤ 2`, any Born-rule outcome
law `L` (one exists, `nonempty_stabLaw`), a minimum-weight decoder and local stochastic noise of
rate `0 ≤ p ≤ 3.8 · 10⁻⁸`, the decoded output distribution computed from the Born rule is within
`|faults| / (72 e) · (p/p₀)^{(m+1)/2}`, `p₀ = (1728 e)^{-2}`, of the ideal Born-rule output
distribution. -/
theorem surface_tvDist_born_le {m : ℕ}
    {C : JointCircuit B (SurfaceQubit m) (Fin (surfaceNumZ m)) Unit} (hS : C.IsSurface m)
    (hinv : ∀ n, C.lay n * C.lay n = 1)
    (hstab : ∀ n K, ∃ K', CliffordCircuit.apply (C.gates n) (C.checkOp K) = C.checkOp K')
    (hlr : ∀ n, (C.lay n).RowWeightLe 2) (hlc : ∀ n, (C.lay n).ColWeightLe 2)
    (L : FOp.StabLaw (LOp.circ C.ops) (LOp.zeroStab (Fin B × SurfaceQubit m)))
    {dec : Decoder (L.recordModel C.detP (C.detOK hS.isCSS hinv hstab) C.outP).problem}
    (hdec : dec.IsMinWeight) {w : Finset C.Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 38 / 10 ^ 9) :
    tvDist (L.bornDecodedDist (L.recordModel C.detP (C.detOK hS.isCSS hinv hstab) C.outP) w
        dec.decode)
      (FOp.bornIdealDist (LOp.circ C.ops) (LOp.zeroStab (Fin B × SurfaceQubit m)) C.outP) ≤
      (Fintype.card C.Mech : ℝ) / (72 * Real.exp 1) *
        (p / zhouThreshold 3 6) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
  have hp' : p < (121 / 144 : ℝ) * zhouThreshold 3 6 := hp.trans_lt lt_zhouThreshold_three_six
  have h := C.tvDist_born_le_of_layers hS.isCSS hinv hstab L (d := m + 1) (r := 4) (c := 2)
    (Nat.succ_pos m) (hS.H_eq ▸ rowWeightLe_surfaceCodeHZ m)
    (hS.H_eq ▸ colWeightLe_surfaceCodeHZ m) hlr hlc
    (fun x hx _ hl => surfaceCode_xDistance_of_zLog_dotProduct_ne_zero m (hS.H_eq ▸ hx)
      (by rw [hS.zLog_eq] at hl; exact hl))
    (hS.zLog_eq ▸ linearIndependent_unit (surfaceCodeZLog_ne_zero m)) hdec hw hp0 hp'
  have hc : (4 * Real.exp 1 * ((max 2 3 : ℕ) : ℝ) * ((4 + 2 : ℕ) : ℝ)) = 72 * Real.exp 1 := by
    norm_num; ring
  rw [hc] at h
  exact h

end JointCircuit

end AFT
