/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.CNOT.Det

/-!
# Born-rule total-variation bound for transversal CNOT circuits

For a transversal CNOT circuit on a CSS code with readout pivots, written out as the labelled
stabilizer circuit `AFT.CNOTCircuit.ops`, the record model of its Born-rule outcome law
(`AFT.FOp.StabLaw.recordModel`) with the detectors and outputs of the two sectors
(`AFT.CNOTCircuit.detP`, `AFT.CNOTCircuit.outP`) has deterministic detectors
(`AFT.CNOTCircuit.detOK`), the transversal distance property with `t = 1`
(`AFT.CNOTCircuit.dist_spread`) and adjacency degree at most `(r + 2) · max c 3`
(`AFT.CNOTCircuit.degree_le`). Zhou et al.'s SI Theorem 10 for Born-rule distributions
(`AFT.FOp.StabLaw.tvDist_born_le_zhou`) then bounds the distance between the decoded and the ideal
output distributions (`AFT.CNOTCircuit.tvDist_born_le`), with no hypothesis on the record model;
the outcome law exists for every circuit (`AFT.FOp.nonempty_stabLaw`). On the unrotated surface
code the readout pivots are explicit (`AFT.CNOTCircuit.surfacePivots`) and the bound is
`|faults| / (72 e) · (p/p₀)^{(m+1)/2}` for `p ≤ 3.8 · 10⁻⁸`
(`AFT.CNOTCircuit.surface_tvDist_born_le`).

**Scope restriction (noise model):** the faults are single-qubit `X` and `Z` errors on every
qubit at every time step and readout errors modelled by a single-qubit error on a pivot qubit of
the check before and after its measurement; gate faults are not separate mechanisms. Documented in
`docs/paper-gaps/zhou24_aft_frame_model.tex`.
-/

open Matrix Pauli Finset
open ComposableFT (tvDist)

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

namespace CNOTCircuit

variable {B : ℕ} {ι κX κZ LX LZ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κX]
  [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] [Fintype LX] [DecidableEq LX] [Fintype LZ]
  [DecidableEq LZ] (C : CNOTCircuit B ι κX κZ LX LZ)

/-- The Born-rule outcome law of the circuit exists. -/
theorem nonempty_stabLaw (π : C.Pivots) :
    Nonempty (FOp.StabLaw (LOp.circ (C.ops π)) (LOp.zeroStab (Fin B × ι))) :=
  FOp.nonempty_stabLaw _ (C.measHerm_ops π) LOp.isStabState_zeroStab

/-- **Zhou et al., arXiv:2406.17653v2, SI Theorems 10 and 11 for transversal CNOT circuits,
Born-rule form** (`t = 1`): for a transversal CNOT circuit on a CSS code of distance `d` (in
both sectors) with checks of row weight `≤ r` and column weight `≤ c`, under local stochastic
noise of rate `p < (121/144) p₀`, `p₀ = zhouThreshold (max c 3) (r + 2)`, with a minimum-weight
decoder, the decoded output distribution computed from the Born rule is within
`|faults| / (4 e · max c 3 · (r + 2)) · (p/p₀)^{d/2}` of the ideal Born-rule output
distribution. At `t = 1` the exponent `⌈d/t⌉/2` of `AFT.FOp.StabLaw.tvDist_born_le_zhou` is the
printed `d/(2t)`. -/
theorem tvDist_born_le (π : C.Pivots) (hCSS : C.HX * C.HZᵀ = 0)
    (L : FOp.StabLaw (LOp.circ (C.ops π)) (LOp.zeroStab (Fin B × ι))) {d r c : ℕ} (hd : 0 < d)
    (hrowX : C.HX.RowWeightLe r) (hcolX : C.HX.ColWeightLe c) (hrowZ : C.HZ.RowWeightLe r)
    (hcolZ : C.HZ.ColWeightLe c)
    (hdistX : ∀ x : ι → F2, C.HZ *ᵥ x = 0 → ∀ ℓ, C.zLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hindZ : LinearIndependent F2 fun ℓ => C.zLog ℓ)
    (hdistZ : ∀ x : ι → F2, C.HX *ᵥ x = 0 → ∀ ℓ, C.xLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hindX : LinearIndependent F2 fun ℓ => C.xLog ℓ)
    {dec : Decoder (L.recordModel (C.detP π) (C.detOK π hCSS) (C.outP π)).problem}
    (hdec : dec.IsMinWeight) {w : Finset C.PMech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < (121 / 144 : ℝ) * zhouThreshold (max c 3) (r + 2)) :
    tvDist (L.bornDecodedDist (L.recordModel (C.detP π) (C.detOK π hCSS) (C.outP π)) w
        dec.decode)
      (FOp.bornIdealDist (LOp.circ (C.ops π)) (LOp.zeroStab (Fin B × ι)) (C.outP π)) ≤
      (Fintype.card C.PMech : ℝ) / (4 * Real.exp 1 * ((max c 3 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)) *
        (p / zhouThreshold (max c 3) (r + 2)) ^ ((d : ℝ) / 2) := by
  have h := L.tvDist_born_le_zhou (C.detP π) (C.detOK π hCSS) (C.outP π) (t := 1)
    (c := max c 3) (r := r + 2) (le_max_of_le_right (by norm_num)) (by omega) hd one_pos
    (C.dist_spread L (C.detOK π hCSS) hdistX hindZ hdistZ hindX)
    (fun μ => (C.degree_le L (C.detOK π hCSS) hrowX hcolX hrowZ hcolZ μ).trans (by
      rw [mul_comm (r + 2), mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num)))
    hdec hw hp0 hp
  simpa using h

/-- **Readout pivots of the unrotated surface code**: the `X` check of row `(i, j)` acts on the
horizontal qubit `(i, j)`, the `Z` check of row `(i, j)` on the horizontal qubit `(i, j)`. -/
def surfacePivots {m : ℕ}
    (C : CNOTCircuit B (SurfaceQubit m) (Fin (surfaceNumX m)) (Fin (surfaceNumZ m)) Unit Unit)
    (hC : C.IsSurface m) : C.Pivots where
  pX k := Sum.inl ((finProdFinEquiv.symm k).1.castSucc, (finProdFinEquiv.symm k).2)
  pZ j := Sum.inl ((finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2.castSucc)
  hX k := by
    rw [hC.HX_eq]
    simp [surfaceCodeHX, openRepCheck]
  hZ j := by
    rw [hC.HZ_eq]
    simp [surfaceCodeHZ, openRepCheck]

/-- **Surface-code instance, Born-rule form** (Zhou et al., arXiv:2406.17653v2, SI Theorems 10
and 11, `t = 1`, `d = m + 1`): for a transversal CNOT circuit on `surfaceCode m` with the readout
pivots `surfacePivots`, any Born-rule outcome law `L` of the circuit (one exists,
`nonempty_stabLaw`), a minimum-weight decoder and local stochastic noise of rate
`0 ≤ p ≤ 3.8 · 10⁻⁸`, the decoded output distribution of both sectors computed from the Born rule
is within `|faults| / (72 e) · (p/p₀)^{(m+1)/2}`, `p₀ = (1728 e)^{-2}`, of the ideal Born-rule
output distribution. -/
theorem surface_tvDist_born_le {m : ℕ}
    {C : CNOTCircuit B (SurfaceQubit m) (Fin (surfaceNumX m)) (Fin (surfaceNumZ m)) Unit Unit}
    (hC : C.IsSurface m)
    (L : FOp.StabLaw (LOp.circ (C.ops (C.surfacePivots hC)))
      (LOp.zeroStab (Fin B × SurfaceQubit m)))
    {dec : Decoder (L.recordModel (C.detP (C.surfacePivots hC))
      (C.detOK (C.surfacePivots hC)
        (by rw [hC.HX_eq, hC.HZ_eq]; exact surfaceCodeHX_mul_surfaceCodeHZ_transpose m))
      (C.outP (C.surfacePivots hC))).problem}
    (hdec : dec.IsMinWeight) {w : Finset C.PMech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 38 / 10 ^ 9) :
    tvDist (L.bornDecodedDist (L.recordModel (C.detP (C.surfacePivots hC))
        (C.detOK (C.surfacePivots hC)
          (by rw [hC.HX_eq, hC.HZ_eq]; exact surfaceCodeHX_mul_surfaceCodeHZ_transpose m))
        (C.outP (C.surfacePivots hC))) w dec.decode)
      (FOp.bornIdealDist (LOp.circ (C.ops (C.surfacePivots hC)))
        (LOp.zeroStab (Fin B × SurfaceQubit m)) (C.outP (C.surfacePivots hC))) ≤
      (Fintype.card C.PMech : ℝ) / (72 * Real.exp 1) *
        (p / zhouThreshold 3 6) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
  have hp' : p < (121 / 144 : ℝ) * zhouThreshold 3 6 := hp.trans_lt lt_zhouThreshold_three_six
  have h := C.tvDist_born_le (C.surfacePivots hC)
    (by rw [hC.HX_eq, hC.HZ_eq]; exact surfaceCodeHX_mul_surfaceCodeHZ_transpose m) L
    (d := m + 1) (r := 4) (c := 2) (Nat.succ_pos m)
    (hC.HX_eq ▸ rowWeightLe_surfaceCodeHX m) (hC.HX_eq ▸ colWeightLe_surfaceCodeHX m)
    (hC.HZ_eq ▸ rowWeightLe_surfaceCodeHZ m) (hC.HZ_eq ▸ colWeightLe_surfaceCodeHZ m)
    (fun x hx _ hl => surfaceCode_xDistance_of_zLog_dotProduct_ne_zero m (hC.HZ_eq ▸ hx)
      (by rw [hC.zLog_eq] at hl; exact hl))
    (hC.zLog_eq ▸ linearIndependent_unit (surfaceCodeZLog_ne_zero m))
    (fun x hx _ hl => surfaceCode_zDistance_of_xLog_dotProduct_ne_zero m (hC.HX_eq ▸ hx)
      (by rw [hC.xLog_eq] at hl; exact hl))
    (hC.xLog_eq ▸ linearIndependent_unit (surfaceCodeXLog_ne_zero m)) hdec hw hp0 hp'
  have hc : (4 * Real.exp 1 * ((max 2 3 : ℕ) : ℝ) * ((4 + 2 : ℕ) : ℝ)) = 72 * Real.exp 1 := by
    norm_num; ring
  rw [hc] at h
  exact h

end CNOTCircuit

end AFT
