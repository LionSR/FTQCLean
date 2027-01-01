/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.CNOT.GateFaults
import FTQCLean.FT.AlgorithmicFT.Decoder.StabStages

/-!
# The staged decoder for transversal CNOT circuits

Zhou et al., arXiv:2406.17653v2, SI Definition *decoding strategy* and SI Theorem 10: the
decoder runs in stages, stage `j` decoding the record up to the `j`-th logical measurement, and
the consistency step commits the logical outputs; the conclusion bounds the committed reliable
readout, with an abort symbol. In a transversal CNOT circuit (`AFT.CNOTCircuit`) every logical
measurement is in the final transversal measurement round, so the truncation of the circuit at
every stage `j ≥ 1` is the whole circuit and each stage decodes the whole record with the
detectors of the circuit (`AFT.FOp.StabLaw.tvDist_commit_born_le_zhou_final`). With the
distance property (`t = 1`) and the degree bound of `FT/AlgorithmicFT/CNOT/CorrFaults.lean` this
gives the staged form of SI Theorem 10 for the Born-rule distributions.

## Main results

* `AFT.CNOTCircuit.CorrFaults.tvDist_commit_born_le`: the staged form for transversal CNOT
  circuits with single-qubit, readout and transversal correlated faults.
* `AFT.CNOTCircuit.tvDist_commit_born_le_gate`: the staged form with the two-qubit faults of
  every CNOT gate, `p₀ = zhouThreshold (max (max c 3) (4 c)) (9 r + 2)`.
* `AFT.CNOTCircuit.surface_tvDist_commit_born_le_gate`: on `surfaceCode m`, the committed
  readout is within `(N + 1) · |faults| / (1216 e) · (p/p₀)^{(m+1)/2}`, `p₀ = (29184 e)^{-2}`, of
  the ideal readout, for `0 ≤ p ≤ 1.3 · 10⁻¹⁰`.

**Scope restriction (noise model):** the checks are measured ideally, with readout errors as
measurement errors (`FT/AlgorithmicFT/Decoder/MeasFlip.lean`); the syndrome-extraction circuits are
not written out. **Scope restriction (non-adaptive circuits):** the circuit is fixed and its logical
measurements are all in the last round. Documented in
`docs/paper-gaps/zhou24_aft_frame_model.tex` and `docs/paper-gaps/zhou24_aft_adaptivity.tex`.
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

namespace CorrFaults

variable {C} {G : Type*} [Fintype G] [DecidableEq G] (F : C.CorrFaults G) (π : C.Pivots)

open scoped Classical in
/-- **Zhou et al., arXiv:2406.17653v2, SI Theorem 10, staged form, for transversal CNOT circuits
with correlated faults** (`t = 1`): with the hypotheses of `CorrFaults.tvDist_born_le`, the
logical outputs numbered by `σ`, and reliable parities `W` (`(W i ∘ σ) ᵥ* Λ = 0`), the Born-rule
law of the committed readout of the `N + 1`-stage decoder (`none` for an abort) is within
`(N + 1) · |faults| / (4 e c' r') · (p/p₀)^{d/2}` of the Born-rule law of the ideal readout,
`c' = max (max c 3) (2 w c)`, `r' = r + 2 + r K`, `p₀ = zhouThreshold c' r'`. -/
theorem tvDist_commit_born_le (hCSS : C.HX * C.HZᵀ = 0)
    (L : FOp.StabLaw (LOp.circ (F.opsE π)) (LOp.zeroStab (Fin B × ι))) {N r₀ : ℕ}
    (σ : C.POut ≃ Fin N) (W : Fin r₀ → Fin N → F2)
    (hW : ∀ i, (fun o => W i (σ o)) ᵥ*
      (L.recordModel (F.detPE π) (F.detOKE π hCSS) (F.outPE π)).frameLogical = 0)
    {d r c w K : ℕ}
    (hd : 0 < d) (hrowX : C.HX.RowWeightLe r) (hcolX : C.HX.ColWeightLe c)
    (hrowZ : C.HZ.RowWeightLe r) (hcolZ : C.HZ.ColWeightLe c)
    (hdistX : ∀ x : ι → F2, C.HZ *ᵥ x = 0 → ∀ ℓ, C.zLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hindZ : LinearIndependent F2 fun ℓ => C.zLog ℓ)
    (hdistZ : ∀ x : ι → F2, C.HX *ᵥ x = 0 → ∀ ℓ, C.xLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hindX : LinearIndependent F2 fun ℓ => C.xLog ℓ)
    (hwX : ∀ g, #(univ.filter fun b => F.xPat g b ≠ 0) ≤ w)
    (hwZ : ∀ g, #(univ.filter fun b => F.zPat g b ≠ 0) ≤ w)
    (hKX : ∀ (u : ℕ) b q,
      #(univ.filter fun g => (F.slot g : ℕ) = u ∧ F.qubit g = q ∧ F.xPat g b ≠ 0) ≤ K)
    (hKZ : ∀ (u : ℕ) b q,
      #(univ.filter fun g => (F.slot g : ℕ) = u ∧ F.qubit g = q ∧ F.zPat g b ≠ 0) ≤ K)
    {dec : Decoder (L.recordModel (F.detPE π) (F.detOKE π hCSS) (F.outPE π)).problem}
    (hdec : dec.IsMinWeight) {wt : Finset (C.PMech ⊕ G) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic wt (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < (121 / 144 : ℝ) * zhouThreshold (max (max c 3) (2 * w * c)) (r + 2 + r * K)) :
    tvDist
        (FOp.bornPushLaw (LOp.circ (F.opsE π)) (LOp.zeroStab (Fin B × ι)) wt F2.indicator
          fun v => committedReadout
            ((L.recordModel (F.detPE π) (F.detOKE π hCSS) (F.outPE π)).frameLogical.submatrix
              σ.symm id) W fun _ i =>
                (L.recordModel (F.detPE π) (F.detOKE π hCSS) (F.outPE π)).decodedOut
                  dec.decode v (σ.symm i))
        (FOp.bornPushLaw (LOp.circ (F.opsE π)) (LOp.zeroStab (Fin B × ι)) wt (fun _ => 0)
          fun v => idealReadout W fun i => (F.outPE π *ᵥ v) (σ.symm i)) ≤
      (N + 1) * ((Fintype.card (C.PMech ⊕ G) : ℝ) /
          (4 * Real.exp 1 * ((max (max c 3) (2 * w * c) : ℕ) : ℝ) * ((r + 2 + r * K : ℕ) : ℝ)) *
        (p / zhouThreshold (max (max c 3) (2 * w * c)) (r + 2 + r * K)) ^ ((d : ℝ) / 2)) := by
  have hle : (r + 2 + r * K) * max (max c 3) (2 * w * c) ≤
      48 * max (max c 3) (2 * w * c) * (r + 2 + r * K) := by
    rw [mul_comm (r + 2 + r * K)]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 48))
  have h := L.tvDist_commit_born_le_zhou_final (F.detPE π) (F.detOKE π hCSS) (F.outPE π) σ W hW
    (t := 1) (c := max (max c 3) (2 * w * c)) (r := r + 2 + r * K)
    (le_max_of_le_left (le_max_of_le_right (by norm_num))) (by omega) hd one_pos
    (F.dist_spread L (F.detOKE π hCSS) hdistX hindZ hdistZ hindX)
    (fun μ => (F.degree_le L (F.detOKE π hCSS) hrowX hcolX hrowZ hcolZ hwX hwZ hKX hKZ μ).trans
      hle)
    hdec hw hp0 hp
  simpa using h

end CorrFaults

open scoped Classical in
/-- **Zhou et al., arXiv:2406.17653v2, SI Theorem 10, staged form, for transversal CNOT circuits
with gate faults** (`t = 1`): with the hypotheses of `tvDist_born_le_gate`, the logical outputs
numbered by `σ` and reliable parities `W`, the Born-rule law of the committed readout of the
`N + 1`-stage decoder (`none` for an abort) is within
`(N + 1) · |faults| / (4 e c' r') · (p/p₀)^{d/2}` of the Born-rule law of the ideal readout,
`c' = max (max c 3) (4 c)`, `r' = 9 r + 2`, `p₀ = zhouThreshold c' r'`. -/
theorem tvDist_commit_born_le_gate (π : C.Pivots) (hCSS : C.HX * C.HZᵀ = 0)
    (L : FOp.StabLaw (LOp.circ (C.gateFaults.opsE π)) (LOp.zeroStab (Fin B × ι))) {N r₀ : ℕ}
    (σ : C.POut ≃ Fin N) (W : Fin r₀ → Fin N → F2)
    (hW : ∀ i, (fun o => W i (σ o)) ᵥ* (L.recordModel (C.gateFaults.detPE π)
      (C.gateFaults.detOKE π hCSS) (C.gateFaults.outPE π)).frameLogical = 0)
    {d r c : ℕ} (hd : 0 < d) (hrowX : C.HX.RowWeightLe r) (hcolX : C.HX.ColWeightLe c)
    (hrowZ : C.HZ.RowWeightLe r) (hcolZ : C.HZ.ColWeightLe c)
    (hdistX : ∀ x : ι → F2, C.HZ *ᵥ x = 0 → ∀ ℓ, C.zLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hindZ : LinearIndependent F2 fun ℓ => C.zLog ℓ)
    (hdistZ : ∀ x : ι → F2, C.HX *ᵥ x = 0 → ∀ ℓ, C.xLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hindX : LinearIndependent F2 fun ℓ => C.xLog ℓ)
    {dec : Decoder (L.recordModel (C.gateFaults.detPE π) (C.gateFaults.detOKE π hCSS)
      (C.gateFaults.outPE π)).problem}
    (hdec : dec.IsMinWeight) {wt : Finset (C.PMech ⊕ C.GateMech) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic wt (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < (121 / 144 : ℝ) * zhouThreshold (max (max c 3) (4 * c)) (9 * r + 2)) :
    tvDist
        (FOp.bornPushLaw (LOp.circ (C.gateFaults.opsE π)) (LOp.zeroStab (Fin B × ι)) wt
          F2.indicator fun v => committedReadout
            ((L.recordModel (C.gateFaults.detPE π) (C.gateFaults.detOKE π hCSS)
              (C.gateFaults.outPE π)).frameLogical.submatrix σ.symm id) W fun _ i =>
                (L.recordModel (C.gateFaults.detPE π) (C.gateFaults.detOKE π hCSS)
                  (C.gateFaults.outPE π)).decodedOut dec.decode v (σ.symm i))
        (FOp.bornPushLaw (LOp.circ (C.gateFaults.opsE π)) (LOp.zeroStab (Fin B × ι)) wt
          (fun _ => 0) fun v => idealReadout W fun i => (C.gateFaults.outPE π *ᵥ v) (σ.symm i)) ≤
      (N + 1) * ((Fintype.card (C.PMech ⊕ C.GateMech) : ℝ) /
          (4 * Real.exp 1 * ((max (max c 3) (4 * c) : ℕ) : ℝ) * ((9 * r + 2 : ℕ) : ℝ)) *
        (p / zhouThreshold (max (max c 3) (4 * c)) (9 * r + 2)) ^ ((d : ℝ) / 2)) := by
  have hc : 2 * 2 * c = 4 * c := by ring
  have hr : r + 2 + r * 8 = 9 * r + 2 := by ring
  have h := C.gateFaults.tvDist_commit_born_le π hCSS L σ W hW (w := 2) (K := 8) hd hrowX hcolX
    hrowZ hcolZ hdistX hindZ hdistZ hindX C.card_xPat_gateFaults_le C.card_zPat_gateFaults_le
    C.card_gateFaults_x_le C.card_gateFaults_z_le hdec hw hp0 (by rwa [hc, hr])
  rwa [hc, hr] at h

open scoped Classical in
/-- **Surface-code instance of the staged form with gate faults** (Zhou et al.,
arXiv:2406.17653v2, SI Theorems 10 and 11, `t = 1`, `d = m + 1`): for a transversal CNOT circuit
on `surfaceCode m` with the readout pivots `surfacePivots`, single-qubit faults at every time
step, the `15` two-qubit Pauli faults of every CNOT pair and pivot readout faults, any Born-rule
outcome law `L`, logical outputs numbered by `σ`, reliable parities `W`, a minimum-weight decoder
and local stochastic noise of rate `0 ≤ p ≤ 1.3 · 10⁻¹⁰`, the Born-rule law of the committed
readout of the `N + 1`-stage decoder (`none` for an abort) is within
`(N + 1) · |faults| / (1216 e) · (p/p₀)^{(m+1)/2}`, `p₀ = (29184 e)^{-2}`, of the Born-rule law of
the ideal readout. -/
theorem surface_tvDist_commit_born_le_gate {m : ℕ}
    {C : CNOTCircuit B (SurfaceQubit m) (Fin (surfaceNumX m)) (Fin (surfaceNumZ m)) Unit Unit}
    (hC : C.IsSurface m)
    (L : FOp.StabLaw (LOp.circ (C.gateFaults.opsE (C.surfacePivots hC)))
      (LOp.zeroStab (Fin B × SurfaceQubit m))) {N r₀ : ℕ}
    (σ : C.POut ≃ Fin N) (W : Fin r₀ → Fin N → F2)
    (hW : ∀ i, (fun o => W i (σ o)) ᵥ* (L.recordModel (C.gateFaults.detPE (C.surfacePivots hC))
      (C.gateFaults.detOKE (C.surfacePivots hC)
        (by rw [hC.HX_eq, hC.HZ_eq]; exact surfaceCodeHX_mul_surfaceCodeHZ_transpose m))
      (C.gateFaults.outPE (C.surfacePivots hC))).frameLogical = 0)
    {dec : Decoder (L.recordModel (C.gateFaults.detPE (C.surfacePivots hC))
      (C.gateFaults.detOKE (C.surfacePivots hC)
        (by rw [hC.HX_eq, hC.HZ_eq]; exact surfaceCodeHX_mul_surfaceCodeHZ_transpose m))
      (C.gateFaults.outPE (C.surfacePivots hC))).problem}
    (hdec : dec.IsMinWeight) {wt : Finset (C.PMech ⊕ C.GateMech) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic wt (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 13 / 10 ^ 11) :
    tvDist
        (FOp.bornPushLaw (LOp.circ (C.gateFaults.opsE (C.surfacePivots hC)))
          (LOp.zeroStab (Fin B × SurfaceQubit m)) wt F2.indicator fun v => committedReadout
            ((L.recordModel (C.gateFaults.detPE (C.surfacePivots hC))
              (C.gateFaults.detOKE (C.surfacePivots hC)
                (by rw [hC.HX_eq, hC.HZ_eq]; exact surfaceCodeHX_mul_surfaceCodeHZ_transpose m))
              (C.gateFaults.outPE (C.surfacePivots hC))).frameLogical.submatrix σ.symm id) W
            fun _ i => (L.recordModel (C.gateFaults.detPE (C.surfacePivots hC))
              (C.gateFaults.detOKE (C.surfacePivots hC)
                (by rw [hC.HX_eq, hC.HZ_eq]; exact surfaceCodeHX_mul_surfaceCodeHZ_transpose m))
              (C.gateFaults.outPE (C.surfacePivots hC))).decodedOut dec.decode v (σ.symm i))
        (FOp.bornPushLaw (LOp.circ (C.gateFaults.opsE (C.surfacePivots hC)))
          (LOp.zeroStab (Fin B × SurfaceQubit m)) wt (fun _ => 0) fun v =>
            idealReadout W fun i => (C.gateFaults.outPE (C.surfacePivots hC) *ᵥ v) (σ.symm i)) ≤
      (N + 1) * ((Fintype.card (C.PMech ⊕ C.GateMech) : ℝ) / (1216 * Real.exp 1) *
        (p / zhouThreshold 8 38) ^ (((m + 1 : ℕ) : ℝ) / 2)) := by
  have hp' : p < (121 / 144 : ℝ) * zhouThreshold (max (max 2 3) (4 * 2)) (9 * 4 + 2) :=
    hp.trans_lt lt_zhouThreshold_eight_thirtyEight
  have h := C.tvDist_commit_born_le_gate (C.surfacePivots hC)
    (by rw [hC.HX_eq, hC.HZ_eq]; exact surfaceCodeHX_mul_surfaceCodeHZ_transpose m) L σ W hW
    (d := m + 1) (r := 4) (c := 2) (Nat.succ_pos m)
    (hC.HX_eq ▸ rowWeightLe_surfaceCodeHX m) (hC.HX_eq ▸ colWeightLe_surfaceCodeHX m)
    (hC.HZ_eq ▸ rowWeightLe_surfaceCodeHZ m) (hC.HZ_eq ▸ colWeightLe_surfaceCodeHZ m)
    (fun x hx _ hl => surfaceCode_xDistance_of_zLog_dotProduct_ne_zero m (hC.HZ_eq ▸ hx)
      (by rw [hC.zLog_eq] at hl; exact hl))
    (hC.zLog_eq ▸ linearIndependent_unit (surfaceCodeZLog_ne_zero m))
    (fun x hx _ hl => surfaceCode_zDistance_of_xLog_dotProduct_ne_zero m (hC.HX_eq ▸ hx)
      (by rw [hC.xLog_eq] at hl; exact hl))
    (hC.xLog_eq ▸ linearIndependent_unit (surfaceCodeXLog_ne_zero m)) hdec hw hp0 hp'
  have hc : (4 * Real.exp 1 * ((max (max 2 3) (4 * 2) : ℕ) : ℝ) * ((9 * 4 + 2 : ℕ) : ℝ)) =
      1216 * Real.exp 1 := by
    norm_num; ring
  have hm : max (max 2 3) (4 * 2) = 8 := by norm_num
  rw [hc, hm, show 9 * 4 + 2 = 38 by norm_num] at h
  exact h

end CNOTCircuit

end AFT
