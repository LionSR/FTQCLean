/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.GridPPM
import FTQCLean.Codes.HomomorphicMeasurementFaultDistance

/-!
# `X`-type fault distance of the horizontal and grid Pauli product measurements

Xu et al., arXiv:2407.18490, §III.D.2 (Theorem `theorem:horizontal_PPMs_FT`) and §IV.A
(Alg. `alg:HGP_grid_PPMs`), through the fault-distance count of a homomorphic measurement
(arXiv:2610.10731, SI, Prop. `prop:fd`, formalized as `HomMeasFault.xFaultDist_eq_min`).

The data block is `hgp A B`, with `Z`-checks `H_Z = hgpHZ A B` and `X`-stabilizers `C_X`; the
ancilla block is `hgp A' B` for the punctured-augmented `A' = A^{S,+H_rep}`, with `Z`-checks
`hgpHZ A' B`. The homomorphic CNOT of pattern `γ = ppmMap` propagates an `X` error `e` of the data
to `γᵀ e` on the ancilla (`CSSCode.homCNOT_ofX_inl`). The hypothesis of
`HomMeasFault.xFaultDist_eq_min` (the source's Prop. `prop:chain`) holds: `γᵀ` maps data
`X`-stabilizers to ancilla `X`-stabilizers, which pass the ancilla `Z`-checks and commute with every
read-out ancilla `Z`-logical (`HorizontalHyperedges.ppmMap_transpose_mulVec_mem`). Hence the
`X`-type fault distance of reading out `Z̄'_{t,b}` (horizontal gadget) or
`∑_{b ∈ F s} Z̄'_{t,b}` (grid gadget) is `min(d, d_X)`
(`HorizontalHyperedges.xFaultDist_ancillaZ_eq_min`,
`HorizontalHyperedges.xFaultDist_gridAncillaZ_eq_min`).

**Scope restriction (one read-out logical, `X` faults):** the count is for one read-out ancilla
logical and for `X` faults, as in `HomMeasFault.xFaultDist_eq_min`; the lower bound of `d_X` in
terms of the distances of the codes, the `Z`-type count and the mask step are not formalized. See
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`.
-/

open Matrix

variable {rA nA rB nB τ : Type*} [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB] [Fintype τ]
  [DecidableEq rA] [DecidableEq nA] [DecidableEq rB] [DecidableEq nB] [DecidableEq τ]

namespace HorizontalHyperedges

variable {IA : Finset nA} (𝓔 : HorizontalHyperedges IA τ) {A : Matrix rA nA F2}
  (hA : (LinearCode.ofCheck A).IsInfoSet IA) (B : Matrix rB nB F2) {IB : Finset nB}
  (hB : (LinearCode.ofCheck B).IsInfoSet IB)

/-- An `X`-stabilizer of a CSS code built from check matrices passes its `Z`-checks. -/
private theorem hZ_mulVec_eq_zero_of_mem {ι ρX ρZ : Type*} [Fintype ι] [Fintype ρX] [Fintype ρZ]
    {HX : Matrix ρX ι F2} {HZ : Matrix ρZ ι F2} (h : HX * HZᵀ = 0) {v : ι → F2}
    (hv : v ∈ (CSSCode.ofCheck HX HZ h).C_X) : HZ *ᵥ v = 0 := by
  have hd := (CSSCode.ofCheck HX HZ h).orth hv
  rw [CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hd
  exact hd

/-- **The homomorphic CNOT maps data `X`-stabilizers to ancilla `X`-stabilizers**
(arXiv:2407.18490, Prop. *Puncturing–Augmenting homomorphism*; arXiv:2610.10731, Prop.
`prop:chain`): for `s` in the `X`-stabilizers of `hgp A B`, `γᵀ s` passes the `Z`-checks of the
ancilla `hgp A' B` and is orthogonal to every vector of the dual of its `X`-stabilizers. -/
theorem ppmMap_transpose_mulVec_mem {s : (nA × nB) ⊕ (rA × rB) → F2}
    (hs : s ∈ (CSSCode.hgp A B).C_X)
    {z : ({j // j ∉ 𝓔.punct} × nB) ⊕ ((rA ⊕ 𝓔.RepIndex) × rB) → F2}
    (hz : z ∈ (CSSCode.hgp (𝓔.ancillaCheck A) B).C_X.dual) :
    hgpHZ (𝓔.ancillaCheck A) B *ᵥ (𝓔.ppmMapᵀ *ᵥ s) = 0 ∧ z ⬝ᵥ (𝓔.ppmMapᵀ *ᵥ s) = 0 := by
  have hmem : 𝓔.ppmMapᵀ *ᵥ s ∈ (CSSCode.hgp (𝓔.ancillaCheck A) B).C_X := by
    rw [Matrix.mulVec_transpose]
    exact ((CSSCode.mapAut_homCNOT_iff _ _ _).1 (𝓔.mapAut_homCNOT_ppmMap A B)).1 s hs
  refine ⟨hZ_mulVec_eq_zero_of_mem _ hmem, ?_⟩
  rw [dotProduct_comm]
  exact LinearCode.mem_dual.1 hz _ hmem

omit [DecidableEq τ] in
/-- **`X`-type fault distance of the horizontal gadget** (arXiv:2407.18490, Theorem
`theorem:horizontal_PPMs_FT`, `X` part, through arXiv:2610.10731, Prop. `prop:fd`): reading out
`Z̄'_{t,b}` after the homomorphic CNOT `ppmMap`, the least weight of an undetected harmful set of
`X` faults is `min(d, d_X)`. -/
theorem xFaultDist_ancillaZ_eq_min (t : τ) (b : IB) :
    HomMeasFault.xFaultDist (hgpHZ A B) (CSSCode.hgp A B).C_X
        (hgpHZ (𝓔.ancillaCheck A) B) 𝓔.ppmMapᵀ (𝓔.ancillaZ hA t b) =
      min (HomMeasFault.dataDist (hgpHZ A B) (CSSCode.hgp A B).C_X)
        (HomMeasFault.dX (hgpHZ (𝓔.ancillaCheck A) B) 𝓔.ppmMapᵀ (𝓔.ancillaZ hA t b)) := by
  classical
  exact HomMeasFault.xFaultDist_eq_min _ _ _ _ _ fun _ hs =>
    𝓔.ppmMap_transpose_mulVec_mem B hs (𝓔.ancillaZ_mem hA B t b)

variable {σ : Type*} (F : σ → Finset nB)

/-- The grid ancilla operator lies in the dual of the ancilla `X`-stabilizers. -/
theorem gridAncillaZ_mem (t : τ) (s : σ) :
    𝓔.gridAncillaZ hA F IB t s ∈ (CSSCode.hgp (𝓔.ancillaCheck A) B).C_X.dual := by
  refine Submodule.sum_mem _ fun b _ => ?_
  split_ifs
  · exact 𝓔.ancillaZ_mem hA B t b
  · exact Submodule.zero_mem _

omit [DecidableEq τ] in
/-- **`X`-type fault distance of a grid Pauli product measurement** (arXiv:2407.18490, Alg.
`alg:HGP_grid_PPMs`, step 5, `X` part, through arXiv:2610.10731, Prop. `prop:fd`): reading out
`∑_{b ∈ F s} Z̄'_{t,b}` after the homomorphic CNOT `ppmMap`, the least weight of an undetected
harmful set of `X` faults is `min(d, d_X)`.

**Scope restriction (one read-out logical, `X` faults):** see the module docstring and
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`. -/
theorem xFaultDist_gridAncillaZ_eq_min (t : τ) (s : σ) :
    HomMeasFault.xFaultDist (hgpHZ A B) (CSSCode.hgp A B).C_X
        (hgpHZ (𝓔.ancillaCheck A) B) 𝓔.ppmMapᵀ (𝓔.gridAncillaZ hA F IB t s) =
      min (HomMeasFault.dataDist (hgpHZ A B) (CSSCode.hgp A B).C_X)
        (HomMeasFault.dX (hgpHZ (𝓔.ancillaCheck A) B) 𝓔.ppmMapᵀ
          (𝓔.gridAncillaZ hA F IB t s)) := by
  classical
  exact HomMeasFault.xFaultDist_eq_min _ _ _ _ _ fun _ hs =>
    𝓔.ppmMap_transpose_mulVec_mem B hs (𝓔.gridAncillaZ_mem hA B F t s)

end HorizontalHyperedges
