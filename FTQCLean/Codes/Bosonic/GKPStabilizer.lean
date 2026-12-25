/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.GKPQudit
import FTQCLean.Stabilizer.Distance

/-!
# GKP codes from qubit stabilizer codes

Concatenating a qubit stabilizer code on `n` qubits with the square GKP qubit code on each of
`n` modes gives a GKP code on `n` modes. Its stabilizer lattice is obtained from the
symplectic subspace `V = S.hat ⊆ F₂^{2n}` of the stabilizer by "Construction A":

`Λ(V) = { v / √2 : v ∈ ℤ^{2n}, v mod 2 ∈ V }`

(arXiv:quant-ph/0008040v3, §VI; Harrington, PhD thesis, Caltech 2004, §4.3; Conrad, Eisert,
Arzani, arXiv:2109.14645v3, §2, eq. (43)). The lattice contains `√2 ℤ^{2n}`, the stabilizer
lattice of the `n` single-mode square codes, and lies in `ℤ^{2n} / √2`.

This is the lattice `GKP.quditConstructionA 2 V` of `FTQCLean.Codes.Bosonic.GKPQudit`, which is
symplectically integral for isotropic `V` and has the symplectic dual `Λ(V^⊥)`. For a stabilizer
code `S` with `k` logical qubits:

* `StabCode.relIndex_gkp`: `[Λ(S.hat)^⊥ : Λ(S.hat)] = (2^k)²`, so the concatenated code encodes
  `k` qubits;
* `StabCode.distGE_gkp`: if `S.DistGE d` then the GKP code has distance at least `√(d/2)`, so it
  corrects every shift of length below `√(d/2)/2` (`StabCode.sub_mem_gkp_of_distGE`).
-/

/-! ## GKP codes from stabilizer codes -/

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- The stabilizer lattice of the GKP code obtained by concatenating the stabilizer code `S`
with the square GKP qubit code on every mode (arXiv:2109.14645v3, §2, eq. (43)). -/
noncomputable def gkp (S : StabCode ι) : Submodule ℤ (Symp ι ℝ) := GKP.quditConstructionA 2 S.hat

/-- The displacements of `S.gkp` commute. -/
theorem gkp_isIntegral (S : StabCode ι) {x y : Symp ι ℝ} (hx : x ∈ S.gkp) (hy : y ∈ S.gkp) :
    ∃ k : ℤ, Symp.form x y = k :=
  GKP.quditConstructionA_isIntegral S.isIsotropic_hat hx hy

theorem gkp_le_symplecticDual (S : StabCode ι) : S.gkp ≤ GKP.symplecticDual S.gkp :=
  GKP.quditConstructionA_le_symplecticDual S.isIsotropic_hat

/-- The logical operators of `S.gkp` are the lifts of the normalizer: `S.gkp^⊥ = Λ(S.hat^⊥)`. -/
theorem symplecticDual_gkp (S : StabCode ι) :
    GKP.symplecticDual S.gkp = GKP.quditConstructionA 2 (Symp.dual S.hat) :=
  GKP.symplecticDual_quditConstructionA S.hat

/-- The concatenated GKP code encodes `k` qubits: `[S.gkp^⊥ : S.gkp] = (2^k)²`. -/
theorem relIndex_gkp (S : StabCode ι) :
    S.gkp.toAddSubgroup.relIndex (GKP.symplecticDual S.gkp).toAddSubgroup =
      (2 ^ S.numLogical) ^ 2 := by
  rw [symplecticDual_gkp, gkp, GKP.relIndex_quditConstructionA S.hat_le_dual]
  change 2 ^ (Module.finrank F2 (Symp.dual S.hat) - Module.finrank F2 S.hat) = _
  have h := Symp.finrank_add_finrank_dual S.hat
  have hk := S.rank_add_numLogical
  rw [rank] at hk
  rw [← pow_mul]
  congr 1
  omega

/-- **Distance of the concatenated code.** If `S` has distance at least `d`, every nontrivial
logical vector of `S.gkp` has length at least `√(d/2)`; in quadrature units, `√(π d)`
(arXiv:2109.14645v3, §5.1, eq. (65)). -/
theorem distGE_gkp {S : StabCode ι} {d : ℕ} (hS : S.DistGE d) :
    GKP.DistGE S.gkp (Real.sqrt (d / 2)) := by
  intro y hy hyL
  rw [symplecticDual_gkp] at hy
  refine mod_cast GKP.distGE_quditConstructionA (V := S.hat) (W := Symp.dual S.hat)
    (fun w hw hwV => ?_) hy hyL
  by_contra hlt
  exact hwV ((distGE_iff_symp.1 hS) w hw (not_le.1 hlt))

/-- The concatenated code corrects every shift of length below `√(d/2)/2`. -/
theorem sub_mem_gkp_of_distGE {S : StabCode ι} {d : ℕ} (hS : S.DistGE d) {e e' : Symp ι ℝ}
    (he : GKP.pnorm e < Real.sqrt (d / 2) / 2) (he' : GKP.pnorm e' < Real.sqrt (d / 2) / 2)
    (hsyn : e - e' ∈ GKP.symplecticDual S.gkp) : e - e' ∈ S.gkp :=
  GKP.sub_mem_of_distGE (distGE_gkp hS) he he' hsyn

end StabCode
