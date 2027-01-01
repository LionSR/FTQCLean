/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.PlanarCode.DKLPGadgets
import FTQCLean.FT.Gadget.Teleportation.GateTeleportation
import FTQCLean.Clifford.HierarchyLevels

/-!
# The Toffoli gate consuming the DKLP ancilla

Dennis, Kitaev, Landahl and Preskill (arXiv:quant-ph/0110143, §9) complete the universal gate set
with the Toffoli gate, reduced (following Shor) to the preparation of the three-qubit ancilla
`|ψ⟩_anc = 2^(-3/2) ∑_{abc} (-1)^{abc} |abc⟩` (`DKLPGadgets.toffoliAncilla`, unnormalized). The
paper does not write out the circuit that consumes the ancilla. This file gives one: the ancilla
is `√8` times the `CCZ` magic state `CCZ |+⟩^{⊗3}` (`toffoliAncilla_eq_smul_magicStateCCZ`), so
the library's `CCZ` gate teleportation (`GateTeleportation.ccz_teleportation`: transversal CNOT
from data to ancilla, `Z` measurement of the ancilla with outcome `b`, the Clifford correction
`cczCorr b` made of `CZ` and `Z` gates) applies, and conjugating by a Hadamard on the target
turns `CCZ` into the Toffoli gate (`Clifford.hadamard_mul_ccz_mul_hadamard`).

* `toffoli_teleportation`: **the Toffoli gate from the ancilla.** For every data state `ψ` and
  every outcome `b`, the circuit `H₂ · cczCorr b · (⟨b| on the ancilla) · CNOT^{⊗3} · H₂` applied
  to `ψ ⊗ ∑_{abc} (-1)^{abc}|abc⟩` gives `(-1)^{b₀ b₁ b₂} (Tof ψ) ⊗ |b⟩`.
* `toffoli_teleportation_prob`: each outcome occurs with squared norm `⟨ψ, ψ⟩` for the
  unnormalized ancilla of squared norm `8`, i.e. with probability `1/8`.

Everything except the ancilla is a Clifford operation or a Pauli measurement, as DKLP require.
-/

namespace DKLPGadgets

open GateTeleportation Matrix

/-- The DKLP ancilla is `√8` times the `CCZ` magic state `CCZ |+⟩^{⊗3}` (DKLP §9). -/
theorem toffoliAncilla_eq_smul_magicStateCCZ :
    toffoliAncilla = ((Real.sqrt 8 : ℝ) : ℂ) • magicStateCCZ := by
  have h8 : ((Real.sqrt 8 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast this.ne'
  ext s
  simp only [toffoliAncilla, magicStateCCZ, plusState3, Clifford.ccz, mulVec_diagonal,
    Pi.smul_apply, smul_eq_mul]
  field_simp

theorem tensorBlock_smul {ι : Type*} (ψ φ : (ι → F2) → ℂ) (c : ℂ) :
    tensorBlock ψ (c • φ) = c • tensorBlock ψ φ := by
  ext s
  simp only [tensorBlock, Pi.smul_apply, smul_eq_mul]
  ring

/-- An operator on the data block acts on a product state through its data factor. -/
theorem onData_mulVec_tensorBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (ι → F2) (ι → F2) ℂ) (ψ φ : (ι → F2) → ℂ) :
    onData A *ᵥ tensorBlock ψ φ = tensorBlock (A *ᵥ ψ) φ := by
  classical
  let e : (Bool × ι → F2) ≃ (ι → F2) × (ι → F2) :=
    { toFun := fun s => (fun i => s (false, i), fun i => s (true, i))
      invFun := fun p q => if q.1 then p.2 q.2 else p.1 q.2
      left_inv := fun s => by
        funext ⟨b, i⟩
        cases b <;> rfl
      right_inv := fun p => by
        rcases p with ⟨x, a⟩
        rfl }
  ext t
  simp only [mulVec, dotProduct, tensorBlock]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (fun i => t (true, i))]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [onData, of_apply, e, Equiv.coe_fn_symm_mk, Bool.false_eq_true, ↓reduceIte]
    ring
  · intro a _ ha
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : (fun i => t (true, i)) ≠ (fun i => (e.symm (x, a)) (true, i)) := by
      simpa [e] using ha.symm
    simp only [onData, of_apply, hne, ↓reduceIte, zero_mul]
  · simp

/-- **The Toffoli gate consuming the DKLP ancilla** (DKLP §9, with Shor's reduction). Apply a
Hadamard to the target data qubit, the transversal CNOT from the data to the ancilla
`∑_{abc} (-1)^{abc} |abc⟩`, measure the ancilla in the `Z` basis with outcome `b`, apply the
Clifford correction `cczCorr b` (`CZ` and `Z` gates on the data) and the Hadamard again: the
data carry `Tof ψ`, up to the sign `(-1)^{b₀ b₁ b₂}`. -/
theorem toffoli_teleportation (ψ : (Fin 3 → F2) → ℂ) (b : Fin 3 → F2) :
    onData (Clifford.hadamard 2) *ᵥ (cczCorr b *ᵥ (ancProj3 b *ᵥ (cnot3 *ᵥ
      (onData (Clifford.hadamard 2) *ᵥ tensorBlock ψ toffoliAncilla)))) =
      (-1 : ℂ) ^ ((b 0).val * (b 1).val * (b 2).val) •
        tensorBlock (Clifford.tof 0 1 2 *ᵥ ψ) (Pi.single b 1) := by
  have h8 : ((Real.sqrt 8 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast this.ne'
  rw [onData_mulVec_tensorBlock, toffoliAncilla_eq_smul_magicStateCCZ, tensorBlock_smul,
    mulVec_smul, mulVec_smul, mulVec_smul, ccz_teleportation, smul_smul, mulVec_smul,
    onData_mulVec_tensorBlock, mulVec_mulVec, mulVec_mulVec,
    Clifford.hadamard_mul_ccz_mul_hadamard (by decide) (by decide)]
  congr 1
  field_simp

/-- Each outcome of `toffoli_teleportation` has squared norm `⟨ψ, ψ⟩` (the unnormalized
ancilla has squared norm `8`), i.e. probability `1/8`, independent of `ψ`. -/
theorem toffoli_teleportation_prob (ψ : (Fin 3 → F2) → ℂ) (b : Fin 3 → F2) :
    star (ancProj3 b *ᵥ (cnot3 *ᵥ (onData (Clifford.hadamard 2) *ᵥ
        tensorBlock ψ toffoliAncilla))) ⬝ᵥ
      (ancProj3 b *ᵥ (cnot3 *ᵥ (onData (Clifford.hadamard 2) *ᵥ
        tensorBlock ψ toffoliAncilla))) = star ψ ⬝ᵥ ψ := by
  have hU := Clifford.hadamard_mem_unitaryGroup (ι := Fin 3) 2
  have hiso : star (Clifford.hadamard (2 : Fin 3) *ᵥ ψ) ⬝ᵥ (Clifford.hadamard 2 *ᵥ ψ) =
      star ψ ⬝ᵥ ψ :=
    Matrix.star_mulVec_dotProduct_mulVec_of_isometry (Unitary.star_mul_self_of_mem hU) ψ ψ
  rw [onData_mulVec_tensorBlock, toffoliAncilla_eq_smul_magicStateCCZ, tensorBlock_smul,
    mulVec_smul, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
    ccz_teleportation_prob, hiso]
  have hs : star ((Real.sqrt 8 : ℝ) : ℂ) * ((Real.sqrt 8 : ℝ) : ℂ) = 8 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [smul_eq_mul]
  linear_combination (star ψ ⬝ᵥ ψ) / 8 * hs

end DKLPGadgets
