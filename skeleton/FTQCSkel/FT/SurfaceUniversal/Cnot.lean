/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversalLogic

/-!
# The lattice-surgery CNOT as a program on a register of patches

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §17.3.3 (lattice surgery)
and §17.3.5. `LatticeSurgery.surfaceCode_latticeSurgeryCNOT` is the three-block identity for
product basis states. Here the same gate is a program of four steps on a register of `n`
patches, and its composite ideal operation is identified on the whole register code:

1. reset the ancilla patch `a` to `|+̄⟩` (its old content is read with decoded outcome `a₀`);
2. smooth merge-and-split of the control `c` and `a` (decoded `Z̄ Z̄` outcome `b₁`);
3. rough merge-and-split of `a` and the target `t` (decoded `X̄ X̄` outcome `b₂`);
4. destructive `Z̄` readout of `a` (decoded outcome `a₃`) with delivery of a new state `φ`.

## Main definitions and statements

* `cnotT`: the transversal CNOT of two blocks of the same CSS code, the permutation of words
  `(u, v) ↦ (u, u + v)`; `cnotT_tensorSum_ket`: it is the logical CNOT of the two patches.
* `cnotIdeal`: the recorded Pauli frame `Z̄_c^{b₂} X̄_t^{b₁ + a₃}` times the logical CNOT of
  `(c, t)` times the collapse `|φ⟩⟨a₀|` of the ancilla.
* `cnot_ideal_register`: the product of the four ideal operations is a nonzero multiple of
  `cnotIdeal` on the register code.
* `cnot_program`: the same for the composite ideal operation `Step.runIdeal` of any four
  two-patch steps with these ideal operations, lifted to the register (the reset
  `prepPlusStep`, `mergeSplitStep`, `roughMergeSplitStep`, and `readStep` or a reset).

## Restrictions

The scalar is only asserted to be nonzero (it is `± (2 √2)⁻¹` times a power of the norm of
the coset states). The ancilla is collapsed, not restored: it holds `φ` afterwards.
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam SurfaceUniversal PatchRegister

/-- **The transversal CNOT** of two blocks on the same qubits: the permutation matrix of
`(u, v) ↦ (u, u + v)` on pairs of words. -/
def cnotT (α : Type) [Fintype α] [DecidableEq α] : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ :=
  fun u v => if u ∘ Sum.inl = v ∘ Sum.inl ∧ u ∘ Sum.inr = v ∘ Sum.inl + v ∘ Sum.inr then 1 else 0

/-- The transversal CNOT reads its input at `(u_L, u_L + u_R)`. -/
theorem cnotT_mulVec_apply {α : Type} [Fintype α] [DecidableEq α] (f : (α ⊕ α → F2) → ℂ)
    (u : α ⊕ α → F2) :
    (cnotT α *ᵥ f) u = f (Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inl + u ∘ Sum.inr)) := by
  simp only [Matrix.mulVec, dotProduct, cnotT, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inl + u ∘ Sum.inr))]
  · refine ite_eq_left_iff.mpr fun h => absurd ⟨rfl, ?_⟩ h
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, ← add_assoc, F2.vec_add_self, zero_add]
  · intro v _ hv
    refine ite_eq_right_iff.mpr ?_
    rintro ⟨h1, h2⟩
    refine absurd (funext fun q => ?_) hv
    rcases q with q | q
    · exact congrFun h1.symm q
    · have := congrFun h2 q
      simp only [Function.comp_apply, Pi.add_apply] at this
      simp only [Sum.elim_inr, Pi.add_apply, Function.comp_apply, this, h1, ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add]
  · simp

variable {n m : ℕ}

open scoped Classical in
/-- The encoded basis state `|ā⟩` is a multiple of the indicator of the coset `a X̄ + C_X`. -/
theorem nX_mul_ket_apply (a : F2) (w : SurfaceQubit m → F2) :
    nX m * (surfaceLogicalBlock m).ket a w =
      if w - a • surfaceXLog m ∈ (surfaceCode m).C_X then 1 else 0 := by
  rw [ket_eq_coset, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (nX_ne_zero m),
    one_mul]
  rfl

/-- `|ā⟩(w) |b̄⟩(w + r) = |ā⟩(w) |a + b⟩(r)`: on the support of `|ā⟩` the word `w` is
`a X̄` up to an `X` stabilizer. -/
theorem ket_mul_ket_add (a b : F2) (w r : SurfaceQubit m → F2) :
    (surfaceLogicalBlock m).ket a w * (surfaceLogicalBlock m).ket b (w + r) =
      (surfaceLogicalBlock m).ket a w * (surfaceLogicalBlock m).ket (a + b) r := by
  classical
  have h : ∀ v : SurfaceQubit m → F2, (surfaceLogicalBlock m).ket a w *
      (surfaceLogicalBlock m).ket b v = (nX m)⁻¹ * (nX m)⁻¹ *
        ((nX m * (surfaceLogicalBlock m).ket a w) * (nX m * (surfaceLogicalBlock m).ket b v)) := by
    intro v
    field_simp [nX_ne_zero m]
  have h' : (surfaceLogicalBlock m).ket a w * (surfaceLogicalBlock m).ket (a + b) r =
      (nX m)⁻¹ * (nX m)⁻¹ * ((nX m * (surfaceLogicalBlock m).ket a w) *
        (nX m * (surfaceLogicalBlock m).ket (a + b) r)) := by
    field_simp [nX_ne_zero m]
  rw [h, h', nX_mul_ket_apply, nX_mul_ket_apply, nX_mul_ket_apply]
  by_cases hw : w - a • surfaceXLog m ∈ (surfaceCode m).C_X
  · have e : w + r - b • surfaceXLog m =
        (r - (a + b) • surfaceXLog m) + (w - a • surfaceXLog m) := by
      funext q
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have key : ∀ a b x₁ x₂ x₃ : F2,
          x₁ + x₂ - b * x₃ = x₂ - (a + b) * x₃ + (x₁ - a * x₃) := by decide
      exact key _ _ _ _ _
    rw [e, (surfaceCode m).C_X.add_mem_iff_left hw]
  · simp [hw]

/-- The transversal CNOT is the logical CNOT of two patches. -/
theorem cnotT_tensorSum_ket (a b : F2) :
    cnotT (SurfaceQubit m) *ᵥ
        tensorSum ((surfaceLogicalBlock m).ket a) ((surfaceLogicalBlock m).ket b) =
      tensorSum ((surfaceLogicalBlock m).ket a) ((surfaceLogicalBlock m).ket (a + b)) := by
  funext u
  rw [cnotT_mulVec_apply]
  simp only [tensorSum, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact ket_mul_ket_add a b _ _

/-- **A code state of one patch is determined by its values at `0` and `X̄`**:
`χ = √|C_X| (χ(0) |0̄⟩ + χ(X̄) |1̄⟩)`. -/
theorem apply_eq_sum_ket {χ : (SurfaceQubit m → F2) → ℂ}
    (hχ : χ ∈ (surfaceCode m).toStabCode.codeSpace) (v : SurfaceQubit m → F2) :
    χ v = nX m * ∑ y : F2, (surfaceLogicalBlock m).ket y v * χ (y • surfaceXLog m) := by
  classical
  rw [Finset.mul_sum]
  have e : ∀ y : F2, nX m * ((surfaceLogicalBlock m).ket y v * χ (y • surfaceXLog m)) =
      (if v - y • surfaceXLog m ∈ (surfaceCode m).C_X then 1 else 0) * χ v := by
    intro y
    rw [← mul_assoc, nX_mul_ket_apply]
    split_ifs with h
    · rw [one_mul, one_mul]
      have := apply_add_of_mem hχ (y • surfaceXLog m) h
      rw [add_sub_cancel] at this
      exact this.symm
    · simp
  simp only [e, ← Finset.sum_mul]
  rw [show (Finset.univ : Finset F2) = {0, 1} from rfl, Finset.sum_pair (by decide), zero_smul,
    sub_zero, one_smul, coset_ind_add]
  split_ifs with hv
  · rw [one_mul]
  · rw [zero_mul, apply_eq_zero_of_not_mem hχ hv]

/-- **A code state of two patches in the encoded product basis.** -/
theorem eq_sum_tensorSum {ψ : Early.Word m → ℂ} (hψ : ψ ∈ (incoming m).codeSpace) :
    ψ = ∑ y : F2, ∑ y' : F2,
      (nX m * nX m * ψ (Sum.elim (y • surfaceXLog m) (y' • surfaceXLog m))) •
        tensorSum ((surfaceLogicalBlock m).ket y) ((surfaceLogicalBlock m).ket y') := by
  rw [mem_sumBlock_iff] at hψ
  funext u
  have h1 := apply_eq_sum_ket (hψ.1 (u ∘ Sum.inr)) (u ∘ Sum.inl)
  simp only [lslice, Sum.elim_comp_inl_inr] at h1
  rw [h1]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensorSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h2 := apply_eq_sum_ket (hψ.2 (y • surfaceXLog m)) (u ∘ Sum.inr)
  simp only [rslice] at h2
  rw [h2]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- The transversal CNOT preserves the code space of two patches. -/
theorem cnotT_mem {ψ : Early.Word m → ℂ} (hψ : ψ ∈ (incoming m).codeSpace) :
    cnotT (SurfaceQubit m) *ᵥ ψ ∈ (incoming m).codeSpace := by
  rw [eq_sum_tensorSum hψ, Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun y _ => ?_
  rw [Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun y' _ => ?_
  rw [Matrix.mulVec_smul, cnotT_tensorSum_ket]
  exact Submodule.smul_mem _ _ (tensorSum_mem_codeSpace_sumBlock
    ((surfaceLogicalBlock m).ket_mem_codeSpace _) ((surfaceLogicalBlock m).ket_mem_codeSpace _))

/-- **The ideal operation of the lattice-surgery CNOT** with control `c`, ancilla `a` and
target `t` on a register: the collapse `|φ⟩⟨a₀ X̄|` of the ancilla, the logical CNOT of
`(c, t)`, and the recorded Pauli frame `Z̄_c^{b₂} X̄_t^{b₁ + a₃}`. -/
noncomputable def cnotIdeal (c a t : Fin n) (φ : (SurfaceQubit m → F2) → ℂ)
    (a₀ b₁ b₂ a₃ : F2) : Matrix (SurfReg n m) (SurfReg n m) ℂ :=
  onPatch c (Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m)) ^ b₂.val) *
    (onPatch t (Pauli.toMatrix (Pauli.ofX (surfaceXLog m)) ^ (b₁ + a₃).val) *
      (lift c t (cnotT (SurfaceQubit m)) *
        onPatch a (vecMulVec φ (Pi.single (a₀ • surfaceXLog m) 1))))

-- SKEL unit=g17.surface_cnot size=L route=three-patch slices; surfaceCode_latticeSurgeryCNOT
/-- **The lattice-surgery CNOT on a register.** For distinct patches `c`, `a`, `t` and all
outcomes, the product of the ideal operations of the four steps (reset of `a` to `|+̄⟩`, smooth
merge of `(c, a)`, rough merge of `(a, t)`, readout of `a` with delivery of `φ`) is a nonzero
multiple of `cnotIdeal` on the register code. -/
theorem cnot_ideal_register {c a t : Fin n} (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    (φ : (SurfaceQubit m → F2) → ℂ) (a₀ b₁ b₂ a₃ : F2) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ Ψ ∈ surfRegCode n m,
      (onPatch a (vecMulVec φ (Pi.single (a₃ • surfaceXLog m) 1)) *
        (lift a t (Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask m)) b₂) *
          (lift c a (Split.parityProj m b₁) *
            onPatch a (vecMulVec (surfaceLogicalBlock m).ketPlus
              (Pi.single (a₀ • surfaceXLog m) 1))))) *ᵥ Ψ =
        κ • (cnotIdeal c a t φ a₀ b₁ b₂ a₃ *ᵥ Ψ) := by
  sorry

variable {Ω : Type*}

-- SKEL unit=g17.surface_cnot size=S route=unfold runIdeal, onPatch_left, cnot_ideal_register
/-- **The CNOT program.** Four two-patch steps on the pairs `(a, s)`, `(c, a)`, `(a, t)`,
`(a, s')` (`s`, `s'` any spectator patches) whose ideal operations on the run `ω` are the reset
of the left patch to `|+̄⟩`, the `Z̄ Z̄` parity projection, the `X̄ X̄` parity projection and the
readout of the left patch with delivery of `φ`: the composite ideal operation of the lifted
program is a nonzero multiple of `cnotIdeal` on the register code. -/
theorem cnot_program {c a t s s' : Fin n} (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    (has : a ≠ s) (has' : a ≠ s')
    (g₁ g₂ g₃ g₄ : Step Ω (Early.Word m) (incoming m).codeSpace)
    (φ : (SurfaceQubit m → F2) → ℂ) (a₀ b₁ b₂ a₃ : F2) (ω : Ω)
    (h₁ : g₁.ideal ω = onL (vecMulVec (surfaceLogicalBlock m).ketPlus
      (Pi.single (a₀ • surfaceXLog m) 1)))
    (h₂ : g₂.ideal ω = Split.parityProj m b₁)
    (h₃ : g₃.ideal ω = Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask m)) b₂)
    (h₄ : g₄.ideal ω = onL (vecMulVec φ (Pi.single (a₃ • surfaceXLog m) 1))) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ Ψ ∈ surfRegCode n m,
      Step.runIdeal (([⟨a, s, has, g₁⟩, ⟨c, a, hca, g₂⟩, ⟨a, t, hat, g₃⟩, ⟨a, s', has', g₄⟩] :
        List (PairStep Ω n m)).map PairStep.lift) ω *ᵥ Ψ =
        κ • (cnotIdeal c a t φ a₀ b₁ b₂ a₃ *ᵥ Ψ) := by
  sorry

end SurfaceComputation
