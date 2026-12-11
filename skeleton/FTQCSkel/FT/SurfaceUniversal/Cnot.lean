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

variable {n m : ℕ}

-- SKEL unit=g17.surface_cnot size=S route=the sum has one term v = (u.inl, u.inl + u.inr)
/-- The transversal CNOT is the logical CNOT of two patches. -/
theorem cnotT_tensorSum_ket (a b : F2) :
    cnotT (SurfaceQubit m) *ᵥ
        tensorSum ((surfaceLogicalBlock m).ket a) ((surfaceLogicalBlock m).ket b) =
      tensorSum ((surfaceLogicalBlock m).ket a) ((surfaceLogicalBlock m).ket (a + b)) := by
  sorry

-- SKEL unit=g17.surface_cnot size=S route=cnotT conjugates stabilizer pairs to stabilizer pairs
/-- The transversal CNOT preserves the code space of two patches. -/
theorem cnotT_mem {ψ : Early.Word m → ℂ} (hψ : ψ ∈ (incoming m).codeSpace) :
    cnotT (SurfaceQubit m) *ᵥ ψ ∈ (incoming m).codeSpace := by
  sorry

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
