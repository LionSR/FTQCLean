/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.SrcTeleport

/-!
# The logical Hadamard as a lattice-surgery program with one ancilla

The Hadamard is, up to a phase, `√X S √X`. Each factor is teleported into the data qubit `x`
through an ancilla prepared in `|Y⟩`:

* `√X` (twice): reset the ancilla to `|Y⟩`, measure `X_x X_a`, read the ancilla in the `Z`
  basis (the destructive readout of the next reset);
* `S`: reset the ancilla to `|Y⟩`, measure `Z_x Z_a`, then `X_a`;

and the ancilla ends in `|0⟩`. `hadProg x` is this program of eight steps on the qubits
`Option κ` (the ancilla is `none`). `hadProg_tens`: for every word of records, the program sends
`φ ⊗ |0⟩` to a multiple of `(X^a Z^b H_x φ) ⊗ |0⟩`, the Pauli frame `(a, b) = hadFrame x l`
depending on the records only.

This replaces the transversal Hadamard followed by the rotation of the patch (Section 17.3.4)
by the injection of `|Y⟩` states, which the same section uses for the phase gate.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.4 (Figure 17.24; the phase gate by `|Y⟩` injection).
-/

open Finset Matrix

namespace SurfaceComputation

open LogicalCompile

variable {κ : Type}

/-- **The logical Hadamard on `x` as a program with the ancilla `none`**: `√X`, `S`, `√X`, each
teleported through a fresh `|Y⟩` on the ancilla, then the ancilla reset to `|0⟩`. -/
def hadProg (x : κ) : List (GInstr (Option κ)) :=
  [ug (.prep none .stateY), ug (.mxx (some x) none), ug (.prep none .stateY),
    ug (.mzz (some x) none), ug (.mx none), ug (.prep none .stateY),
    ug (.mxx (some x) none), ug (.prep none .zero)]

/-- The program of the Hadamard has eight steps. -/
@[simp] theorem length_hadProg (x : κ) : (hadProg x).length = 8 := rfl

variable [Fintype κ] [DecidableEq κ]

/-- `X^a Z^b` squares to the sign `(-1)^{a b}`. -/
theorem pauliAt_mulVec_pauliAt (o : κ) (a b : F2) (ψ : (κ → F2) → ℂ) :
    pauliAt o a b *ᵥ (pauliAt o a b *ᵥ ψ) = sgn (a * b) • ψ := by
  funext u
  have hu : u + Pi.single o a + Pi.single o a = u := by
    rw [add_assoc, ← Pi.single_add, F2.add_self, Pi.single_zero, add_zero]
  rw [pauliAt_mulVec, pauliAt_mulVec, hu, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  congr 1
  simp only [Pi.add_apply, Pi.single_eq_same]
  generalize u o = y
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp [sgn, show (1 : F2) + 1 = 0 from rfl]

/-- **The measurement of `X_q X_a` followed by the reset of the ancilla**: measuring `X_q X_a`
with outcome `b`, then reading the ancilla in the `Z` basis with outcome `c` and resetting it to
`s`, acts on the data as `(μ(c) + (-1)^b μ(c + 1) X_q) / 2`. -/
theorem teleport_xdiag_tens (q : κ) (μ s : F2 → ℂ) (b c : F2) (ψ : (κ → F2) → ℂ) :
    resetOp none s c *ᵥ (xProj (Pi.single (some q) 1 + Pi.single none 1) b *ᵥ tens ψ μ) =
      tens ((2 : ℂ)⁻¹ • (μ c • ψ + (sgn b * μ (c + 1)) • (flipOp (Pi.single q 1) *ᵥ ψ))) s := by
  funext u
  have h1 : (fun i => (Function.update u none c + (Pi.single (some q) 1 + Pi.single none 1) :
      Option κ → F2) (some i)) = (fun i => u (some i)) + Pi.single q 1 := by
    funext i
    by_cases hi : i = q
    · subst hi; simp
    · simp [hi]
  have h0 : (fun i => Function.update u none c (some i)) = fun i => u (some i) := by
    funext i; simp
  simp only [resetOp_mulVec, xProj_mulVec, tens, h0, h1, neg_one_pow_val]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, flipOp_mulVec, Function.update_self,
    Pi.single_eq_same, Pi.single_eq_of_ne (Option.some_ne_none q).symm, zero_add]
  ring

-- SKEL unit=g17.had_compose size=L route=unfold `progProd` over the eight steps (`List.ofFn_succ`,
--   `progOp`, `ug`, `LInstr.kraus`, `Matrix.mulVec_mulVec`); step 0 `resetOp_none_tens` (zero
--   unless `l 0 = 0`); steps 1-2 and 6-7 `teleport_xdiag_tens`, steps 3-4 `teleport_tens`, step 5
--   `resetOp_none_tens`; `ketY = (1, i)/√2` (`stateY_vec_apply`) makes the three data operators
--   `√X`, `S`, `√X` up to Paulis and scalars; the frame found numerically is
--   `(1 + l 3 + l 4 + l 6 + l 7, 1 + l 1 + l 2 + l 3 + l 4)`; finish by `funext` and cases on
--   the bits of the data qubit `x` (`hadamard_mulVec`, `pauliAt_mulVec`)
/-- **The program of the Hadamard on product states**: for every word of records `l` there are a
Pauli frame and a scalar such that the program sends `φ ⊗ |0⟩` to the scalar times
`(X^a Z^b H_x φ) ⊗ |0⟩`. The scalar is zero for the records of probability zero. -/
theorem hadProg_tens (x : κ) (l : Fin (hadProg x).length → F2) :
    ∃ fr : F2 × F2, ∃ c : ℂ, ∀ φ : (κ → F2) → ℂ,
      progProd (hadProg x) l *ᵥ tens φ (Pi.single 0 1) =
        c • tens (pauliAt x fr.1 fr.2 *ᵥ (Clifford.hadamard x *ᵥ φ)) (Pi.single 0 1) := by
  sorry

/-- **The Pauli frame of the Hadamard program** for the word of records `l`. -/
noncomputable def hadFrame (x : κ) (l : Fin (hadProg x).length → F2) : F2 × F2 :=
  (hadProg_tens x l).choose

/-- The defining property of the Pauli frame. -/
theorem hadFrame_spec (x : κ) (l : Fin (hadProg x).length → F2) :
    ∃ c : ℂ, ∀ φ : (κ → F2) → ℂ,
      progProd (hadProg x) l *ᵥ tens φ (Pi.single 0 1) =
        c • tens (pauliAt x (hadFrame x l).1 (hadFrame x l).2 *ᵥ (Clifford.hadamard x *ᵥ φ))
          (Pi.single 0 1) :=
  (hadProg_tens x l).choose_spec

end SurfaceComputation
