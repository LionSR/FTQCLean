/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.SrcRunRound

/-!
# Logical steps of the distillation rounds: CNOT by merges and gate teleportation

The rounds of Section 17.3.5 use two logical steps made of lattice-surgery instructions.

* `cnot_by_merges`: the CNOT of Section 17.3.4: an ancilla reset to `|+⟩`, the measurements
  of `Z_c Z_a`, `X_a X_t` and `Z_a`; on states with the ancilla in `|0⟩` it acts as the CNOT
  from `c` to `t` up to a Pauli frame on `c` and `t` fixed by the outcomes, the ancilla left in
  the measured basis state.
* `teleport_diag`: a diagonal gate teleported from an input state `w` on the qubit `i` into the
  qubit `q` by the measurements of `Z_q Z_i` and `X_i`: the gate `diag (w (· + b₁))` up to
  `Z_q^{b₂}`. With `w = |T⟩` it is `T` or `T†` (Protocol 13.2), with `w = |Y⟩` it is `S` or
  `S†`, and with an arbitrary state it is an arbitrary diagonal operator, which is what makes a
  bad input a local error on `q`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Sections 17.3.4 (CNOT by lattice surgery) and 13.3 (gate teleportation in Protocol 13.2).
-/

open Finset Matrix

namespace SurfaceComputation

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The CNOT from `c` to `t` on the logical qubits. -/
def cnotOp (c t : A) : Matrix (A → F2) (A → F2) ℂ :=
  Matrix.of fun u u' => if u = Function.update u' t (u' t + u' c) then 1 else 0

/-- The diagonal operator `d (u_q)` on the qubit `q`. -/
def diagAt (q : A) (d : F2 → ℂ) : Matrix (A → F2) (A → F2) ℂ :=
  Matrix.diagonal fun u => d (u q)

/-- The state `v` on the qubit `i` next to the state `ψ` of the other qubits (read with the
qubit `i` set to `0`). -/
def attach (i : A) (v : F2 → ℂ) (ψ : (A → F2) → ℂ) : (A → F2) → ℂ :=
  fun u => v (u i) * ψ (Function.update u i 0)

/-- The `X` basis state `|±_b⟩ = (|0⟩ + (-1)^b |1⟩) / √2`. -/
noncomputable def xKet (b : F2) : F2 → ℂ :=
  fun a => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (b.val * a.val)

-- SKEL unit=g17.src_rounds size=M route=expand zProj, xProj on basis states; Pauli frame by cases
/-- **The CNOT by lattice surgery**: with the ancilla `a` in `|0⟩`, the reset of `a` to `|+⟩`
and the measurements of `Z_c Z_a`, `X_a X_t`, `Z_a` act as the CNOT from `c` to `t` up to a
Pauli frame `X_t^x Z_c^z` fixed by the outcomes, the ancilla left in `|b₃⟩`. -/
theorem cnot_by_merges (c a t : A) (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    (b₁ b₂ b₃ : F2) : ∃ x z : F2, ∀ ψ : (A → F2) → ℂ, ∃ κ : ℂ,
      (LInstr.mz a).kraus b₃ *ᵥ ((LInstr.mxx a t).kraus b₂ *ᵥ ((LInstr.mzz c a).kraus b₁ *ᵥ
        ((LInstr.prep a PrepState.plus).kraus 0 *ᵥ attach a (Pi.single 0 1) ψ))) =
      κ • attach a (Pi.single b₃ 1)
        (pauliAt t x 0 *ᵥ (pauliAt c 0 z *ᵥ (cnotOp c t *ᵥ ψ))) := by
  sorry

-- SKEL unit=g17.src_rounds size=S route=expand zProj, xProj on attach; collect the sign of b₁ b₂
/-- **Teleportation of a diagonal gate**: with the state `w` on the qubit `i`, the measurements
of `Z_q Z_i` (outcome `b₁`) and `X_i` (outcome `b₂`) apply `Z_q^{b₂} diag (w (· + b₁))` to
`q`, the qubit `i` left in `|±_{b₂}⟩`. -/
theorem teleport_diag (q i : A) (hqi : q ≠ i) (w : F2 → ℂ) (b₁ b₂ : F2)
    (ψ : (A → F2) → ℂ) : ∃ κ : ℂ,
      (LInstr.mx i).kraus b₂ *ᵥ ((LInstr.mzz q i).kraus b₁ *ᵥ attach i w ψ) =
      κ • attach i (xKet b₂) (pauliAt q 0 b₂ *ᵥ (diagAt q (fun a => w (a + b₁)) *ᵥ ψ)) := by
  sorry

end SurfaceComputation
