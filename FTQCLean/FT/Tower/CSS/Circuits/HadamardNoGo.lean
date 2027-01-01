/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TableauSim
import Mathlib.Algebra.Ring.BooleanRing

/-!
# The two-bit model does not extend to the Hadamard gate

`FTQCLean.FT.Tower.CSS.Circuits.BornBridge` proves that the two-bit sampling model of
`FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit` is the Born rule for CSS circuits (preparations,
`CNOT`, waits, `Z` and `X` measurements). The natural extension to the full Clifford group lets a
qubit carry its point `(x, z)` of phase space and a Hadamard gate exchange `x` and `z` (a symplectic
frame instead of two decoupled ones). This file shows, on a two-qubit circuit, that this extension
is
**not** quantum mechanics, so that a fault-tolerance proof for circuits with transversal `H` (and
`S`) cannot reuse the sampling semantics with a symplectic frame: it must work with the Born rule
(for instance through the stabilizer simulation `StabCircuit.sim`) and Pauli frames relative to
the ideal run.

## The circuit

On `|00⟩`: `H₀`, `CNOT₀₁`, `H₀`, `CNOT₁₀`, `H₀`, then `X` measurements of both qubits
(`CSSTower.hCircuit`). It prepares `(|00⟩ - |11⟩)/√2`, stabilized by `-X₀X₁`, so that the two `X`
outcomes always differ.

* **Born rule** (`CSSTower.born_hCircuit_eq`): the branch of equal outcomes has probability `0`,
  computed by the tableau simulator (`SimTableau.tabSim`, by kernel reduction) and the
  Gottesman–Knill theorem `SimTableau.gottesman_knill_zero`.
* **Two-bit model with `H` exchanging `x` and `z`** (`CSSTower.twoBitH`), started at `(0, z₀)`
  (which is `|00⟩` for every initial frame `z₀`, `CSSTower.sum_ppoB_zero`): the two outcomes are
  always equal (`CSSTower.twoBitH_eq`).

`CSSTower.hadamard_swap_not_born` states both. (The reason: the product `X₀X₁Z₀Z₁` of two
stabilizers is `-Y₀Y₁`, and its sign is invisible to the two bits.)

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 6.1 (Clifford gates) and 6.2 (Theorem 6.7).
-/

open Matrix Pauli

namespace CSSTower

/-- The two-qubit circuit `H₀`, `CNOT₀₁`, `H₀`, `CNOT₁₀`, `H₀`, then the `X` measurements of
both qubits. -/
def hCircuit : StabCircuit (Fin 2) :=
  .gate (.H 0) <| .gate (.CNOT 0 1 (by decide)) <| .gate (.H 0) <|
    .gate (.CNOT 1 0 (by decide)) <| .gate (.H 0) <|
      .measure (X 0) fun _ => .measure (X 1) fun _ => .done

theorem hCircuit_measHermitian : hCircuit.MeasHermitian :=
  ⟨isHermitian_X 0, fun _ => ⟨isHermitian_X 1, fun _ => trivial⟩⟩

/-- The basis state `|00⟩` is fixed by the `Z` operators. -/
theorem single_zero_mem_fixedSpace :
    (Pi.single 0 1 : (Fin 2 → F2) → ℂ) ∈ fixedSpace (Set.range (Z : Fin 2 → Pauli (Fin 2))) := by
  rintro _ ⟨j, rfl⟩
  funext t
  rw [Matrix.mulVec_single_one, Matrix.col_apply, toMatrix_Z_apply]
  by_cases h : t = 0
  · subst h
    simp
  · simp [h]

/-- **The Born rule for the circuit**: on `|00⟩`, the branch in which both `X` measurements give
the outcome `(-1)^b` has probability `0`. -/
theorem born_hCircuit_eq (b : F2) :
    star (StabCircuit.branchOp hCircuit [b, b] *ᵥ Pi.single 0 1) ⬝ᵥ
      (StabCircuit.branchOp hCircuit [b, b] *ᵥ Pi.single 0 1) = 0 := by
  rw [(SimTableau.gottesman_knill_zero hCircuit hCircuit_measHermitian [b, b]
    single_zero_mem_fixedSpace).1]
  have h : (SimTableau.tabSim hCircuit (SimTableau.zero 2) [b, b]).val.1 = 0 := by
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> decide +kernel
  rw [h, Rat.cast_zero, zero_mul]

/-- The Hadamard gate on the qubit `q` in the two-bit model with a symplectic frame: it exchanges
the bits `x_q` and `z_q`. -/
def hswap (q : Fin 2) (s : (Fin 2 → Bool) × (Fin 2 → Bool)) : (Fin 2 → Bool) × (Fin 2 → Bool) :=
  (Function.update s.1 q (s.2 q), Function.update s.2 q (s.1 q))

/-- The `CNOT` from `c` to `t` in the two-bit model (as in `CSSTower.step`): `x_t += x_c`,
`z_c += z_t`. -/
def cxz (c t : Fin 2) (s : (Fin 2 → Bool) × (Fin 2 → Bool)) : (Fin 2 → Bool) × (Fin 2 → Bool) :=
  (Function.update s.1 t (s.1 t + s.1 c), Function.update s.2 c (s.2 c + s.2 t))

/-- **The circuit in the two-bit model with `H` exchanging `x` and `z`**, from the point
`(0, z₀)`; the outcome of the `X` measurement of `q` is the bit `z_q` of the final point. -/
def twoBitH (z₀ : Fin 2 → Bool) : (Fin 2 → Bool) × (Fin 2 → Bool) :=
  hswap 0 (cxz 1 0 (hswap 0 (cxz 0 1 (hswap 0 (0, z₀)))))

/-- In the two-bit model with `H`, the two `X` outcomes are always equal. -/
theorem twoBitH_eq (z₀ : Fin 2 → Bool) : (twoBitH z₀).2 0 = (twoBitH z₀).2 1 := by
  have h : z₀ = ![z₀ 0, z₀ 1] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  generalize z₀ 0 = a, z₀ 1 = b
  revert a b
  decide

/-- **The two-bit model with a Hadamard gate exchanging `x` and `z` is not the Born rule**: on
the circuit `CSSTower.hCircuit` it predicts equal `X` outcomes for every initial frame, while
quantum mechanics gives equal outcomes with probability `0`. -/
theorem hadamard_swap_not_born :
    (∀ z₀ : Fin 2 → Bool, (twoBitH z₀).2 0 = (twoBitH z₀).2 1) ∧
      ∀ b : F2, star (StabCircuit.branchOp hCircuit [b, b] *ᵥ Pi.single 0 1) ⬝ᵥ
        (StabCircuit.branchOp hCircuit [b, b] *ᵥ Pi.single 0 1) = 0 :=
  ⟨twoBitH_eq, born_hCircuit_eq⟩

end CSSTower
