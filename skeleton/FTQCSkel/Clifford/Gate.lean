/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Clifford.PauliAut
import FTQCLean.Pauli.Tensor
/-!
# The standard Clifford gates acting on the Pauli group

The Hadamard gate, the phase gate `R_{π/4}`, the controlled-NOT, the controlled-`Z` and the
swap, as phase-fixing automorphisms of the Pauli group: their action by conjugation, with all
signs, given by explicit computable formulas on the normal form `i^k X^x Z^z`. This file does
not mention matrices; that the gate matrices induce these automorphisms is proved in
`FTQCSkel.Clifford.Matrix.Gates`.

Conventions (Gottesman, Section 6.1.3). `Y = iXZ`. The Hadamard gate exchanges `X` and `Z` and
sends `Y` to `-Y`. The phase gate `R_{π/4}` sends `X ↦ Y`, `Y ↦ -X`, `Z ↦ Z`. The gate
`CNOT c t` with control `c` and target `t` sends `X_c ↦ X_c X_t`, `Z_t ↦ Z_c Z_t` and fixes
`X_t`, `Z_c`. The controlled-`Z` sends `X_a ↦ X_a Z_b`, `X_b ↦ Z_a X_b` and fixes `Z_a`, `Z_b`.

Source: Gottesman, Section 6.1.3 (eqs. (6.5) to (6.24)) and Section 6.1.4 (eqs. (6.79) to
(6.82)).

## Main definitions

* `Pauli.hadamardFun`, `Pauli.phaseFun`, `Pauli.cnotFun`, `Pauli.czFun`: the actions on normal
  forms, computable.
* `PauliAut.hadamard`, `PauliAut.phaseGate`, `PauliAut.cnot`, `PauliAut.cz`, `PauliAut.perm`,
  `PauliAut.swap`: the gates as elements of `PauliAut ι`.
* `Symp.hadamardMatrix`, `Symp.phaseMatrix`, `Symp.cnotMatrix`, `Symp.czMatrix`: their binary
  symplectic matrices.

## Main statements

* The conjugation tables: `PauliAut.hadamard_X`, `PauliAut.phaseGate_X`, `PauliAut.cnot_X_control`
  and their companions.
* `PauliAut.phaseGate_mul_phaseGate`: the square of the phase gate is conjugation by `Z`.
* `PauliAut.cz_eq`, `PauliAut.swap_eq`: the controlled-`Z` and the swap from Hadamard gates and
  controlled-NOT gates.
* `PauliAut.symplecticMatrix_hadamard` and companions: the symplectic matrices of the gates.
-/

open Matrix

namespace Pauli

variable {ι : Type*} [DecidableEq ι]

/-- The action of the Hadamard gate on qubit `j` on a Pauli operator in normal form: it
exchanges the `x` and `z` bits at `j` and multiplies by `-1` when both are set
(`H X H = Z`, `H Z H = X`, `H Y H = -Y`; Gottesman, eq. (6.6), p. 89). -/
def hadamardFun (j : ι) (P : Pauli ι) : Pauli ι :=
  ⟨Function.update P.x j (P.z j), Function.update P.z j (P.x j),
    P.phase + F2.toPhase (P.x j * P.z j)⟩

/-- The action of the phase gate `R_{π/4}` on qubit `j` on a Pauli operator in normal form: it
adds the `x` bit at `j` to the `z` bit at `j` and multiplies by `i` when the `x` bit is set
(`X ↦ Y = iXZ`, `Z ↦ Z`, hence `Y ↦ -X`; Gottesman, eq. (6.9), p. 89). -/
def phaseFun (j : ι) (P : Pauli ι) : Pauli ι :=
  ⟨P.x, Function.update P.z j (P.z j + P.x j), P.phase + ((P.x j).val : ZMod 4)⟩

/-- The action of the inverse of the phase gate on qubit `j`: `X ↦ -Y`, `Z ↦ Z`. -/
def phaseInvFun (j : ι) (P : Pauli ι) : Pauli ι :=
  ⟨P.x, Function.update P.z j (P.z j + P.x j), P.phase - ((P.x j).val : ZMod 4)⟩

/-- The action of the controlled-NOT with control `c` and target `t` on a Pauli operator in
normal form: the `x` bit of the control is added to the `x` bit of the target and the `z` bit of
the target to the `z` bit of the control; no sign appears in the normal form `i^k X^x Z^z`
(Gottesman, eq. (6.12), p. 89). It is an automorphism only for `c ≠ t`. -/
def cnotFun (c t : ι) (P : Pauli ι) : Pauli ι :=
  ⟨Function.update P.x t (P.x t + P.x c), Function.update P.z c (P.z c + P.z t), P.phase⟩

/-- The action of the controlled-`Z` on qubits `a ≠ b` on a Pauli operator in normal form: the
`x` bit of each qubit is added to the `z` bit of the other, with a sign `-1` when both `x` bits
are set (`X ⊗ X ↦ Y ⊗ Y`). -/
def czFun (a b : ι) (P : Pauli ι) : Pauli ι :=
  ⟨P.x, Function.update (Function.update P.z a (P.z a + P.x b)) b (P.z b + P.x a),
    P.phase + F2.toPhase (P.x a * P.x b)⟩

theorem hadamardFun_hadamardFun (j : ι) (P : Pauli ι) : hadamardFun j (hadamardFun j P) = P := by
  ext i
  · by_cases h : i = j <;> simp [hadamardFun, h]
  · by_cases h : i = j <;> simp [hadamardFun, h]
  · simp [hadamardFun, add_assoc, mul_comm]

theorem phaseInvFun_phaseFun (j : ι) (P : Pauli ι) : phaseInvFun j (phaseFun j P) = P := by
  ext i
  · rfl
  · by_cases h : i = j <;> simp [phaseInvFun, phaseFun, h, add_assoc, CharTwo.add_self_eq_zero]
  · simp [phaseInvFun, phaseFun]

theorem phaseFun_phaseInvFun (j : ι) (P : Pauli ι) : phaseFun j (phaseInvFun j P) = P := by
  ext i
  · rfl
  · by_cases h : i = j <;> simp [phaseInvFun, phaseFun, h, add_assoc, CharTwo.add_self_eq_zero]
  · simp [phaseInvFun, phaseFun]

theorem cnotFun_cnotFun {c t : ι} (h : c ≠ t) (P : Pauli ι) :
    cnotFun c t (cnotFun c t P) = P := by
  ext i
  · by_cases hi : i = t <;>
      simp [cnotFun, hi, h, add_assoc, CharTwo.add_self_eq_zero]
  · by_cases hi : i = c <;>
      simp [cnotFun, hi, h.symm, add_assoc, CharTwo.add_self_eq_zero]
  · rfl

theorem czFun_czFun {a b : ι} (h : a ≠ b) (P : Pauli ι) : czFun a b (czFun a b P) = P := by
  ext i
  · rfl
  · by_cases ha : i = a <;> by_cases hb : i = b <;>
      simp_all [czFun, add_assoc, CharTwo.add_self_eq_zero]
  · simp [czFun, add_assoc]

theorem hadamardFun_scalar (j : ι) (k : ZMod 4) :
    hadamardFun j (scalar k : Pauli ι) = scalar k := by
  ext i
  · by_cases h : i = j <;> simp [hadamardFun, h]
  · by_cases h : i = j <;> simp [hadamardFun, h]
  · simp [hadamardFun]

theorem phaseFun_scalar (j : ι) (k : ZMod 4) : phaseFun j (scalar k : Pauli ι) = scalar k := by
  ext i
  · rfl
  · by_cases h : i = j <;> simp [phaseFun, h]
  · simp [phaseFun]

theorem cnotFun_scalar (c t : ι) (k : ZMod 4) : cnotFun c t (scalar k : Pauli ι) = scalar k := by
  ext i
  · by_cases h : i = t <;> simp [cnotFun, h]
  · by_cases h : i = c <;> simp [cnotFun, h]
  · rfl

theorem czFun_scalar (a b : ι) (k : ZMod 4) : czFun a b (scalar k : Pauli ι) = scalar k := by
  ext i
  · rfl
  · by_cases ha : i = a <;> by_cases hb : i = b <;> simp [czFun, ha, hb]
  · simp [czFun]

variable [Fintype ι]

private theorem update_dotProduct_update (a b : ι → F2) (i j : ι) (u v : F2) :
    Function.update a i u ⬝ᵥ Function.update b j v =
      a ⬝ᵥ b + a j * (v - b j) + (u - a i) * b i +
        if i = j then (u - a i) * (v - b j) else 0 := by
  have ha : Function.update a i u = a + Pi.single i (u - a i) := by
    ext l; by_cases h : l = i <;> simp [h]
  have hb : Function.update b j v = b + Pi.single j (v - b j) := by
    ext l; by_cases h : l = j <;> simp [h]
  rw [ha, hb, add_dotProduct, dotProduct_add, dotProduct_add, single_dotProduct,
    dotProduct_single, single_dotProduct, Pi.single_apply]
  split_ifs <;> ring

theorem hadamardFun_mul (j : ι) (P Q : Pauli ι) :
    hadamardFun j (P * Q) = hadamardFun j P * hadamardFun j Q := by
  ext i
  · by_cases h : i = j <;> simp [hadamardFun, h]
  · by_cases h : i = j <;> simp [hadamardFun, h]
  · change P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) +
        F2.toPhase ((P.x j + Q.x j) * (P.z j + Q.z j)) =
      P.phase + F2.toPhase (P.x j * P.z j) + (Q.phase + F2.toPhase (Q.x j * Q.z j)) +
        F2.toPhase (Function.update P.z j (P.x j) ⬝ᵥ Function.update Q.x j (Q.z j))
    rw [update_dotProduct_update]
    simp only [↓reduceIte]
    generalize P.z ⬝ᵥ Q.x = d
    generalize P.x j = a; generalize P.z j = b; generalize Q.x j = a'; generalize Q.z j = b'
    generalize P.phase = k; generalize Q.phase = k'
    revert d a b a' b' k k'; decide

/-- Updating one coordinate of the left factor of a dot product. -/
private theorem update_dotProduct (a b : ι → F2) (i : ι) (u : F2) :
    Function.update a i u ⬝ᵥ b = a ⬝ᵥ b + (u - a i) * b i := by
  have h := update_dotProduct_update a b i i u (b i)
  rw [Function.update_eq_self] at h
  rw [h]; simp

/-- The action of the phase gate on normal forms is multiplicative (Gottesman, eq. (6.9),
p. 89, extended to all Pauli operators). -/
theorem phaseFun_mul (j : ι) (P Q : Pauli ι) :
    phaseFun j (P * Q) = phaseFun j P * phaseFun j Q := by
  ext i
  · rfl
  · by_cases h : i = j <;> simp [phaseFun, h]; ring
  · change P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) + ((P.x j + Q.x j).val : ZMod 4) =
      P.phase + ((P.x j).val : ZMod 4) + (Q.phase + ((Q.x j).val : ZMod 4)) +
        F2.toPhase (Function.update P.z j (P.z j + P.x j) ⬝ᵥ Q.x)
    rw [update_dotProduct]
    generalize P.z ⬝ᵥ Q.x = d
    generalize P.x j = a; generalize P.z j = b; generalize Q.x j = a'
    generalize P.phase = k; generalize Q.phase = k'
    revert d a b a' k k'; decide

theorem cnotFun_mul {c t : ι} (h : c ≠ t) (P Q : Pauli ι) :
    cnotFun c t (P * Q) = cnotFun c t P * cnotFun c t Q := by
  ext i
  · by_cases hi : i = t <;> simp [cnotFun, hi]; ring
  · by_cases hi : i = c <;> simp [cnotFun, hi]; ring
  · change P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) =
      P.phase + Q.phase + F2.toPhase (Function.update P.z c (P.z c + P.z t) ⬝ᵥ
        Function.update Q.x t (Q.x t + Q.x c))
    rw [update_dotProduct_update]
    simp only [h, ↓reduceIte]
    congr 2
    generalize P.z ⬝ᵥ Q.x = d
    generalize P.z t = a; generalize Q.x c = a'; generalize P.z c = b; generalize Q.x t = b'
    revert d a b a' b'; decide

/-- The action of the controlled-`Z` on normal forms is multiplicative (Gottesman, eq. (6.18),
p. 90, extended to all Pauli operators). -/
theorem czFun_mul {a b : ι} (h : a ≠ b) (P Q : Pauli ι) :
    czFun a b (P * Q) = czFun a b P * czFun a b Q := by
  ext i
  · rfl
  · by_cases ha : i = a <;> by_cases hb : i = b <;> simp [czFun, ha, hb, h] <;> ring
  · change P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) +
        F2.toPhase ((P.x a + Q.x a) * (P.x b + Q.x b)) =
      P.phase + F2.toPhase (P.x a * P.x b) + (Q.phase + F2.toPhase (Q.x a * Q.x b)) +
        F2.toPhase (Function.update (Function.update P.z a (P.z a + P.x b)) b (P.z b + P.x a) ⬝ᵥ
          Q.x)
    rw [update_dotProduct, update_dotProduct, Function.update_of_ne h.symm]
    generalize P.z ⬝ᵥ Q.x = d
    generalize P.x a = xa; generalize P.x b = xb; generalize Q.x a = ya; generalize Q.x b = yb
    generalize P.z a = za; generalize P.z b = zb
    generalize P.phase = k; generalize Q.phase = k'
    revert d xa xb ya yb za zb k k'; decide

end Pauli

namespace PauliAut

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hadamard gate on qubit `j`, acting on the Pauli group by conjugation (Gottesman,
eqs. (6.5) and (6.6), p. 89). -/
def hadamard (j : ι) : PauliAut ι :=
  mk { toFun := hadamardFun j
       invFun := hadamardFun j
       left_inv := hadamardFun_hadamardFun j
       right_inv := hadamardFun_hadamardFun j
       map_mul' := hadamardFun_mul j }
    (hadamardFun_scalar j)

/-- The phase gate `R_{π/4}` on qubit `j`, acting on the Pauli group by conjugation (Gottesman,
eqs. (6.8) and (6.9), p. 89). -/
def phaseGate (j : ι) : PauliAut ι :=
  mk { toFun := phaseFun j
       invFun := phaseInvFun j
       left_inv := phaseInvFun_phaseFun j
       right_inv := phaseFun_phaseInvFun j
       map_mul' := phaseFun_mul j }
    (phaseFun_scalar j)

/-- The controlled-NOT gate with control `c` and target `t ≠ c`, acting on the Pauli group by
conjugation (Gottesman, eqs. (6.11) and (6.12), p. 89). -/
def cnot (c t : ι) (h : c ≠ t) : PauliAut ι :=
  mk { toFun := cnotFun c t
       invFun := cnotFun c t
       left_inv := cnotFun_cnotFun h
       right_inv := cnotFun_cnotFun h
       map_mul' := cnotFun_mul h }
    (cnotFun_scalar c t)

/-- The controlled-`Z` gate on the qubits `a ≠ b`, acting on the Pauli group by conjugation
(Gottesman, eq. (6.18), p. 90). -/
def cz (a b : ι) (h : a ≠ b) : PauliAut ι :=
  mk { toFun := czFun a b
       invFun := czFun a b
       left_inv := czFun_czFun h
       right_inv := czFun_czFun h
       map_mul' := czFun_mul h }
    (czFun_scalar a b)

/-- A permutation of the qubits, acting on the Pauli group. -/
def perm (e : Equiv.Perm ι) : PauliAut ι :=
  mk (GenPauli.reindex e) fun _ => rfl

/-- The swap of the qubits `a` and `b`, acting on the Pauli group (Gottesman, eq. (6.19),
p. 90). -/
def swap (a b : ι) : PauliAut ι := perm (Equiv.swap a b)

@[simp] theorem hadamard_apply (j : ι) (P : Pauli ι) : hadamard j P = hadamardFun j P := rfl

@[simp] theorem phaseGate_apply (j : ι) (P : Pauli ι) : phaseGate j P = phaseFun j P := rfl

@[simp] theorem cnot_apply (c t : ι) (h : c ≠ t) (P : Pauli ι) : cnot c t h P = cnotFun c t P :=
  rfl

@[simp] theorem cz_apply (a b : ι) (h : a ≠ b) (P : Pauli ι) : cz a b h P = czFun a b P := rfl

omit [DecidableEq ι] in
@[simp] theorem perm_apply (e : Equiv.Perm ι) (P : Pauli ι) :
    perm e P = GenPauli.reindex e P := rfl

/-! ### The conjugation tables -/

/-- `H X H† = Z` (Gottesman, eq. (6.6), p. 89). -/
theorem hadamard_X (j : ι) : hadamard j (X j) = Z j := by
  ext i
  · by_cases h : i = j <;> simp [hadamardFun, h]
  · by_cases h : i = j <;> simp [hadamardFun, h]
  · simp [hadamardFun]

/-- `H Z H† = X` (Gottesman, eq. (6.6), p. 89). -/
theorem hadamard_Z (j : ι) : hadamard j (Z j) = X j := by
  ext i
  · by_cases h : i = j <;> simp [hadamardFun, h]
  · by_cases h : i = j <;> simp [hadamardFun, h]
  · simp [hadamardFun]

/-- `H Y H† = -Y` (Gottesman, eq. (6.6), p. 89). -/
theorem hadamard_Y (j : ι) : hadamard j (Y j) = -Y j := by
  ext i
  · by_cases h : i = j <;> simp [hadamardFun, h]
  · by_cases h : i = j <;> simp [hadamardFun, h]
  · simp [hadamardFun]

/-- The Hadamard gate on qubit `j` fixes the Pauli operators that act trivially on `j`. -/
theorem hadamard_apply_of_eq_zero (j : ι) {P : Pauli ι} (hx : P.x j = 0) (hz : P.z j = 0) :
    hadamard j P = P := by
  ext i
  · by_cases h : i = j <;> simp [hadamardFun, h, hx, hz]
  · by_cases h : i = j <;> simp [hadamardFun, h, hx, hz]
  · simp [hadamardFun, hx]

/-- `R_{π/4} X R_{π/4}† = Y` (Gottesman, eq. (6.9), p. 89). -/
theorem phaseGate_X (j : ι) : phaseGate j (X j) = Y j := by
  ext i
  · rfl
  · by_cases h : i = j <;> simp [phaseFun, h]
  · change (0 : ZMod 4) + (((Pi.single j (1 : F2) : ι → F2) j).val : ZMod 4) = 1
    rw [Pi.single_eq_same]
    rfl

/-- `R_{π/4} Z R_{π/4}† = Z` (Gottesman, eq. (6.9), p. 89). -/
theorem phaseGate_Z (j : ι) : phaseGate j (Z j) = Z j := by
  ext i
  · rfl
  · by_cases h : i = j <;> simp [phaseFun, h]
  · simp [phaseFun]

/-- `R_{π/4} Y R_{π/4}† = -X` (Gottesman, eq. (6.9), p. 89). -/
theorem phaseGate_Y (j : ι) : phaseGate j (Y j) = -X j := by
  ext i
  · rfl
  · by_cases h : i = j <;> simp [phaseFun, h, CharTwo.add_self_eq_zero]
  · change (1 : ZMod 4) + (((Pi.single j (1 : F2) : ι → F2) j).val : ZMod 4) = 0 + 2
    rw [Pi.single_eq_same]
    rfl

/-- The phase gate on qubit `j` fixes the Pauli operators with no `X` or `Y` on `j`. -/
theorem phaseGate_apply_of_eq_zero (j : ι) {P : Pauli ι} (hx : P.x j = 0) :
    phaseGate j P = P := by
  ext i
  · rfl
  · by_cases h : i = j <;> simp [phaseFun, h, hx]
  · simp [phaseFun, hx]

/-- `CNOT (X ⊗ I) CNOT† = X ⊗ X` (Gottesman, eq. (6.12), p. 89). -/
theorem cnot_X_control (c t : ι) (h : c ≠ t) : cnot c t h (X c) = X c * X t := by
  ext i
  · by_cases hi : i = t <;> simp [cnotFun, hi, h.symm, Pi.single_apply]
  · by_cases hi : i = c <;> simp [cnotFun, hi, h.symm]
  · simp [cnotFun]

/-- `CNOT (I ⊗ X) CNOT† = I ⊗ X` (Gottesman, eq. (6.12), p. 89). -/
theorem cnot_X_target (c t : ι) (h : c ≠ t) : cnot c t h (X t) = X t := by
  ext i
  · by_cases hi : i = t <;> simp [cnotFun, hi, h]
  · by_cases hi : i = c <;> simp [cnotFun, hi, h]
  · simp [cnotFun]

/-- `CNOT (Z ⊗ I) CNOT† = Z ⊗ I` (Gottesman, eq. (6.12), p. 89). -/
theorem cnot_Z_control (c t : ι) (h : c ≠ t) : cnot c t h (Z c) = Z c := by
  ext i
  · by_cases hi : i = t <;> simp [cnotFun, hi, h.symm]
  · by_cases hi : i = c <;> simp [cnotFun, hi, h.symm]
  · simp [cnotFun]

/-- `CNOT (I ⊗ Z) CNOT† = Z ⊗ Z` (Gottesman, eq. (6.12), p. 89). -/
theorem cnot_Z_target (c t : ι) (h : c ≠ t) : cnot c t h (Z t) = Z c * Z t := by
  ext i
  · by_cases hi : i = t <;> simp [cnotFun, hi, h]
  · by_cases hi : i = c <;> simp [cnotFun, hi, h, Pi.single_apply]
  · simp [cnotFun]

/-- The controlled-NOT fixes the Pauli operators with no `X` or `Y` on the control and no `Z`
or `Y` on the target. -/
theorem cnot_apply_of_eq_zero (c t : ι) (h : c ≠ t) {P : Pauli ι} (hx : P.x c = 0)
    (hz : P.z t = 0) : cnot c t h P = P := by
  ext i
  · by_cases hi : i = t <;> simp [cnotFun, hi, hx]
  · by_cases hi : i = c <;> simp [cnotFun, hi, hz]
  · rfl

/-- The controlled-`Z` sends `X ⊗ I` to `X ⊗ Z`. -/
theorem cz_X_left (a b : ι) (h : a ≠ b) : cz a b h (X a) = X a * Z b := by
  ext i
  · simp [czFun]
  · by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all [czFun]
  · simp [czFun, h]

/-- The controlled-`Z` sends `I ⊗ X` to `Z ⊗ X`. -/
theorem cz_X_right (a b : ι) (h : a ≠ b) : cz a b h (X b) = Z a * X b := by
  ext i
  · simp [czFun]
  · by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all [czFun]
  · simp [czFun, h.symm]

/-- The controlled-`Z` fixes the Pauli operators with no `X` or `Y` on its two qubits; in
particular it fixes every `Z_j`. -/
theorem cz_apply_of_eq_zero (a b : ι) (h : a ≠ b) {P : Pauli ι} (ha : P.x a = 0)
    (hb : P.x b = 0) : cz a b h P = P := by
  ext i
  · rfl
  · by_cases hia : i = a <;> by_cases hib : i = b <;> simp_all [czFun]
  · simp [czFun, ha]

/-! ### Relations between the gates -/

/-- The Hadamard gate is an involution on the Pauli group. -/
theorem hadamard_mul_hadamard (j : ι) : hadamard j * hadamard j = 1 :=
  ext fun P => hadamardFun_hadamardFun j P

/-- The controlled-NOT is an involution on the Pauli group. -/
theorem cnot_mul_cnot (c t : ι) (h : c ≠ t) : cnot c t h * cnot c t h = 1 :=
  ext fun P => cnotFun_cnotFun h P

/-- The square of the phase gate acts on the Pauli group as conjugation by `Z`.

**Book erratum:** the proof of Theorem 6.8 (p. 100) says `Z = (R_{π/4})^2`. As matrices
`(R_{π/4})^2 = -iZ` (see `Clifford.phaseGate_mul_phaseGate`); the two agree only up to a phase,
which is all that the conjugation action sees. -/
theorem phaseGate_mul_phaseGate (j : ι) : phaseGate j * phaseGate j = inner (Z j) := by
  refine ext fun P => ?_
  ext i
  · simp [phaseFun]
  · by_cases h : i = j
    · subst h
      simp only [mul_apply, phaseGate_apply, phaseFun, Function.update_self, Function.update_idem,
        inner_apply, GenPauli.mul_z, GenPauli.Z_z, GenPauli.inv_z, Pi.add_apply,
        Pi.single_eq_same, Pi.neg_apply, ZMod.neg_eq_self_mod_two]
      generalize P.z i = a; generalize P.x i = b; revert a b; decide
    · simp [phaseFun, h]
  · simp only [mul_apply, phaseGate_apply, phaseFun, ZMod.natCast_val, Function.update_self,
      inner_apply, GenPauli.mul_phase, GenPauli.Z_phase, zero_add, GenPauli.Z_z,
      single_dotProduct, one_mul, GenPauli.inv_phase, neg_zero, GenPauli.Z_x, dotProduct_zero,
      F2.toPhase_zero, add_zero, GenPauli.mul_z, GenPauli.inv_x]
    generalize P.x j = a; generalize P.phase = k; revert a k; decide

/-- `(R_{π/4} H)^3` acts trivially on the Pauli group: as a matrix it is a phase, an eighth root
of unity for the usual normalizations (see `Clifford.phaseGate_mul_hadamard_pow_three`). -/
theorem phaseGate_mul_hadamard_pow_three (j : ι) : (phaseGate j * hadamard j) ^ 3 = 1 := by
  have key : ∀ P : Pauli ι, P.x j = 0 → P.z j = 0 →
      ((phaseGate j * hadamard j) ^ 3) P = P := by
    intro P hx hz
    have hP : (phaseGate j * hadamard j) P = P := by
      rw [mul_apply, hadamard_apply_of_eq_zero j hx hz, phaseGate_apply_of_eq_zero j hx]
    rw [pow_succ, pow_succ, pow_one, mul_apply, mul_apply, hP, hP, hP]
  refine ext_gen (fun i => ?_) (fun i => ?_) <;> by_cases h : i = j
  · subst h
    simp only [pow_succ, pow_zero, one_mul, mul_apply, hadamard_X, phaseGate_Z, hadamard_Z,
      phaseGate_X, hadamard_Y, apply_neg, phaseGate_Y, neg_neg, one_apply]
  · exact key _ (by simp [X, Ne.symm h]) (by simp [X])
  · subst h
    simp only [pow_succ, pow_zero, one_mul, mul_apply, hadamard_X, phaseGate_Z, hadamard_Z,
      phaseGate_X, hadamard_Y, apply_neg, phaseGate_Y, neg_neg, one_apply]
  · exact key _ (by simp [Z]) (by simp [Z, Ne.symm h])

/-- The controlled-`Z` is the controlled-NOT conjugated by a Hadamard gate on the target
(Gottesman, eq. (6.17), p. 90). -/
theorem cz_eq (a b : ι) (h : a ≠ b) : cz a b h = hadamard b * cnot a b h * hadamard b := by
  refine ext fun P => ?_
  ext i
  · by_cases ha : i = a <;> by_cases hb : i = b <;>
      simp [czFun, cnotFun, hadamardFun, ha, hb, h, h.symm]
  · by_cases ha : i = a <;> by_cases hb : i = b <;>
      simp [czFun, cnotFun, hadamardFun, ha, hb, h, h.symm]
  · simp only [cz_apply, czFun, mul_apply, hadamard_apply, hadamardFun, cnot_apply, cnotFun,
      Function.update_self, ne_eq, h, not_false_eq_true, Function.update_of_ne,
      Function.update_idem, h.symm, Function.update_eq_self]
    generalize P.x a = u; generalize P.x b = v; generalize P.z b = w; generalize P.phase = k
    revert u v w k; decide

/-- The swap is a product of three controlled-NOT gates with alternating directions (Gottesman,
eq. (6.20), p. 90). -/
theorem swap_eq (a b : ι) (h : a ≠ b) :
    swap a b = cnot a b h * cnot b a h.symm * cnot a b h := by
  refine ext fun P => ?_
  ext i
  · by_cases ha : i = a <;> by_cases hb : i = b <;>
      simp [swap, cnotFun, Equiv.swap_apply_def, ha, hb, h, h.symm] <;> grind
  · by_cases ha : i = a <;> by_cases hb : i = b <;>
      simp [swap, cnotFun, Equiv.swap_apply_def, ha, hb, h, h.symm] <;> grind
  · rfl

end PauliAut

/-! ### The symplectic matrices of the gates -/

namespace Symp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The binary symplectic matrix of the Hadamard gate on qubit `j`: it exchanges the
coordinates `x_j` and `z_j` (Gottesman, eq. (6.79), p. 101). -/
def hadamardMatrix (j : ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) F2 :=
  Matrix.fromBlocks (1 - Matrix.single j j 1) (Matrix.single j j 1) (Matrix.single j j 1)
    (1 - Matrix.single j j 1)

/-- The binary symplectic matrix of the phase gate on qubit `j`: it adds `x_j` to `z_j`
(Gottesman, eq. (6.80), p. 101). -/
def phaseMatrix (j : ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) F2 :=
  Matrix.fromBlocks 1 0 (Matrix.single j j 1) 1

/-- The binary symplectic matrix of the controlled-NOT with control `c` and target `t`: it adds
`x_c` to `x_t` and `z_t` to `z_c` (Gottesman, eq. (6.81), p. 101). -/
def cnotMatrix (c t : ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) F2 :=
  Matrix.fromBlocks (1 + Matrix.single t c 1) 0 0 (1 + Matrix.single c t 1)

/-- The binary symplectic matrix of the controlled-`Z` on the qubits `a`, `b`: it adds `x_a` to
`z_b` and `x_b` to `z_a`. -/
def czMatrix (a b : ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) F2 :=
  Matrix.fromBlocks 1 0 (Matrix.single a b 1 + Matrix.single b a 1) 1

/-- A block matrix over a commutative ring is symplectic exactly when its blocks satisfy
`Aᵀ C = Cᵀ A`, `Bᵀ D = Dᵀ B` and `Aᵀ D - Cᵀ B = 1` (Gottesman, Section 6.3, p. 103, where the
conditions are listed over `Z_2`). -/
theorem fromBlocks_mem_symplecticGroup_iff {R : Type*} [CommRing R] (A B C D : Matrix ι ι R) :
    Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup ι R ↔
      Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧ Aᵀ * D - Cᵀ * B = 1 :=
  SymplecticGroup.fromBlocks_mem_iff

end Symp

namespace PauliAut

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The Pauli operator of the coordinate vector at `Sum.inl i` is `X_i`. -/
private theorem ofSymp_single_inl (i : ι) :
    (GenPauli.ofSymp (Pi.single (Sum.inl i) 1) : Pauli ι) = X i := by
  ext k <;> simp [GenPauli.X, Pi.single_apply]

omit [Fintype ι] in
/-- The Pauli operator of the coordinate vector at `Sum.inr i` is `Z_i`. -/
private theorem ofSymp_single_inr (i : ι) :
    (GenPauli.ofSymp (Pi.single (Sum.inr i) 1) : Pauli ι) = Z i := by
  ext k <;> simp [GenPauli.Z, Pi.single_apply]

/-- The symplectic matrix of the Hadamard gate (Gottesman, eq. (6.79), p. 101). -/
theorem symplecticMatrix_hadamard (j : ι) :
    (hadamard j).symplecticMatrix = Symp.hadamardMatrix j := by
  ext (r | r) (c | c) <;>
    simp [hadamardFun, Symp.hadamardMatrix,
      symplecticMatrix_apply, ofSymp_single_inl, ofSymp_single_inr, GenPauli.toSymp,
      GenPauli.X, GenPauli.Z, Pi.single_apply, Matrix.single_apply, Matrix.one_apply,
      Function.update_apply] <;> grind

/-- The symplectic matrix of the phase gate (Gottesman, eq. (6.80), p. 101). -/
theorem symplecticMatrix_phaseGate (j : ι) :
    (phaseGate j).symplecticMatrix = Symp.phaseMatrix j := by
  ext (r | r) (c | c) <;>
    simp [phaseFun, Symp.phaseMatrix,
      symplecticMatrix_apply, ofSymp_single_inl, ofSymp_single_inr, GenPauli.toSymp,
      GenPauli.X, GenPauli.Z, Pi.single_apply, Matrix.single_apply, Matrix.one_apply,
      Function.update_apply] <;> grind

/-- The symplectic matrix of the controlled-NOT (Gottesman, eq. (6.81), p. 101). -/
theorem symplecticMatrix_cnot (c t : ι) (h : c ≠ t) :
    (cnot c t h).symplecticMatrix = Symp.cnotMatrix c t := by
  ext (r | r) (k | k) <;>
    simp [cnotFun, Symp.cnotMatrix,
      symplecticMatrix_apply, ofSymp_single_inl, ofSymp_single_inr, GenPauli.toSymp,
      GenPauli.X, GenPauli.Z, Pi.single_apply, Matrix.single_apply, Matrix.one_apply,
      Function.update_apply] <;> grind

/-- The symplectic matrix of the controlled-`Z`. -/
theorem symplecticMatrix_cz (a b : ι) (h : a ≠ b) :
    (cz a b h).symplecticMatrix = Symp.czMatrix a b := by
  ext (r | r) (k | k) <;>
    simp [czFun, Symp.czMatrix,
      symplecticMatrix_apply, ofSymp_single_inl, ofSymp_single_inr, GenPauli.toSymp,
      GenPauli.X, GenPauli.Z, Pi.single_apply, Matrix.single_apply, Matrix.one_apply,
      Function.update_apply] <;> grind

end PauliAut
