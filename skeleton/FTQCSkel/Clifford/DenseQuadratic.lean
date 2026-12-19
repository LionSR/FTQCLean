/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Group

/-!
# Diagonal Clifford unitaries

A diagonal unitary `diag(d)` on a register of qubits is in the Clifford group exactly when its
phases are those of a quadratic form with values in `ℤ/4`: along every edge of the cube of basis
states the ratio of the two phases is a fourth root of unity, around every two-dimensional face
the alternating product of the four phases is `±1`, and around every three-dimensional face the
alternating product of the eight phases is `1`. The three conditions involve at most three
qubits at a time; this is what reduces Theorem 6.9 for diagonal gates to registers of at most
three qubits (`FTQCSkel.Clifford.DenseDiagonal`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 6.5, Theorem 6.9, p. 107 (the characterization is not printed in the book; it is used
for the case of Theorem 6.9 in which the extra gate is diagonal).

## Main definitions

* `CliffordDense.IsQuadraticPhase`: the three conditions on the diagonal entries.

## Main statements

* `CliffordDense.diagonal_mem_clifford_iff`: a diagonal unitary is Clifford exactly when its
  entries form a quadratic phase.
-/

open Matrix

namespace CliffordDense

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The entries `d` of a diagonal matrix on the register `κ` form a **quadratic phase** if
flipping one qubit multiplies the entry by a fourth root of unity, the alternating product of
the entries around a square of two distinct qubits is `±1`, and the alternating product around
a cube of three distinct qubits is `1`. The conditions are written without division. -/
def IsQuadraticPhase (d : (κ → F2) → ℂ) : Prop :=
  (∀ x j, d (x + Pi.single j 1) ^ 4 = d x ^ 4) ∧
  (∀ x j k, j ≠ k → (d x * d (x + Pi.single j 1 + Pi.single k 1)) ^ 2 =
    (d (x + Pi.single j 1) * d (x + Pi.single k 1)) ^ 2) ∧
  ∀ x j k l, j ≠ k → j ≠ l → k ≠ l →
    d x * d (x + Pi.single j 1 + Pi.single k 1) * d (x + Pi.single j 1 + Pi.single l 1) *
        d (x + Pi.single k 1 + Pi.single l 1) =
      d (x + Pi.single j 1) * d (x + Pi.single k 1) * d (x + Pi.single l 1) *
        d (x + Pi.single j 1 + Pi.single k 1 + Pi.single l 1)

-- SKEL unit=g6.cd_quad size=M route=by `Clifford.mem_iff`, `V X_j Vᴴ` is the matrix of a Pauli
--   operator `Q_j`; its entry at `(x + e_j, x)` is `d (x + e_j) / d x` (`|d x| = 1` from
--   unitarity), and the entries of a Pauli matrix on its support are `i^a (-1)^{z · x}` with `a`,
--   `z` fixed: fourth powers give the first condition, the ratio of the entries at `x + e_k` and
--   `x` is `(-1)^{z k}`, which gives the second, and its independence of `x` gives the third
/-- The entries of a diagonal Clifford unitary form a quadratic phase. -/
theorem isQuadraticPhase_of_mem_clifford {V : Matrix.unitaryGroup (κ → F2) ℂ}
    {d : (κ → F2) → ℂ} (hV : (V : Matrix (κ → F2) (κ → F2) ℂ) = Matrix.diagonal d)
    (hVC : V ∈ Clifford κ) : IsQuadraticPhase d := by
  sorry

-- SKEL unit=g6.cd_quad size=M route=if `d` vanishes somewhere it vanishes everywhere (first
--   condition, the cube of basis states is connected) and any `c`, `z` work. Otherwise put `r_j x
--   = d (x + e_j) / d x`. The three conditions give `r_j (x + e_k) = ε_{jk} r_j x` with a sign
--   `ε_{jk}` independent of `x` (for `k = j`: `r_j (x + e_j) = (r_j x)⁻¹ = (r_j x)^2 * r_j x`, and
--   `(r_j x)^2 = ±1` is independent of `x`), so `r_j x = r_j 0 * (-1)^{z_j · x}` with `(r_j 0)^4 =
--   1`; then induction on the support of `a` (`Finset.induction_on` over the set of `j` with `a j
--   = 1`), using `d (x + a + e_j) = r_j (x + a) * d (x + a)`
/-- For a quadratic phase `d`, the translate of `d` by any `a` is `d` times a fourth root of
unity and a sign character. -/
theorem exists_translate_of_isQuadraticPhase {d : (κ → F2) → ℂ} (hd : IsQuadraticPhase d)
    (a : κ → F2) :
    ∃ c : ℂ, ∃ z : κ → F2, c ^ 4 = 1 ∧
      ∀ x, d (x + a) = c * (-1 : ℂ) ^ (z ⬝ᵥ x).val * d x := by
  sorry

-- SKEL unit=g6.cd_quad size=M route=`|d x| = 1` by unitarity. For a Pauli operator `P` with
--   `X`-part `a`, the matrix of `P` is supported on the pairs `(x + a, x)` with entries a power of
--   `i` times a sign character of `x` (`Pauli.toMatrix_apply`), and the entry of `V P Vᴴ` there is
--   `d (x + a) / d x` times it; by `exists_translate_of_isQuadraticPhase` this is again a power of
--   `i` times a sign character, so `V P Vᴴ` is the matrix of a Pauli operator with the same
--   `X`-part and `Z`-part shifted by `z`; conclude with `Clifford.mem_iff`
/-- A diagonal unitary whose entries form a quadratic phase is a Clifford unitary. -/
theorem mem_clifford_of_isQuadraticPhase {V : Matrix.unitaryGroup (κ → F2) ℂ}
    {d : (κ → F2) → ℂ} (hV : (V : Matrix (κ → F2) (κ → F2) ℂ) = Matrix.diagonal d)
    (hd : IsQuadraticPhase d) : V ∈ Clifford κ := by
  sorry

/-- **Diagonal Clifford unitaries.** A diagonal unitary is in the Clifford group exactly when
its entries form a quadratic phase. -/
theorem diagonal_mem_clifford_iff {V : Matrix.unitaryGroup (κ → F2) ℂ} {d : (κ → F2) → ℂ}
    (hV : (V : Matrix (κ → F2) (κ → F2) ℂ) = Matrix.diagonal d) :
    V ∈ Clifford κ ↔ IsQuadraticPhase d :=
  ⟨isQuadraticPhase_of_mem_clifford hV, mem_clifford_of_isQuadraticPhase hV⟩

end CliffordDense
