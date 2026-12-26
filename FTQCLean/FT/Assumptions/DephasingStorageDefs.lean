/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.EntropyFresh

/-!
# Definitions of the dephasing storage model

The definitions that the statement of `DephasingStorage.storage_time_bound` uses, kept apart
from the proofs in `FTQCLean.FT.Assumptions.DephasingStorage` so that a reader can check the
statement in `comparator/FTQCComparator/DephasingStorage/Challenge.lean` against this file alone.
The model is that of Ben-Or, Gottesman and Hassidim, *Quantum refrigerator*, arXiv:1301.1995,
Section 2: `n` qubits without fresh qubits, an arbitrary unitary at every step, then dephasing
`ρ ↦ (1 - p) ρ + p Z ρ Z` on every qubit.

## Main definitions

* `DephasingStorage.schur`: the Schur (entrywise) multiplier.
* `DephasingStorage.qdeph`, `DephasingStorage.dephN`: dephasing of one qubit and of a register.
* `DephasingStorage.storageState`: the state after `t` steps of the protocol.
-/

open Matrix

namespace DephasingStorage

open EntropyFresh

section Schur

variable {κ : Type*}

/-- The Schur (entrywise) multiplier by the weight matrix `w`. -/
noncomputable def schur (w : κ → κ → ℂ) : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun X := Matrix.of fun i j => w i j * X i j
  map_add' X Y := by ext i j; simp [mul_add]
  map_smul' c X := by ext i j; simp; ring

end Schur

section Dephasing

/-- The Schur weight of single-qubit dephasing with contraction factor `c`: the diagonal entries
are kept, the off-diagonal entries are multiplied by `c`. -/
noncomputable def coef (c : ℝ) (a b : Fin 2) : ℂ := if a = b then 1 else (c : ℂ)

/-- **Single-qubit dephasing** with contraction factor `c`: `X ↦ (1 - p) X + p Z X Z` for
`c = 1 - 2 p` (`qdeph_eq`). For `c = 0` it is the complete dephasing `X ↦ diag X`. -/
noncomputable def qdeph (c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  schur (coef c)

/-- The Pauli `Z`. -/
noncomputable def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]

/-- The Schur weight of dephasing with contraction factor `c` on each of the `n` qubits of the
register `Fin (2 ^ n)` (sites peeled off by `EntropyFresh.regEquiv`): the entry `(x, y)` is
multiplied by `c ^ (number of sites where x and y differ)`. -/
noncomputable def wt (c : ℝ) : (n : ℕ) → Fin (2 ^ n) → Fin (2 ^ n) → ℂ
  | 0 => fun _ _ => 1
  | n + 1 => fun i j => coef c ((regEquiv 2 n).symm i).1 ((regEquiv 2 n).symm j).1 *
      wt c n ((regEquiv 2 n).symm i).2 ((regEquiv 2 n).symm j).2

/-- **Dephasing on every qubit of an `n`-qubit register**, with contraction factor `c`; for
`c = 1 - 2 p` it is `ρ ↦ (1 - p) ρ + p Z ρ Z` on each qubit, for `c = 0` the complete dephasing
in the computational basis. -/
noncomputable def dephN (c : ℝ) (n : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  schur (wt c n)

end Dephasing

/-- The state after `t` steps of the storage protocol of Ben-Or, Gottesman and Hassidim
(Section 2): at step `t` an arbitrary unitary `U t` acts on the `n` qubits, then every qubit is
dephased with contraction factor `c t` (`c t = 1 - 2 p` for dephasing probability `p`). The
reference `Fin r` is never touched. -/
noncomputable def storageState {r n : ℕ} (c : ℕ → ℝ)
    (U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ) :
    ℕ → Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ
  | 0 => ρ₀
  | t + 1 =>
    idTensorMap (dephN (c t) n) (idTensorMap (singleKrausMap (U t)) (storageState c U ρ₀ t))

end DephasingStorage
