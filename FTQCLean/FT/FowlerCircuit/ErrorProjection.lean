/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Noise

/-!
# The check measurements turn an error on one qubit into a Pauli error

Fowler (arXiv:1206.0800v2, p. 1 and 2) justifies Pauli noise as follows. A general error on a qubit
is a combination of `I`, `X`, `XZ` and `Z`. The next measurement of the checks projects the state
to one of the four terms, and the outcomes tell which one.

* `Fowler.eq_pauli_combination`: the decomposition, the second equation of the paper.
* `Fowler.checkProj_mulVec_error`: let `A` be a check that anticommutes with `X` and commutes with
  `Z` on the qubit, as the checks `M₃`, `M₈` of the paper, and let `B` be a check that commutes
  with `X` and anticommutes with `Z`, as `M₅`, `M₆`. After the outcomes `(-1)^a` and `(-1)^b` the
  state is `X^a Z^b` applied to the code state, up to the coefficient.
-/

open Matrix

namespace Fowler

/-- **Every one-qubit operator is a combination of `I`, `X`, `XZ` and `Z`** (Fowler, p. 1). -/
theorem eq_pauli_combination (a b c d : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) = ((a + d) / 2) • 1 + ((b + c) / 2) • !![0, 1; 1, 0]
      + ((-b + c) / 2) • (!![0, 1; 1, 0] * !![1, 0; 0, -1]) + ((a - d) / 2) • !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The projector onto the outcome `(-1)^a` of a check `M`. -/
noncomputable def checkProj (M : Matrix n n ℂ) (a : Fin 2) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (1 + (-1 : ℂ) ^ (a : ℕ) • M)

/-- The combination of `I`, `X`, `XZ` and `Z` with the coefficient `e a b` of `X^a Z^b`. -/
def pauliCombination (e : Fin 2 → Fin 2 → ℂ) (X Z : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ a, ∑ b, e a b • (X ^ (a : ℕ) * Z ^ (b : ℕ))

/-- **The check measurements project a general error to a Pauli error** (Fowler, p. 2). -/
theorem checkProj_mulVec_error {A B X Z : Matrix n n ℂ} {ψ : n → ℂ} (hA : A *ᵥ ψ = ψ)
    (hB : B *ᵥ ψ = ψ) (hAX : A * X = -(X * A)) (hAZ : A * Z = Z * A) (hBX : B * X = X * B)
    (hBZ : B * Z = -(Z * B)) (e : Fin 2 → Fin 2 → ℂ) (a b : Fin 2) :
    checkProj A a *ᵥ (checkProj B b *ᵥ (pauliCombination e X Z *ᵥ ψ)) =
      e a b • ((X ^ (a : ℕ) * Z ^ (b : ℕ)) *ᵥ ψ) := by
  have hAv (c d : Fin 2) : A *ᵥ (X ^ (c : ℕ) * Z ^ (d : ℕ)) *ᵥ ψ =
      (-1 : ℂ) ^ (c : ℕ) • (X ^ (c : ℕ) * Z ^ (d : ℕ)) *ᵥ ψ := by
    have h : A * (X ^ (c : ℕ) * Z ^ (d : ℕ)) =
        (-1 : ℂ) ^ (c : ℕ) • (X ^ (c : ℕ) * Z ^ (d : ℕ) * A) := by
      fin_cases c <;> fin_cases d <;> simp [mul_assoc, ← hAZ] <;>
        simp [← mul_assoc, hAX]
    rw [mulVec_mulVec, h, smul_mulVec, ← mulVec_mulVec, hA]
  have hBv (c d : Fin 2) : B *ᵥ (X ^ (c : ℕ) * Z ^ (d : ℕ)) *ᵥ ψ =
      (-1 : ℂ) ^ (d : ℕ) • (X ^ (c : ℕ) * Z ^ (d : ℕ)) *ᵥ ψ := by
    have h : B * (X ^ (c : ℕ) * Z ^ (d : ℕ)) =
        (-1 : ℂ) ^ (d : ℕ) • (X ^ (c : ℕ) * Z ^ (d : ℕ) * B) := by
      have h0 : B * (X * Z) = -(X * Z * B) := by
        rw [← mul_assoc, hBX, mul_assoc, hBZ, mul_neg, mul_assoc]
      fin_cases c <;> fin_cases d <;> simp [hBX, hBZ, h0]
    rw [mulVec_mulVec, h, smul_mulVec, ← mulVec_mulVec, hB]
  have hP {M : Matrix n n ℂ} {v : n → ℂ} (c d : Fin 2) (h : M *ᵥ v = (-1 : ℂ) ^ (d : ℕ) • v) :
      checkProj M c *ᵥ v = if d = c then v else 0 := by
    rw [checkProj, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, h, smul_smul]
    fin_cases c <;> fin_cases d <;> simp <;> module
  simp only [pauliCombination, sum_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, hP _ _ (hBv _ _),
    smul_ite, smul_zero, hP _ _ (hAv _ _),
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Fowler
