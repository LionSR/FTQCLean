/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.PlanarCode.DKLPGadgets

/-!
# The Toffoli ancilla and the real-observable trick

Dennis, Kitaev, Landahl and Preskill, arXiv:quant-ph/0110143, §9, complete a universal gate set
from Clifford operations and two prepared ancillas. This file records two further facts used
there (the first two are in `FTQCLean.FT.Counting.PlanarCode.DKLPGadgets`).

* **The Toffoli ancilla is the common eigenstate of `Λ(Z)₁₂ X₃` and its cyclic shifts.**
  `toffoliAncilla` is a `+1` eigenvector of `Λ(Z)₂₃ X₁` and `Λ(Z)₃₁ X₂`
  (`cz_flip_toffoliAncilla_shift₁`, `_shift₂`), and every common `+1` eigenvector of the three
  operators is a multiple of it (`eq_smul_toffoliAncilla`). Measuring the three operators
  therefore prepares the ancilla, as DKLP state.
* **Real observables do not distinguish `U` from `U*`** (`expect_conj_mulVec`). The
  phase-gate ancilla `a |+⟩ + b |−⟩` of DKLP §9 applies either the gate `U` or its complex
  conjugate `U*`; for a real initial state `ψ` and a real Hermitian observable `A` (such as a
  projector onto a computational basis outcome), `⟨U* ψ| A |U* ψ⟩ = ⟨U ψ| A |U ψ⟩`, so the
  outcome statistics do not depend on which of the two was applied.
-/

namespace DKLPGadgets

open Clifford Matrix

/-- One eigen-equation of the ancilla stabilizers: `(Λ(Z)_{ab} X_k v)(t) = (-1)^{t_a t_b}
v(t + e_k)`. -/
theorem cz_flip_mulVec_apply {ι : Type*} [DecidableEq ι] [Fintype ι] (a b k : ι)
    (v : (ι → F2) → ℂ) (t : ι → F2) :
    ((cz a b * flip k) *ᵥ v) t =
      (-1 : ℂ) ^ ((t a).val * (t b).val) * v (Function.update t k (t k + 1)) := by
  rw [← mulVec_mulVec, cz, mulVec_diagonal, flip_mulVec]

/-- The Toffoli ancilla is a `+1` eigenvector of `Λ(Z)₂₃ X₁` (DKLP §9). -/
theorem cz_flip_toffoliAncilla_shift₁ :
    (cz 1 2 * flip (0 : Fin 3)) *ᵥ toffoliAncilla = toffoliAncilla := by
  ext t
  rw [cz_flip_mulVec_apply]
  simp only [toffoliAncilla, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
    Function.update_of_ne, ← pow_add]
  generalize t 0 = x
  generalize t 1 = y
  generalize t 2 = z
  have h : ∀ x y z : F2, (y.val * z.val + (x + 1).val * y.val * z.val) % 2 =
      x.val * y.val * z.val % 2 := by decide
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- The Toffoli ancilla is a `+1` eigenvector of `Λ(Z)₃₁ X₂` (DKLP §9). -/
theorem cz_flip_toffoliAncilla_shift₂ :
    (cz 2 0 * flip (1 : Fin 3)) *ᵥ toffoliAncilla = toffoliAncilla := by
  ext t
  rw [cz_flip_mulVec_apply]
  simp only [toffoliAncilla, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
    Function.update_of_ne, ← pow_add]
  generalize t 0 = x
  generalize t 1 = y
  generalize t 2 = z
  have h : ∀ x y z : F2, (z.val * x.val + x.val * (y + 1).val * z.val) % 2 =
      x.val * y.val * z.val % 2 := by decide
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- **The Toffoli ancilla is the only common `+1` eigenvector** of `Λ(Z)₁₂ X₃`, `Λ(Z)₂₃ X₁` and
`Λ(Z)₃₁ X₂`, up to a scalar (DKLP §9: the ancilla is prepared by measuring these three
operators). -/
theorem eq_smul_toffoliAncilla (v : (Fin 3 → F2) → ℂ)
    (h₂ : (cz 0 1 * flip (2 : Fin 3)) *ᵥ v = v) (h₀ : (cz 1 2 * flip (0 : Fin 3)) *ᵥ v = v)
    (h₁ : (cz 2 0 * flip (1 : Fin 3)) *ᵥ v = v) : v = v 0 • toffoliAncilla := by
  have e₂ := fun t => (cz_flip_mulVec_apply 0 1 2 v t).symm.trans (congrFun h₂ t)
  have e₀ := fun t => (cz_flip_mulVec_apply 1 2 0 v t).symm.trans (congrFun h₀ t)
  have e₁ := fun t => (cz_flip_mulVec_apply 2 0 1 v t).symm.trans (congrFun h₁ t)
  have z : (0 : Fin 3 → F2) = ![0, 0, 0] := by decide
  have f001 := e₂ ![0, 0, 0]
  have f100 := e₀ ![0, 0, 0]
  have f010 := e₁ ![0, 0, 0]
  have f011 := e₂ ![0, 1, 0]
  have f101 := e₂ ![1, 0, 0]
  have f110 := e₁ ![1, 0, 0]
  have f111 := e₂ ![1, 1, 0]
  rw [show Function.update (![0, 0, 0] : Fin 3 → F2) 2 (![0, 0, 0] 2 + 1) = ![0, 0, 1] by
    decide] at f001
  rw [show Function.update (![0, 0, 0] : Fin 3 → F2) 0 (![0, 0, 0] 0 + 1) = ![1, 0, 0] by
    decide] at f100
  rw [show Function.update (![0, 0, 0] : Fin 3 → F2) 1 (![0, 0, 0] 1 + 1) = ![0, 1, 0] by
    decide] at f010
  rw [show Function.update (![0, 1, 0] : Fin 3 → F2) 2 (![0, 1, 0] 2 + 1) = ![0, 1, 1] by
    decide] at f011
  rw [show Function.update (![1, 0, 0] : Fin 3 → F2) 2 (![1, 0, 0] 2 + 1) = ![1, 0, 1] by
    decide] at f101
  rw [show Function.update (![1, 0, 0] : Fin 3 → F2) 1 (![1, 0, 0] 1 + 1) = ![1, 1, 0] by
    decide] at f110
  rw [show Function.update (![1, 1, 0] : Fin 3 → F2) 2 (![1, 1, 0] 2 + 1) = ![1, 1, 1] by
    decide] at f111
  have v1 : (1 : F2).val = 1 := rfl
  have v0 : (0 : F2).val = 0 := rfl
  replace f001 : v ![0, 0, 1] = v ![0, 0, 0] := by simpa [v0, v1] using f001
  replace f100 : v ![1, 0, 0] = v ![0, 0, 0] := by simpa [v0, v1] using f100
  replace f010 : v ![0, 1, 0] = v ![0, 0, 0] := by simpa [v0, v1] using f010
  replace f011 : v ![0, 1, 1] = v ![0, 1, 0] := by simpa [v0, v1] using f011
  replace f101 : v ![1, 0, 1] = v ![1, 0, 0] := by simpa [v0, v1] using f101
  replace f110 : v ![1, 1, 0] = v ![1, 0, 0] := by simpa [v0, v1] using f110
  replace f111 : -v ![1, 1, 1] = v ![1, 1, 0] := by simpa [v0, v1] using f111
  funext s
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : F2, s = ![a, b, c] :=
    ⟨s 0, s 1, s 2, by ext i; fin_cases i <;> rfl⟩
  rw [z, Pi.smul_apply, smul_eq_mul, toffoliAncilla]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> simp only [v0, v1] <;> norm_num [v0, v1]
  · rw [f001]
  · rw [f010]
  · rw [f011, f010]
  · rw [f100]
  · rw [f101, f100]
  · rw [f110, f100]
  · linear_combination -f111 - f110 - f100

/-! ### The real-observable trick -/

section RealObservable

variable {n : Type*} [Fintype n]

/-- The expectation value `⟨φ| A |φ⟩`. -/
def expect (A : Matrix n n ℂ) (φ : n → ℂ) : ℂ := star φ ⬝ᵥ (A *ᵥ φ)

/-- For a real initial state `ψ`, the entrywise conjugate gate gives the conjugate state:
`U* ψ = (U ψ)*`. -/
theorem map_star_mulVec_of_real (U : Matrix n n ℂ) {ψ : n → ℂ} (hψ : star ψ = ψ) :
    U.map star *ᵥ ψ = star (U *ᵥ ψ) := by
  funext i
  have hj : ∀ j, ψ j = star (ψ j) := fun j => (congrFun hψ j).symm
  simp only [mulVec, dotProduct, Matrix.map_apply, Pi.star_apply, star_sum, star_mul']
  exact Finset.sum_congr rfl fun j _ => by rw [← hj j]

/-- The expectation of a real observable in a conjugate state is the conjugate expectation. -/
theorem expect_star (A : Matrix n n ℂ) (hA : A.map star = A) (φ : n → ℂ) :
    expect A (star φ) = star (expect A φ) := by
  have hij : ∀ i j, star (A i j) = A i j := fun i j => congrFun (congrFun hA i) j
  simp only [expect, dotProduct, mulVec, Pi.star_apply, star_star, star_sum, star_mul', hij]

/-- The expectation of a Hermitian observable is real. -/
theorem star_expect_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) (φ : n → ℂ) :
    star (expect A φ) = expect A φ := by
  have hij : ∀ i j, star (A j i) = A i j := fun i j => by
    have := congrFun (congrFun hA i) j
    simpa [Matrix.conjTranspose_apply] using this
  simp only [expect, dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hij]
  ring

/-- **Real observables do not distinguish `U` from `U*`** (DKLP §9). For a real initial state `ψ`
and a real Hermitian observable `A`, applying the gate `U` or its entrywise complex conjugate
`U*` gives the same expectation value, so the same outcome statistics. -/
theorem expect_conj_mulVec (U A : Matrix n n ℂ) (hA : A.map star = A) (hH : A.IsHermitian)
    {ψ : n → ℂ} (hψ : star ψ = ψ) :
    expect A (U.map star *ᵥ ψ) = expect A (U *ᵥ ψ) := by
  rw [map_star_mulVec_of_real U hψ, expect_star A hA, star_expect_of_isHermitian hH]

end RealObservable

end DKLPGadgets
