/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Noiseless.LocOp

/-!
# Pauli operators with signs affine in a record

A stabilizer description of the states produced by a fragment depends on the outcomes of its
measurements: after a measurement of `M` with outcome `b`, the state is fixed by `(-1)^b M`
(Gottesman, Section 6.2.3). Along a fragment every sign is therefore an affine function of the
record. A *signed Pauli operator* (`Tableau.SPauli Q L`) is a Pauli operator `p` (with its phase
`i^k`) and a mask `r : L → F₂` of locations; it fixes a vector `ψ` at the record `τ` if

  `P_p ψ = (-1)^{r ⬝ τ} ψ`  (`Tableau.SPauli.Fixes`).

Products of fixing operators fix (`Tableau.SPauli.Fixes.mul`), and every operator fixes the zero
vector, so a description holds for every record, including records of probability zero.

An operator whose Pauli part is a scalar `i^k` is a *detector*: it forces `ψ = 0` unless
`i^k = (-1)^{r ⬝ τ}` (`Tableau.SPauli.Fixes.eq_zero_of_detector`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 3.2
(stabilizers), Section 6.2.3 (measurement of a Pauli operator on a stabilizer state).

## Main definitions

* `FTQCLean.Tower.Tableau.sgnC`: the sign `(-1)^b`.
* `FTQCLean.Tower.Tableau.SPauli`, `FTQCLean.Tower.Tableau.SPauli.Fixes`.
-/

open Finset Matrix

namespace FTQCLean.Tower.Tableau

/-! ### Signs -/

/-- The sign `(-1)^b`. -/
def sgnC (b : F2) : ℂ := if b = 0 then 1 else -1

theorem F2.one_add_one : (1 : F2) + 1 = 0 := by decide

theorem F2.val_one' : ZMod.val (1 : F2) = 1 := rfl

@[simp] theorem sgnC_zero : sgnC 0 = 1 := by simp [sgnC]

@[simp] theorem sgnC_one : sgnC 1 = -1 := by simp [sgnC]

theorem neg_one_pow_val (a : F2) : (-1 : ℂ) ^ a.val = sgnC a := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp [sgnC]
  · simp [sgnC, F2.val_one']

theorem sgnC_add (a b : F2) : sgnC (a + b) = sgnC a * sgnC b := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp [F2.one_add_one]

theorem sgnC_mul_self (a : F2) : sgnC a * sgnC a = 1 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp

theorem sgnC_ne_zero (a : F2) : sgnC a ≠ 0 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp

theorem sgnC_sum {ι : Type} (s : Finset ι) (f : ι → F2) :
    sgnC (∑ i ∈ s, f i) = ∏ i ∈ s, sgnC (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sgnC_add, ih]

/-! ### Signed Pauli operators -/

/-- A Pauli operator on `Q` with a sign `(-1)^{r ⬝ τ}` affine in the record `τ : L → F₂`. -/
structure SPauli (Q L : Type) where
  /-- The Pauli operator, with its phase. -/
  p : Pauli Q
  /-- The locations whose outcomes enter the sign. -/
  r : L → F2

namespace SPauli

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L]

/-- The product of two signed Pauli operators. -/
def mul (e f : SPauli Q L) : SPauli Q L := ⟨e.p * f.p, e.r + f.r⟩

/-- **A signed Pauli operator fixes `ψ` at the record `τ`**: `P_p ψ = (-1)^{r ⬝ τ} ψ`. -/
def Fixes (e : SPauli Q L) (τ : L → F2) (ψ : (Q → F2) → ℂ) : Prop :=
  Pauli.toMatrix e.p *ᵥ ψ = sgnC (e.r ⬝ᵥ τ) • ψ

theorem fixes_zero (e : SPauli Q L) (τ : L → F2) : e.Fixes τ 0 := by
  simp [Fixes]

theorem Fixes.mul {e f : SPauli Q L} {τ : L → F2} {ψ : (Q → F2) → ℂ} (he : e.Fixes τ ψ)
    (hf : f.Fixes τ ψ) : (e.mul f).Fixes τ ψ := by
  unfold Fixes at *
  rw [SPauli.mul, map_mul, ← mulVec_mulVec, hf, mulVec_smul, he, smul_smul, add_dotProduct,
    sgnC_add, mul_comm]

theorem Fixes.smul {e : SPauli Q L} {τ : L → F2} {ψ : (Q → F2) → ℂ} (he : e.Fixes τ ψ) (c : ℂ) :
    e.Fixes τ (c • ψ) := by
  unfold Fixes at *
  rw [mulVec_smul, he, smul_comm]

/-- **A detector**: an operator with Pauli part `1` forces `ψ = 0` unless `r ⬝ τ = 0`. -/
theorem Fixes.eq_zero_of_detector {e : SPauli Q L} {τ : L → F2} {ψ : (Q → F2) → ℂ}
    (he : e.Fixes τ ψ) (hp : e.p = 1) (hr : e.r ⬝ᵥ τ = 1) : ψ = 0 := by
  unfold Fixes at he
  rw [hp, map_one, one_mulVec, hr, sgnC_one, neg_one_smul] at he
  funext q
  have := congrFun he q
  simp only [Pi.neg_apply] at this
  simpa using CharZero.eq_neg_self_iff.1 this

/-- **A detector with sign**: an operator with Pauli part `-1` forces `ψ = 0` unless
`r ⬝ τ = 1`. -/
theorem Fixes.eq_zero_of_detector_neg {e : SPauli Q L} {τ : L → F2} {ψ : (Q → F2) → ℂ}
    (he : e.Fixes τ ψ) (hp : e.p = -1) (hr : e.r ⬝ᵥ τ = 0) : ψ = 0 := by
  unfold Fixes at he
  rw [hp, Pauli.toMatrix_neg, map_one, neg_mulVec, one_mulVec, hr, sgnC_zero, one_smul] at he
  funext q
  have := congrFun he q
  simp only [Pi.neg_apply] at this
  simpa using (CharZero.eq_neg_self_iff.1 this.symm)

end SPauli

end FTQCLean.Tower.Tableau
