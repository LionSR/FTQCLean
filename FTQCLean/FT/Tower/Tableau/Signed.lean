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
record. A *signed Pauli operator* (`Tableau.SPauli Q`) is a Pauli operator `p` (with its
phase `i^k`) and a list `r` of positions of a flat circuit; it fixes a vector `ψ` at the record
`u : ℕ → F₂` (outcomes indexed by positions, as for `Noiseless.posOp`) if

  `P_p ψ = (-1)^{∑_{n ∈ r} u n} ψ`  (`Tableau.SPauli.Fixes`).

Products of fixing operators fix (`Tableau.SPauli.Fixes.mul`), and every operator fixes the zero
vector, so a description holds for every record, including records of probability zero.

An operator whose Pauli part is a scalar `i^k` is a *detector*: it forces `ψ = 0` unless
its sign is `+1` (`Tableau.SPauli.Fixes.eq_zero_of_detector`).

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

/-- The sign bit `∑_{n ∈ r} u n` of a list of positions `r` at the record `u`. -/
def sgnBit (r : List ℕ) (u : ℕ → F2) : F2 := (r.map u).sum

theorem sgnBit_append (r r' : List ℕ) (u : ℕ → F2) :
    sgnBit (r ++ r') u = sgnBit r u + sgnBit r' u := by
  simp [sgnBit]

@[simp] theorem sgnBit_nil (u : ℕ → F2) : sgnBit [] u = 0 := rfl

@[simp] theorem sgnBit_singleton (n : ℕ) (u : ℕ → F2) : sgnBit [n] u = u n := by
  simp [sgnBit]

/-- A Pauli operator on `Q` with the sign `(-1)^{∑_{n ∈ r} u n}`, affine in the record `u` of a
flat circuit (outcomes indexed by positions). -/
structure SPauli (Q : Type) where
  /-- The Pauli operator, with its phase. -/
  p : Pauli Q
  /-- The positions whose outcomes enter the sign. -/
  r : List ℕ

namespace SPauli

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The product of two signed Pauli operators. -/
def mul (e f : SPauli Q) : SPauli Q := ⟨e.p * f.p, e.r ++ f.r⟩

/-- **A signed Pauli operator fixes `ψ` at the record `u`**: `P_p ψ = (-1)^{∑_{n ∈ r} u n} ψ`. -/
def Fixes (e : SPauli Q) (u : ℕ → F2) (ψ : (Q → F2) → ℂ) : Prop :=
  Pauli.toMatrix e.p *ᵥ ψ = sgnC (sgnBit e.r u) • ψ

theorem fixes_zero (e : SPauli Q) (u : ℕ → F2) : e.Fixes u 0 := by
  simp [Fixes]

theorem Fixes.mul {e f : SPauli Q} {u : ℕ → F2} {ψ : (Q → F2) → ℂ} (he : e.Fixes u ψ)
    (hf : f.Fixes u ψ) : (e.mul f).Fixes u ψ := by
  unfold Fixes at *
  rw [SPauli.mul, map_mul, ← mulVec_mulVec, hf, mulVec_smul, he, smul_smul, sgnBit_append,
    sgnC_add, mul_comm]

theorem Fixes.smul {e : SPauli Q} {u : ℕ → F2} {ψ : (Q → F2) → ℂ} (he : e.Fixes u ψ) (c : ℂ) :
    e.Fixes u (c • ψ) := by
  unfold Fixes at *
  rw [mulVec_smul, he, smul_comm]

/-- **A detector**: an operator with Pauli part `1` forces `ψ = 0` unless its sign bit is `0`. -/
theorem Fixes.eq_zero_of_detector {e : SPauli Q} {u : ℕ → F2} {ψ : (Q → F2) → ℂ}
    (he : e.Fixes u ψ) (hp : e.p = 1) (hr : sgnBit e.r u = 1) : ψ = 0 := by
  unfold Fixes at he
  rw [hp, map_one, one_mulVec, hr, sgnC_one, neg_one_smul] at he
  funext q
  have := congrFun he q
  simp only [Pi.neg_apply] at this
  simpa using CharZero.eq_neg_self_iff.1 this

/-- **A detector with sign**: an operator with Pauli part `-1` forces `ψ = 0` unless its sign bit
is `1`. -/
theorem Fixes.eq_zero_of_detector_neg {e : SPauli Q} {u : ℕ → F2} {ψ : (Q → F2) → ℂ}
    (he : e.Fixes u ψ) (hp : e.p = -1) (hr : sgnBit e.r u = 0) : ψ = 0 := by
  unfold Fixes at he
  rw [hp, Pauli.toMatrix_neg, map_one, neg_mulVec, one_mulVec, hr, sgnC_zero, one_smul] at he
  funext q
  have := congrFun he q
  simp only [Pi.neg_apply] at this
  simpa using (CharZero.eq_neg_self_iff.1 this.symm)

end SPauli

end FTQCLean.Tower.Tableau
