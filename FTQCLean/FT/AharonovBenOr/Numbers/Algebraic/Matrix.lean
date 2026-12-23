/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Names
import FTQCLean.FT.AharonovBenOr.Density.Universal.Relabel

/-!
# Algebraic entries under relabeling, inverse and determinant
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

open PolynomialDensity

namespace Algebraic

variable {E F N : Type}

theorem sum {f : N → ℂ} (s : Finset N) (h : ∀ i, IsAlgebraic ℤ (f i)) :
    IsAlgebraic ℤ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (isAlgebraic_zero (R := ℤ) (A := ℂ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem prod {f : N → ℂ} (s : Finset N) (h : ∀ i, IsAlgebraic ℤ (f i)) :
    IsAlgebraic ℤ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (isAlgebraic_one (R := ℤ) (A := ℂ))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i).mul ih

theorem mul [Fintype N] {U : Matrix E N ℂ} {V : Matrix N F ℂ}
    (h : Algebraic U) (g : Algebraic V) : Algebraic (U * V) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum _ fun k => (h i k).mul (g k j)

theorem scale {U : Matrix E F ℂ} {z : ℂ}
    (h : Algebraic U) (g : IsAlgebraic ℤ z) : Algebraic (z • U) :=
  fun i j => g.mul (h i j)

theorem one (E : Type) [DecidableEq E] : Algebraic (1 : Matrix E E ℂ) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact isAlgebraic_one
  exact isAlgebraic_zero

variable [Fintype E] [DecidableEq E]

theorem inv {U : Matrix.unitaryGroup E ℂ} (h : Algebraic U.val) :
    Algebraic (U⁻¹).val :=
  fun i j => conj_algebraic (h j i)

theorem reindex [Fintype F] [DecidableEq F] (e : F ≃ E)
    {U : Matrix.unitaryGroup E ℂ} (h : Algebraic U.val) : Algebraic (relabel e U).val := by
  rw [relabel_apply]
  exact fun i j => h (e i) (e j)

theorem det {U : Matrix E E ℂ} (h : Algebraic U) : IsAlgebraic ℤ U.det := by
  rw [Matrix.det_apply]
  apply sum
  intro σ
  have hp := prod (f := fun i => U (σ i) i) Finset.univ (fun i => h (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he
  · simpa [he] using hp
  simpa [he] using hp.neg

end Algebraic

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
