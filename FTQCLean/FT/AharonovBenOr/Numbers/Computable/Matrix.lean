/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Matrix
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Root
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Unit

/-!
# Polynomial-time matrix entries and a complete grid at every scale
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

open PolynomialDensity

variable {E F N : Type}

def PolyEntries (U : Matrix E F ℂ) := ∀ i j, PolyNumber (U i j)

theorem PolyNumber.neg (h : PolyNumber z) : PolyNumber (-z) := by
  simpa only [zero_sub] using zero.sub h

theorem Algebraic.polynomial {U : Matrix E F ℂ} (h : Algebraic U) : PolyEntries U :=
  fun i j => PolyNumber.algebraic (h i j)

theorem PolyEntries.mul [Fintype N] {U : Matrix E N ℂ} {V : Matrix N F ℂ}
    (h : PolyEntries U) (g : PolyEntries V) : PolyEntries (U * V) := by
  intro i j
  rw [Matrix.mul_apply]
  exact PolyNumber.sum _ fun k => (h i k).mul (g k j)

theorem PolyEntries.scale {U : Matrix E F ℂ} (h : PolyEntries U) (g : PolyNumber z) :
    PolyEntries (z • U) :=
  fun i j => g.mul (h i j)

variable [Fintype E] [DecidableEq E]

theorem PolyEntries.reindex [Fintype F] [DecidableEq F] (e : F ≃ E)
    {U : Matrix.unitaryGroup E ℂ} (h : PolyEntries U.val) : PolyEntries (relabel e U).val := by
  rw [relabel_apply]
  exact fun i j => h (e i) (e j)

theorem PolyEntries.det {U : Matrix E E ℂ} (h : PolyEntries U) : PolyNumber U.det := by
  rw [Matrix.det_apply]
  apply PolyNumber.sum
  intro σ
  have hp := PolyNumber.prod (f := fun i => U (σ i) i) univ (fun i => h (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he
  · simpa [he] using hp
  simpa [he] using hp.neg

theorem PolyEntries.names {U : Matrix.specialUnitaryGroup (Fin d) ℂ} (h : PolyEntries U.val) :
    ∃ v : ℕ → Grid d, Fast unary (grid d) v ∧ Names v U.val ∧ ∀ k, Small (v k) (2 ^ k) := by
  choose t ht he using fun i j => (h i j).unit (entry_bound U i j)
  exact ⟨fun k i j => t i j k, Fast.make_grid ht, fun k i j => (he i j k).1,
    fun k i j => (he i j k).2⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
