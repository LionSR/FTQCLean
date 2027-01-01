/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Output

/-!
# A physically prepared unused position

An even number of data bits needs one extra zero to pair the
register including its work patch. This is a source transformation
on states, including unnormalized branches.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace Pad

variable {n k : ℕ} {Y : Type}

noncomputable def add (n : ℕ) : Matrix (Logical.Bits (n + 1)) (Logical.Bits n) ℂ :=
  Matrix.of fun y x => if y = Logical.extend x then 1 else 0

theorem isometry (n : ℕ) : (add n)ᴴ * add n = 1 := by
  ext x y
  simp [Matrix.mul_apply, Matrix.one_apply, add, Logical.extend_injective.eq_iff, eq_comm]

theorem mass_add (ψ : Logical.State n) : mass (add n *ᵥ ψ) = mass ψ := by
  apply Complex.ofReal_injective
  rw [mass_complex, mass_complex, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, isometry, Matrix.one_mulVec]

theorem basis (x : Logical.Bits n) : add n *ᵥ Logical.ket x = Logical.ket (Logical.extend x) := by
  rw [Logical.ket, Matrix.mulVec_single_one]
  ext y
  simp [Logical.ket, add, Pi.single_apply]

theorem update (x : Logical.Bits n) (i : Fin n) (b : F2) :
    Function.update (Logical.extend x) i.succ b = Logical.extend (Function.update x i b) := by
  funext j
  cases j using Fin.cases with
  | zero => rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]; simp
  | succ j => by_cases h : j = i <;> simp [h]

theorem apply_column (f : Logical.Bits n → Logical.State n)
    (g : Logical.Bits (n + 1) → Logical.State (n + 1))
    (h : ∀ x, g (Logical.extend x) = add n *ᵥ f x) (ψ : Logical.State n) :
    Logical.linear g (add n *ᵥ ψ) = add n *ᵥ Logical.linear f ψ := by
  rw [Logical.linear, Logical.linear, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, ← h, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [add, Matrix.of_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul,
    Fintype.sum_ite_eq']

end Pad

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
