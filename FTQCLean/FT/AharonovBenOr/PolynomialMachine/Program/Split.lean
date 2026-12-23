/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Window

/-!
# Resolving joint errors on a data and spectator column

Any matrix on the pair, even one acting jointly on both words,
expands into product maps with the same allowed bad set. The
expansion concerns linear maps and carries no independence claim.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [DecidableEq X] [DecidableEq Y]

abbrev PairEntry (X Y : Type) := Option ((X × Y) × (X × Y))

def pairWeight (D : Matrix (X × Y) (X × Y) ℂ) (b : Bool) : PairEntry X Y → ℂ
  | none => if b then 0 else 1
  | some (x, y) => if b then D x y else 0

def sideUnit (b : Bool) (f : X × Y → Z) [DecidableEq Z] :
    PairEntry X Y → Matrix Z Z ℂ
  | none => 1
  | some (x, y) => if b then Matrix.single (f x) (f y) 1 else 1

omit [DecidableEq X] [DecidableEq Y] in
theorem side_unit_false (f : X × Y → Z) [DecidableEq Z] (z : PairEntry X Y) :
    sideUnit false f z = 1 := by
  cases z <;> rfl

theorem tensor_single (a b : X × Y) :
    (Matrix.single a.1 b.1 (1 : ℂ)) ⊗ₖ (Matrix.single a.2 b.2 (1 : ℂ)) =
      Matrix.single a b (1 : ℂ) := by
  ext x y
  simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Prod.ext_iff]
  split_ifs <;> simp_all

variable [Fintype X] [Fintype Y]

theorem pair_sum (D : Matrix (X × Y) (X × Y) ℂ) (b : Bool) (h : b = false → D = 1) :
    ∑ z, pairWeight D b z • (sideUnit b Prod.fst z ⊗ₖ sideUnit b Prod.snd z) = D := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  cases b with
  | false =>
    simp [pairWeight, sideUnit, h rfl]
  | true =>
    simp only [pairWeight, ite_true, zero_smul, zero_add]
    refine Eq.trans ?_ (Matrix.matrix_eq_sum_single D).symm
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [sideUnit, sideUnit, ite_eq_left rfl, ite_eq_left rfl, tensor_single,
      Matrix.smul_single, smul_eq_mul, mul_one]

variable [Fintype I] [DecidableEq I]

theorem split_columns (D : I → Matrix (X × Y) (X × Y) ℂ) (s : Finset I)
    (hd : ∀ i ∉ s, D i = 1) :
    ∃ (c : (I → PairEntry X Y) → ℂ)
      (A : (I → PairEntry X Y) → I → Matrix X X ℂ)
      (B : (I → PairEntry X Y) → I → Matrix Y Y ℂ),
      (∀ z i, i ∉ s → A z i = 1 ∧ B z i = 1) ∧
      Matrix.piKron D = ∑ z, c z • Matrix.piKron (fun i => A z i ⊗ₖ B z i) := by
  let b := fun i => decide (i ∈ s)
  let w := fun i => pairWeight (D i) (b i)
  let A := fun (z : I → PairEntry X Y) i => sideUnit (b i) Prod.fst (z i)
  let B := fun (z : I → PairEntry X Y) i => sideUnit (b i) Prod.snd (z i)
  refine ⟨fun z => ∏ i, w i (z i), A, B, ?_, ?_⟩
  · intro z i hi
    have h : b i = false := decide_eq_false hi
    simp only [A, B, h, side_unit_false, and_self]
  ext x y
  have he : ∀ i, D i (x i) (y i) =
      ∑ z, w i z * (sideUnit (b i) Prod.fst z ⊗ₖ sideUnit (b i) Prod.snd z) (x i) (y i) := by
    intro i
    have ht := pair_sum (D i) (b i) (fun h => hd i (of_decide_eq_false h))
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun M : Matrix (X × Y) (X × Y) ℂ => M (x i) (y i)) ht.symm
  simp only [Matrix.piKron_apply, he, Fintype.prod_sum, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, A, B]

end

end FTQCLean.AharonovBenOr.PolynomialMachine
