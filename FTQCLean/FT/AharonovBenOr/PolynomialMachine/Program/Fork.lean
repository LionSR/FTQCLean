/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Reliable

/-!
# A column of independently addressed raw copies

The arithmetic is compiled separately for each source column. A fault
inside one such computation can disturb all its outgoing copies.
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

abbrev Bundle (I Y : Type) := Y × (I → Y)

def identical (I : Type) (y : Y) : Bundle I Y := (y, fun _ => y)

def preserve (f : X → Equiv.Perm Y) : Equiv.Perm (X × Y) where
  toFun t := (t.1, f t.1 t.2)
  invFun t := (t.1, (f t.1).symm t.2)
  left_inv _ := Prod.ext rfl (Equiv.symm_apply_apply _ _)
  right_inv _ := Prod.ext rfl (Equiv.apply_symm_apply _ _)

def copyMap (I X Y : Type) (z : I → Y) [DecidableEq (I → Y)] :
    Equiv.Perm ((X × Y) × (I → Y)) :=
  preserve fun r => Equiv.swap z (fun _ => r.2)

variable (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y)
  (I : Type) [Fintype I] [DecidableEq I]

abbrev copies := M.pair (M.many I)
abbrev privateLayout := L.pair (copies M I)

variable [Occupied L] [Occupied M] [Nonempty I] [DecidableEq Y]

def forkColumn : Program G₁ (L.pair M) (privateLayout L M I) :=
  let base := L.pair M
  let buf := M.many I
  ((allocate base buf).seq (reversible (base.pair buf) (copyMap I X Y (origin buf)))).route
    (Wiring.refl _) (Wiring.assoc L M buf).symm

theorem fork_line [DecidableEq X] : (forkColumn L M I).Line
    (columnsOf fun z => (z.1, identical I z.2)) := by
  let := Fintype.ofEquiv _ L.unpack
  let := Fintype.ofEquiv _ M.unpack
  let base := L.pair M
  let buf := M.many I
  have hp := ((allocate_matrix base buf).line.seq
    (reversible_line (base.pair buf) (copyMap I X Y (origin buf)))).route
    (Wiring.refl _) (Wiring.assoc L M buf).symm
  suffices he :
      ((forwardMatrix (copyMap I X Y (origin buf))) *
        columnsOf (fun x : X × Y => (x, origin buf))).submatrix
          (Wiring.assoc L M buf).symm.basis (Wiring.refl base).basis =
        columnsOf (fun z : X × Y => (z.1, identical I z.2)) by
    rwa [he] at hp
  ext z x
  rw [Matrix.submatrix_apply, post_map, fwd]
  have hv : copyMap I X Y (origin buf) (x, origin buf) =
      (Wiring.assoc L M buf).symm.basis (x.1, identical I x.2) :=
    Prod.ext rfl (Equiv.swap_apply_left _ _)
  change (if (Wiring.assoc L M buf).symm.basis z =
    copyMap I X Y (origin buf) (x, origin buf) then (1 : ℂ) else 0) = _
  rw [hv]
  simp only [(Wiring.assoc L M buf).symm.basis.injective.eq_iff, columnsOf, Matrix.of_apply]

end

end FTQCLean.AharonovBenOr.PolynomialMachine
