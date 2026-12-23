/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Table

/-!
# A physical compiler for private reversible control

Two evaluations suffice for any permutation. The first computes the
new word. The second subtracts the inverse at this word to erase the
original, so the final trace reveals no information.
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

theorem cross_perm {L : Layout Σp X} {M : Layout Σp Y}
    [DecidableEq X] [DecidableEq Y]
    (i o : Wiring L M) {u : Program G₁ M M} (a : Equiv.Perm X) {b : Equiv.Perm Y}
    (hu : u.Line (forwardMatrix b)) (h : ∀ x, b (i.basis x) = o.basis (a x)) :
    (u.route i o).Line (forwardMatrix a) := by
  have he : (forwardMatrix b).submatrix o.basis i.basis = forwardMatrix a := by
    ext x y
    rw [Matrix.submatrix_apply, fwd, fwd, h]
    simp only [o.basis.injective.eq_iff]
  rw [← he]
  exact hu.route i o

variable [Fintype I] [DecidableEq I] [Nonempty I]

def reversibleWord (e : Equiv.Perm (I → κ)) : Program G₁ (Wₚ I) (Wₚ I) :=
  let swap := Wiring.flip (Wₚ I) (Wₚ I)
  scratch (((table e).route swap (Wiring.refl _)).seq
    ((table (fun x => -e.symm x)).route swap swap))

theorem reversible_word (e : Equiv.Perm (I → κ)) :
    (reversibleWord e).Line (forwardMatrix e) := by
  let swap := Wiring.flip (Wₚ I) (Wₚ I)
  let a := (Equiv.prodComm _ _).trans (translate e)
  let b := controlledAdd (fun x => -e.symm x)
  have hp := cross_perm swap (Wiring.refl _) a (table_line e) (fun _ => rfl)
  have hq := routed_perm swap b (table_line fun x => -e.symm x) (fun _ => rfl)
  have hs := hp.seq hq
  rw [perm_seq] at hs
  apply scratch_perm hs
  intro x
  change ((0 : I → κ) + e x, x + -e.symm (0 + e x)) = (e x, 0)
  simp

def reversible (L : Layout Σp X) [Occupied L] (e : Equiv.Perm X) :
    Program G₁ L L :=
  letI := Occupied.site (L := L)
  let w := linearize L (Equiv.refl _)
  (reversibleWord (w.basis.symm.trans (e.trans w.basis))).route w w

theorem reversible_line (L : Layout Σp X) [Occupied L] [DecidableEq X]
    (e : Equiv.Perm X) : (reversible L e).Line (forwardMatrix e) := by
  have := Occupied.site (L := L)
  let w := linearize L (Equiv.refl _)
  apply routed_perm w _ (reversible_word (w.basis.symm.trans (e.trans w.basis)))
  intro x
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]

end

end FTQCLean.AharonovBenOr.PolynomialMachine
