/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.List
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Workspace

/-!
# Physical lookup and uncomputation

For an arbitrary field-valued table the compiler allocates all prefix
products, performs the addressed schedule and releases the zeroed
workspace. The resulting Kraus maps are scalar multiples of a single
permutation on the data and its control.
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

open FeedbackGate FeedbackCircuit

def translate [AddGroup Y] (f : X → Y) : Equiv.Perm (Y × X) where
  toFun x := (x.1 + f x.2, x.2)
  invFun x := (x.1 - f x.2, x.2)
  left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl

theorem scratch_view {L : Layout Σp X} {M : Layout Σp Y} {N : Layout Σp Z}
    [Occupied L] [Occupied M] [DecidableEq X] [DecidableEq Z]
    (w : Wiring (L.pair M) N) {u : Program G₁ N N} (a : Equiv.Perm X) {b : Equiv.Perm Z}
    (hu : u.Line (forwardMatrix b))
    (h : ∀ x, b (w.basis (x, origin M)) = w.basis (a x, origin M)) :
    (scratch (u.route w w)).Line (forwardMatrix a) := by
  let := M.unpack.symm.decidableEq
  let c := w.basis.trans (b.trans w.basis.symm)
  apply scratch_perm (routed_perm w c hu _) a
  · intro x
    change w.basis.symm (b (w.basis (x, origin M))) = _
    rw [h, Equiv.symm_apply_apply]
  · intro x
    exact (w.basis.apply_symm_apply _).symm

variable [Fintype I] [DecidableEq I] [Nonempty I]

local notation "R" => registers p I

def table (f : (I → κ) → (I → κ)) : Program G₁ ((registers p I).pair R) ((registers p I).pair R) :=
  let w := packTable p I (factorCount I p)
  scratch (L := (registers p I).pair (registers p I))
    (M := Wₚ (Aux (factorCount I p)))
    ((listProgram (table_room _) (tableSchedule f)).route w w)

theorem table_line (f : (I → κ) → (I → κ)) :
    (table f).Line (forwardMatrix (translate f)) := by
  apply scratch_view (L := (registers p I).pair (registers p I))
    (M := Wₚ (Aux (factorCount I p))) (packTable p I _) _ (list_exact _ _).line
  rintro ⟨x, y⟩
  let n := factorCount I p
  change schedulePerm (tableSchedule f) ((packTable p I n).basis
    ((x, y), origin (Wₚ (Aux n)))) = (packTable p I n).basis
      ((x + f y, y), origin (Wₚ (Aux n)))
  rw [table_zero, tableSchedule_apply, table_zero]

theorem table_time (f : (I → κ) → (I → κ)) :
    (table f).time = (tableSchedule f).length + 3 := by
  unfold table
  rw [scratch_time, Program.route_time, list_time]

end

end FTQCLean.AharonovBenOr.PolynomialMachine
