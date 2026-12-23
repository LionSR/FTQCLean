/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.GuardedBudget
import FTQCLean.FT.AharonovBenOr.Network.Basis.Bundle

/-!
# Placing an encoded blank in one addressed row
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

local instance noInput : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

def emptyInput (S : Ports) : grid start S ≃ start :=
  ⟨Prod.fst, fun i => Empty.elim i, fun i => Empty.elim i.1, fun i => Empty.elim i⟩

theorem one_blank (T : Act Q S one) (a : Q) :
    blocks (rename (Panel.oneRow S) (emptyInput S) (T * loadWord (fun _ => a))) =
      bank (A := one) (fun _ => outputBlock T) * loadWord (fun _ => a) *
        bank (fun _ : start => inputBlock (0 : Act Q one S)) := by
  ext x y
  rw [one_bank]
  conv_rhs =>
    rw [Matrix.mul_apply, Fintype.sum_unique, Entrance.void_bank, mul_one, Matrix.mul_apply]
  change (T * loadWord (A := one) (fun _ => a)) (x ())
    (move Q (emptyInput S) ((collect start S Q).symm y)) = _
  erw [Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rfl

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

def blankStep := h.prepare.wires (emptyInput S) (Panel.oneRow S)

theorem blank_timed : h.blankStep.Timed := h.prepareSpread.choose

theorem blank_step (hn : n ≤ k) (hk : k ≤ q)
    {Y : Space Q one start} (hg : loadWord (fun _ => W.blank) ∈ Y)
    {M : Act Q (grid one S) (grid start S)} (hm : Branch h.blankStep n M) :
    blocks M ∈ rectangleSpace h.code k n Y := by
  obtain ⟨N, hN, rfl⟩ := hm
  let V := rectangleSpace h.code k n Y
  have hh := h.prepare_branch (show n * 1 ≤ n by omega) (hn.trans hk) hN
  refine Submodule.span_induction
    (p := fun R _ => blocks (rename (Panel.oneRow S) (emptyInput S) R) ∈ V)
    ?_ V.zero_mem (fun _ _ _ _ => V.add_mem) (fun a _ _ => V.smul_mem a) hh
  rintro _ ⟨T, ht, rfl⟩
  exact Submodule.subset_span ⟨fun _ => 0, fun _ => T, _, fun i => isEmptyElim i,
    fun _ => ht, hg, one_blank T W.blank⟩

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
