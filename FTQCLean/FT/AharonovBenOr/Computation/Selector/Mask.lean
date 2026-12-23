/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Absorb

/-!
# A faulty selector may affect all candidate wires in its column
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

def affected (A : Ports) (p : S → Bool) : grid A S → Bool := fun i => p i.2

def focus (p : S → Bool) (x : Wire (active (affected A p)) Q) :
    Wire (active p) (words A Q) :=
  fun i a => x ⟨(a, i.val), i.property⟩

theorem untouched (p : S → Bool) (x y : Wire (grid A S) Q) :
    (parts p (words A Q) (columns A S Q x)).2 = (parts p (words A Q) (columns A S Q y)).2 ↔
      (parts (affected A p) Q x).2 = (parts (affected A p) Q y).2 := by
  constructor
  · intro h
    funext i
    exact congrFun (congrFun h (⟨i.val.2, i.property⟩ : inactive p)) i.val.1
  intro h
  funext i a
  exact congrFun h (⟨(a, i.val), i.property⟩ : inactive (affected A p))

theorem weave_mask (p : S → Bool) (L : S → Act Q A A)
    (hl : ∀ i, p i = false → ∃ z : ℂ, L i = z • (1 : Act Q A A)) :
    weave L ∈ onMask (affected A p) Q := by
  have hh (i : inactive p) := hl i.val (Bool.eq_false_iff.mpr i.property)
  choose c hc using hh
  let D := bank (Q := words A Q) (X := words A Q) (fun i : active p => L i.val)
  let N := D.submatrix (focus p) (focus p)
  have he : weave L = (∏ i, c i) • liftActive (affected A p) N := by
    ext x y
    change bank (Q := words A Q) (X := words A Q) L (columns A S Q x) (columns A S Q y) = _
    erw [bank_restrict (Q := words A Q) p, funext hc,
      bank_scalar (Q := words A Q), Matrix.smul_apply, Matrix.one_apply,
      if_congr (untouched p x y) rfl rfl, Matrix.smul_apply]
    let a := parts (affected A p) Q x
    let b := parts (affected A p) Q y
    change N a.1 b.1 * ((∏ i, c i) • (if a.2 = b.2 then 1 else 0)) =
      (∏ i, c i) • (N a.1 b.1 * (1 : Act Q (inactive (affected A p)) _) a.2 b.2)
    rw [Matrix.one_apply, mul_smul_comm]
  rw [he]
  exact Submodule.smul_mem _ _ (lift_mem _ _)

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
