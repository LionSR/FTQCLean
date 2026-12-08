/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Logic.Equiv.Defs

/-!
# Registers of several blocks

Configurations of the sites `κ × ι` (several blocks of the same shape) as `κ`-tuples of block
configurations. QICLean's `ManyBody.blockConfigEquiv` and `ManyBody.blockSystem`
(`QICLean/ManyBody/Sites/Block.lean`) treat blocks as the fibres of a map `V → B`; the product case
here is the instance `Prod.fst`, but the two are not definitionally equal. To move upstream to
QICLean (`QICLean/ManyBody/Sites/Block.lean`) as the product case of `blockConfigEquiv`, after
which this file is deleted.

Source: Gottesman, Section 9.1 (blocks).

## Main definitions

* `Register.blocks`: configurations of `κ × ι` as `κ`-tuples of configurations of `ι`.
-/

variable {ι κ : Type*}

namespace Register

/-- Configurations of the sites `κ × ι` as `κ`-tuples of configurations of blocks: block `k`
consists of the sites `(k, i)`. This regroups a register of several blocks as a register whose
sites are the blocks. -/
def blocks (X : κ × ι → Type*) : (∀ p, X p) ≃ ∀ k, ∀ i, X (k, i) where
  toFun f k i := f (k, i)
  invFun g p := g p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem blocks_apply (X : κ × ι → Type*) (f : ∀ p, X p) (k : κ) (i : ι) :
    blocks X f k i = f (k, i) :=
  rfl

@[simp]
theorem blocks_symm_apply (X : κ × ι → Type*) (g : ∀ k, ∀ i, X (k, i)) (p : κ × ι) :
    (blocks X).symm g p = g p.1 p.2 :=
  rfl

end Register
