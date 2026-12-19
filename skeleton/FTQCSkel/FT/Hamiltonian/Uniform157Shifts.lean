/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentClifford
import FTQCSkel.FT.Hamiltonian.Uniform157Block

/-!
# Lemma 15.7: the logical shifts of a family of blocks

The \*-decoder of one level of the Steane simulation (Gottesman, Section 14.4.2) decodes one
bit from each of a family of blocks of seven bits of the configuration: the cells of the
measurement of a measurement gadget, the cells of the seven preparations of the data block of
a preparation gadget, the seven qubits of a data block at the end. The logical shift of a
configuration of the simulated circuit is the product of the logical shifts
(`QHam.blockShift`) of the blocks that it flips. This file proves, for any family of blocks
whose flips commute, do not change the frame estimates, and change the decoded bit of their
own block only, that these products are a representation by isometries that moves the decoded
configuration by the shift: the fields `dC_mem`, `sh_add`, `sh_inner`, `sh_fibre` of
`QHam.StarShift`.

## Main definitions

* `QHam.BlockFam`, `QHam.BlockFam.IsOk`: a family of blocks and its compatibility.
* `QHam.BlockFam.sh`: the product of the logical shifts of a set of blocks.
* `QHam.cfgT`, `QHam.BlockFam.dCfg`, `QHam.BlockFam.shCfg`: the group of the shifts, the decoded
  configuration and the logical shifts when the blocks are the live cells and the qubits of a
  circuit.

## Main statements

* `QHam.BlockFam.sh_add`, `QHam.BlockFam.sh_inner`, `QHam.BlockFam.sh_single_ne_zero`.
* `QHam.BlockFam.shCfg_add`, `QHam.BlockFam.shCfg_inner`, `QHam.BlockFam.shCfg_fibre`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 14.4.2 (the \*-decoder); Lemma 15.7 (p. 312), eq. (15.67).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower

/-- **A family of blocks** of seven bits on a set `X` of configurations: for every block, the
flips of the configuration by the words of seven bits, the frame estimate of the other kind,
and the decoded bit. -/
structure BlockFam (X ι : Type) where
  /-- The flips of the block. -/
  fl : ι → W7 → X → X
  /-- The frame estimate that gives the signs of the flips of the block. -/
  e : ι → X → W7
  /-- The decoded bit of the block. -/
  d : ι → X → Bool

namespace BlockFam

variable {X ι : Type}

/-- **The compatibility of a family of blocks**: the flips of every block are an action, the
flips of any two blocks commute, no flip changes a frame estimate, the flip of a block by a
representative of the logical operator changes its decoded bit, and the flips of a block do
not change the decoded bits of the other blocks. -/
structure IsOk (F : BlockFam X ι) : Prop where
  flip : ∀ i, IsFlipAction (F.fl i)
  comm : ∀ i j u v p, F.fl i u (F.fl j v p) = F.fl j v (F.fl i u p)
  est : ∀ i j u p, F.e i (F.fl j u p) = F.e i p
  dec_self : ∀ i o p, F.d i (F.fl i (oddRep o) p) = !F.d i p
  dec_other : ∀ i j, i ≠ j → ∀ u p, F.d j (F.fl i u p) = F.d j p

/-- **The logical shift of a set of blocks**: the product of the logical shifts of the blocks
`i` with `t i = true` (in the order of an enumeration; they commute for a compatible family). -/
noncomputable def sh [Fintype X] [Fintype ι] (F : BlockFam X ι) (t : ι → Bool) :
    (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
  (((univ.filter fun i => t i = true).toList.map fun i => blockShift (F.fl i) (F.e i)).foldr
    (fun A B => A ∘ₗ B) LinearMap.id)

-- SKEL unit=g15.ls_shifts size=M route=symmetric difference; blockShift_comm and comp_self
/-- **The logical shifts of the sets of blocks are a representation** of the group of the
sets of blocks. -/
theorem sh_add [Fintype X] [Fintype ι] {F : BlockFam X ι} (hF : F.IsOk) (t t' : ι → Bool) :
    F.sh (t + t') = F.sh t ∘ₗ F.sh t' :=
  sorry

-- SKEL unit=g15.ls_shifts size=S route=induction on the list with blockShift_inner
/-- **The logical shift of a set of blocks preserves the inner product.** -/
theorem sh_inner [Fintype X] [Fintype ι] {F : BlockFam X ι} (hF : F.IsOk) (t : ι → Bool)
    (ξ ξ' : X → ℂ) :
    ∑ p, star (F.sh t ξ p) * F.sh t ξ' p = ∑ p, star (ξ p) * ξ' p :=
  sorry

-- SKEL unit=g15.ls_shifts size=M route=induction on the list; blockShift_single_ne_zero
/-- **The logical shift of a set of blocks moves the decoded bits by the set**: it sends a
configuration to configurations whose decoded bits differ exactly on the blocks of the set. -/
theorem sh_single_ne_zero [Fintype X] [DecidableEq X] [Fintype ι] {F : BlockFam X ι}
    (hF : F.IsOk) {t : ι → Bool} {p p' : X} (h : F.sh t (Pi.single p 1) p' ≠ 0) (i : ι) :
    F.d i p' + t i = F.d i p :=
  sorry

end BlockFam

/-! ### The blocks of the live cells and of the qubits of a circuit -/

section Cfg

variable {X L Q : Type} [Fintype L] [Fintype Q]
  (live : L → Prop) [DecidablePred live]

/-- The set of blocks flipped by a shift of the configurations: the live cells that it flips and
the qubits that it flips. -/
def cfgIdx (t : Cfg L Q) : {l : L // live l} ⊕ Q → Bool :=
  Sum.elim (fun l => t.1 l.val) fun q => decide (t.2 q = 1)

omit [Fintype L] [Fintype Q] [DecidablePred live] in
/-- **The group of the shifts**: the shifts that flip live cells only. -/
def cfgT : AddSubgroup (Cfg L Q) where
  carrier := {t | ∀ l, ¬ live l → t.1 l = false}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a b ha hb l hl
    change a.1 l + b.1 l = false
    rw [ha l hl, hb l hl]
    rfl
  neg_mem' := by
    intro a ha l hl
    change -(a.1 l) = false
    rw [ha l hl]
    rfl

omit [Fintype L] [Fintype Q] [DecidablePred live] in
theorem mem_cfgT {t : Cfg L Q} : t ∈ cfgT live ↔ ∀ l, ¬ live l → t.1 l = false :=
  Iff.rfl

/-- **The decoded configuration of a family of blocks** indexed by the live cells and the
qubits: the decoded bit of every live cell and of every qubit, and `0` on the other cells. -/
def BlockFam.dCfg (F : BlockFam X ({l : L // live l} ⊕ Q)) (p : X) : Cfg L Q :=
  (fun l => if h : live l then F.d (Sum.inl ⟨l, h⟩) p else false,
    fun q => if F.d (Sum.inr q) p then 1 else 0)

/-- **The logical shift of a shift of the configurations**: that of the set of the blocks it
flips. -/
noncomputable def BlockFam.shCfg [Fintype X] (F : BlockFam X ({l : L // live l} ⊕ Q))
    (t : Cfg L Q) : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
  F.sh (cfgIdx live t)

omit [Fintype L] [Fintype Q] in
/-- The decoded configuration lies in the group of the shifts. -/
theorem BlockFam.dCfg_mem (F : BlockFam X ({l : L // live l} ⊕ Q)) (p : X) :
    F.dCfg live p ∈ cfgT live :=
  fun l hl => by simp [BlockFam.dCfg, hl]

-- SKEL unit=g15.ls_shifts size=S route=cfgIdx is additive; BlockFam.sh_add
/-- **The logical shifts are a representation** of the shifts of the configurations. -/
theorem BlockFam.shCfg_add [Fintype X] {F : BlockFam X ({l : L // live l} ⊕ Q)}
    (hF : F.IsOk) (t t' : Cfg L Q) :
    F.shCfg live (t + t') = F.shCfg live t ∘ₗ F.shCfg live t' :=
  sorry

/-- **The logical shifts preserve the inner product.** -/
theorem BlockFam.shCfg_inner [Fintype X] {F : BlockFam X ({l : L // live l} ⊕ Q)}
    (hF : F.IsOk) (t : Cfg L Q) (ξ ξ' : X → ℂ) :
    ∑ p, star (F.shCfg live t ξ p) * F.shCfg live t ξ' p = ∑ p, star (ξ p) * ξ' p :=
  F.sh_inner hF _ ξ ξ'

-- SKEL unit=g15.ls_shifts size=S route=BlockFam.sh_single_ne_zero on every cell and qubit
/-- **The logical shift of a shift `t` flipping live cells only moves the decoded configuration
by `t`.** -/
theorem BlockFam.shCfg_fibre [Fintype X] [DecidableEq X]
    {F : BlockFam X ({l : L // live l} ⊕ Q)} (hF : F.IsOk) {t : Cfg L Q}
    (ht : t ∈ cfgT live) {p p' : X} (h : F.shCfg live t (Pi.single p 1) p' ≠ 0) :
    F.dCfg live p' + t = F.dCfg live p :=
  sorry

end Cfg

end QHam
