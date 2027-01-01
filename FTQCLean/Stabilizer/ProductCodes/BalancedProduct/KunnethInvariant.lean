/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.BalancedProduct.Kunneth

/-!
# The homology of a balanced product is the invariant part of the homology

Breuckmann–Eberhardt (arXiv:2103.06309v2, App. A.6, L1081–1082) state, for a finite group `G`
of odd order acting on complexes `C` and `D` over `𝔽₂`, the balanced Künneth formula
`H_n(C ⊗_G D) ≅ ⊕_{p+q=n} H_p(C) ⊗_G H_q(D)`. Its proof has two steps:

1. the homology of the quotient `E/G` of a complex with a `G`-action is the `G`-invariant part
   `H_n(E)^G` of the homology of `E` (taking invariants is exact when `|G|` is invertible);
2. applied to `E = C ⊗ D`: `H_n(C ⊗ D) ≅ ⊕ H_p(C) ⊗ H_q(D)` equivariantly (Künneth over a
   field) and `(M ⊗ N)^G ≅ M ⊗_G N` for `|G|` invertible.

`Stabilizer/ProductCodes/BalancedProduct/Kunneth.lean` identifies `H_n(E/G)` with
`(Z_n ∩ E_n^G)/(B_n ∩ E_n^G)`. This file completes **step 1**: with
`W_n = {z ∈ Z_n | g z + z ∈ B_n for all g}`, the preimage in the cycles of the `G`-invariant
homology classes, `W_n = (Z_n ∩ E_n^G) + B_n` for `|G|` odd (averaging over the group), so
`b_n(E/G) = dim W_n − dim B_n = dim H_n(E)^G`.

The second step, the identification of the invariant homology `H_n(C ⊗ D)^G` with
`⊕_{p+q=n} H_p(C) ⊗_G H_q(D)` (an equivariant Künneth formula for `BasedComplex.tensor` and the
comparison of invariants with coinvariants), is in
`Stabilizer/ProductCodes/BalancedProduct/KunnethFormula.lean`
(`IsAction.betti_balancedProduct_eq_sum`).

## Main definitions

* `IsAction.invariantClasses`: the cycles whose homology class is `G`-invariant.

## Main statements

* `IsAction.d_mulVec_comp_act`: the action on chains commutes with the boundary.
* `IsAction.invariantClasses_eq`: `W_n = (Z_n ∩ E_n^G) ⊔ B_n` for `|G|` odd.
* `IsAction.betti_quotient_eq_invariant`: `b_n(E/G) = dim W_n − dim B_n`.
* `IsAction.betti_balancedProduct_eq_invariant`: the same for `C ⊗_G D`, the invariant
  homology of `C ⊗ D`.
-/

open Finset Matrix

namespace BasedComplex.IsAction

variable {G : Type*} [Group G] {C : BasedComplex} {act : C.CellAction G} (A : C.IsAction act)

include A in
/-- **The action on chains commutes with the boundary** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1076–1078: `G` acts on the complex by chain maps):
`∂ (x ∘ g) = (∂ x) ∘ g`. -/
theorem d_mulVec_comp_act (i : ℕ) (g : G) (x : C.Cell (i + 1) → F2) :
    C.d i *ᵥ (x ∘ act (i + 1) g) = (C.d i *ᵥ x) ∘ act i g := by
  funext a
  simp only [mulVec, dotProduct, Function.comp_apply]
  refine Fintype.sum_equiv (act (i + 1) g) _ _ fun b ↦ ?_
  rw [← A.d_act i g a b]

include A in
/-- Translating a boundary by the group gives a boundary (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1076–1078). -/
theorem comp_act_mem_boundaries {n : ℕ} (g : G) {x : C.Cell n → F2}
    (hx : x ∈ C.boundaries n) : x ∘ act n g ∈ C.boundaries n := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨y ∘ act (n + 1) g, A.d_mulVec_comp_act n g y⟩

include A in
/-- Translating a cycle by the group gives a cycle (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.6, L1076–1078). -/
theorem comp_act_mem_cycles : ∀ {n : ℕ} (g : G) {x : C.Cell n → F2},
    x ∈ C.cycles n → x ∘ act n g ∈ C.cycles n
  | 0, _, _, _ => Submodule.mem_top
  | i + 1, g, x, hx => by
    change C.d i *ᵥ x = 0 at hx
    change C.d i *ᵥ (x ∘ act (i + 1) g) = 0
    rw [A.d_mulVec_comp_act, hx]
    rfl

/-- **The cycles with `G`-invariant homology class**, `W_n = {z ∈ Z_n | z ∘ g + z ∈ B_n}`: the
preimage in `Z_n` of the invariant part `H_n^G` of the homology (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1081–1082). -/
def invariantClasses (_ : C.IsAction act) (n : ℕ) : Submodule F2 (C.Cell n → F2) where
  carrier := {z | z ∈ C.cycles n ∧ ∀ g : G, z ∘ act n g + z ∈ C.boundaries n}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨add_mem hx hy, fun g ↦ ?_⟩
    have : (x + y) ∘ act n g + (x + y) = (x ∘ act n g + x) + (y ∘ act n g + y) := by
      funext a; simp only [Pi.add_apply, Function.comp_apply]; abel
    rw [this]
    exact add_mem (hx' g) (hy' g)
  zero_mem' := ⟨zero_mem _, fun g ↦ by
    have : (0 : C.Cell n → F2) ∘ act n g + 0 = 0 := by funext a; simp
    rw [this]
    exact zero_mem _⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    refine ⟨Submodule.smul_mem _ c hx, fun g ↦ ?_⟩
    have : (c • x) ∘ act n g + c • x = c • (x ∘ act n g + x) := by
      funext a; simp [mul_add]
    rw [this]
    exact Submodule.smul_mem _ c (hx' g)

theorem mem_invariantClasses {n : ℕ} {z : C.Cell n → F2} :
    z ∈ A.invariantClasses n ↔
      z ∈ C.cycles n ∧ ∀ g : G, z ∘ act n g + z ∈ C.boundaries n :=
  Iff.rfl

/-- **Invariant classes are represented by invariant cycles** (odd order; Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1081–1082): `W_n = (Z_n ∩ E_n^G) ⊔ B_n`. A cycle `z` with
invariant class differs from its average `Σ_g z ∘ g` by `Σ_g (z ∘ g + z)`, a boundary, since
`|G| ≡ 1 (mod 2)`. -/
theorem invariantClasses_eq [Fintype G] (hG : Odd (Fintype.card G)) (n : ℕ) :
    A.invariantClasses n = (C.cycles n ⊓ A.invariants n) ⊔ C.boundaries n := by
  apply le_antisymm
  · rintro z ⟨hz, hz'⟩
    set avg : C.Cell n → F2 := ∑ g : G, z ∘ act n g with havg
    have havgZ : avg ∈ C.cycles n := Submodule.sum_mem _ fun g _ ↦ A.comp_act_mem_cycles g hz
    have havgI : avg ∈ A.invariants n := by
      intro h a
      simp only [havg, Finset.sum_apply, Function.comp_apply]
      refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g ↦ ?_
      simp only [Equiv.coe_mulRight, act_mul_apply]
    have hsum : z = avg + ∑ g : G, (z ∘ act n g + z) := by
      rw [Finset.sum_add_distrib, ← havg, Finset.sum_const, Finset.card_univ, ← add_assoc,
        F2.vec_add_self, zero_add]
      funext a
      simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_eq_one_iff_odd.2 hG, one_mul]
    rw [hsum]
    exact Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨havgZ, havgI⟩)
      (Submodule.sum_mem _ fun g _ ↦ hz' g)
  · refine sup_le ?_ ?_
    · rintro z ⟨hz, hzI⟩
      refine ⟨hz, fun g ↦ ?_⟩
      have : z ∘ act n g + z = 0 := by
        funext a
        simp only [Pi.add_apply, Function.comp_apply, hzI g a, Pi.zero_apply]
        exact CharTwo.add_self_eq_zero _
      rw [this]
      exact zero_mem _
    · intro z hz
      exact ⟨C.boundaries_le_cycles n hz, fun g ↦ add_mem (A.comp_act_mem_boundaries g hz) hz⟩

/-- **Homology of the quotient is the invariant homology** (odd order; Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1081–1082, first step of the balanced Künneth formula):
`b_n(E/G) = dim W_n − dim B_n = dim H_n(E)^G`. -/
theorem betti_quotient_eq_invariant [Fintype G] (hG : Odd (Fintype.card G)) (n : ℕ) :
    A.quotient.betti n =
      Module.finrank F2 (A.invariantClasses n) - Module.finrank F2 (C.boundaries n) := by
  rw [A.betti_quotient hG, A.invariantClasses_eq hG]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (C.cycles n ⊓ A.invariants n)
    (C.boundaries n)
  have hinf : C.cycles n ⊓ A.invariants n ⊓ C.boundaries n = C.boundaries n ⊓ A.invariants n := by
    rw [inf_right_comm, inf_eq_right.2 (C.boundaries_le_cycles n), inf_comm]
  rw [hinf] at h
  omega

/-- **Homology of the balanced product is the invariant homology of the tensor product** (odd
order; Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1081–1082, first step of the
balanced Künneth formula): `b_n(C ⊗_G D) = dim H_n(C ⊗ D)^G`, the dimension of the space of
`G`-invariant homology classes of `C ⊗ D` under the diagonal action. -/
theorem betti_balancedProduct_eq_invariant [Fintype G] {D : BasedComplex}
    {actD : D.CellAction G} (B : D.IsAction actD) (hG : Odd (Fintype.card G)) (n : ℕ) :
    (A.balancedProduct B).betti n =
      Module.finrank F2 ((A.tensor B).invariantClasses n) -
        Module.finrank F2 ((C.tensor D).boundaries n) :=
  (A.tensor B).betti_quotient_eq_invariant hG n

end BasedComplex.IsAction
