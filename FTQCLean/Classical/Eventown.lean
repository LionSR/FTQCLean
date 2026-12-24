/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Dual
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Card

/-!
# Eventown

**Theorem** (`Eventown.card_le`, Berlekamp; Graver). A family of subsets of an `n`-set in which
every member and every pairwise intersection has even size has at most `2^⌊n/2⌋` members.

**Proof.** The indicator vectors span a binary code `W` with `⟨1_A, 1_B⟩ = |A ∩ B| = 0` in
`𝔽₂`, so `W` is weakly self-dual: `W ≤ W^⊥`, whence `2 dim W ≤ dim W + dim W^⊥ = n`
(`LinearCode.finrank_dual_add_finrank`). The family injects into `W`, which has `2^{dim W}`
elements.

The bound is attained: pair up the points and take all unions of pairs. Compare oddtown
(`FranklWilson.oddtown`), where odd sizes force at most `n` members.

## References

* E. R. Berlekamp, *On subsets with intersections of even cardinality*, Canad. Math. Bull. 12
  (1969).
* L. Babai and P. Frankl, *Linear Algebra Methods in Combinatorics*, §1.1.
-/

open Finset Module

namespace Eventown

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The indicator vector of a set, over `𝔽₂`. -/
def ind (A : Finset ι) : ι → ZMod 2 := fun i => if i ∈ A then 1 else 0

theorem ind_dotProduct (A B : Finset ι) : ind A ⬝ᵥ ind B = (#(A ∩ B) : ZMod 2) := by
  simp only [dotProduct, ind, ite_zero_mul_ite_zero, mul_one]
  rw [sum_boole]
  congr 2
  ext i
  simp

omit [Fintype ι] in
theorem ind_injective : Function.Injective (ind (ι := ι)) := by
  intro A B h
  ext i
  have := congrFun h i
  simp only [ind] at this
  split_ifs at this with hA hB hB <;> simp_all

/-- **Eventown.** -/
theorem card_le (F : Finset (Finset ι)) (h : ∀ A ∈ F, ∀ B ∈ F, Even #(A ∩ B)) :
    #F ≤ 2 ^ (Fintype.card ι / 2) := by
  set W : LinearCode (ZMod 2) ι := Submodule.span (ZMod 2) (ind '' (F : Set (Finset ι)))
  have hW : W ≤ W.dual := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨A, hA, rfl⟩
    rw [SetLike.mem_coe, LinearCode.mem_dual]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      rw [ind_dotProduct, ZMod.natCast_eq_zero_iff_even]
      exact h B hB A hA
    | zero => simp
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  have hdim : finrank (ZMod 2) W ≤ Fintype.card ι / 2 := by
    have h1 := LinearCode.finrank_dual_add_finrank W
    have h2 := Submodule.finrank_mono hW
    omega
  classical
  calc #F = #(F.image ind) := (card_image_of_injective _ ind_injective).symm
    _ = Fintype.card (F.image ind) := (Fintype.card_coe _).symm
    _ ≤ Fintype.card W := Fintype.card_le_of_injective
        (fun x => ⟨x.val, Submodule.subset_span (by
          obtain ⟨A, hA, hx⟩ := mem_image.mp x.property
          exact ⟨A, hA, hx⟩)⟩)
        (fun x y hxy => Subtype.ext (congrArg Subtype.val hxy :))
    _ = 2 ^ finrank (ZMod 2) W := by rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    _ ≤ 2 ^ (Fintype.card ι / 2) := Nat.pow_le_pow_right two_pos hdim

end Eventown
