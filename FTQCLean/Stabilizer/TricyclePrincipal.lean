/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TricycleDistance
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Principal-ideal Koszul reduction, 2-torsion dichotomy, and tricycle counterexamples

Menon et al., *Magic tricycles*, arXiv:2508.10714v2, Theorem `thm::dzdx`, asserts that every
tricycle code satisfies `d_Z ≤ d_X`. `Stabilizer/TricycleDistance.lean` established `d_Z ≤ d_X`,
`k = 3 · dim(ker A ∩ ker B ∩ ker C)`, and `dim(ker H_meta) = dim(im H_Z) + k` for every finite
abelian group `G` of odd order (where `𝔽₂[G]` is semisimple / von Neumann regular), and exhibited
an obstruction over `ℤ₂ × ℤ₂` where all three induced `Z`-candidates `zOfX x j` of a nontrivial
`X`-logical `x` are trivial `Z`-stabilizers.

This module removes the odd-order restriction completely for **principal-ideal triples** and
determines the **exact** algebraic boundary of both `IsPrincipalIdealRing (AddMonoidAlgebra F2 G)`
and the direct `zOfX` reduction across **all** finite abelian groups `G`:

1. **Principal-ideal Koszul theorem (`IsPrincipalTriple`):** over *any* characteristic-`2`
   commutative ring `R`, if the ideal `(a, b, c) ⊆ R` is principal (`∃ g a' b' c' u v w`,
   `a = g a'`, `b = g b'`, `c = g c'`, `a u + b v + c w = g`), then:
   * If all three induced vectors `z₀, z₁, z₂` lie in `im H_Zᵀ`, then `x ∈ im H_Xᵀ`
     (`Tricycle.mem_im_hXTranspose_of_all_zOfX_mem_im_hZTranspose`).
   * Hence every nontrivial `X`-logical of `Tricycle.groupCode a b c` induces at least one
     nontrivial `Z`-logical `zOfX x j` with `wt(zOfX x j) + wt(blk x j) = wt(x)`
     (`Tricycle.exists_zLogical_of_xLogical_of_isPrincipalTriple`), proving Menon et al.
     Theorem `thm::dzdx` (`d_Z ≤ d_X`, `Tricycle.zDistance_le_xDistance_of_isPrincipalTriple`),
     `d = d_Z` (`Tricycle.distance_toStabCode_eq_zDistance_of_isPrincipalTriple`), and strict
     distance drop under full three-block support
     (`Tricycle.zDistance_lt_hammingNorm_of_fullSupport_of_isPrincipalTriple`).
   * Moreover, `im H_Zᵀ` equals the kernel of the surjective map `(g)³ → (g)`,
     `(x₀, x₁, x₂) ↦ a' x₀ + b' x₁ + c' x₂`, yielding the exact logical dimension formula
     `k = 3 · dim(ker A ∩ ker B ∩ ker C)` (`Tricycle.numLogical_groupCode_of_isPrincipalTriple`)
     and exact metacheck homology count `dim(ker H_meta) = dim(im H_Z) + k`
     (`Tricycle.finrank_ker_hMeta_of_isPrincipalTriple`), even when `𝔽₂[G]` is non-semisimple and
     the Koszul complex does not split as a direct sum.

2. **Exact structural characterization across all finite abelian groups `G`:**
   `AddMonoidAlgebra F2 G` is a principal ideal ring **if and only if** the 2-torsion subgroup of
   `G` has size at most `2` (`Fintype.card {g : G // g + g = 0} ≤ 2`, equivalently `G` has cyclic
   Sylow 2-subgroup, `G ≅ G₂ × G_odd` with `G₂` cyclic and `|G_odd|` odd)
   (`Tricycle.isPrincipalIdealRing_addMonoidAlgebra_iff_twoTorsion_le_two`).
   This subsumes **every cyclic group `ZMod n` (even or odd `n ≥ 1`)**, every odd-order finite
   abelian group, and every `ℤ_{2^e} × H` with `|H|` odd, giving unconditional `d_Z ≤ d_X`,
   `d = d_Z`, `k = 3 · dim(ker A ∩ ker B ∩ ker C)`, and `dim(ker H_meta) = dim(im H_Z) + k`
   (`Tricycle.zDistance_le_xDistance_of_twoTorsion_le_two`,
   `Tricycle.zDistance_le_xDistance_of_isAddCyclic`, `Tricycle.zDistance_le_xDistance_zmod`,
   `Tricycle.numLogical_groupCode_of_twoTorsion_le_two`,
   `Tricycle.finrank_ker_hMeta_of_twoTorsion_le_two`).

3. **Sharp universal obstruction and exact `zOfX` dichotomy:** whenever
   `2 < Fintype.card {g : G // g + g = 0}`, lifting the `ℤ₂ × ℤ₂` obstruction along an injective
   homomorphism `ℤ₂ × ℤ₂ →+ G` yields `a, b, c : G → F2` and a nontrivial `X`-logical `x` whose
   three induced `Z`-candidates `zOfX x 0, zOfX x 1, zOfX x 2` are all trivial `Z`-stabilizers
   (`Tricycle.Counterexample.exists_all_zOfX_trivial_of_two_lt_twoTorsion`). Consequently,
   the direct `zOfX` reduction succeeds universally on `G` **if and only if**
   `Fintype.card {g : G // g + g = 0} ≤ 2`
   (`Tricycle.exists_zOfX_nontrivial_iff_twoTorsion_le_two`).

4. **Two concrete refutations outside the principal-ideal regime:**
   * **General commuting-matrix tricycle codes (`Tricycle.code A B C`):** on `Fin 4` (12 qubits),
     three pairwise-commuting binary matrices (`A * B = A * C = B * C = 0`) yield a tricycle code
     with `d_X = 1 < 2 = d_Z`, refuting `d_Z ≤ d_X` for general commuting-matrix tricycle codes
     (`Tricycle.Counterexample.commuting_not_zDistance_le_xDistance`).
   * **Non-principal abelian group `ℤ₂³`:** on `G = ZMod 2 × ZMod 2 × ZMod 2` (24 qubits),
     `a = (1 + g₁)(1 + g₂)`, `b = (1 + g₂)(1 + g₃)`, `c = (1 + g₁)(1 + g₃)` satisfy
     `dim(ker A ∩ ker B ∩ ker C) = 4` but `k = 14 ≠ 12 = 3 · 4` (not even divisible by `3`),
     refuting the universal `k = 3 · dim(ker A ∩ ker B ∩ ker C)` formula outside the
     principal-ideal regime
     (`Tricycle.Counterexample.nonprincipal_numLogical_ne_three_mul_commonKer`).

**What remains open:** whether `d_Z ≤ d_X` itself holds for all *abelian group* tricycle codes
`Tricycle.groupCode a b c` on groups with non-cyclic Sylow 2-subgroup (e.g. `ℤ₂ × ℤ₂`, `ℤ₂³`),
which would require a proof avoiding both the false distributivity lemma and the failing direct
`zOfX` reduction.
-/

open Finset Matrix Module

namespace Tricycle

/-! ### Part 1: Principal-ideal Koszul reduction over any characteristic-2 commutative ring -/

/-- A triple `(a, b, c)` in a commutative ring `R` is *principal* if the ideal `(a, b, c)` is
generated by a single element `g`: `a = g a'`, `b = g b'`, `c = g c'`, and `a u + b v + c w = g`. -/
def IsPrincipalTriple {R : Type*} [CommRing R] (a b c : R) : Prop :=
  ∃ g a' b' c' u v w : R,
    a = g * a' ∧ b = g * b' ∧ c = g * c' ∧ a * u + b * v + c * w = g

/-- `IsPrincipalTriple a b c` is equivalent to `(Ideal.span {a, b, c}).IsPrincipal`. -/
theorem isPrincipalTriple_iff_isPrincipal_span {R : Type*} [CommRing R] (a b c : R) :
    IsPrincipalTriple a b c ↔ (Ideal.span ({a, b, c} : Set R)).IsPrincipal := by
  constructor
  · rintro ⟨g, a', b', c', u, v, w, ha, hb, hc, hbez⟩
    refine ⟨⟨g, ?_⟩⟩
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (rfl | rfl | rfl)
      · rw [ha, mul_comm]; exact Ideal.mem_span_singleton.2 ⟨a', by ring⟩
      · rw [hb, mul_comm]; exact Ideal.mem_span_singleton.2 ⟨b', by ring⟩
      · rw [hc, mul_comm]; exact Ideal.mem_span_singleton.2 ⟨c', by ring⟩
    · rw [Ideal.span_singleton_le_iff_mem, ← hbez]
      have haM : a ∈ Ideal.span ({a, b, c} : Set R) := Ideal.subset_span (by simp)
      have hbM : b ∈ Ideal.span ({a, b, c} : Set R) := Ideal.subset_span (by simp)
      have hcM : c ∈ Ideal.span ({a, b, c} : Set R) := Ideal.subset_span (by simp)
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right u _ haM)
        (Ideal.mul_mem_right v _ hbM)) (Ideal.mul_mem_right w _ hcM)
  · intro hP
    obtain ⟨g, hg⟩ := hP.principal
    have hmem : ∀ x ∈ ({a, b, c} : Set R), x ∈ Ideal.span {g} := fun x hx => by
      change x ∈ R ∙ g
      rw [← hg]; exact Ideal.subset_span hx
    obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton.1 (hmem a (by simp))
    obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton.1 (hmem b (by simp))
    obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton.1 (hmem c (by simp))
    have hg_mem : g ∈ Ideal.span ({a, b, c} : Set R) := by
      rw [hg]; exact Ideal.subset_span (Set.mem_singleton g)
    rw [Ideal.mem_span_insert] at hg_mem
    obtain ⟨u, r₁, hr₁, hgu⟩ := hg_mem
    rw [Ideal.mem_span_insert] at hr₁
    obtain ⟨v, r₂, hr₂, hr₁v⟩ := hr₁
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 hr₂
    refine ⟨g, a', b', c', u, v, w, ha', hb', hc', ?_⟩
    rw [hgu, hr₁v, hw]
    ring

/-- Every triple in a principal ideal ring is a principal triple. -/
theorem isPrincipalTriple_of_isPrincipalIdealRing {R : Type*} [CommRing R]
    [IsPrincipalIdealRing R] (a b c : R) : IsPrincipalTriple a b c :=
  (isPrincipalTriple_iff_isPrincipal_span a b c).2 (IsPrincipalIdealRing.principal _)

section PrincipalKoszul

variable {R : Type*} [CommRing R]

private theorem add_self_charTwo (h2 : (2 : R) = 0) (r : R) : r + r = 0 := by
  rw [← two_mul, h2, zero_mul]

private theorem eq_of_add_eq_zero_charTwo (h2 : (2 : R) = 0) {r s : R} (h : r + s = 0) :
    r = s := by
  calc
    r = r + (s + s) := by rw [add_self_charTwo h2, add_zero]
    _ = (r + s) + s := by ring
    _ = s := by rw [h, zero_add]

/-- **Universal 3-map principal-ideal Koszul reduction** (char 2, any commutative ring `R`):
if `(a, b, c)` is a principal triple and all three induced vectors `(0, x₂, x₁)`, `(x₂, 0, x₀)`,
`(x₁, x₀, 0)` lie in the Koszul image `im H_Zᵀ`, then `(x₀, x₁, x₂) = (a μ, b μ, c μ)` for an
explicit `μ ∈ R`. -/
theorem mem_im_hXTranspose_of_all_zOfX_mem_im_hZTranspose (h2 : (2 : R) = 0)
    {a b c x₀ x₁ x₂ : R} (hP : IsPrincipalTriple a b c)
    (hz0 : ∃ u₀ v₀ w₀ : R,
      0 = c * u₀ + b * w₀ ∧ x₂ = c * v₀ + a * w₀ ∧ x₁ = a * u₀ + b * v₀)
    (hz1 : ∃ u₁ v₁ w₁ : R,
      x₂ = c * u₁ + b * w₁ ∧ 0 = c * v₁ + a * w₁ ∧ x₀ = a * u₁ + b * v₁)
    (hz2 : ∃ u₂ v₂ w₂ : R,
      x₁ = c * u₂ + b * w₂ ∧ x₀ = c * v₂ + a * w₂ ∧ 0 = a * u₂ + b * v₂) :
    ∃ μ : R, x₀ = a * μ ∧ x₁ = b * μ ∧ x₂ = c * μ := by
  obtain ⟨g, a', b', c', u, v, w, ha, hb, hc, hbez⟩ := hP
  obtain ⟨u₀, v₀, w₀, hz0_0, hz0_1, hz0_2⟩ := hz0
  obtain ⟨u₁, v₁, w₁, hz1_0, hz1_1, hz1_2⟩ := hz1
  obtain ⟨u₂, v₂, w₂, hz2_0, hz2_1, hz2_2⟩ := hz2
  let y₀ : R := a' * u₁ + b' * v₁
  let y₁ : R := a' * u₀ + b' * v₀
  let y₂ : R := c' * u₁ + b' * w₁
  have hgy0 : g * y₀ = x₀ := by
    calc
      g * y₀ = (g * a') * u₁ + (g * b') * v₁ := by dsimp [y₀]; ring
      _ = a * u₁ + b * v₁ := by rw [← ha, ← hb]
      _ = x₀ := hz1_2.symm
  have hgy1 : g * y₁ = x₁ := by
    calc
      g * y₁ = (g * a') * u₀ + (g * b') * v₀ := by dsimp [y₁]; ring
      _ = a * u₀ + b * v₀ := by rw [← ha, ← hb]
      _ = x₁ := hz0_2.symm
  have hgy2 : g * y₂ = x₂ := by
    calc
      g * y₂ = (g * c') * u₁ + (g * b') * w₁ := by dsimp [y₂]; ring
      _ = c * u₁ + b * w₁ := by rw [← hc, ← hb]
      _ = x₂ := hz1_0.symm
  have hcb_bc : c' * b + b' * c = 0 := by
    have heq : c' * b = b' * c := by rw [hb, hc]; ring
    rw [heq, add_self_charTwo h2]
  have hca_ac : c' * a + a' * c = 0 := by
    have heq : c' * a = a' * c := by rw [ha, hc]; ring
    rw [heq, add_self_charTwo h2]
  have hau2 : a * u₂ = b * v₂ := eq_of_add_eq_zero_charTwo h2 hz2_2.symm
  have haw2 : a * w₂ = x₀ + c * v₂ := by
    apply eq_of_add_eq_zero_charTwo h2
    calc
      a * w₂ + (x₀ + c * v₂) = (c * v₂ + a * w₂) + x₀ := by ring
      _ = x₀ + x₀ := by rw [← hz2_1]
      _ = 0 := add_self_charTwo h2 x₀
  have hay1 : a * y₁ = b * y₀ := by
    calc
      a * y₁ = a' * (g * y₁) := by rw [ha]; ring
      _ = a' * (c * u₂ + b * w₂) := by rw [hgy1, hz2_0]
      _ = c' * (a * u₂) + b' * (a * w₂) := by rw [ha, hb, hc]; ring
      _ = c' * (b * v₂) + b' * (x₀ + c * v₂) := by rw [hau2, haw2]
      _ = (c' * b + b' * c) * v₂ + b' * x₀ := by ring
      _ = b' * (g * y₀) := by rw [hcb_bc, zero_mul, zero_add, hgy0]
      _ = b * y₀ := by rw [hb]; ring
  have hau1 : a * u₁ = x₀ + b * v₁ := by
    apply eq_of_add_eq_zero_charTwo h2
    calc
      a * u₁ + (x₀ + b * v₁) = (a * u₁ + b * v₁) + x₀ := by ring
      _ = x₀ + x₀ := by rw [← hz1_2]
      _ = 0 := add_self_charTwo h2 x₀
  have haw1 : a * w₁ = c * v₁ := (eq_of_add_eq_zero_charTwo h2 hz1_1.symm).symm
  have hay2 : a * y₂ = c * y₀ := by
    calc
      a * y₂ = a' * (g * y₂) := by rw [ha]; ring
      _ = a' * (c * u₁ + b * w₁) := by rw [hgy2, hz1_0]
      _ = c' * (a * u₁) + b' * (a * w₁) := by rw [ha, hb, hc]; ring
      _ = c' * (x₀ + b * v₁) + b' * (c * v₁) := by rw [hau1, haw1]
      _ = (c' * b + b' * c) * v₁ + c' * x₀ := by ring
      _ = c' * (g * y₀) := by rw [hcb_bc, zero_mul, zero_add, hgy0]
      _ = c * y₀ := by rw [hc]; ring
  have hbv0 : b * v₀ = x₁ + a * u₀ := by
    apply eq_of_add_eq_zero_charTwo h2
    calc
      b * v₀ + (x₁ + a * u₀) = (a * u₀ + b * v₀) + x₁ := by ring
      _ = x₁ + x₁ := by rw [← hz0_2]
      _ = 0 := add_self_charTwo h2 x₁
  have hbw0 : b * w₀ = c * u₀ := (eq_of_add_eq_zero_charTwo h2 hz0_0.symm).symm
  have hby2 : b * y₂ = c * y₁ := by
    calc
      b * y₂ = b' * (g * y₂) := by rw [hb]; ring
      _ = b' * (c * v₀ + a * w₀) := by rw [hgy2, hz0_1]
      _ = c' * (b * v₀) + a' * (b * w₀) := by rw [ha, hb, hc]; ring
      _ = c' * (x₁ + a * u₀) + a' * (c * u₀) := by rw [hbv0, hbw0]
      _ = (c' * a + a' * c) * u₀ + c' * x₁ := by ring
      _ = c' * (g * y₁) := by rw [hca_ac, zero_mul, zero_add, hgy1]
      _ = c * y₁ := by rw [hc]; ring
  refine ⟨u * y₀ + v * y₁ + w * y₂, ?_, ?_, ?_⟩
  · calc
      x₀ = g * y₀ := hgy0.symm
      _ = (a * u + b * v + c * w) * y₀ := by rw [hbez]
      _ = u * (a * y₀) + v * (b * y₀) + w * (c * y₀) := by ring
      _ = u * (a * y₀) + v * (a * y₁) + w * (a * y₂) := by rw [hay1, hay2]
      _ = a * (u * y₀ + v * y₁ + w * y₂) := by ring
  · calc
      x₁ = g * y₁ := hgy1.symm
      _ = (a * u + b * v + c * w) * y₁ := by rw [hbez]
      _ = u * (a * y₁) + v * (b * y₁) + w * (c * y₁) := by ring
      _ = u * (b * y₀) + v * (b * y₁) + w * (b * y₂) := by rw [hay1, hby2]
      _ = b * (u * y₀ + v * y₁ + w * y₂) := by ring
  · calc
      x₂ = g * y₂ := hgy2.symm
      _ = (a * u + b * v + c * w) * y₂ := by rw [hbez]
      _ = u * (a * y₂) + v * (b * y₂) + w * (c * y₂) := by ring
      _ = u * (c * y₀) + v * (c * y₁) + w * (c * y₂) := by rw [hay2, hby2]
      _ = c * (u * y₀ + v * y₁ + w * y₂) := by ring

/-- **Exact Koszul `im H_Zᵀ` characterization for principal triples in characteristic 2**:
under `a = g a'`, `b = g b'`, `c = g c'`, `a u + b v + c w = g`, a triple `(x₀, x₁, x₂)` lies in
`{(c p + b r, c q + a r, a p + b q) | p, q, r ∈ R}` if and only if each `x_j` is a multiple of `g`
and `a' x₀ + b' x₁ + c' x₂ = 0`. -/
theorem koszul_im_hZTranspose_iff_of_isPrincipalTriple (h2 : (2 : R) = 0)
    {a b c g a' b' c' u v w x₀ x₁ x₂ : R}
    (ha : a = g * a') (hb : b = g * b') (hc : c = g * c') (hbez : a * u + b * v + c * w = g) :
    (∃ p q r : R, x₀ = c * p + b * r ∧ x₁ = c * q + a * r ∧ x₂ = a * p + b * q) ↔
      (∃ y₀ y₁ y₂ : R, x₀ = g * y₀ ∧ x₁ = g * y₁ ∧ x₂ = g * y₂) ∧
      a' * x₀ + b' * x₁ + c' * x₂ = 0 := by
  constructor
  · rintro ⟨p, q, r, hx0, hx1, hx2⟩
    refine ⟨⟨c' * p + b' * r, c' * q + a' * r, a' * p + b' * q, ?_, ?_, ?_⟩, ?_⟩
    · rw [hx0, hb, hc]; ring
    · rw [hx1, ha, hc]; ring
    · rw [hx2, ha, hb]; ring
    · rw [hx0, hx1, hx2, ha, hb, hc]
      have h1 : a' * (g * c' * p + g * b' * r) + b' * (g * c' * q + g * a' * r) +
          c' * (g * a' * p + g * b' * q) =
          (a' * c' * g * p + a' * c' * g * p) +
          (b' * c' * g * q + b' * c' * g * q) +
          (a' * b' * g * r + a' * b' * g * r) := by ring
      have hz1 : a' * c' * g * p + a' * c' * g * p = 0 := add_self_charTwo h2 _
      have hz2 : b' * c' * g * q + b' * c' * g * q = 0 := add_self_charTwo h2 _
      have hz3 : a' * b' * g * r + a' * b' * g * r = 0 := add_self_charTwo h2 _
      rw [h1, hz1, hz2, hz3, add_zero, add_zero]
  · rintro ⟨⟨y₀, y₁, y₂, hx0, hx1, hx2⟩, hlin⟩
    have hsum : a * y₀ + b * y₁ + c * y₂ = 0 := by
      calc
        a * y₀ + b * y₁ + c * y₂ = a' * (g * y₀) + b' * (g * y₁) + c' * (g * y₂) := by
          rw [ha, hb, hc]; ring
        _ = a' * x₀ + b' * x₁ + c' * x₂ := by rw [← hx0, ← hx1, ← hx2]
        _ = 0 := hlin
    have hay0 : a * y₀ = b * y₁ + c * y₂ := by
      apply eq_of_add_eq_zero_charTwo h2
      simpa [add_assoc] using hsum
    have hby1 : b * y₁ = a * y₀ + c * y₂ := by
      apply eq_of_add_eq_zero_charTwo h2
      calc
        b * y₁ + (a * y₀ + c * y₂) = a * y₀ + b * y₁ + c * y₂ := by ring
        _ = 0 := hsum
    have hcy2 : c * y₂ = a * y₀ + b * y₁ := by
      apply eq_of_add_eq_zero_charTwo h2
      calc
        c * y₂ + (a * y₀ + b * y₁) = a * y₀ + b * y₁ + c * y₂ := by ring
        _ = 0 := hsum
    refine ⟨w * y₀ + u * y₂, w * y₁ + v * y₂, v * y₀ + u * y₁, ?_, ?_, ?_⟩
    · calc
        x₀ = g * y₀ := hx0
        _ = (a * u + b * v + c * w) * y₀ := by rw [hbez]
        _ = u * (a * y₀) + (b * v + c * w) * y₀ := by ring
        _ = u * (b * y₁ + c * y₂) + (b * v + c * w) * y₀ := by rw [hay0]
        _ = c * (w * y₀ + u * y₂) + b * (v * y₀ + u * y₁) := by ring
    · calc
        x₁ = g * y₁ := hx1
        _ = (a * u + b * v + c * w) * y₁ := by rw [hbez]
        _ = v * (b * y₁) + (a * u + c * w) * y₁ := by ring
        _ = v * (a * y₀ + c * y₂) + (a * u + c * w) * y₁ := by rw [hby1]
        _ = c * (w * y₁ + v * y₂) + a * (v * y₀ + u * y₁) := by ring
    · calc
        x₂ = g * y₂ := hx2
        _ = (a * u + b * v + c * w) * y₂ := by rw [hbez]
        _ = w * (c * y₂) + (a * u + b * v) * y₂ := by ring
        _ = w * (a * y₀ + b * y₁) + (a * u + b * v) * y₂ := by rw [hcy2]
        _ = a * (w * y₀ + u * y₂) + b * (w * y₁ + v * y₂) := by ring

end PrincipalKoszul

/-! ### Part 2: Distance, logical dimension, and metacheck homology for principal triples -/

section PrincipalGroupCode

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Induced `Z`-logical existence for principal-ideal abelian tricycle codes**:
if `(toAlg a, toAlg b, toAlg c)` is a principal triple in `𝔽₂[G]`, then every nontrivial
`X`-logical `x ∈ C_Z.dual \ C_X` produces at least one sector `j : Fin 3` such that `zOfX x j`
is a nontrivial `Z`-logical with `wt(zOfX x j) + wt(blk x j) = wt(x)`. -/
theorem exists_zLogical_of_xLogical_of_isPrincipalTriple [DecidableEq G] {a b c : G → F2}
    (hP : IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c))
    {x : Fin 3 × G → F2}
    (hx : x ∈ (groupCode a b c).C_Z.dual) (hnot : x ∉ (groupCode a b c).C_X) :
    ∃ j : Fin 3,
      zOfX x j ∈ (groupCode a b c).C_X.dual ∧
      zOfX x j ∉ (groupCode a b c).C_Z ∧
      hammingNorm (zOfX x j) + hammingNorm (blk x j) = hammingNorm x := by
  have hxZ : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0 := by
    simpa [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck] using hx
  by_contra hnone
  push Not at hnone
  have hall : ∀ j : Fin 3, zOfX x j ∈ (groupCode a b c).C_Z := fun j => by
    have hmemX : zOfX x j ∈ (groupCode a b c).C_X.dual := by
      rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck]
      exact hX_mulVec_zOfX a b c hxZ j
    by_contra hjnot
    exact hnone j hmemX hjnot (hammingNorm_zOfX_add x j)
  have hconv : ∀ (j : Fin 3),
      ∃ u v w : AddMonoidAlgebra F2 G,
        toAlg (rev (blk (zOfX x j) 0)) = toAlg c * u + toAlg b * w ∧
        toAlg (rev (blk (zOfX x j) 1)) = toAlg c * v + toAlg a * w ∧
        toAlg (rev (blk (zOfX x j) 2)) = toAlg a * u + toAlg b * v := fun j => by
    have hj := hall j
    rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff] at hj
    obtain ⟨u, v, w, h0, h1, h2⟩ := hj
    refine ⟨toAlg (rev u), toAlg (rev v), toAlg (rev w), ?_, ?_, ?_⟩
    · have := congrArg (fun t => toAlg (rev t)) h0
      simpa [rev_add, rev_circMatrix_transpose_mulVec, toAlg_circMatrix_mulVec] using this
    · have := congrArg (fun t => toAlg (rev t)) h1
      simpa [rev_add, rev_circMatrix_transpose_mulVec, toAlg_circMatrix_mulVec] using this
    · have := congrArg (fun t => toAlg (rev t)) h2
      simpa [rev_add, rev_circMatrix_transpose_mulVec, toAlg_circMatrix_mulVec] using this
  have hz0 : ∃ u₀ v₀ w₀ : AddMonoidAlgebra F2 G,
      0 = toAlg c * u₀ + toAlg b * w₀ ∧
      toAlg (blk x 2) = toAlg c * v₀ + toAlg a * w₀ ∧
      toAlg (blk x 1) = toAlg a * u₀ + toAlg b * v₀ := by
    simpa [zOfX] using hconv 0
  have hz1 : ∃ u₁ v₁ w₁ : AddMonoidAlgebra F2 G,
      toAlg (blk x 2) = toAlg c * u₁ + toAlg b * w₁ ∧
      0 = toAlg c * v₁ + toAlg a * w₁ ∧
      toAlg (blk x 0) = toAlg a * u₁ + toAlg b * v₁ := by
    simpa [zOfX] using hconv 1
  have hz2 : ∃ u₂ v₂ w₂ : AddMonoidAlgebra F2 G,
      toAlg (blk x 1) = toAlg c * u₂ + toAlg b * w₂ ∧
      toAlg (blk x 0) = toAlg c * v₂ + toAlg a * w₂ ∧
      0 = toAlg a * u₂ + toAlg b * v₂ := by
    simpa [zOfX] using hconv 2
  obtain ⟨μ, hμ0, hμ1, hμ2⟩ :=
    mem_im_hXTranspose_of_all_zOfX_mem_im_hZTranspose two_eq_zero_addMonoidAlgebra hP hz0 hz1 hz2
  have hx_mem : x ∈ (groupCode a b c).C_X := by
    rw [groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff]
    refine ⟨toAlg.symm μ, ?_, ?_, ?_⟩
    · apply toAlg.injective; simpa [toAlg_circMatrix_mulVec] using hμ0
    · apply toAlg.injective; simpa [toAlg_circMatrix_mulVec] using hμ1
    · apply toAlg.injective; simpa [toAlg_circMatrix_mulVec] using hμ2
  exact hnot hx_mem

/-- **Menon et al. Theorem `thm::dzdx` (`d_Z ≤ d_X`) for principal-ideal abelian tricycle codes**
(arXiv:2508.10714v2): whenever `(toAlg a, toAlg b, toAlg c)` is a principal ideal in `𝔽₂[G]`,
`d_Z ≤ d_X`. -/
theorem zDistance_le_xDistance_of_isPrincipalTriple [DecidableEq G] {a b c : G → F2}
    (hP : IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  rw [CSSCode.xDistance, le_iInf_iff]
  rintro ⟨x, hx, hnot⟩
  obtain ⟨j, hz, hznot, hw⟩ := exists_zLogical_of_xLogical_of_isPrincipalTriple hP hx hnot
  have hle : hammingNorm (zOfX x j) ≤ hammingNorm x := by omega
  exact (CSSCode.zDistance_le hz hznot).trans (by exact_mod_cast hle)

/-- For any principal-ideal abelian tricycle code, the overall code distance equals `d_Z`. -/
theorem distance_toStabCode_eq_zDistance_of_isPrincipalTriple [DecidableEq G] {a b c : G → F2}
    (hP : IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  rw [CSSCode.distance_toStabCode,
    min_eq_right (zDistance_le_xDistance_of_isPrincipalTriple hP)]

/-- Strict distance drop for principal-ideal abelian tricycle codes: any nontrivial `X`-logical
`x` with nonzero support in all three blocks satisfies `d_Z < wt(x)`. -/
theorem zDistance_lt_hammingNorm_of_fullSupport_of_isPrincipalTriple [DecidableEq G]
    {a b c : G → F2} (hP : IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c))
    {x : Fin 3 × G → F2}
    (hx : x ∈ (groupCode a b c).C_Z.dual) (hnot : x ∉ (groupCode a b c).C_X)
    (hfull : ∀ j : Fin 3, blk x j ≠ 0) :
    (groupCode a b c).zDistance < hammingNorm x := by
  obtain ⟨j, hz, hznot, _⟩ := exists_zLogical_of_xLogical_of_isPrincipalTriple hP hx hnot
  exact lt_of_le_of_lt (CSSCode.zDistance_le hz hznot)
    (by exact_mod_cast hammingNorm_zOfX_lt x j (hfull j))

private noncomputable def mulLeftF2 (r : AddMonoidAlgebra F2 G) :
    AddMonoidAlgebra F2 G →ₗ[F2] AddMonoidAlgebra F2 G where
  toFun x := r * x
  map_add' x y := mul_add r x y
  map_smul' c x := by simp

private theorem finrank_C_X_eq_finrank_mulLeft_of_isPrincipalTriple [DecidableEq G]
    {a b c : G → F2} {g a' b' c' u v w : AddMonoidAlgebra F2 G}
    (ha : toAlg a = g * a') (hb : toAlg b = g * b') (hc : toAlg c = g * c')
    (hbez : toAlg a * u + toAlg b * v + toAlg c * w = g) :
    Module.finrank F2 (groupCode a b c).C_X =
      Module.finrank F2 (LinearMap.range (mulLeftF2 g)) ∧
    Module.finrank F2 (LinearMap.range (mulLeftF2 g)) +
      Module.finrank F2 (commonKer a b c) = Fintype.card G := by
  let T : (G → F2) →ₗ[F2] (Fin 3 × G → F2) :=
    { toFun := fun y => ofBlks (circMatrix a *ᵥ y) (circMatrix b *ᵥ y) (circMatrix c *ᵥ y)
      map_add' := fun y₁ y₂ => by
        funext ⟨j, x⟩
        fin_cases j <;> simp [ofBlks, Matrix.mulVec_add]
      map_smul' := fun r y => by
        funext ⟨j, x⟩
        fin_cases j <;> simp [ofBlks, Matrix.mulVec_smul] }
  have hrangeT : LinearMap.range T = (groupCode a b c).C_X := by
    ext x
    rw [LinearMap.mem_range, groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl, rfl, rfl⟩
    · rintro ⟨y, h0, h1, h2⟩
      refine ⟨y, ?_⟩
      funext ⟨j, k⟩
      fin_cases j
      · exact (congrFun h0 k).symm
      · exact (congrFun h1 k).symm
      · exact (congrFun h2 k).symm
  have hkerT : LinearMap.ker T = commonKer a b c := by
    ext y
    simp only [LinearMap.mem_ker, commonKer, Submodule.mem_inf, Matrix.mulVecLin_apply]
    constructor
    · intro hy
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · funext k; exact congrFun hy (0, k)
      · funext k; exact congrFun hy (1, k)
      · funext k; exact congrFun hy (2, k)
    · rintro ⟨⟨h0, h1⟩, h2⟩
      funext ⟨j, k⟩
      fin_cases j
      · exact congrFun h0 k
      · exact congrFun h1 k
      · exact congrFun h2 k
  have hker_g : (LinearMap.ker (mulLeftF2 g)).comap toAlg.toLinearMap =
      commonKer a b c := by
    ext y
    simp only [Submodule.mem_comap, LinearMap.mem_ker, mulLeftF2, LinearMap.coe_mk,
      AddHom.coe_mk, commonKer, Submodule.mem_inf, Matrix.mulVecLin_apply]
    constructor
    · intro hgy
      change g * toAlg y = 0 at hgy
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · apply toAlg.injective
        rw [toAlg_circMatrix_mulVec, map_zero, ha, mul_comm g a', mul_assoc, hgy, mul_zero]
      · apply toAlg.injective
        rw [toAlg_circMatrix_mulVec, map_zero, hb, mul_comm g b', mul_assoc, hgy, mul_zero]
      · apply toAlg.injective
        rw [toAlg_circMatrix_mulVec, map_zero, hc, mul_comm g c', mul_assoc, hgy, mul_zero]
    · rintro ⟨⟨h0, h1⟩, h2⟩
      have ha0 : toAlg a * toAlg y = 0 := by rw [← toAlg_circMatrix_mulVec, h0, map_zero]
      have hb0 : toAlg b * toAlg y = 0 := by rw [← toAlg_circMatrix_mulVec, h1, map_zero]
      have hc0 : toAlg c * toAlg y = 0 := by rw [← toAlg_circMatrix_mulVec, h2, map_zero]
      calc
        g * toAlg y = (toAlg a * u + toAlg b * v + toAlg c * w) * toAlg y := by rw [hbez]
        _ = u * (toAlg a * toAlg y) + v * (toAlg b * toAlg y) + w * (toAlg c * toAlg y) := by ring
        _ = 0 := by rw [ha0, hb0, hc0, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
  have hker_dim : Module.finrank F2 (LinearMap.ker (mulLeftF2 g)) =
      Module.finrank F2 (commonKer a b c) := by
    have hmap : (commonKer a b c).map toAlg.toLinearMap = LinearMap.ker (mulLeftF2 g) := by
      rw [← hker_g, Submodule.map_comap_eq_self]
      rw [LinearMap.range_eq_top.2 toAlg.surjective]
      exact le_top
    have heq := (toAlg.submoduleMap (commonKer a b c)).finrank_eq
    rw [hmap] at heq
    exact heq.symm
  have hrnT := LinearMap.finrank_range_add_finrank_ker T
  rw [hrangeT, hkerT, Module.finrank_fintype_fun_eq_card] at hrnT
  have hrng := LinearMap.finrank_range_add_finrank_ker (mulLeftF2 g)
  have hdimR : Module.finrank F2 (AddMonoidAlgebra F2 G) = Fintype.card G := by
    rw [← toAlg.finrank_eq, Module.finrank_fintype_fun_eq_card]
  rw [hker_dim, hdimR] at hrng
  exact ⟨by omega, hrng⟩

omit [Fintype G] in
private theorem finrank_koszul_im_eq_two_mul_of_isPrincipalTriple [Finite G]
    {a b c g a' b' c' u v w : AddMonoidAlgebra F2 G}
    (ha : a = g * a') (hb : b = g * b') (hc : c = g * c') (hbez : a * u + b * v + c * w = g) :
    let K : Submodule F2 (Fin 3 → AddMonoidAlgebra F2 G) :=
      { carrier := {x | ∃ p q r : AddMonoidAlgebra F2 G,
          x 0 = c * p + b * r ∧ x 1 = c * q + a * r ∧ x 2 = a * p + b * q}
        add_mem' := by
          rintro x y ⟨p₁, q₁, r₁, hx0, hx1, hx2⟩ ⟨p₂, q₂, r₂, hy0, hy1, hy2⟩
          refine ⟨p₁ + p₂, q₁ + q₂, r₁ + r₂, ?_, ?_, ?_⟩
          · simp only [Pi.add_apply, hx0, hy0]; ring
          · simp only [Pi.add_apply, hx1, hy1]; ring
          · simp only [Pi.add_apply, hx2, hy2]; ring
        zero_mem' := ⟨0, 0, 0, by simp, by simp, by simp⟩
        smul_mem' := by
          rintro s x ⟨p, q, r, hx0, hx1, hx2⟩
          refine ⟨s • p, s • q, s • r, ?_, ?_, ?_⟩
          · simp only [Pi.smul_apply, hx0, smul_add, mul_smul_comm]
          · simp only [Pi.smul_apply, hx1, smul_add, mul_smul_comm]
          · simp only [Pi.smul_apply, hx2, smul_add, mul_smul_comm] }
    Module.finrank F2 K = 2 * Module.finrank F2 (LinearMap.range (mulLeftF2 g)) := by
  intro K
  have := Fintype.ofFinite G
  let I := LinearMap.range (mulLeftF2 g)
  have hmemI : ∀ r : AddMonoidAlgebra F2 G, r ∈ I ↔ ∃ y, r = g * y := fun r => by
    simp only [I, LinearMap.mem_range, mulLeftF2, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
  let Φ : (Fin 3 → I) →ₗ[F2] I :=
    { toFun := fun x =>
        ⟨a' * (x 0).val + b' * (x 1).val + c' * (x 2).val, by
          obtain ⟨y₀, hy₀⟩ := (hmemI _).1 (x 0).property
          obtain ⟨y₁, hy₁⟩ := (hmemI _).1 (x 1).property
          obtain ⟨y₂, hy₂⟩ := (hmemI _).1 (x 2).property
          rw [hmemI]
          refine ⟨a' * y₀ + b' * y₁ + c' * y₂, ?_⟩
          rw [hy₀, hy₁, hy₂]; ring⟩
      map_add' := fun x y => Subtype.ext (by
        change a' * ((x 0).val + (y 0).val) + b' * ((x 1).val + (y 1).val) +
          c' * ((x 2).val + (y 2).val) =
          (a' * (x 0).val + b' * (x 1).val + c' * (x 2).val) +
          (a' * (y 0).val + b' * (y 1).val + c' * (y 2).val)
        ring)
      map_smul' := fun s x => by
        ext
        simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, smul_add, mul_smul_comm] }
  have hΦ_surj : Function.Surjective Φ := by
    intro z
    obtain ⟨r, hr⟩ := (hmemI z.val).1 z.property
    let x : Fin 3 → I := ![⟨g * (u * r), (hmemI _).2 ⟨u * r, rfl⟩⟩,
      ⟨g * (v * r), (hmemI _).2 ⟨v * r, rfl⟩⟩,
      ⟨g * (w * r), (hmemI _).2 ⟨w * r, rfl⟩⟩]
    refine ⟨x, Subtype.ext ?_⟩
    change a' * (g * (u * r)) + b' * (g * (v * r)) + c' * (g * (w * r)) = z.val
    calc
      a' * (g * (u * r)) + b' * (g * (v * r)) + c' * (g * (w * r))
          = ((g * a') * u + (g * b') * v + (g * c') * w) * r := by ring
      _ = (a * u + b * v + c * w) * r := by rw [← ha, ← hb, ← hc]
      _ = g * r := by rw [hbez]
      _ = z.val := hr.symm
  have hEquiv : K ≃ₗ[F2] LinearMap.ker Φ :=
    { toFun := fun x =>
        ⟨fun j => ⟨x.val j, by
          obtain ⟨⟨y₀, y₁, y₂, h0, h1, h2⟩, _⟩ :=
            (koszul_im_hZTranspose_iff_of_isPrincipalTriple two_eq_zero_addMonoidAlgebra
              ha hb hc hbez).1 x.property
          rw [hmemI]
          fin_cases j
          · exact ⟨y₀, h0⟩
          · exact ⟨y₁, h1⟩
          · exact ⟨y₂, h2⟩⟩, by
          rw [LinearMap.mem_ker]
          apply Subtype.ext
          exact ((koszul_im_hZTranspose_iff_of_isPrincipalTriple two_eq_zero_addMonoidAlgebra
            ha hb hc hbez).1 x.property).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y =>
        ⟨fun j => (y.val j).val, by
          rw [show (fun j => (y.val j).val) ∈ K ↔
            ∃ p q r : AddMonoidAlgebra F2 G,
              (y.val 0).val = c * p + b * r ∧
              (y.val 1).val = c * q + a * r ∧
              (y.val 2).val = a * p + b * q from Iff.rfl]
          rw [koszul_im_hZTranspose_iff_of_isPrincipalTriple two_eq_zero_addMonoidAlgebra
            ha hb hc hbez]
          refine ⟨?_, ?_⟩
          · obtain ⟨y₀, hy₀⟩ := (hmemI _).1 (y.val 0).property
            obtain ⟨y₁, hy₁⟩ := (hmemI _).1 (y.val 1).property
            obtain ⟨y₂, hy₂⟩ := (hmemI _).1 (y.val 2).property
            exact ⟨y₀, y₁, y₂, hy₀, hy₁, hy₂⟩
          · exact congrArg Subtype.val (LinearMap.mem_ker.1 y.property)⟩
      left_inv := fun _ => Subtype.ext (funext fun _ => rfl)
      right_inv := fun _ => Subtype.ext (funext fun _ => Subtype.ext rfl) }
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.2 hΦ_surj, finrank_top, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hrn
  rw [hEquiv.finrank_eq]
  change Module.finrank F2 (LinearMap.ker Φ) = 2 * Module.finrank F2 I
  omega

/-- **Exact logical dimension for principal-ideal abelian tricycle codes**:
`k = 3 · dim(ker A ∩ ker B ∩ ker C)` whenever `(toAlg a, toAlg b, toAlg c)` is a principal ideal
in `𝔽₂[G]` (without requiring semisimplicity / odd `|G|`). -/
theorem numLogical_groupCode_of_isPrincipalTriple [DecidableEq G] {a b c : G → F2}
    (hP : IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).toStabCode.numLogical = 3 * Module.finrank F2 (commonKer a b c) := by
  obtain ⟨g, a', b', c', u, v, w, ha, hb, hc, hbez⟩ := hP
  obtain ⟨hCX, hI⟩ := finrank_C_X_eq_finrank_mulLeft_of_isPrincipalTriple ha hb hc hbez
  let e : (Fin 3 × G → F2) ≃ₗ[F2] (Fin 3 → AddMonoidAlgebra F2 G) :=
    { toFun := fun z j => toAlg (rev (blk z j))
      map_add' := fun z₁ z₂ => funext fun j => by
        change toAlg (rev (blk (z₁ + z₂) j)) = toAlg (rev (blk z₁ j)) + toAlg (rev (blk z₂ j))
        have hb' : blk (z₁ + z₂) j = blk z₁ j + blk z₂ j := rfl
        rw [hb', rev_add, map_add]
      map_smul' := fun s z => funext fun j => by
        change toAlg (rev (blk (s • z) j)) = s • toAlg (rev (blk z j))
        have hb' : rev (blk (s • z) j) = s • rev (blk z j) := rfl
        rw [hb', map_smul]
      invFun := fun f ⟨j, x⟩ => rev (toAlg.symm (f j)) x
      left_inv := fun z => funext fun ⟨j, x⟩ => by
        change rev (toAlg.symm (toAlg (rev (blk z j)))) x = z (j, x)
        rw [LinearEquiv.symm_apply_apply, rev_rev]; rfl
      right_inv := fun f => funext fun j => by
        change toAlg (rev (rev (toAlg.symm (f j)))) = f j
        rw [rev_rev, LinearEquiv.apply_symm_apply] }
  let K : Submodule F2 (Fin 3 → AddMonoidAlgebra F2 G) :=
    { carrier := {x | ∃ p q r : AddMonoidAlgebra F2 G,
        x 0 = toAlg c * p + toAlg b * r ∧
        x 1 = toAlg c * q + toAlg a * r ∧
        x 2 = toAlg a * p + toAlg b * q}
      add_mem' := by
        rintro x y ⟨p₁, q₁, r₁, hx0, hx1, hx2⟩ ⟨p₂, q₂, r₂, hy0, hy1, hy2⟩
        refine ⟨p₁ + p₂, q₁ + q₂, r₁ + r₂, ?_, ?_, ?_⟩
        · simp only [Pi.add_apply, hx0, hy0]; ring
        · simp only [Pi.add_apply, hx1, hy1]; ring
        · simp only [Pi.add_apply, hx2, hy2]; ring
      zero_mem' := ⟨0, 0, 0, by simp, by simp, by simp⟩
      smul_mem' := by
        rintro s x ⟨p, q, r, hx0, hx1, hx2⟩
        refine ⟨s • p, s • q, s • r, ?_, ?_, ?_⟩
        · simp only [Pi.smul_apply, hx0, smul_add, mul_smul_comm]
        · simp only [Pi.smul_apply, hx1, smul_add, mul_smul_comm]
        · simp only [Pi.smul_apply, hx2, smul_add, mul_smul_comm] }
  have hmap : (groupCode a b c).C_Z.map e.toLinearMap = K := by
    ext f
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff] at hz
      obtain ⟨p, q, r, h0, h1, h2⟩ := hz
      refine ⟨toAlg (rev p), toAlg (rev q), toAlg (rev r), ?_, ?_, ?_⟩
      · have := congrArg (fun t => toAlg (rev t)) h0
        simpa [e, rev_add, rev_circMatrix_transpose_mulVec, toAlg_circMatrix_mulVec] using this
      · have := congrArg (fun t => toAlg (rev t)) h1
        simpa [e, rev_add, rev_circMatrix_transpose_mulVec, toAlg_circMatrix_mulVec] using this
      · have := congrArg (fun t => toAlg (rev t)) h2
        simpa [e, rev_add, rev_circMatrix_transpose_mulVec, toAlg_circMatrix_mulVec] using this
    · rintro ⟨p, q, r, h0, h1, h2⟩
      refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
      rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff]
      refine ⟨rev (toAlg.symm p), rev (toAlg.symm q), rev (toAlg.symm r), ?_, ?_, ?_⟩
      · have heq : rev (blk (e.symm f) 0) =
            rev ((circMatrix c)ᵀ *ᵥ rev (toAlg.symm p) +
              (circMatrix b)ᵀ *ᵥ rev (toAlg.symm r)) := by
          apply toAlg.injective
          have hl : toAlg (rev (blk (e.symm f) 0)) = f 0 := by
            have := congrFun (e.apply_symm_apply f) 0
            simpa [e] using this
          rw [hl, h0, rev_add, rev_circMatrix_transpose_mulVec, rev_circMatrix_transpose_mulVec,
            rev_rev, rev_rev, map_add, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec,
            LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        simpa [rev_rev] using congrArg rev heq
      · have heq : rev (blk (e.symm f) 1) =
            rev ((circMatrix c)ᵀ *ᵥ rev (toAlg.symm q) +
              (circMatrix a)ᵀ *ᵥ rev (toAlg.symm r)) := by
          apply toAlg.injective
          have hl : toAlg (rev (blk (e.symm f) 1)) = f 1 := by
            have := congrFun (e.apply_symm_apply f) 1
            simpa [e] using this
          rw [hl, h1, rev_add, rev_circMatrix_transpose_mulVec, rev_circMatrix_transpose_mulVec,
            rev_rev, rev_rev, map_add, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec,
            LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        simpa [rev_rev] using congrArg rev heq
      · have heq : rev (blk (e.symm f) 2) =
            rev ((circMatrix a)ᵀ *ᵥ rev (toAlg.symm p) +
              (circMatrix b)ᵀ *ᵥ rev (toAlg.symm q)) := by
          apply toAlg.injective
          have hl : toAlg (rev (blk (e.symm f) 2)) = f 2 := by
            have := congrFun (e.apply_symm_apply f) 2
            simpa [e] using this
          rw [hl, h2, rev_add, rev_circMatrix_transpose_mulVec, rev_circMatrix_transpose_mulVec,
            rev_rev, rev_rev, map_add, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec,
            LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        simpa [rev_rev] using congrArg rev heq
  have hCZ : Module.finrank F2 (groupCode a b c).C_Z =
      2 * Module.finrank F2 (LinearMap.range (mulLeftF2 g)) := by
    have heq := (e.submoduleMap (groupCode a b c).C_Z).finrank_eq
    rw [hmap] at heq
    rw [heq]
    exact finrank_koszul_im_eq_two_mul_of_isPrincipalTriple ha hb hc hbez
  have hnum := (groupCode a b c).numLogical_toStabCode_add
  rw [card_qubits, hCX, hCZ] at hnum
  omega

/-- **Exact metacheck homology dimension for principal-ideal abelian tricycle codes**:
`dim(ker H_meta) = dim(im H_Z) + k` whenever `(toAlg a, toAlg b, toAlg c)` is a principal ideal
in `𝔽₂[G]` (even when `𝔽₂[G]` is non-semisimple). -/
theorem finrank_ker_hMeta_of_isPrincipalTriple [DecidableEq G] {a b c : G → F2}
    (hP : IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    Module.finrank F2
        (LinearMap.ker (hMeta (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin) =
      Module.finrank F2
          (LinearMap.range (hZ (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin) +
        (groupCode a b c).toStabCode.numLogical := by
  obtain ⟨g, a', b', c', u, v, w, ha, hb, hc, hbez⟩ := hP
  obtain ⟨_, hI⟩ := finrank_C_X_eq_finrank_mulLeft_of_isPrincipalTriple ha hb hc hbez
  have hk := numLogical_groupCode_of_isPrincipalTriple ⟨g, a', b', c', u, v, w, ha, hb, hc, hbez⟩
  -- Range of `hMeta` corresponds via `toAlg` to `range (mulLeftF2 g)`.
  have hmeta_range :
      (LinearMap.range (hMeta (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin).map
        toAlg.toLinearMap = LinearMap.range (mulLeftF2 g) := by
    ext r
    simp only [Submodule.mem_map, LinearMap.mem_range, Matrix.mulVecLin_apply, mulLeftF2,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      have hs : toAlg (hMeta (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ s) =
          toAlg b * toAlg (blk s 0) + toAlg a * toAlg (blk s 1) + toAlg c * toAlg (blk s 2) := by
        have hvec : hMeta (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ s =
            circMatrix b *ᵥ blk s 0 + circMatrix a *ᵥ blk s 1 + circMatrix c *ᵥ blk s 2 := by
          funext x
          simp [Matrix.mulVec, dotProduct, hMeta, metaBlock, Fintype.sum_prod_type,
            Fin.sum_univ_three, blk]
        rw [hvec, map_add, map_add, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec,
          toAlg_circMatrix_mulVec]
      refine ⟨b' * toAlg (blk s 0) + a' * toAlg (blk s 1) + c' * toAlg (blk s 2), ?_⟩
      change g * (b' * toAlg (blk s 0) + a' * toAlg (blk s 1) + c' * toAlg (blk s 2)) =
        toAlg (hMeta (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ s)
      rw [hs, ha, hb, hc]; ring
    · rintro ⟨y, rfl⟩
      let s : Fin 3 × G → F2 :=
        ofBlks (toAlg.symm (v * y)) (toAlg.symm (u * y)) (toAlg.symm (w * y))
      refine ⟨hMeta (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ s, ⟨s, rfl⟩, ?_⟩
      have hvec : hMeta (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ s =
          circMatrix b *ᵥ blk s 0 + circMatrix a *ᵥ blk s 1 + circMatrix c *ᵥ blk s 2 := by
        funext x
        simp [Matrix.mulVec, dotProduct, hMeta, metaBlock, Fintype.sum_prod_type,
          Fin.sum_univ_three, blk]
      change toAlg (hMeta (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ s) = g * y
      rw [hvec, map_add, map_add, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec,
        toAlg_circMatrix_mulVec]
      simp only [s, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two,
        LinearEquiv.apply_symm_apply]
      calc
        toAlg b * (v * y) + toAlg a * (u * y) + toAlg c * (w * y)
            = (toAlg a * u + toAlg b * v + toAlg c * w) * y := by ring
        _ = g * y := by rw [hbez]
  have hmeta_rk : Module.finrank F2
      (LinearMap.range (hMeta (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin) =
      Module.finrank F2 (LinearMap.range (mulLeftF2 g)) := by
    have heq := (toAlg.submoduleMap
      (LinearMap.range (hMeta (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin)).finrank_eq
    rw [hmeta_range] at heq
    exact heq
  have hrnMeta := LinearMap.finrank_range_add_finrank_ker
    (hMeta (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin
  rw [hmeta_rk, Module.finrank_fintype_fun_eq_card, card_qubits] at hrnMeta
  -- Range of `hZ` corresponds via `toAlg` (with `(a, b)` swapped) to the Koszul image `K'`.
  let e : (Fin 3 × G → F2) ≃ₗ[F2] (Fin 3 → AddMonoidAlgebra F2 G) :=
    { toFun := fun z j => toAlg (blk z j)
      map_add' := fun z₁ z₂ => funext fun j => by
        change toAlg (blk (z₁ + z₂) j) = toAlg (blk z₁ j) + toAlg (blk z₂ j)
        exact map_add toAlg (blk z₁ j) (blk z₂ j)
      map_smul' := fun s z => funext fun j => by
        change toAlg (blk (s • z) j) = s • toAlg (blk z j)
        exact map_smul toAlg s (blk z j)
      invFun := fun f ⟨j, x⟩ => toAlg.symm (f j) x
      left_inv := fun z => funext fun ⟨j, x⟩ => by
        change toAlg.symm (toAlg (blk z j)) x = z (j, x)
        rw [LinearEquiv.symm_apply_apply]; rfl
      right_inv := fun f => funext fun j => by
        change toAlg (toAlg.symm (f j)) = f j
        rw [LinearEquiv.apply_symm_apply] }
  let K' : Submodule F2 (Fin 3 → AddMonoidAlgebra F2 G) :=
    { carrier := {x | ∃ p q r : AddMonoidAlgebra F2 G,
        x 0 = toAlg c * p + toAlg a * r ∧
        x 1 = toAlg c * q + toAlg b * r ∧
        x 2 = toAlg b * p + toAlg a * q}
      add_mem' := by
        rintro x y ⟨p₁, q₁, r₁, hx0, hx1, hx2⟩ ⟨p₂, q₂, r₂, hy0, hy1, hy2⟩
        refine ⟨p₁ + p₂, q₁ + q₂, r₁ + r₂, ?_, ?_, ?_⟩
        · simp only [Pi.add_apply, hx0, hy0]; ring
        · simp only [Pi.add_apply, hx1, hy1]; ring
        · simp only [Pi.add_apply, hx2, hy2]; ring
      zero_mem' := ⟨0, 0, 0, by simp, by simp, by simp⟩
      smul_mem' := by
        rintro s x ⟨p, q, r, hx0, hx1, hx2⟩
        refine ⟨s • p, s • q, s • r, ?_, ?_, ?_⟩
        · simp only [Pi.smul_apply, hx0, smul_add, mul_smul_comm]
        · simp only [Pi.smul_apply, hx1, smul_add, mul_smul_comm]
        · simp only [Pi.smul_apply, hx2, smul_add, mul_smul_comm] }
  have hZ_apply : ∀ y : Fin 3 × G → F2,
      blk (hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ y) 0 =
        circMatrix c *ᵥ blk y 0 + circMatrix a *ᵥ blk y 2 ∧
      blk (hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ y) 1 =
        circMatrix c *ᵥ blk y 1 + circMatrix b *ᵥ blk y 2 ∧
      blk (hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ y) 2 =
        circMatrix b *ᵥ blk y 0 + circMatrix a *ᵥ blk y 1 := fun y => by
    refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩ <;>
      simp [blk, Matrix.mulVec, dotProduct, hZ, zBlock, Fintype.sum_prod_type, Fin.sum_univ_three]
  have hZ_map :
      (LinearMap.range (hZ (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin).map
        e.toLinearMap = K' := by
    ext f
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      obtain ⟨h0, h1, h2⟩ := hZ_apply y
      refine ⟨toAlg (blk y 0), toAlg (blk y 1), toAlg (blk y 2), ?_, ?_, ?_⟩
      · change toAlg (blk (hZ _ _ _ *ᵥ y) 0) = _
        rw [h0, map_add, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec]
      · change toAlg (blk (hZ _ _ _ *ᵥ y) 1) = _
        rw [h1, map_add, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec]
      · change toAlg (blk (hZ _ _ _ *ᵥ y) 2) = _
        rw [h2, map_add, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec]
    · rintro ⟨p, q, r, h0, h1, h2⟩
      let y : Fin 3 × G → F2 := ofBlks (toAlg.symm p) (toAlg.symm q) (toAlg.symm r)
      refine ⟨hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ y, ⟨y, rfl⟩, ?_⟩
      obtain ⟨hz0, hz1, hz2⟩ := hZ_apply y
      funext j
      fin_cases j
      · change toAlg (blk (hZ _ _ _ *ᵥ y) 0) = f 0
        rw [hz0, map_add, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec]
        simpa [y] using h0.symm
      · change toAlg (blk (hZ _ _ _ *ᵥ y) 1) = f 1
        rw [hz1, map_add, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec]
        simpa [y] using h1.symm
      · change toAlg (blk (hZ _ _ _ *ᵥ y) 2) = f 2
        rw [hz2, map_add, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec]
        simpa [y] using h2.symm
  have hZ_rk : Module.finrank F2
      (LinearMap.range (hZ (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin) =
      2 * Module.finrank F2 (LinearMap.range (mulLeftF2 g)) := by
    have heq := (e.submoduleMap
      (LinearMap.range (hZ (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin)).finrank_eq
    rw [hZ_map] at heq
    rw [heq]
    have hbez' : toAlg b * v + toAlg a * u + toAlg c * w = g := by
      simpa [add_comm, add_left_comm, add_assoc] using hbez
    exact finrank_koszul_im_eq_two_mul_of_isPrincipalTriple hb ha hc hbez'
  omega

/-- Exact metacheck completeness `ker H_meta = im H_Z` for any principal-ideal abelian tricycle
code with `k = 0`. -/
theorem ker_hMeta_eq_range_hZ_of_isPrincipalTriple_of_numLogical_eq_zero [DecidableEq G]
    {a b c : G → F2} (hP : IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c))
    (hk : (groupCode a b c).toStabCode.numLogical = 0) :
    LinearMap.ker (hMeta (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin =
      LinearMap.range (hZ (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin := by
  have hle : LinearMap.range (hZ (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin ≤
      LinearMap.ker (hMeta (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin := by
    rintro _ ⟨e, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      meta_mul_hZ (circMatrix_mul_comm a b) (circMatrix_mul_comm a c) (circMatrix_mul_comm b c),
      Matrix.zero_mulVec]
  have hdim := finrank_ker_hMeta_of_isPrincipalTriple hP
  rw [hk, add_zero] at hdim
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim.symm).symm

end PrincipalGroupCode

/-! ### Part 3: Principal ideal ring characterization for `𝔽₂[G]` -/

section RingStructure

/-- Peirce summand `{x : A // e * x = x}` associated to an idempotent `e` in a commutative ring. -/
@[ext]
private structure PeirceRing {A : Type*} [CommRing A] (e : A) where
  val : A
  idem_mul : e * val = val

@[instance_reducible]
private def peirceRingCommRing {A : Type*} [CommRing A] {e : A} (he : e * e = e) :
    CommRing (PeirceRing e) where
  zero := ⟨0, mul_zero e⟩
  one := ⟨e, he⟩
  add x y := ⟨x.val + y.val, by rw [mul_add, x.idem_mul, y.idem_mul]⟩
  neg x := ⟨-x.val, by rw [mul_neg, x.idem_mul]⟩
  mul x y := ⟨x.val * y.val, by rw [← mul_assoc, x.idem_mul]⟩
  nsmul n x := ⟨n • x.val, by
    rw [nsmul_eq_mul, ← mul_assoc, mul_comm e (n : A), mul_assoc, x.idem_mul]⟩
  zsmul n x := ⟨n • x.val, by
    rw [zsmul_eq_mul, ← mul_assoc, mul_comm e (n : A), mul_assoc, x.idem_mul]⟩
  add_assoc x y z := PeirceRing.ext (add_assoc x.val y.val z.val)
  zero_add x := PeirceRing.ext (zero_add x.val)
  add_zero x := PeirceRing.ext (add_zero x.val)
  nsmul_zero x := PeirceRing.ext (zero_nsmul x.val)
  nsmul_succ n x := PeirceRing.ext (succ_nsmul x.val n)
  zsmul_zero' x := PeirceRing.ext (zero_zsmul x.val)
  zsmul_succ' n x := PeirceRing.ext (by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := PeirceRing.ext (by
    change Int.negSucc n • x.val = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  neg_add_cancel x := PeirceRing.ext (neg_add_cancel x.val)
  add_comm x y := PeirceRing.ext (add_comm x.val y.val)
  mul_assoc x y z := PeirceRing.ext (mul_assoc x.val y.val z.val)
  one_mul x := PeirceRing.ext x.idem_mul
  mul_one x := PeirceRing.ext (by change x.val * e = x.val; rw [mul_comm, x.idem_mul])
  left_distrib x y z := PeirceRing.ext (left_distrib x.val y.val z.val)
  right_distrib x y z := PeirceRing.ext (right_distrib x.val y.val z.val)
  zero_mul x := PeirceRing.ext (zero_mul x.val)
  mul_zero x := PeirceRing.ext (mul_zero x.val)
  mul_comm x y := PeirceRing.ext (mul_comm x.val y.val)

/-- Peirce decomposition `A ≃+* PeirceRing e × PeirceRing (1 - e)` for an idempotent `e`. -/
private def peirceRingEquiv {A : Type*} [CommRing A] {e : A} (he : e * e = e) :
    letI : CommRing (PeirceRing e) := peirceRingCommRing he
    letI : CommRing (PeirceRing (1 - e)) := peirceRingCommRing (by
      calc
        (1 - e) * (1 - e) = 1 - 2 * e + e * e := by ring
        _ = 1 - 2 * e + e := by rw [he]
        _ = 1 - e := by ring)
    A ≃+* PeirceRing e × PeirceRing (1 - e) := by
  let he' : (1 - e) * (1 - e) = 1 - e := by
    calc
      (1 - e) * (1 - e) = 1 - 2 * e + e * e := by ring
      _ = 1 - 2 * e + e := by rw [he]
      _ = 1 - e := by ring
  letI : CommRing (PeirceRing e) := peirceRingCommRing he
  letI : CommRing (PeirceRing (1 - e)) := peirceRingCommRing he'
  have he1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h1e : (1 - e) * e = 0 := by rw [mul_comm, he1]
  refine
    { toFun := fun a =>
        (⟨e * a, by rw [← mul_assoc, he]⟩, ⟨(1 - e) * a, by rw [← mul_assoc, he']⟩)
      invFun := fun p => p.1.val + p.2.val
      left_inv := fun a => by dsimp only; ring
      right_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => by
        refine Prod.ext ?_ ?_
        · change (⟨e * (x + y), _⟩ : PeirceRing e) = ⟨x, hx⟩
          congr 1
          calc
            e * (x + y) = e * x + e * ((1 - e) * y) := by rw [mul_add, hy]
            _ = x + (e * (1 - e)) * y := by rw [hx, mul_assoc]
            _ = x := by rw [he1, zero_mul, add_zero]
        · change (⟨(1 - e) * (x + y), _⟩ : PeirceRing (1 - e)) = ⟨y, hy⟩
          congr 1
          calc
            (1 - e) * (x + y) = (1 - e) * (e * x) + (1 - e) * y := by rw [mul_add, hx]
            _ = ((1 - e) * e) * x + y := by rw [mul_assoc, hy]
            _ = y := by rw [h1e, zero_mul, zero_add]
      map_mul' := fun a b => by
        refine Prod.ext ?_ ?_
        · change (⟨e * (a * b), _⟩ : PeirceRing e) = ⟨(e * a) * (e * b), _⟩
          congr 1
          calc
            e * (a * b) = (e * e) * (a * b) := by rw [he]
            _ = (e * a) * (e * b) := by ring
        · change (⟨(1 - e) * (a * b), _⟩ : PeirceRing (1 - e)) = ⟨((1 - e) * a) * ((1 - e) * b), _⟩
          congr 1
          calc
            (1 - e) * (a * b) = ((1 - e) * (1 - e)) * (a * b) := by rw [he']
            _ = ((1 - e) * a) * ((1 - e) * b) := by ring
      map_add' := fun a b => by
        refine Prod.ext ?_ ?_
        · change (⟨e * (a + b), _⟩ : PeirceRing e) = ⟨e * a + e * b, _⟩
          congr 1; ring
        · change (⟨(1 - e) * (a + b), _⟩ : PeirceRing (1 - e)) = ⟨(1 - e) * a + (1 - e) * b, _⟩
          congr 1; ring }

/-- Product of two commutative principal ideal rings is a principal ideal ring. -/
private theorem isPrincipalIdealRing_prod {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [IsPrincipalIdealRing R₁] [IsPrincipalIdealRing R₂] :
    IsPrincipalIdealRing (R₁ × R₂) := by
  constructor
  intro I
  obtain ⟨g₁, hg₁⟩ := (IsPrincipalIdealRing.principal (I.map (RingHom.fst R₁ R₂))).principal
  obtain ⟨g₂, hg₂⟩ := (IsPrincipalIdealRing.principal (I.map (RingHom.snd R₁ R₂))).principal
  have hg₁_mem : g₁ ∈ I.map (RingHom.fst R₁ R₂) := by
    rw [hg₁]; exact Ideal.subset_span (Set.mem_singleton g₁)
  have hg₂_mem : g₂ ∈ I.map (RingHom.snd R₁ R₂) := by
    rw [hg₂]; exact Ideal.subset_span (Set.mem_singleton g₂)
  have hmem_fst : (g₁, (0 : R₂)) ∈ I := by
    obtain ⟨⟨a, b⟩, habI, hab1⟩ := (Ideal.mem_map_iff_of_surjective (RingHom.fst R₁ R₂)
      Prod.fst_surjective).1 hg₁_mem
    dsimp at hab1
    subst hab1
    have h1 : ((1 : R₁), (0 : R₂)) * (a, b) ∈ I := I.mul_mem_left _ habI
    simpa using h1
  have hmem_snd : ((0 : R₁), g₂) ∈ I := by
    obtain ⟨⟨a, b⟩, habI, hab2⟩ := (Ideal.mem_map_iff_of_surjective (RingHom.snd R₁ R₂)
      Prod.snd_surjective).1 hg₂_mem
    dsimp at hab2
    subst hab2
    have h1 : ((0 : R₁), (1 : R₂)) * (a, b) ∈ I := I.mul_mem_left _ habI
    simpa using h1
  refine ⟨⟨(g₁, g₂), ?_⟩⟩
  apply le_antisymm
  · intro ⟨x, y⟩ hxy
    have hx : x ∈ Ideal.span {g₁} := by
      change x ∈ R₁ ∙ g₁; rw [← hg₁]; exact Ideal.mem_map_of_mem _ hxy
    have hy : y ∈ Ideal.span {g₂} := by
      change y ∈ R₂ ∙ g₂; rw [← hg₂]; exact Ideal.mem_map_of_mem _ hxy
    obtain ⟨r₁, hr₁⟩ := Ideal.mem_span_singleton.1 hx
    obtain ⟨r₂, hr₂⟩ := Ideal.mem_span_singleton.1 hy
    rw [Ideal.mem_span_singleton]
    refine ⟨(r₁, r₂), Prod.ext hr₁ hr₂⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have hsum : (g₁, (0 : R₂)) + ((0 : R₁), g₂) = (g₁, g₂) := by simp
    rw [← hsum]
    exact I.add_mem hmem_fst hmem_snd

/-- Coefficient formula for products in `AddMonoidAlgebra R M` over a finite abelian group `M`. -/
private theorem addMonoidAlgebra_mul_coeff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Fintype M] [DecidableEq M] (u v : AddMonoidAlgebra R M) (m : M) :
    (u * v).coeff m = ∑ x : M, ∑ y : M, if x + y = m then u.coeff x * v.coeff y else 0 := by
  have hu := AddMonoidAlgebra.sum_coeff_single u
  have hv := AddMonoidAlgebra.sum_coeff_single v
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hu hv
  conv_lhs => rw [← hu, ← hv, Finset.sum_mul]
  simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
  simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Functoriality of `AddMonoidAlgebra · M` with respect to ring equivalences of coefficients. -/
private noncomputable def addMonoidAlgebraCoeffEquiv {A B M : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Fintype M] (e : A ≃+* B) :
    AddMonoidAlgebra A M ≃+* AddMonoidAlgebra B M := by
  classical
  refine
    { toFun := fun r => ∑ m : M, AddMonoidAlgebra.single m (e (r.coeff m))
      invFun := fun s => ∑ m : M, AddMonoidAlgebra.single m (e.symm (s.coeff m))
      left_inv := fun r => by
        ext m
        simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      right_inv := fun s => by
        ext m
        simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      map_add' := fun r₁ r₂ => by
        ext m
        simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          Finset.sum_add_distrib]
      map_mul' := fun r₁ r₂ => by
        ext m
        have hl : (∑ x : M, AddMonoidAlgebra.single x (e ((r₁ * r₂).coeff x))).coeff m =
            e ((r₁ * r₂).coeff m) := by
          simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        rw [hl, addMonoidAlgebra_mul_coeff, addMonoidAlgebra_mul_coeff, map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hxy : x + y = m
        · simp [hxy, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply]
        · simp [hxy] }

/-- Product splitting
`AddMonoidAlgebra (A₁ × A₂) M ≃+* AddMonoidAlgebra A₁ M × AddMonoidAlgebra A₂ M`. -/
private noncomputable def addMonoidAlgebraProdCoeffEquiv {A₁ A₂ M : Type*} [CommRing A₁]
    [CommRing A₂] [AddCommGroup M] [Fintype M] :
    AddMonoidAlgebra (A₁ × A₂) M ≃+* AddMonoidAlgebra A₁ M × AddMonoidAlgebra A₂ M := by
  classical
  refine
    { toFun := fun r =>
        (∑ m : M, AddMonoidAlgebra.single m (r.coeff m).1,
         ∑ m : M, AddMonoidAlgebra.single m (r.coeff m).2)
      invFun := fun p => ∑ m : M, AddMonoidAlgebra.single m (p.1.coeff m, p.2.coeff m)
      left_inv := fun r => by
        ext m
        · simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        · simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      right_inv := fun ⟨s₁, s₂⟩ => by
        refine Prod.ext ?_ ?_ <;> (ext m; simp [AddMonoidAlgebra.coeff_sum,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply])
      map_add' := fun r₁ r₂ => by
        refine Prod.ext ?_ ?_ <;> (ext m; simp [AddMonoidAlgebra.coeff_sum,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_add_distrib])
      map_mul' := fun r₁ r₂ => by
        refine Prod.ext ?_ ?_
        · ext m
          change (∑ x : M, AddMonoidAlgebra.single x ((r₁ * r₂).coeff x).1).coeff m =
            ((∑ x : M, AddMonoidAlgebra.single x (r₁.coeff x).1) *
              (∑ x : M, AddMonoidAlgebra.single x (r₂.coeff x).1)).coeff m
          have hl : (∑ x : M, AddMonoidAlgebra.single x ((r₁ * r₂).coeff x).1).coeff m =
              ((r₁ * r₂).coeff m).1 := by
            simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          rw [hl, addMonoidAlgebra_mul_coeff r₁ r₂ m, addMonoidAlgebra_mul_coeff]
          change (AddMonoidHom.fst A₁ A₂) _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hxy : x + y = m
          · simp [hxy, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
              Finsupp.single_apply]
          · simp [hxy]
        · ext m
          change (∑ x : M, AddMonoidAlgebra.single x ((r₁ * r₂).coeff x).2).coeff m =
            ((∑ x : M, AddMonoidAlgebra.single x (r₁.coeff x).2) *
              (∑ x : M, AddMonoidAlgebra.single x (r₂.coeff x).2)).coeff m
          have hl : (∑ x : M, AddMonoidAlgebra.single x ((r₁ * r₂).coeff x).2).coeff m =
              ((r₁ * r₂).coeff m).2 := by
            simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          rw [hl, addMonoidAlgebra_mul_coeff r₁ r₂ m, addMonoidAlgebra_mul_coeff]
          change (AddMonoidHom.snd A₁ A₂) _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hxy : x + y = m
          · simp [hxy, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
              Finsupp.single_apply]
          · simp [hxy] }

/-- Currying equivalence
`AddMonoidAlgebra R (G₁ × G₂) ≃+* AddMonoidAlgebra (AddMonoidAlgebra R G₂) G₁`. -/
private noncomputable def addMonoidAlgebraProdGroupEquiv {R G₁ G₂ : Type*} [CommRing R]
    [AddCommGroup G₁] [AddCommGroup G₂] [Fintype G₁] [Fintype G₂] :
    AddMonoidAlgebra R (G₁ × G₂) ≃+* AddMonoidAlgebra (AddMonoidAlgebra R G₂) G₁ := by
  classical
  refine
    { toFun := fun r =>
        ∑ g₁ : G₁, AddMonoidAlgebra.single g₁
          (∑ g₂ : G₂, AddMonoidAlgebra.single g₂ (r.coeff (g₁, g₂)))
      invFun := fun s =>
        ∑ p : G₁ × G₂, AddMonoidAlgebra.single p ((s.coeff p.1).coeff p.2)
      left_inv := fun r => by
        ext ⟨g₁, g₂⟩
        simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      right_inv := fun s => by
        ext g₁ g₂
        simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      map_add' := fun r₁ r₂ => by
        ext g₁ g₂
        simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          Finset.sum_add_distrib]
      map_mul' := fun r₁ r₂ => by
        ext g₁ g₂
        have hl : ((∑ x : G₁, AddMonoidAlgebra.single x
            (∑ y : G₂, AddMonoidAlgebra.single y ((r₁ * r₂).coeff (x, y)))).coeff g₁).coeff g₂ =
            (r₁ * r₂).coeff (g₁, g₂) := by
          simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        rw [hl, addMonoidAlgebra_mul_coeff r₁ r₂ (g₁, g₂), addMonoidAlgebra_mul_coeff _ _ g₁]
        have hr_step : ∀ x₁ y₁ : G₁,
            ((if x₁ + y₁ = g₁ then
              (∑ g : G₁, AddMonoidAlgebra.single g
                (∑ h : G₂, AddMonoidAlgebra.single h (r₁.coeff (g, h)))).coeff x₁ *
              (∑ g : G₁, AddMonoidAlgebra.single g
                (∑ h : G₂, AddMonoidAlgebra.single h (r₂.coeff (g, h)))).coeff y₁
            else 0)).coeff g₂ =
            ∑ x₂ : G₂, ∑ y₂ : G₂,
              if x₁ + y₁ = g₁ ∧ x₂ + y₂ = g₂ then
                r₁.coeff (x₁, x₂) * r₂.coeff (y₁, y₂)
              else 0 := fun x₁ y₁ => by
          by_cases h1 : x₁ + y₁ = g₁
          · simp only [h1, ↓reduceIte, true_and]
            rw [addMonoidAlgebra_mul_coeff]
            refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun y₂ _ => ?_
            split_ifs
            · simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
            · rfl
          · simp [h1]
        have hpush : ∀ f : G₁ → G₁ → AddMonoidAlgebra R G₂,
            (∑ x₁ : G₁, ∑ y₁ : G₁, f x₁ y₁).coeff g₂ =
              ∑ x₁ : G₁, ∑ y₁ : G₁, (f x₁ y₁).coeff g₂ := fun f => by
          simp [AddMonoidAlgebra.coeff_sum]
        rw [hpush]
        rw [Fintype.sum_prod_type]
        trans ∑ x₁ : G₁, ∑ y₁ : G₁, ∑ x₂ : G₂, ∑ y₂ : G₂,
            if x₁ + y₁ = g₁ ∧ x₂ + y₂ = g₂ then r₁.coeff (x₁, x₂) * r₂.coeff (y₁, y₂) else 0
        · refine Finset.sum_congr rfl fun x₁ _ => ?_
          trans ∑ x₂ : G₂, ∑ y₁ : G₁, ∑ y₂ : G₂,
              if x₁ + y₁ = g₁ ∧ x₂ + y₂ = g₂ then r₁.coeff (x₁, x₂) * r₂.coeff (y₁, y₂) else 0
          · refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            refine Finset.sum_congr rfl fun y₂ _ => ?_
            simp [Prod.mk_add_mk, Prod.mk.injEq]
          · rw [Finset.sum_comm]
        · refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ => ?_
          exact (hr_step x₁ y₁).symm }

/-- For any field `K` and finite cyclic additive group `C`, `AddMonoidAlgebra K C` is a principal
ideal ring (as a quotient of `Polynomial K`). -/
private theorem isPrincipalIdealRing_addMonoidAlgebra_of_field_of_isAddCyclic
    {K C : Type*} [Field K] [AddCommGroup C] [Finite C] [IsAddCyclic C] :
    IsPrincipalIdealRing (AddMonoidAlgebra K C) := by
  classical
  have := Fintype.ofFinite C
  obtain ⟨g₀, hg₀⟩ := IsAddCyclic.exists_zsmul_surjective (G := C)
  let φ : Polynomial K →+* AddMonoidAlgebra K C :=
    Polynomial.eval₂RingHom AddMonoidAlgebra.singleZeroRingHom (AddMonoidAlgebra.single g₀ (1 : K))
  have hpow : ∀ n : ℕ, (AddMonoidAlgebra.single g₀ (1 : K)) ^ n =
      AddMonoidAlgebra.single (n • g₀) (1 : K) := fun n => by
    induction n with
    | zero => simp [AddMonoidAlgebra.one_def]
    | succ n ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
  have hmon : ∀ (n : ℕ) (a : K), φ (Polynomial.monomial n a) =
      AddMonoidAlgebra.single (n • g₀) a := fun n a => by
    change Polynomial.eval₂ AddMonoidAlgebra.singleZeroRingHom
      (AddMonoidAlgebra.single g₀ (1 : K)) (Polynomial.monomial n a) = _
    rw [Polynomial.eval₂_monomial, hpow]
    change AddMonoidAlgebra.single (0 : C) a * AddMonoidAlgebra.single (n • g₀) (1 : K) = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  have hnat : ∀ c : C, ∃ n : ℕ, n • g₀ = c := fun c => by
    obtain ⟨k, rfl⟩ := hg₀ c
    let N : ℕ := Fintype.card C
    have hN : 0 < N := Fintype.card_pos
    have hNg : (N : ℤ) • g₀ = 0 := by
      rw [natCast_zsmul]; exact card_nsmul_eq_zero
    let r : ℤ := k % (N : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg k (by exact_mod_cast hN.ne')
    refine ⟨r.toNat, ?_⟩
    have hmod : k = (N : ℤ) * (k / (N : ℤ)) + r := (Int.mul_ediv_add_emod k (N : ℤ)).symm
    have hrz : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    rw [← natCast_zsmul, hrz]
    calc
      r • g₀ = ((N : ℤ) * (k / (N : ℤ))) • g₀ + r • g₀ := by
        rw [mul_comm, mul_zsmul, hNg, zsmul_zero, zero_add]
      _ = ((N : ℤ) * (k / (N : ℤ)) + r) • g₀ := (add_zsmul _ _ _).symm
      _ = k • g₀ := by rw [← hmod]
  have hsurj : Function.Surjective φ := fun s => by
    let idx : C → ℕ := fun c => Classical.choose (hnat c)
    have hidx : ∀ c : C, idx c • g₀ = c := fun c => Classical.choose_spec (hnat c)
    refine ⟨∑ c : C, Polynomial.monomial (idx c) (s.coeff c), ?_⟩
    rw [map_sum]
    have hs := AddMonoidAlgebra.sum_coeff_single s
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hs
    conv_rhs => rw [← hs]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hmon, hidx]
  exact IsPrincipalIdealRing.of_surjective φ hsurj

/-- A finite abelian 2-group whose 2-torsion subgroup has size at most `2` is cyclic. -/
private theorem isAddCyclic_of_twoPower_of_twoTorsion_le_two {H : Type*} [AddCommGroup H]
    [Fintype H] [DecidableEq H] {e : ℕ} (hexp : ∀ g : H, (2 ^ e) • g = 0)
    (h2 : Fintype.card {g : H // g + g = 0} ≤ 2) : IsAddCyclic H := by
  classical
  have hord_pow : ∀ g : H, ∃ k : ℕ, addOrderOf g = 2 ^ k := fun g => by
    obtain ⟨k, -, hk⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).1 (addOrderOf_dvd_of_nsmul_eq_zero (hexp g))
    exact ⟨k, hk⟩
  obtain ⟨x, -, hx_max⟩ := Finset.exists_max_image (Finset.univ : Finset H) addOrderOf
    Finset.univ_nonempty
  set S : AddSubgroup H := AddSubgroup.zmultiples x
  by_contra hnotcyc
  have hex_out : (Finset.univ.filter (fun g : H => g ∉ S)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ g : H, g ∈ S := fun g => by
      by_contra hnotin
      have : g ∈ Finset.univ.filter (fun g : H => g ∉ S) := by simp [hnotin]
      rw [hemp] at this
      exact Finset.notMem_empty g this
    exact hnotcyc ⟨⟨x, fun g => hall g⟩⟩
  obtain ⟨y, hy_mem, hy_min⟩ := Finset.exists_min_image _ addOrderOf hex_out
  have hy_not : y ∉ S := (Finset.mem_filter.1 hy_mem).2
  have hy_ne : y ≠ 0 := fun h => hy_not (h ▸ S.zero_mem)
  obtain ⟨r, hr⟩ := hord_pow y
  obtain ⟨s, hs⟩ := hord_pow x
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hr
    have h1y : (1 : ℕ) • y = 0 := by rw [← hr, addOrderOf_nsmul_eq_zero]
    rw [one_nsmul] at h1y
    exact hy_ne h1y
  have hrs : r ≤ s := by
    have hle : addOrderOf y ≤ addOrderOf x := hx_max y (Finset.mem_univ y)
    rw [hr, hs] at hle
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hle
  have hs_pos : 1 ≤ s := le_trans hr_pos hrs
  have h2y_ord : addOrderOf (2 • y) = 2 ^ (r - 1) := by
    have h1 : 2 ^ (r - 1) • (2 • y) = 0 := by
      rw [← mul_nsmul', ← pow_succ, Nat.sub_add_cancel hr_pos, ← hr, addOrderOf_nsmul_eq_zero]
    have hdvd : addOrderOf (2 • y) ∣ 2 ^ (r - 1) := addOrderOf_dvd_of_nsmul_eq_zero h1
    have hdvd2 : 2 ^ r ∣ 2 * addOrderOf (2 • y) := by
      rw [← hr]
      apply addOrderOf_dvd_of_nsmul_eq_zero
      rw [mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero]
    have hle1 : addOrderOf (2 • y) ≤ 2 ^ (r - 1) := Nat.le_of_dvd (by positivity) hdvd
    have hle2 : 2 ^ (r - 1) ≤ addOrderOf (2 • y) := by
      have : 2 * 2 ^ (r - 1) ∣ 2 * addOrderOf (2 • y) := by
        simpa [← pow_succ', Nat.sub_add_cancel hr_pos] using hdvd2
      exact Nat.le_of_dvd (addOrderOf_pos_iff.2 (isOfFinAddOrder_of_finite _))
        (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) this)
    omega
  have h2y_lt : addOrderOf (2 • y) < addOrderOf y := by
    rw [h2y_ord, hr]
    exact Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
  have h2y_in : 2 • y ∈ S := by
    by_contra h2not
    have hle := hy_min (2 • y) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2not⟩)
    omega
  obtain ⟨k, hk⟩ := h2y_in
  dsimp only at hk
  have h2k : (2 : ℤ) ∣ k := by
    have hzero : ((2 ^ (s - 1) : ℕ) : ℤ) • (2 • y) = 0 := by
      rw [natCast_zsmul, ← mul_nsmul', ← pow_succ, Nat.sub_add_cancel hs_pos]
      have hdvd : addOrderOf y ∣ 2 ^ s := by
        rw [hr]; exact Nat.pow_dvd_pow 2 hrs
      exact addOrderOf_dvd_iff_nsmul_eq_zero.1 hdvd
    rw [← hk, ← mul_zsmul] at hzero
    have hdvd : (addOrderOf x : ℤ) ∣ ((2 ^ (s - 1) : ℕ) : ℤ) * k :=
      addOrderOf_dvd_iff_zsmul_eq_zero.2 hzero
    rw [hs] at hdvd
    have hpow_eq : ((2 ^ s : ℕ) : ℤ) = ((2 ^ (s - 1) : ℕ) : ℤ) * 2 := by
      push_cast
      rw [← pow_succ, Nat.sub_add_cancel hs_pos]
    rw [hpow_eq] at hdvd
    exact Int.dvd_of_mul_dvd_mul_left (by positivity : ((2 ^ (s - 1) : ℕ) : ℤ) ≠ 0) hdvd
  obtain ⟨l, rfl⟩ := h2k
  let z : H := y - l • x
  have hz_not : z ∉ S := fun hz => by
    have hyl : y = z + l • x := by dsimp [z]; abel
    exact hy_not (hyl ▸ S.add_mem hz ⟨l, rfl⟩)
  have hz_ne : z ≠ 0 := fun h => hz_not (h ▸ S.zero_mem)
  have hz2 : z + z = 0 := by
    calc
      z + z = 2 • y - (2 * l) • x := by
        dsimp [z]
        rw [two_nsmul, mul_zsmul, two_zsmul]
        abel
      _ = 0 := by rw [hk, sub_self]
  let w : H := (2 ^ (s - 1)) • x
  have hw_in : w ∈ S := ⟨(2 ^ (s - 1) : ℕ), by dsimp [w]; exact natCast_zsmul x _⟩
  have hw_ne : w ≠ 0 := fun h => by
    have hdvd : addOrderOf x ∣ 2 ^ (s - 1) := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [hs] at hdvd
    have hle := Nat.le_of_dvd (by positivity) hdvd
    have hlt : 2 ^ (s - 1) < 2 ^ s := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
    omega
  have hw2 : w + w = 0 := by
    calc
      w + w = (2 ^ s) • x := by
        dsimp [w]
        rw [← two_nsmul, ← mul_nsmul', ← pow_succ', Nat.sub_add_cancel hs_pos]
      _ = 0 := by rw [← hs, addOrderOf_nsmul_eq_zero]
  have hwz : w ≠ z := fun h => hz_not (h ▸ hw_in)
  let t0 : {g : H // g + g = 0} := ⟨0, add_zero 0⟩
  let tw : {g : H // g + g = 0} := ⟨w, hw2⟩
  let tz : {g : H // g + g = 0} := ⟨z, hz2⟩
  have hcard3 : ({t0, tw, tz} : Finset {g : H // g + g = 0}).card = 3 := by
    have h0w : t0 ≠ tw := fun h => hw_ne (congrArg Subtype.val h).symm
    have h0z : t0 ≠ tz := fun h => hz_ne (congrArg Subtype.val h).symm
    have hwz' : tw ≠ tz := fun h => hwz (congrArg Subtype.val h)
    simp [Finset.card_insert_of_notMem, h0w, h0z, hwz']
  have hle3 : 3 ≤ Fintype.card {g : H // g + g = 0} := by
    rw [← hcard3]
    exact Finset.card_le_univ _
  omega

/-- Primary 2-part vs odd-part splitting of any finite abelian group `G`:
`G ≃+ G₂ × G_odd` where `(2 ^ e) • x = 0` on `G₂` and `Odd (Nat.card G_odd)`. -/
private theorem exists_twoPart_oddPart_equiv (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (e : ℕ) (G2 Godd : AddSubgroup G),
      Nonempty (G ≃+ G2 × Godd) ∧
      (∀ x : G2, (2 ^ e) • x = 0) ∧
      Odd (Nat.card Godd) := by
  classical
  have := Fintype.ofFinite G
  let n : ℕ := Fintype.card G
  let e : ℕ := n.factorization 2
  let p : ℕ := 2 ^ e
  let m : ℕ := n / p
  have hp_dvd : p ∣ n := Nat.ordProj_dvd n 2
  have hpm : p * m = n := Nat.mul_div_cancel' hp_dvd
  have h2_ndvd_m : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two Fintype.card_ne_zero
  have hm_odd : Odd m := Nat.odd_iff.2 (by omega)
  have hcop : Nat.Coprime p m :=
    Nat.Coprime.pow_left e (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.2 h2_ndvd_m)
  let G2 : AddSubgroup G :=
    { carrier := {g | p • g = 0}
      zero_mem' := nsmul_zero p
      add_mem' := fun {x y} hx hy => by
        change p • (x + y) = 0
        rw [nsmul_add, hx, hy, add_zero]
      neg_mem' := fun {x} hx => by
        change p • (-x) = 0
        rw [smul_neg, hx, neg_zero] }
  let Godd : AddSubgroup G :=
    { carrier := {g | m • g = 0}
      zero_mem' := nsmul_zero m
      add_mem' := fun {x y} hx hy => by
        change m • (x + y) = 0
        rw [nsmul_add, hx, hy, add_zero]
      neg_mem' := fun {x} hx => by
        change m • (-x) = 0
        rw [smul_neg, hx, neg_zero] }
  let a : ℤ := Nat.gcdA p m
  let b : ℤ := Nat.gcdB p m
  have hbez : (p : ℤ) * a + (m : ℤ) * b = 1 := by
    have hg := Nat.gcd_eq_gcd_ab p m
    rw [hcop.gcd_eq_one] at hg
    simpa [a, b] using hg.symm
  have hng : ∀ g : G, n • g = 0 := fun g => card_nsmul_eq_zero
  have hmem2 : ∀ g : G, ((m : ℤ) * b) • g ∈ G2 := fun g => by
    change p • (((m : ℤ) * b) • g) = 0
    rw [← natCast_zsmul, ← mul_zsmul]
    calc
      ((p : ℤ) * ((m : ℤ) * b)) • g = (b * (n : ℤ)) • g := by
        congr 1; rw [← hpm]; push_cast; ring
      _ = b • ((n : ℤ) • g) := mul_zsmul g b (n : ℤ)
      _ = 0 := by rw [natCast_zsmul, hng, zsmul_zero]
  have hmemO : ∀ g : G, ((p : ℤ) * a) • g ∈ Godd := fun g => by
    change m • (((p : ℤ) * a) • g) = 0
    rw [← natCast_zsmul, ← mul_zsmul]
    calc
      ((m : ℤ) * ((p : ℤ) * a)) • g = (a * (n : ℤ)) • g := by
        congr 1; rw [← hpm]; push_cast; ring
      _ = a • ((n : ℤ) • g) := mul_zsmul g a (n : ℤ)
      _ = 0 := by rw [natCast_zsmul, hng, zsmul_zero]
  let eqG : G ≃+ G2 × Godd :=
    { toFun := fun g => (⟨((m : ℤ) * b) • g, hmem2 g⟩, ⟨((p : ℤ) * a) • g, hmemO g⟩)
      invFun := fun q => q.1.val + q.2.val
      left_inv := fun g => by
        dsimp only
        rw [← add_zsmul, add_comm, hbez, one_zsmul]
      right_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => by
        have hx' : (p : ℤ) • x = 0 := by rw [natCast_zsmul]; exact hx
        have hy' : (m : ℤ) • y = 0 := by rw [natCast_zsmul]; exact hy
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change ((m : ℤ) * b) • (x + y) = x
          rw [zsmul_add, show ((m : ℤ) * b) • y = b • ((m : ℤ) • y) by
            rw [mul_comm, mul_zsmul], hy', zsmul_zero, add_zero]
          have hmb : (m : ℤ) * b = 1 - (p : ℤ) * a := by linarith
          rw [hmb, sub_zsmul, one_zsmul, show ((p : ℤ) * a) • x = a • ((p : ℤ) • x) by
            rw [mul_comm, mul_zsmul], hx', zsmul_zero]
          abel
        · change ((p : ℤ) * a) • (x + y) = y
          rw [zsmul_add, show ((p : ℤ) * a) • x = a • ((p : ℤ) • x) by
            rw [mul_comm, mul_zsmul], hx', zsmul_zero, zero_add]
          have hpa : (p : ℤ) * a = 1 - (m : ℤ) * b := by linarith
          rw [hpa, sub_zsmul, one_zsmul, show ((m : ℤ) * b) • y = b • ((m : ℤ) • y) by
            rw [mul_comm, mul_zsmul], hy', zsmul_zero]
          abel
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> exact zsmul_add _ _ _ }
  have hGodd_odd : Odd (Nat.card Godd) := by
    rw [Nat.card_eq_fintype_card]
    by_contra hnot
    have h2dvd : 2 ∣ Fintype.card Godd := by
      rw [Nat.not_odd_iff_even] at hnot
      exact even_iff_two_dvd.1 hnot
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card 2 h2dvd
    have h2y : 2 • y = 0 := by rw [← hy, addOrderOf_nsmul_eq_zero]
    have hmy : m • y = 0 := Subtype.ext (by change m • y.val = 0; exact y.property)
    obtain ⟨k, hk⟩ := hm_odd
    have hy0 : y = 0 := by
      have : (2 * k + 1) • y = 0 := by rw [← hk]; exact hmy
      rw [add_nsmul, one_nsmul, mul_comm, mul_nsmul', h2y, nsmul_zero, zero_add] at this
      exact this
    rw [hy0, addOrderOf_zero] at hy
    omega
  refine ⟨e, G2, Godd, ⟨eqG⟩, fun x => Subtype.ext (by change p • x.val = 0; exact x.property),
    hGodd_odd⟩

/-- General structural induction principle for `AddMonoidAlgebra A C` over a finite commutative
characteristic-2 von Neumann regular ring `A` and a finite cyclic 2-group `C`: any ring property
preserved by ring equivalences and finite products, holding for subsingleton rings and for
`AddMonoidAlgebra K C` over every characteristic-2 field `K`, holds for `AddMonoidAlgebra A C`. -/
private theorem prop_addMonoidAlgebra_of_vnRegular_charTwo_aux.{u}
    (P : ∀ (R : Type u) [CommRing R], Prop)
    (hEquiv : ∀ {R S : Type u} [CommRing R] [CommRing S], R ≃+* S → P R → P S)
    (hProd : ∀ {R S : Type u} [CommRing R] [CommRing S], P R → P S → P (R × S))
    (hSubsing : ∀ {R : Type u} [CommRing R] [Subsingleton R], P R)
    {C : Type u} [AddCommGroup C] [Finite C] [IsAddCyclic C]
    (hField : ∀ {K : Type u} [Field K], (2 : K) = 0 → P (AddMonoidAlgebra K C)) :
    ∀ (N : ℕ) (A : Type u) [CommRing A] [Fintype A],
      Fintype.card A ≤ N → (2 : A) = 0 → (∀ a : A, IsVNRegular a) →
      P (AddMonoidAlgebra A C) := by
  have := Fintype.ofFinite C
  intro N
  induction N with
  | zero =>
    intro A _ _ hle _ _
    exact absurd (Fintype.card_pos (α := A)) (by omega)
  | succ N ih =>
    intro A _ _ hle h2A hvn
    by_cases hnt : Nontrivial A
    · by_cases hfield : ∀ a : A, a ≠ 0 → IsUnit a
      · have hisf : IsField A :=
          { exists_pair_ne := Nontrivial.exists_pair_ne
            mul_comm := mul_comm
            mul_inv_cancel := fun {a} ha => by
              obtain ⟨u, rfl⟩ := hfield a ha
              exact ⟨u.inv, u.val_inv⟩ }
        let : Field A := hisf.toField
        exact hField h2A
      · push Not at hfield
        obtain ⟨a, ha0, ha_not_unit⟩ := hfield
        obtain ⟨q, hq⟩ := hvn a
        let e : A := a * q
        have he : e * e = e := by
          calc
            (a * q) * (a * q) = (a * q * a) * q := by ring
            _ = a * q := by rw [hq]
        have he0 : e ≠ 0 := fun h => ha0 (by dsimp [e] at h; rw [← hq, h, zero_mul])
        have he1 : e ≠ 1 := fun h => ha_not_unit (isUnit_iff_exists_inv.2 ⟨q, h⟩)
        have he' : (1 - e) * (1 - e) = 1 - e := by
          calc
            (1 - e) * (1 - e) = 1 - 2 * e + e * e := by ring
            _ = 1 - 2 * e + e := by rw [he]
            _ = 1 - e := by ring
        let : CommRing (PeirceRing e) := peirceRingCommRing he
        let : CommRing (PeirceRing (1 - e)) := peirceRingCommRing he'
        let eqA := peirceRingEquiv he
        let : Fintype (PeirceRing e) :=
          Fintype.ofInjective (fun x : PeirceRing e => x.val) (fun x y h => by
            cases x; cases y; congr)
        let : Fintype (PeirceRing (1 - e)) :=
          Fintype.ofInjective (fun x : PeirceRing (1 - e) => x.val) (fun x y h => by
            cases x; cases y; congr)
        have hcard_prod : Fintype.card A =
            Fintype.card (PeirceRing e) * Fintype.card (PeirceRing (1 - e)) := by
          rw [Fintype.card_congr eqA.toEquiv, Fintype.card_prod]
        have h1_lt : 1 < Fintype.card (PeirceRing e) := by
          have hne : (⟨0, mul_zero e⟩ : PeirceRing e) ≠ ⟨e, he⟩ := fun h =>
            he0 (congrArg PeirceRing.val h).symm
          have : Nontrivial (PeirceRing e) := ⟨⟨_, _, hne⟩⟩
          exact Fintype.one_lt_card
        have h2_lt : 1 < Fintype.card (PeirceRing (1 - e)) := by
          have h1e0 : 1 - e ≠ 0 := sub_ne_zero.2 he1.symm
          have hne : (⟨0, mul_zero (1 - e)⟩ : PeirceRing (1 - e)) ≠ ⟨1 - e, he'⟩ := fun h =>
            h1e0 (congrArg PeirceRing.val h).symm
          have : Nontrivial (PeirceRing (1 - e)) := ⟨⟨_, _, hne⟩⟩
          exact Fintype.one_lt_card
        have hlt1 : Fintype.card (PeirceRing e) ≤ N := by nlinarith
        have hlt2 : Fintype.card (PeirceRing (1 - e)) ≤ N := by nlinarith
        have h2_1 : (2 : PeirceRing e) = 0 := by
          rw [← one_add_one_eq_two]
          apply PeirceRing.ext
          change e + e = 0
          rw [← two_mul, h2A, zero_mul]
        have h2_2 : (2 : PeirceRing (1 - e)) = 0 := by
          rw [← one_add_one_eq_two]
          apply PeirceRing.ext
          change (1 - e) + (1 - e) = 0
          rw [← two_mul, h2A, zero_mul]
        have hvn1 : ∀ x : PeirceRing e, IsVNRegular x := fun ⟨x, hx⟩ => by
          obtain ⟨r, hr⟩ := hvn x
          refine ⟨⟨e * r, by rw [← mul_assoc, he]⟩, ?_⟩
          change (⟨x * (e * r) * x, _⟩ : PeirceRing e) = ⟨x, hx⟩
          congr 1
          calc
            x * (e * r) * x = (e * x) * r * x := by ring
            _ = x * r * x := by rw [hx]
            _ = x := hr
        have hvn2 : ∀ x : PeirceRing (1 - e), IsVNRegular x := fun ⟨x, hx⟩ => by
          obtain ⟨r, hr⟩ := hvn x
          refine ⟨⟨(1 - e) * r, by rw [← mul_assoc, he']⟩, ?_⟩
          change (⟨x * ((1 - e) * r) * x, _⟩ : PeirceRing (1 - e)) = ⟨x, hx⟩
          congr 1
          calc
            x * ((1 - e) * r) * x = ((1 - e) * x) * r * x := by ring
            _ = x * r * x := by rw [hx]
            _ = x := hr
        have hp1 : P (AddMonoidAlgebra (PeirceRing e) C) := ih (PeirceRing e) hlt1 h2_1 hvn1
        have hp2 : P (AddMonoidAlgebra (PeirceRing (1 - e)) C) :=
          ih (PeirceRing (1 - e)) hlt2 h2_2 hvn2
        let eFull : AddMonoidAlgebra A C ≃+*
            AddMonoidAlgebra (PeirceRing e) C × AddMonoidAlgebra (PeirceRing (1 - e)) C :=
          (addMonoidAlgebraCoeffEquiv eqA).trans addMonoidAlgebraProdCoeffEquiv
        exact hEquiv eFull.symm (hProd hp1 hp2)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have : Subsingleton A := hnt
      have : Subsingleton (AddMonoidAlgebra A C) :=
        ⟨fun x y => by ext m; exact Subsingleton.elim _ _⟩
      exact hSubsing

/-- **Structural decomposition principle for `𝔽₂[G]` with cyclic Sylow 2-subgroup**:
any ring property `P` preserved by ring equivalences and finite products, holding for subsingleton
rings and for `AddMonoidAlgebra K C` whenever `K` is a characteristic-2 field and `C` is a finite
cyclic 2-group (`(2 ^ e) • g = 0`), holds for `AddMonoidAlgebra F2 G` whenever
`Fintype.card {g : G // g + g = 0} ≤ 2`. -/
theorem prop_addMonoidAlgebra_of_twoTorsion_le_two.{u}
    (P : ∀ (R : Type u) [CommRing R], Prop)
    (hEquiv : ∀ {R S : Type u} [CommRing R] [CommRing S], R ≃+* S → P R → P S)
    (hProd : ∀ {R S : Type u} [CommRing R] [CommRing S], P R → P S → P (R × S))
    (hSubsing : ∀ {R : Type u} [CommRing R] [Subsingleton R], P R)
    (hField : ∀ {K : Type u} [Field K], (2 : K) = 0 →
      ∀ {C : Type u} [AddCommGroup C] [Fintype C] [IsAddCyclic C] (e : ℕ),
        (∀ g : C, (2 ^ e) • g = 0) → P (AddMonoidAlgebra K C))
    {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h2 : Fintype.card {g : G // g + g = 0} ≤ 2) :
    P (AddMonoidAlgebra F2 G) := by
  classical
  obtain ⟨e, G2, Godd, ⟨eqG⟩, hexp, hodd⟩ := exists_twoPart_oddPart_equiv G
  rw [Nat.card_eq_fintype_card] at hodd
  have h2_G2 : Fintype.card {x : G2 // x + x = 0} ≤ 2 := by
    let inj : {x : G2 // x + x = 0} → {g : G // g + g = 0} :=
      fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
    have hinj : Function.Injective inj := fun x y h => by
      have h' : x.val.val = y.val.val := congrArg (fun t : {g : G // g + g = 0} => t.val) h
      exact Subtype.ext (Subtype.ext h')
    exact (Fintype.card_le_of_injective inj hinj).trans h2
  have : IsAddCyclic G2 := isAddCyclic_of_twoPower_of_twoTorsion_le_two hexp h2_G2
  have hvn : ∀ a : AddMonoidAlgebra F2 Godd, IsVNRegular a :=
    exists_isVNRegular_addMonoidAlgebra_of_odd hodd
  let : Fintype (AddMonoidAlgebra F2 Godd) := Fintype.ofEquiv (Godd → F2) toAlg.toEquiv
  have hP_prod : P (AddMonoidAlgebra (AddMonoidAlgebra F2 Godd) G2) :=
    prop_addMonoidAlgebra_of_vnRegular_charTwo_aux P hEquiv hProd hSubsing
      (fun {K} _ h2K => hField h2K e hexp)
      (Fintype.card (AddMonoidAlgebra F2 Godd)) (AddMonoidAlgebra F2 Godd)
      le_rfl two_eq_zero_addMonoidAlgebra hvn
  let eDom : AddMonoidAlgebra F2 G ≃+* AddMonoidAlgebra F2 (G2 × Godd) :=
    (AddMonoidAlgebra.domCongr F2 F2 eqG).toRingEquiv
  let eFull : AddMonoidAlgebra F2 G ≃+* AddMonoidAlgebra (AddMonoidAlgebra F2 Godd) G2 :=
    eDom.trans addMonoidAlgebraProdGroupEquiv
  exact hEquiv eFull.symm hP_prod

/-- **Sufficiency (`⇐`) of the 2-torsion PIR criterion**: for every finite abelian group `G`
whose 2-torsion subgroup has size at most `2` (equivalently, cyclic Sylow 2-subgroup), the group
algebra `AddMonoidAlgebra F2 G` is a principal ideal ring. -/
theorem isPrincipalIdealRing_addMonoidAlgebra_of_twoTorsion_le_two {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (h2 : Fintype.card {g : G // g + g = 0} ≤ 2) :
    IsPrincipalIdealRing (AddMonoidAlgebra F2 G) :=
  prop_addMonoidAlgebra_of_twoTorsion_le_two
    (fun R _ => IsPrincipalIdealRing R)
    (fun e _ => IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective)
    (fun _ _ => isPrincipalIdealRing_prod)
    (fun {R} _ _ => ⟨fun I => ⟨⟨0, by ext x; rw [Subsingleton.elim x 0]; simp⟩⟩⟩)
    (fun {K} _ _ {C} _ _ _ _ _ => isPrincipalIdealRing_addMonoidAlgebra_of_field_of_isAddCyclic)
    h2

/-- Every finite cyclic additive group `G` has `Fintype.card {g : G // g + g = 0} ≤ 2`. -/
theorem twoTorsion_le_two_of_isAddCyclic {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [IsAddCyclic G] : Fintype.card {g : G // g + g = 0} ≤ 2 := by
  classical
  obtain ⟨g₀, hg₀⟩ := IsAddCyclic.exists_zsmul_surjective (G := G)
  let N : ℕ := Fintype.card G
  have hNpos : 0 < N := Fintype.card_pos
  have hord : addOrderOf g₀ = N := by
    apply le_antisymm
    · exact Nat.le_of_dvd hNpos addOrderOf_dvd_card
    · have hsurj : Function.Surjective (fun k : ZMod (addOrderOf g₀) => k.val • g₀) := by
        intro g
        obtain ⟨k, rfl⟩ := hg₀ g
        let d : ℕ := addOrderOf g₀
        have hd : 0 < d := addOrderOf_pos_iff.2 (isOfFinAddOrder_of_finite g₀)
        have : NeZero d := ⟨hd.ne'⟩
        let r : ℤ := k % (d : ℤ)
        have hr0 : 0 ≤ r := Int.emod_nonneg k (by exact_mod_cast hd.ne')
        have hrlt : r.toNat < d := by
          have := Int.emod_lt_of_pos k (Nat.cast_pos.2 hd)
          omega
        refine ⟨(r.toNat : ZMod d), ?_⟩
        change (r.toNat : ZMod d).val • g₀ = k • g₀
        rw [ZMod.val_natCast_of_lt hrlt, ← natCast_zsmul, Int.toNat_of_nonneg hr0]
        have hmod : k = (d : ℤ) * (k / (d : ℤ)) + r := (Int.mul_ediv_add_emod k (d : ℤ)).symm
        calc
          r • g₀ = ((d : ℤ) * (k / (d : ℤ))) • g₀ + r • g₀ := by
            rw [mul_comm, mul_zsmul, natCast_zsmul, addOrderOf_nsmul_eq_zero, zsmul_zero, zero_add]
          _ = ((d : ℤ) * (k / (d : ℤ)) + r) • g₀ := (add_zsmul _ _ _).symm
          _ = k • g₀ := by rw [← hmod]
      have hd : 0 < addOrderOf g₀ := addOrderOf_pos_iff.2 (isOfFinAddOrder_of_finite g₀)
      have : NeZero (addOrderOf g₀) := ⟨hd.ne'⟩
      simpa [N, ZMod.card] using Fintype.card_le_of_surjective _ hsurj
  have hmem : ∀ x : {g : G // g + g = 0},
      x.val = 0 ∨ x.val = (N / 2) • g₀ := fun ⟨g, hg⟩ => by
    obtain ⟨k, rfl⟩ := hg₀ g
    dsimp only at hg ⊢
    have h2k : (2 * k) • g₀ = 0 := by rw [mul_zsmul, two_zsmul]; exact hg
    have hdvd : (N : ℤ) ∣ 2 * k := by
      rw [← hord]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 h2k
    let r : ℤ := k % (N : ℤ)
    have hrem_div : (N : ℤ) ∣ 2 * r := by
      have h1 : (N : ℤ) ∣ 2 * k - 2 * ((N : ℤ) * (k / (N : ℤ))) :=
        dvd_sub hdvd ⟨2 * (k / (N : ℤ)), by ring⟩
      have h2' : 2 * k - 2 * ((N : ℤ) * (k / (N : ℤ))) = 2 * r := by
        have := Int.mul_ediv_add_emod k (N : ℤ)
        linarith
      rwa [h2'] at h1
    have hr0 : 0 ≤ r := Int.emod_nonneg k (by exact_mod_cast hNpos.ne')
    have hrlt : r < (N : ℤ) := Int.emod_lt_of_pos k (Nat.cast_pos.2 hNpos)
    have hk_eq : k • g₀ = r • g₀ := by
      have hmod : k = (N : ℤ) * (k / (N : ℤ)) + r := (Int.mul_ediv_add_emod k (N : ℤ)).symm
      conv_lhs => rw [hmod]
      rw [add_zsmul, mul_comm, mul_zsmul, natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero,
        zsmul_zero, zero_add]
    obtain ⟨t, ht⟩ := hrem_div
    have ht0 : 0 ≤ t := by nlinarith
    have ht2 : t < 2 := by nlinarith
    have ht_cases : t = 0 ∨ t = 1 := by omega
    rcases ht_cases with rfl | rfl
    · left
      have hrzero : r = 0 := by omega
      rw [hk_eq, hrzero, zero_zsmul]
    · right
      have hr_eq : r = (N / 2 : ℕ) := by omega
      rw [hk_eq, hr_eq, natCast_zsmul]
  have hsub : (Finset.univ : Finset {g : G // g + g = 0}).image Subtype.val ⊆
      ({0, (N / 2) • g₀} : Finset G) := by
    intro g hg
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hg
    rcases hmem x with h0 | h1
    · simp [h0]
    · simp [h1]
  calc
    Fintype.card {g : G // g + g = 0}
        = ((Finset.univ : Finset {g : G // g + g = 0}).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ ({0, (N / 2) • g₀} : Finset G).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- `AddMonoidAlgebra F2 G` is a principal ideal ring for every finite cyclic group `G`. -/
theorem isPrincipalIdealRing_addMonoidAlgebra_of_isAddCyclic {G : Type*} [AddCommGroup G]
    [Finite G] [IsAddCyclic G] : IsPrincipalIdealRing (AddMonoidAlgebra F2 G) := by
  classical
  have := Fintype.ofFinite G
  exact isPrincipalIdealRing_addMonoidAlgebra_of_twoTorsion_le_two twoTorsion_le_two_of_isAddCyclic

/-- `AddMonoidAlgebra F2 (ZMod n)` is a principal ideal ring for every `n ≥ 1` (even or odd). -/
theorem isPrincipalIdealRing_addMonoidAlgebra_zmod (n : ℕ) [NeZero n] :
    IsPrincipalIdealRing (AddMonoidAlgebra F2 (ZMod n)) :=
  isPrincipalIdealRing_addMonoidAlgebra_of_isAddCyclic

/-! ### Part 4: Unconditional corollaries for cyclic-Sylow-2 and cyclic abelian tricycle codes -/

section UnconditionalCorollaries

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Menon et al. Theorem `thm::dzdx` (`d_Z ≤ d_X`) for every finite abelian group with cyclic
Sylow 2-subgroup** (`Fintype.card {g : G // g + g = 0} ≤ 2`, including all cyclic groups `ZMod n`
and all odd-order abelian groups) — arXiv:2508.10714v2. -/
theorem zDistance_le_xDistance_of_twoTorsion_le_two (h2 : Fintype.card {g : G // g + g = 0} ≤ 2)
    (a b c : G → F2) : (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  have := isPrincipalIdealRing_addMonoidAlgebra_of_twoTorsion_le_two h2
  exact zDistance_le_xDistance_of_isPrincipalTriple
    (isPrincipalTriple_of_isPrincipalIdealRing _ _ _)

/-- **Menon et al. Theorem `thm::dzdx` (`d_Z ≤ d_X`) for every finite cyclic group `G`**
(even or odd order). -/
theorem zDistance_le_xDistance_of_isAddCyclic [IsAddCyclic G] (a b c : G → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_of_twoTorsion_le_two twoTorsion_le_two_of_isAddCyclic a b c

/-- **Menon et al. Theorem `thm::dzdx` (`d_Z ≤ d_X`) for `ZMod n`**, for every `n ≥ 1`
(even or odd). -/
theorem zDistance_le_xDistance_zmod (n : ℕ) [NeZero n] (a b c : ZMod n → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_of_isAddCyclic a b c

/-- Overall distance `d = d_Z` for every finite abelian group with `|G[2]| ≤ 2`. -/
theorem distance_toStabCode_eq_zDistance_of_twoTorsion_le_two
    (h2 : Fintype.card {g : G // g + g = 0} ≤ 2) (a b c : G → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  have := isPrincipalIdealRing_addMonoidAlgebra_of_twoTorsion_le_two h2
  exact distance_toStabCode_eq_zDistance_of_isPrincipalTriple
    (isPrincipalTriple_of_isPrincipalIdealRing _ _ _)

/-- Exact logical dimension `k = 3 · dim(ker A ∩ ker B ∩ ker C)` for every finite abelian group
with `|G[2]| ≤ 2` (including all cyclic groups `ZMod n`, even or odd). -/
theorem numLogical_groupCode_of_twoTorsion_le_two (h2 : Fintype.card {g : G // g + g = 0} ≤ 2)
    (a b c : G → F2) :
    (groupCode a b c).toStabCode.numLogical = 3 * Module.finrank F2 (commonKer a b c) := by
  have := isPrincipalIdealRing_addMonoidAlgebra_of_twoTorsion_le_two h2
  exact numLogical_groupCode_of_isPrincipalTriple
    (isPrincipalTriple_of_isPrincipalIdealRing _ _ _)

/-- Exact metacheck homology dimension `dim(ker H_meta) = dim(im H_Z) + k` for every finite
abelian group with `|G[2]| ≤ 2`. -/
theorem finrank_ker_hMeta_of_twoTorsion_le_two (h2 : Fintype.card {g : G // g + g = 0} ≤ 2)
    (a b c : G → F2) :
    Module.finrank F2
        (LinearMap.ker (hMeta (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin) =
      Module.finrank F2
          (LinearMap.range (hZ (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin) +
        (groupCode a b c).toStabCode.numLogical := by
  have := isPrincipalIdealRing_addMonoidAlgebra_of_twoTorsion_le_two h2
  exact finrank_ker_hMeta_of_isPrincipalTriple
    (isPrincipalTriple_of_isPrincipalIdealRing _ _ _)

end UnconditionalCorollaries

end RingStructure

/-! ### Part 5: Universal `ℤ₂ × ℤ₂` obstruction lift and exact sharp iff dichotomies -/

namespace Counterexample

/-- Pushforward of a `V4`-vector along an injective homomorphism `ι : V4 →+ G`. -/
def liftV4 {G : Type*} [AddCommGroup G] [DecidableEq G] (ι : V4 →+ G) (v : V4 → F2) : G → F2 :=
  fun g => ∑ p : V4, if ι p = g then v p else 0

private theorem liftV4_apply_hom {G : Type*} [AddCommGroup G] [DecidableEq G] {ι : V4 →+ G}
    (hι : Function.Injective ι) (v : V4 → F2) (p : V4) : liftV4 ι v (ι p) = v p := by
  unfold liftV4
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    have : ι q ≠ ι p := fun h => hqp (hι h)
    simp [this]
  · simp

private theorem liftV4_apply_not_mem {G : Type*} [AddCommGroup G] [DecidableEq G] {ι : V4 →+ G}
    (v : V4 → F2) {g : G} (hg : g ∉ Set.range ι) : liftV4 ι v g = 0 := by
  unfold liftV4
  refine Finset.sum_eq_zero fun p _ => ?_
  have : ι p ≠ g := fun h => hg ⟨p, h⟩
  simp [this]

private theorem liftV4_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (ι : V4 →+ G) :
    liftV4 ι 0 = 0 := by
  funext g; simp [liftV4]

private theorem liftV4_add {G : Type*} [AddCommGroup G] [DecidableEq G] (ι : V4 →+ G)
    (u v : V4 → F2) : liftV4 ι (u + v) = liftV4 ι u + liftV4 ι v := by
  funext g
  simp only [liftV4, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

private theorem liftV4_rev {G : Type*} [AddCommGroup G] [DecidableEq G] {ι : V4 →+ G}
    (v : V4 → F2) : rev (liftV4 ι v) = liftV4 ι (rev v) := by
  funext g
  simp only [rev_apply, liftV4]
  rw [← Equiv.sum_comp (Equiv.neg V4)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hneg : (ι (-p) = -g) ↔ (ι p = g) := by
    rw [map_neg, neg_inj]
  simp only [Equiv.neg_apply, hneg]

private theorem circMatrix_liftV4_mulVec_comp {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {ι : V4 →+ G} (hι : Function.Injective ι) (a : V4 → F2) (u : G → F2)
    (p : V4) : (circMatrix (liftV4 ι a) *ᵥ u) (ι p) = (circMatrix a *ᵥ (u ∘ ι)) p := by
  simp only [Matrix.mulVec, dotProduct, circMatrix_apply, Function.comp_apply]
  have hsum_range :
      ∑ h : G, liftV4 ι a (ι p - h) * u h =
        ∑ q : V4, liftV4 ι a (ι p - ι q) * u (ι q) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι))]
    · rw [Finset.sum_image (fun x _ y _ h => hι h)]
    · intro h _ hnot
      have hnot' : ι p - h ∉ Set.range ι := by
        rintro ⟨r, hr⟩
        apply hnot
        rw [Finset.mem_image]
        refine ⟨p - r, Finset.mem_univ _, ?_⟩
        rw [map_sub, hr]; abel
      rw [liftV4_apply_not_mem a hnot', zero_mul]
  rw [hsum_range]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← map_sub, liftV4_apply_hom hι]

private theorem circMatrix_liftV4_mulVec_liftV4 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {ι : V4 →+ G} (hι : Function.Injective ι) (a v : V4 → F2) :
    circMatrix (liftV4 ι a) *ᵥ liftV4 ι v = liftV4 ι (circMatrix a *ᵥ v) := by
  funext g
  by_cases hg : g ∈ Set.range ι
  · obtain ⟨p, rfl⟩ := hg
    rw [circMatrix_liftV4_mulVec_comp hι, liftV4_apply_hom hι]
    have hcomp : liftV4 ι v ∘ ι = v := funext (liftV4_apply_hom hι v)
    rw [hcomp]
  · rw [liftV4_apply_not_mem _ hg]
    simp only [Matrix.mulVec, dotProduct, circMatrix_apply]
    refine Finset.sum_eq_zero fun h _ => ?_
    by_cases hh : h ∈ Set.range ι
    · obtain ⟨q, rfl⟩ := hh
      have hnot : g - ι q ∉ Set.range ι := by
        rintro ⟨r, hr⟩
        apply hg
        exact ⟨r + q, by rw [map_add, hr]; abel⟩
      rw [liftV4_apply_not_mem a hnot, zero_mul]
    · rw [liftV4_apply_not_mem v hh, mul_zero]

private theorem circMatrix_liftV4_transpose_mulVec_liftV4 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {ι : V4 →+ G} (hι : Function.Injective ι) (a v : V4 → F2) :
    (circMatrix (liftV4 ι a))ᵀ *ᵥ liftV4 ι v = liftV4 ι ((circMatrix a)ᵀ *ᵥ v) := by
  calc
    (circMatrix (liftV4 ι a))ᵀ *ᵥ liftV4 ι v
        = (circMatrix (liftV4 ι a))ᵀ *ᵥ rev (rev (liftV4 ι v)) := by rw [rev_rev]
    _ = rev (circMatrix (liftV4 ι a) *ᵥ rev (liftV4 ι v)) := circMatrix_transpose_mulVec_rev _ _
    _ = rev (circMatrix (liftV4 ι a) *ᵥ liftV4 ι (rev v)) := by rw [liftV4_rev]
    _ = rev (liftV4 ι (circMatrix a *ᵥ rev v)) := by rw [circMatrix_liftV4_mulVec_liftV4 hι]
    _ = liftV4 ι (rev (circMatrix a *ᵥ rev v)) := liftV4_rev _
    _ = liftV4 ι ((circMatrix a)ᵀ *ᵥ v) := by rw [← circMatrix_transpose_mulVec_rev, rev_rev]

/-- **Universal lift of the `ℤ₂ × ℤ₂` obstruction**: for *every* finite abelian group `G` with
`2 < Fintype.card {g : G // g + g = 0}`, there exist `a, b, c : G → F2` and a nontrivial
`X`-logical `x ∈ C_Z.dual \ C_X` whose three induced `Z`-candidates `zOfX x 0, zOfX x 1, zOfX x 2`
all lie in `C_Z`. -/
theorem exists_all_zOfX_trivial_of_two_lt_twoTorsion {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (h2 : 2 < Fintype.card {g : G // g + g = 0}) :
    ∃ (a b c : G → F2) (x : Fin 3 × G → F2),
      x ∈ (groupCode a b c).C_Z.dual ∧
      x ∉ (groupCode a b c).C_X ∧
      ∀ j : Fin 3, zOfX x j ∈ (groupCode a b c).C_Z := by
  -- Extract two distinct nonzero 2-torsion elements `g₁, g₂ : G`.
  let t0 : {g : G // g + g = 0} := ⟨0, add_zero 0⟩
  have hcard_erase : 1 < (Finset.univ.erase t0).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_univ]; omega
  obtain ⟨t1, ht1, t2, ht2, ht12⟩ := Finset.one_lt_card.1 hcard_erase
  let g₁ : G := t1.val
  let g₂ : G := t2.val
  have hg1 : g₁ + g₁ = 0 := t1.property
  have hg2 : g₂ + g₂ = 0 := t2.property
  have hg1_ne : g₁ ≠ 0 := fun h => (Finset.mem_erase.1 ht1).1 (Subtype.ext h)
  have hg2_ne : g₂ ≠ 0 := fun h => (Finset.mem_erase.1 ht2).1 (Subtype.ext h)
  have hg12 : g₁ ≠ g₂ := fun h => ht12 (Subtype.ext h)
  have hg12_sum : g₁ + g₂ ≠ 0 := fun h => hg12 (by
    calc
      g₁ = g₁ + (g₂ + g₂) := by rw [hg2, add_zero]
      _ = (g₁ + g₂) + g₂ := by abel
      _ = g₂ := by rw [h, zero_add])
  have hz2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x
    · left; rfl
    · right; rfl
  let ι : V4 →+ G :=
    { toFun := fun p => p.1.val • g₁ + p.2.val • g₂
      map_zero' := by simp
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
        have hsmul : ∀ (x y : ZMod 2) (g : G), g + g = 0 →
            (x + y).val • g = x.val • g + y.val • g := fun x y g hg => by
          rcases hz2_cases x with rfl | rfl <;> rcases hz2_cases y with rfl | rfl
          · simp
          · simp
          · simp
          · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
            rw [h11, ZMod.val_zero, ZMod.val_one, zero_nsmul, one_nsmul, hg]
        change (a₁ + a₂).val • g₁ + (b₁ + b₂).val • g₂ =
          (a₁.val • g₁ + b₁.val • g₂) + (a₂.val • g₁ + b₂.val • g₂)
        rw [hsmul a₁ a₂ g₁ hg1, hsmul b₁ b₂ g₂ hg2]; abel }
  have hι : Function.Injective ι := by
    intro p q hpq
    have hdiff : ι (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    have hker : ∀ r : V4, ι r = 0 → r = 0 := fun ⟨a, b⟩ hr => by
      rcases hz2_cases a with rfl | rfl <;> rcases hz2_cases b with rfl | rfl
      · rfl
      · exfalso; apply hg2_ne; simpa [ι, ZMod.val_one] using hr
      · exfalso; apply hg1_ne; simpa [ι, ZMod.val_one] using hr
      · exfalso; apply hg12_sum; simpa [ι, ZMod.val_one] using hr
    exact sub_eq_zero.1 (hker (p - q) hdiff)
  let aG := liftV4 ι aV4
  let bG := liftV4 ι bV4
  let cG := liftV4 ι cV4
  let xG : Fin 3 × G → F2 := ofBlks aG bG 0
  obtain ⟨hxV4, hxV4_not, hzV4⟩ := nonsemisimple_xLogical_all_zOfX_trivial
  refine ⟨aG, bG, cG, xG, ?_, ?_, ?_⟩
  · rw [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck, hZ_mulVec_eq_zero_iff] at hxV4 ⊢
    obtain ⟨h0, h1, h2'⟩ := hxV4
    refine ⟨?_, ?_, ?_⟩
    · simp only [xG, blk_ofBlks_zero, blk_ofBlks_two, Matrix.mulVec_zero, add_zero, aG, cG]
      rw [circMatrix_liftV4_mulVec_liftV4 hι]
      simpa [xV4, liftV4_zero] using congrArg (liftV4 ι) h0
    · simp only [xG, blk_ofBlks_one, blk_ofBlks_two, Matrix.mulVec_zero, add_zero, bG, cG]
      rw [circMatrix_liftV4_mulVec_liftV4 hι]
      simpa [xV4, liftV4_zero] using congrArg (liftV4 ι) h1
    · simp only [xG, blk_ofBlks_zero, blk_ofBlks_one, aG, bG]
      rw [circMatrix_liftV4_mulVec_liftV4 hι, circMatrix_liftV4_mulVec_liftV4 hι, ← liftV4_add]
      simpa [xV4, liftV4_zero] using congrArg (liftV4 ι) h2'
  · intro hxG
    rw [groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff] at hxG
    obtain ⟨u, h0, h1, h2'⟩ := hxG
    apply hxV4_not
    rw [groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff]
    refine ⟨u ∘ ι, funext fun p => ?_, funext fun p => ?_, funext fun p => ?_⟩
    · have := congrFun h0 (ι p)
      simpa [xV4, xG, aG, liftV4_apply_hom hι, circMatrix_liftV4_mulVec_comp hι] using this
    · have := congrFun h1 (ι p)
      simpa [xV4, xG, bG, liftV4_apply_hom hι, circMatrix_liftV4_mulVec_comp hι] using this
    · have := congrFun h2' (ι p)
      simpa [xV4, xG, cG, circMatrix_liftV4_mulVec_comp hι] using this
  · intro j
    have hj := hzV4 j
    rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff] at hj ⊢
    obtain ⟨u, v, w, h0, h1, h2'⟩ := hj
    refine ⟨liftV4 ι u, liftV4 ι v, liftV4 ι w, ?_, ?_, ?_⟩
    · rw [circMatrix_liftV4_transpose_mulVec_liftV4 hι,
        circMatrix_liftV4_transpose_mulVec_liftV4 hι, ← liftV4_add, ← h0]
      fin_cases j <;> simp [zOfX, xG, xV4, aG, bG, liftV4_zero, liftV4_rev]
    · rw [circMatrix_liftV4_transpose_mulVec_liftV4 hι,
        circMatrix_liftV4_transpose_mulVec_liftV4 hι, ← liftV4_add, ← h1]
      fin_cases j <;> simp [zOfX, xG, xV4, aG, bG, liftV4_zero, liftV4_rev]
    · rw [circMatrix_liftV4_transpose_mulVec_liftV4 hι,
        circMatrix_liftV4_transpose_mulVec_liftV4 hι, ← liftV4_add, ← h2']
      fin_cases j <;> simp [zOfX, xG, xV4, aG, bG, liftV4_zero, liftV4_rev]

end Counterexample

/-- **Exact sharp PIR characterization of `𝔽₂[G]` across all finite abelian groups**:
`AddMonoidAlgebra F2 G` is a principal ideal ring if and only if the 2-torsion subgroup of `G`
has size at most `2` (equivalently, `G` has cyclic Sylow 2-subgroup). -/
theorem isPrincipalIdealRing_addMonoidAlgebra_iff_twoTorsion_le_two {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] :
    IsPrincipalIdealRing (AddMonoidAlgebra F2 G) ↔ Fintype.card {g : G // g + g = 0} ≤ 2 := by
  constructor
  · intro hPIR
    by_contra hnot
    have hgt : 2 < Fintype.card {g : G // g + g = 0} := by omega
    obtain ⟨a, b, c, x, hx, hnotX, hallZ⟩ :=
      Counterexample.exists_all_zOfX_trivial_of_two_lt_twoTorsion hgt
    obtain ⟨j, -, hjnot, -⟩ := exists_zLogical_of_xLogical_of_isPrincipalTriple
      (isPrincipalTriple_of_isPrincipalIdealRing (toAlg a) (toAlg b) (toAlg c)) hx hnotX
    exact hjnot (hallZ j)
  · exact isPrincipalIdealRing_addMonoidAlgebra_of_twoTorsion_le_two

/-- **Exact sharp dichotomy for the direct `zOfX` reduction across all finite abelian groups**:
every nontrivial `X`-logical of every tricycle code `groupCode a b c` over `G` induces a
nontrivial `Z`-logical among `{zOfX x 0, zOfX x 1, zOfX x 2}` if and only if
`Fintype.card {g : G // g + g = 0} ≤ 2`. -/
theorem exists_zOfX_nontrivial_iff_twoTorsion_le_two {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    (∀ (a b c : G → F2) (x : Fin 3 × G → F2),
      x ∈ (groupCode a b c).C_Z.dual → x ∉ (groupCode a b c).C_X →
      ∃ j : Fin 3, zOfX x j ∉ (groupCode a b c).C_Z) ↔
      Fintype.card {g : G // g + g = 0} ≤ 2 := by
  constructor
  · intro hall
    by_contra hnot
    have hgt : 2 < Fintype.card {g : G // g + g = 0} := by omega
    obtain ⟨a, b, c, x, hx, hnotX, hallZ⟩ :=
      Counterexample.exists_all_zOfX_trivial_of_two_lt_twoTorsion hgt
    obtain ⟨j, hj⟩ := hall a b c x hx hnotX
    exact hj (hallZ j)
  · intro h2 a b c x hx hnotX
    have := isPrincipalIdealRing_addMonoidAlgebra_of_twoTorsion_le_two h2
    obtain ⟨j, -, hjnot, -⟩ := exists_zLogical_of_xLogical_of_isPrincipalTriple
      (isPrincipalTriple_of_isPrincipalIdealRing (toAlg a) (toAlg b) (toAlg c)) hx hnotX
    exact ⟨j, hjnot⟩

/-! ### Part 6: Concrete refutations outside the principal-ideal abelian regime -/

namespace Counterexample

/-! #### 6.1 General commuting binary matrices: `d_X = 1 < 2 = d_Z` -/

/-- First `4 × 4` nilpotent binary matrix in the `d_Z > d_X` commuting-matrix refutation. -/
def matA4 : Matrix (Fin 4) (Fin 4) F2 :=
  ![![0, 0, 1, 1], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]

/-- Second `4 × 4` nilpotent binary matrix in the `d_Z > d_X` commuting-matrix refutation. -/
def matB4 : Matrix (Fin 4) (Fin 4) F2 :=
  ![![0, 0, 1, 1], ![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

/-- Third `4 × 4` nilpotent binary matrix in the `d_Z > d_X` commuting-matrix refutation. -/
def matC4 : Matrix (Fin 4) (Fin 4) F2 :=
  ![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]

theorem matA4_mul_matB4_comm : matA4 * matB4 = matB4 * matA4 := by decide
theorem matA4_mul_matC4_comm : matA4 * matC4 = matC4 * matA4 := by decide
theorem matB4_mul_matC4_comm : matB4 * matC4 = matC4 * matB4 := by decide

/-- The 12-qubit commuting-matrix tricycle code of `matA4, matB4, matC4`. -/
def commutingCode4 : CSSCode (Fin 3 × Fin 4) :=
  code matA4 matB4 matC4 matA4_mul_matB4_comm matA4_mul_matC4_comm matB4_mul_matC4_comm

/-- Weight-1 nontrivial `X`-logical `e_{(0, 0)}` of `commutingCode4`. -/
def xLog4 : Fin 3 × Fin 4 → F2 := fun q => if q = (0, 0) then 1 else 0

/-- Weight-2 nontrivial `Z`-logical `e_{(0, 0)} + e_{(1, 0)}` of `commutingCode4`. -/
def zLog4 : Fin 3 × Fin 4 → F2 := fun q => if q = (0, 0) ∨ q = (1, 0) then 1 else 0

/-- `commutingCode4` has `xDistance = 1`. -/
theorem commutingCode4_xDistance : commutingCode4.xDistance = 1 := by
  have hge : commutingCode4.XDistGE 1 := fun x _ hlt => by
    have hx0 : x = 0 := hammingNorm_eq_zero.1 (by omega)
    rw [hx0]; exact commutingCode4.C_X.zero_mem
  have hxZ : xLog4 ∈ commutingCode4.C_Z.dual := by
    rw [commutingCode4, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck]
    decide
  have hxNot : xLog4 ∉ commutingCode4.C_X := by
    rw [commutingCode4, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff]
    rintro ⟨u, h0, h1, -⟩
    have ha0 := congrFun h0 0
    have hb0 := congrFun h1 0
    have hA : (matA4 *ᵥ u) 0 = u 2 + u 3 := by
      simp [matA4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hB : (matB4 *ᵥ u) 0 = u 2 + u 3 := by
      simp [matB4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hx0 : blk xLog4 0 0 = 1 := by decide
    have hx1 : blk xLog4 1 0 = 0 := by decide
    rw [hx0, hA] at ha0
    rw [hx1, hB] at hb0
    exact one_ne_zero (ha0.trans hb0.symm)
  have hw : hammingNorm xLog4 = 1 := by decide
  exact hge.xDistance_eq hxZ hxNot hw

/-- `commutingCode4` has `zDistance = 2`. -/
theorem commutingCode4_zDistance : commutingCode4.zDistance = 2 := by
  have hge : commutingCode4.ZDistGE 2 := fun z hz hlt => by
    by_cases hw0 : hammingNorm z = 0
    · rw [hammingNorm_eq_zero.1 hw0]; exact commutingCode4.C_Z.zero_mem
    · have hw1 : hammingNorm z = 1 := by omega
      have hcard1 : (Finset.univ.filter (fun q : Fin 3 × Fin 4 => z q ≠ 0)).card = 1 := hw1
      obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.1 hcard1
      have hz_eq : z = fun q => if q = q₀ then 1 else 0 := by
        funext q
        by_cases hqq : q = q₀
        · subst hqq
          have hm : q ∈ Finset.univ.filter (fun p => z p ≠ 0) := by rw [hq₀]; simp
          have hne : z q ≠ 0 := (Finset.mem_filter.1 hm).2
          have h1 : z q = 1 := by
            generalize hb : z q = b at hne ⊢
            fin_cases b
            · exact absurd rfl hne
            · rfl
          simp [h1]
        · have hnm : q ∉ Finset.univ.filter (fun p => z p ≠ 0) := by
            rw [hq₀]; simp [hqq]
          have h0 : z q = 0 := by
            by_contra hne; exact hnm (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
          simp [hqq, h0]
      rw [hz_eq] at hz ⊢
      rw [commutingCode4, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck] at hz
      rw [commutingCode4, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff]
      rcases q₀ with ⟨j, i⟩
      fin_cases j <;> fin_cases i
      · exact absurd hz (by decide)
      · exact absurd hz (by decide)
      · exact ⟨![1, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], by decide, by decide, by decide⟩
      · exact ⟨![0, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 0, 0], by decide, by decide, by decide⟩
      · exact absurd hz (by decide)
      · exact absurd hz (by decide)
      · exact ⟨![0, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0], by decide, by decide, by decide⟩
      · exact ⟨![1, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], by decide, by decide, by decide⟩
      · exact absurd hz (by decide)
      · exact absurd hz (by decide)
      · exact ⟨![1, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], by decide, by decide, by decide⟩
      · exact ⟨![0, 0, 0, 0], ![1, 1, 0, 0], ![0, 0, 0, 0], by decide, by decide, by decide⟩
  have hzX : zLog4 ∈ commutingCode4.C_X.dual := by
    rw [commutingCode4, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck]
    decide
  have hzNot : zLog4 ∉ commutingCode4.C_Z := by
    rw [commutingCode4, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff]
    rintro ⟨u, v, w, h0, -, -⟩
    have hc0 := congrFun h0 0
    have hz0 : blk zLog4 0 0 = 1 := by decide
    have hC0 : ∀ i : Fin 4, matC4 i 0 = 0 := by decide
    have hB0 : ∀ i : Fin 4, matB4 i 0 = 0 := by decide
    have hCB : (matC4ᵀ *ᵥ u + matB4ᵀ *ᵥ w) 0 = 0 := by
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hC0, hB0]
    rw [hz0, hCB] at hc0
    exact one_ne_zero hc0
  have hw : hammingNorm zLog4 = 2 := by decide
  exact hge.zDistance_eq hzX hzNot hw

/-- **Refutation of `d_Z ≤ d_X` for general commuting-matrix tricycle codes**:
`commutingCode4 = Tricycle.code matA4 matB4 matC4 ...` has pairwise-commuting binary matrices
(all pairwise products vanish), yet `d_X = 1 < 2 = d_Z`, so `¬ d_Z ≤ d_X`. -/
theorem commuting_not_zDistance_le_xDistance :
    commutingCode4.xDistance < commutingCode4.zDistance ∧
    ¬ commutingCode4.zDistance ≤ commutingCode4.xDistance := by
  rw [commutingCode4_xDistance, commutingCode4_zDistance]
  exact ⟨by decide, by decide⟩

/-! #### 6.2 Non-principal `ℤ₂³` refutation of `k = 3 · dim(ker A ∩ ker B ∩ ker C)` -/

/-- The elementary abelian 2-group `ℤ₂³` (order `8`, non-cyclic Sylow 2-subgroup). -/
abbrev V8 := ZMod 2 × ZMod 2 × ZMod 2

/-- `a = (1 + g₁)(1 + g₂)` in `𝔽₂[ℤ₂³]`: indicator of the `z = 0` plane. -/
def aV8 : V8 → F2 := fun p => if p.2.2 = 0 then 1 else 0

/-- `b = (1 + g₂)(1 + g₃)` in `𝔽₂[ℤ₂³]`: indicator of the `x = 0` plane. -/
def bV8 : V8 → F2 := fun p => if p.1 = 0 then 1 else 0

/-- `c = (1 + g₁)(1 + g₃)` in `𝔽₂[ℤ₂³]`: indicator of the `y = 0` plane. -/
def cV8 : V8 → F2 := fun p => if p.2.1 = 0 then 1 else 0

private def sliceA (v : V8 → F2) (z : ZMod 2) : F2 :=
  ∑ x : ZMod 2, ∑ y : ZMod 2, v (x, y, z)

private def sliceB (v : V8 → F2) (x : ZMod 2) : F2 :=
  ∑ y : ZMod 2, ∑ z : ZMod 2, v (x, y, z)

private def sliceC (v : V8 → F2) (y : ZMod 2) : F2 :=
  ∑ x : ZMod 2, ∑ z : ZMod 2, v (x, y, z)

private theorem sum_zmod2 (f : ZMod 2 → F2) : (∑ t : ZMod 2, f t) = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private theorem circMatrix_aV8_mulVec (v : V8 → F2) (x y z : ZMod 2) :
    (circMatrix aV8 *ᵥ v) (x, y, z) = sliceA v z := by
  simp only [Matrix.mulVec, dotProduct, circMatrix_apply, aV8, sliceA, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [sum_zmod2]
  fin_cases z
  · change (if (0 : ZMod 2) - 0 = 0 then (1 : F2) else 0) * v (x', y', 0) +
      (if (0 : ZMod 2) - 1 = 0 then (1 : F2) else 0) * v (x', y', 1) = v (x', y', 0)
    simp
  · change (if (1 : ZMod 2) - 0 = 0 then (1 : F2) else 0) * v (x', y', 0) +
      (if (1 : ZMod 2) - 1 = 0 then (1 : F2) else 0) * v (x', y', 1) = v (x', y', 1)
    simp

private theorem circMatrix_bV8_mulVec (v : V8 → F2) (x y z : ZMod 2) :
    (circMatrix bV8 *ᵥ v) (x, y, z) = sliceB v x := by
  simp only [Matrix.mulVec, dotProduct, circMatrix_apply, bV8, sliceB, Fintype.sum_prod_type]
  rw [sum_zmod2]
  fin_cases x
  · change (∑ y', ∑ z', (if (0 : ZMod 2) - 0 = 0 then (1 : F2) else 0) * v (0, y', z')) +
      (∑ y', ∑ z', (if (0 : ZMod 2) - 1 = 0 then (1 : F2) else 0) * v (1, y', z')) =
      ∑ y', ∑ z', v (0, y', z')
    simp
  · change (∑ y', ∑ z', (if (1 : ZMod 2) - 0 = 0 then (1 : F2) else 0) * v (0, y', z')) +
      (∑ y', ∑ z', (if (1 : ZMod 2) - 1 = 0 then (1 : F2) else 0) * v (1, y', z')) =
      ∑ y', ∑ z', v (1, y', z')
    simp

private theorem circMatrix_cV8_mulVec (v : V8 → F2) (x y z : ZMod 2) :
    (circMatrix cV8 *ᵥ v) (x, y, z) = sliceC v y := by
  simp only [Matrix.mulVec, dotProduct, circMatrix_apply, cV8, sliceC, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [sum_zmod2]
  fin_cases y
  · change (∑ z', (if (0 : ZMod 2) - 0 = 0 then (1 : F2) else 0) * v (x', 0, z')) +
      (∑ z', (if (0 : ZMod 2) - 1 = 0 then (1 : F2) else 0) * v (x', 1, z')) =
      ∑ z', v (x', 0, z')
    simp
  · change (∑ z', (if (1 : ZMod 2) - 0 = 0 then (1 : F2) else 0) * v (x', 0, z')) +
      (∑ z', (if (1 : ZMod 2) - 1 = 0 then (1 : F2) else 0) * v (x', 1, z')) =
      ∑ z', v (x', 1, z')
    simp

private theorem circMatrix_aV8_transpose : (circMatrix aV8)ᵀ = circMatrix aV8 := by decide
private theorem circMatrix_bV8_transpose : (circMatrix bV8)ᵀ = circMatrix bV8 := by decide
private theorem circMatrix_cV8_transpose : (circMatrix cV8)ᵀ = circMatrix cV8 := by decide

private theorem slice_total_ab (v : V8 → F2) :
    sliceA v 0 + sliceA v 1 = sliceB v 0 + sliceB v 1 := by
  simp only [sliceA, sliceB, sum_zmod2]
  ring

private theorem slice_total_ac (v : V8 → F2) :
    sliceA v 0 + sliceA v 1 = sliceC v 0 + sliceC v 1 := by
  simp only [sliceA, sliceC, sum_zmod2]
  ring

private theorem finrank_commonKer_V8 :
    Module.finrank F2 (commonKer aV8 bV8 cV8) = 4 := by
  let L : (V8 → F2) →ₗ[F2] (Fin 4 → F2) :=
    { toFun := fun v => ![sliceA v 0, sliceA v 1, sliceB v 0, sliceC v 0]
      map_add' := fun u v => by
        funext i
        fin_cases i <;> simp [sliceA, sliceB, sliceC, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        funext i
        fin_cases i <;> simp [sliceA, sliceB, sliceC, smul_eq_mul, Finset.mul_sum] }
  have hker : LinearMap.ker L = commonKer aV8 bV8 cV8 := by
    ext v
    simp only [LinearMap.mem_ker, commonKer, Submodule.mem_inf, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      have ha0 : sliceA v 0 = 0 := congrFun hv 0
      have ha1 : sliceA v 1 = 0 := congrFun hv 1
      have hb0 : sliceB v 0 = 0 := congrFun hv 2
      have hc0 : sliceC v 0 = 0 := congrFun hv 3
      have hb1 : sliceB v 1 = 0 := by
        have h := slice_total_ab v; rw [ha0, ha1, hb0, zero_add, zero_add] at h; exact h.symm
      have hc1 : sliceC v 1 = 0 := by
        have h := slice_total_ac v; rw [ha0, ha1, hc0, zero_add, zero_add] at h; exact h.symm
      refine ⟨⟨funext fun ⟨x, y, z⟩ => ?_, funext fun ⟨x, y, z⟩ => ?_⟩, funext fun ⟨x, y, z⟩ => ?_⟩
      · rw [circMatrix_aV8_mulVec]; fin_cases z <;> assumption
      · rw [circMatrix_bV8_mulVec]; fin_cases x <;> assumption
      · rw [circMatrix_cV8_mulVec]; fin_cases y <;> assumption
    · rintro ⟨⟨ha, hb⟩, hc⟩
      funext i
      fin_cases i
      · simpa [L, circMatrix_aV8_mulVec] using congrFun ha (0, 0, 0)
      · simpa [L, circMatrix_aV8_mulVec] using congrFun ha (0, 0, 1)
      · simpa [L, circMatrix_bV8_mulVec] using congrFun hb (0, 0, 0)
      · simpa [L, circMatrix_cV8_mulVec] using congrFun hc (0, 0, 0)
  have hsurj : Function.Surjective L := fun w => by
    let e0 : V8 → F2 := fun p => if p = (1, 1, 0) then 1 else 0
    let e1 : V8 → F2 := fun p => if p = (1, 1, 1) then 1 else 0
    let e2 : V8 → F2 := fun p => if p = (0, 1, 0) ∨ p = (1, 1, 0) then 1 else 0
    let e3 : V8 → F2 := fun p => if p = (1, 0, 0) ∨ p = (1, 1, 0) then 1 else 0
    have h0 : L e0 = ![1, 0, 0, 0] := by decide
    have h1 : L e1 = ![0, 1, 0, 0] := by decide
    have h2 : L e2 = ![0, 0, 1, 0] := by decide
    have h3 : L e3 = ![0, 0, 0, 1] := by decide
    refine ⟨w 0 • e0 + w 1 • e1 + w 2 • e2 + w 3 • e3, ?_⟩
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h0, h1, h2, h3]
    funext i; fin_cases i <;> simp
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hker,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hrn
  have hcard8 : Fintype.card V8 = 8 := by decide
  rw [hcard8, Fintype.card_fin] at hrn
  omega

private theorem finrank_C_X_V8 :
    Module.finrank F2 (groupCode aV8 bV8 cV8).C_X = 4 := by
  let T : (V8 → F2) →ₗ[F2] (Fin 3 × V8 → F2) :=
    { toFun := fun y => ofBlks (circMatrix aV8 *ᵥ y) (circMatrix bV8 *ᵥ y) (circMatrix cV8 *ᵥ y)
      map_add' := fun y₁ y₂ => by
        funext ⟨j, x⟩
        fin_cases j <;> simp [ofBlks, Matrix.mulVec_add]
      map_smul' := fun r y => by
        funext ⟨j, x⟩
        fin_cases j <;> simp [ofBlks, Matrix.mulVec_smul] }
  have hrange : LinearMap.range T = (groupCode aV8 bV8 cV8).C_X := by
    ext x
    rw [LinearMap.mem_range, groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl, rfl, rfl⟩
    · rintro ⟨y, h0, h1, h2⟩
      refine ⟨y, funext fun ⟨j, k⟩ => ?_⟩
      fin_cases j
      · exact (congrFun h0 k).symm
      · exact (congrFun h1 k).symm
      · exact (congrFun h2 k).symm
  have hker : LinearMap.ker T = commonKer aV8 bV8 cV8 := by
    ext y
    simp only [LinearMap.mem_ker, commonKer, Submodule.mem_inf, Matrix.mulVecLin_apply]
    constructor
    · intro hy
      exact ⟨⟨funext fun k => congrFun hy (0, k), funext fun k => congrFun hy (1, k)⟩,
        funext fun k => congrFun hy (2, k)⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩
      funext ⟨j, k⟩
      fin_cases j
      · exact congrFun h0 k
      · exact congrFun h1 k
      · exact congrFun h2 k
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [hrange, hker, finrank_commonKer_V8, Module.finrank_fintype_fun_eq_card] at hrn
  have hcard8 : Fintype.card V8 = 8 := by decide
  rw [hcard8] at hrn
  omega

private theorem finrank_C_Z_V8 :
    Module.finrank F2 (groupCode aV8 bV8 cV8).C_Z = 6 := by
  let bit : ZMod 2 → F2 := fun t => if t = 0 then 0 else 1
  let Ψ : (Fin 6 → F2) →ₗ[F2] (Fin 3 × V8 → F2) :=
    { toFun := fun p ⟨j, x, y, z⟩ =>
        match j with
        | ⟨0, _⟩ => p 0 + bit y * p 1 + bit x * p 2
        | ⟨1, _⟩ => p 3 + bit y * p 4 + bit z * p 2
        | ⟨2, _⟩ => p 5 + bit z * p 1 + bit x * p 4
      map_add' := fun p q => by
        funext ⟨j, x, y, z⟩
        fin_cases j <;> simp only [Pi.add_apply] <;> ring
      map_smul' := fun r p => by
        funext ⟨j, x, y, z⟩
        fin_cases j <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h0 : p 0 = 0 := by simpa [Ψ, bit] using congrFun hp (0, (0, 0, 0))
    have h1 : p 0 + p 1 = 0 := by simpa [Ψ, bit] using congrFun hp (0, (0, 1, 0))
    have h2 : p 0 + p 2 = 0 := by simpa [Ψ, bit] using congrFun hp (0, (1, 0, 0))
    have h3 : p 3 = 0 := by simpa [Ψ, bit] using congrFun hp (1, (0, 0, 0))
    have h4 : p 3 + p 4 = 0 := by simpa [Ψ, bit] using congrFun hp (1, (0, 1, 0))
    have h5 : p 5 = 0 := by simpa [Ψ, bit] using congrFun hp (2, (0, 0, 0))
    rw [h0, zero_add] at h1 h2
    rw [h3, zero_add] at h4
    funext i
    fin_cases i <;> assumption
  have hΨ_range : LinearMap.range Ψ = (groupCode aV8 bV8 cV8).C_Z := by
    apply le_antisymm
    · rw [LinearMap.range_le_iff_comap, eq_top_iff]
      intro p _
      have hp_decomp : p =
          p 0 • ![1, 0, 0, 0, 0, 0] + p 1 • ![0, 1, 0, 0, 0, 0] +
          p 2 • ![0, 0, 1, 0, 0, 0] + p 3 • ![0, 0, 0, 1, 0, 0] +
          p 4 • ![0, 0, 0, 0, 1, 0] + p 5 • ![0, 0, 0, 0, 0, 1] := by
        funext i; fin_cases i <;> simp
      change Ψ p ∈ (groupCode aV8 bV8 cV8).C_Z
      rw [hp_decomp]
      simp only [map_add, map_smul]
      have hbasis : ∀ (q : Fin 6 → F2) (u v w : V8 → F2),
          (∀ x y z, Ψ q (0, (x, y, z)) = (circMatrix cV8 *ᵥ u + circMatrix bV8 *ᵥ w) (x, y, z)) →
          (∀ x y z, Ψ q (1, (x, y, z)) = (circMatrix cV8 *ᵥ v + circMatrix aV8 *ᵥ w) (x, y, z)) →
          (∀ x y z, Ψ q (2, (x, y, z)) = (circMatrix aV8 *ᵥ u + circMatrix bV8 *ᵥ v) (x, y, z)) →
          Ψ q ∈ (groupCode aV8 bV8 cV8).C_Z := fun q u v w hb0 hb1 hb2 => by
        rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff,
          circMatrix_aV8_transpose, circMatrix_bV8_transpose, circMatrix_cV8_transpose]
        exact ⟨u, v, w, funext fun ⟨x, y, z⟩ => hb0 x y z,
          funext fun ⟨x, y, z⟩ => hb1 x y z, funext fun ⟨x, y, z⟩ => hb2 x y z⟩
      have hm0 : Ψ ![1, 0, 0, 0, 0, 0] ∈ (groupCode aV8 bV8 cV8).C_Z :=
        hbasis _ (fun t => if t = (0, 0, 0) ∨ t = (0, 1, 0) then 1 else 0) 0 0
          (by decide) (by decide) (by decide)
      have hm1 : Ψ ![0, 1, 0, 0, 0, 0] ∈ (groupCode aV8 bV8 cV8).C_Z :=
        hbasis _ (fun t => if t = (0, 1, 1) then 1 else 0) 0 0
          (by decide) (by decide) (by decide)
      have hm2 : Ψ ![0, 0, 1, 0, 0, 0] ∈ (groupCode aV8 bV8 cV8).C_Z :=
        hbasis _ 0 0 (fun t => if t = (1, 0, 1) then 1 else 0)
          (by decide) (by decide) (by decide)
      have hm3 : Ψ ![0, 0, 0, 1, 0, 0] ∈ (groupCode aV8 bV8 cV8).C_Z :=
        hbasis _ 0 (fun t => if t = (0, 0, 0) ∨ t = (0, 1, 0) then 1 else 0) 0
          (by decide) (by decide) (by decide)
      have hm4 : Ψ ![0, 0, 0, 0, 1, 0] ∈ (groupCode aV8 bV8 cV8).C_Z :=
        hbasis _ 0 (fun t => if t = (1, 1, 0) then 1 else 0) 0
          (by decide) (by decide) (by decide)
      have hm5 : Ψ ![0, 0, 0, 0, 0, 1] ∈ (groupCode aV8 bV8 cV8).C_Z :=
        hbasis _ (fun t => if t = (0, 0, 0) ∨ t = (0, 0, 1) then 1 else 0) 0 0
          (by decide) (by decide) (by decide)
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hm0)
          (Submodule.smul_mem _ _ hm1)) (Submodule.smul_mem _ _ hm2))
        (Submodule.smul_mem _ _ hm3)) (Submodule.smul_mem _ _ hm4))
        (Submodule.smul_mem _ _ hm5)
    · intro z hz
      rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff,
        circMatrix_aV8_transpose, circMatrix_bV8_transpose, circMatrix_cV8_transpose] at hz
      obtain ⟨u, v, w, h0, h1, h2⟩ := hz
      let p : Fin 6 → F2 := ![
        sliceC u 0 + sliceB w 0,
        sliceC u 0 + sliceC u 1,
        sliceB w 0 + sliceB w 1,
        sliceC v 0 + sliceA w 0,
        sliceC v 0 + sliceC v 1,
        sliceA u 0 + sliceB v 0]
      refine ⟨p, funext fun ⟨j, x, y, z'⟩ => ?_⟩
      have hu := slice_total_ac u
      have hv_ab := slice_total_ab v
      have hv_ac := slice_total_ac v
      have hw := slice_total_ab w
      have hchar : ∀ a b : F2, a + a + b = b := fun a b => by rw [F2.add_self, zero_add]
      have hbit0 : bit 0 = 0 := rfl
      have hbit1 : bit 1 = 1 := by decide
      fin_cases j
      · dsimp only
        have heval := congrFun h0 (x, y, z')
        simp only [blk, Pi.add_apply, circMatrix_cV8_mulVec, circMatrix_bV8_mulVec] at heval
        change p 0 + bit y * p 1 + bit x * p 2 = z (0, (x, y, z'))
        rw [heval]
        fin_cases x <;> fin_cases y
        · change p 0 + bit 0 * p 1 + bit 0 * p 2 = sliceC u 0 + sliceB w 0
          simp [p, hbit0]
        · change p 0 + bit 1 * p 1 + bit 0 * p 2 = sliceC u 1 + sliceB w 0
          simp only [p, hbit0, hbit1, zero_mul, one_mul, add_zero, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          calc
            sliceC u 0 + sliceB w 0 + (sliceC u 0 + sliceC u 1)
                = (sliceC u 0 + sliceC u 0) + (sliceC u 1 + sliceB w 0) := by ring
            _ = sliceC u 1 + sliceB w 0 := by rw [F2.add_self, zero_add]
        · change p 0 + bit 0 * p 1 + bit 1 * p 2 = sliceC u 0 + sliceB w 1
          simp only [p, hbit0, hbit1, zero_mul, one_mul, add_zero, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          calc
            sliceC u 0 + sliceB w 0 + (sliceB w 0 + sliceB w 1)
                = (sliceB w 0 + sliceB w 0) + (sliceC u 0 + sliceB w 1) := by ring
            _ = sliceC u 0 + sliceB w 1 := by rw [F2.add_self, zero_add]
        · change p 0 + bit 1 * p 1 + bit 1 * p 2 = sliceC u 1 + sliceB w 1
          simp only [p, hbit1, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          calc
            sliceC u 0 + sliceB w 0 + (sliceC u 0 + sliceC u 1) + (sliceB w 0 + sliceB w 1)
                = (sliceC u 0 + sliceC u 0) + (sliceB w 0 + sliceB w 0) +
                    (sliceC u 1 + sliceB w 1) := by ring
            _ = sliceC u 1 + sliceB w 1 := by rw [F2.add_self, F2.add_self, zero_add, zero_add]
      · dsimp only
        have heval := congrFun h1 (x, y, z')
        simp only [blk, Pi.add_apply, circMatrix_cV8_mulVec, circMatrix_aV8_mulVec] at heval
        change p 3 + bit y * p 4 + bit z' * p 2 = z (1, (x, y, z'))
        rw [heval]
        fin_cases y <;> fin_cases z'
        · change p 3 + bit 0 * p 4 + bit 0 * p 2 = sliceC v 0 + sliceA w 0
          simp [p, hbit0]
        · change p 3 + bit 0 * p 4 + bit 1 * p 2 = sliceC v 0 + sliceA w 1
          simp only [p, hbit0, hbit1, zero_mul, one_mul, add_zero, Matrix.cons_val]
          calc
            sliceC v 0 + sliceA w 0 + (sliceB w 0 + sliceB w 1)
                = sliceC v 0 + sliceA w 0 + (sliceA w 0 + sliceA w 1) := by rw [← hw]
            _ = (sliceA w 0 + sliceA w 0) + (sliceC v 0 + sliceA w 1) := by ring
            _ = sliceC v 0 + sliceA w 1 := by rw [F2.add_self, zero_add]
        · change p 3 + bit 1 * p 4 + bit 0 * p 2 = sliceC v 1 + sliceA w 0
          simp only [p, hbit0, hbit1, zero_mul, one_mul, add_zero, Matrix.cons_val]
          calc
            sliceC v 0 + sliceA w 0 + (sliceC v 0 + sliceC v 1)
                = (sliceC v 0 + sliceC v 0) + (sliceC v 1 + sliceA w 0) := by ring
            _ = sliceC v 1 + sliceA w 0 := by rw [F2.add_self, zero_add]
        · change p 3 + bit 1 * p 4 + bit 1 * p 2 = sliceC v 1 + sliceA w 1
          simp only [p, hbit1, one_mul, Matrix.cons_val]
          calc
            sliceC v 0 + sliceA w 0 + (sliceC v 0 + sliceC v 1) + (sliceB w 0 + sliceB w 1)
                = sliceC v 0 + sliceA w 0 + (sliceC v 0 + sliceC v 1) +
                    (sliceA w 0 + sliceA w 1) := by rw [← hw]
            _ = (sliceC v 0 + sliceC v 0) + (sliceA w 0 + sliceA w 0) +
                    (sliceC v 1 + sliceA w 1) := by ring
            _ = sliceC v 1 + sliceA w 1 := by rw [F2.add_self, F2.add_self, zero_add, zero_add]
      · dsimp only
        have heval := congrFun h2 (x, y, z')
        simp only [blk, Pi.add_apply, circMatrix_aV8_mulVec, circMatrix_bV8_mulVec] at heval
        change p 5 + bit z' * p 1 + bit x * p 4 = z (2, (x, y, z'))
        rw [heval]
        fin_cases x <;> fin_cases z'
        · change p 5 + bit 0 * p 1 + bit 0 * p 4 = sliceA u 0 + sliceB v 0
          simp [p, hbit0]
        · change p 5 + bit 1 * p 1 + bit 0 * p 4 = sliceA u 1 + sliceB v 0
          simp only [p, hbit0, hbit1, zero_mul, one_mul, add_zero, Matrix.cons_val]
          calc
            sliceA u 0 + sliceB v 0 + (sliceC u 0 + sliceC u 1)
                = sliceA u 0 + sliceB v 0 + (sliceA u 0 + sliceA u 1) := by rw [← hu]
            _ = (sliceA u 0 + sliceA u 0) + (sliceA u 1 + sliceB v 0) := by ring
            _ = sliceA u 1 + sliceB v 0 := by rw [F2.add_self, zero_add]
        · change p 5 + bit 0 * p 1 + bit 1 * p 4 = sliceA u 0 + sliceB v 1
          simp only [p, hbit0, hbit1, zero_mul, one_mul, add_zero, Matrix.cons_val]
          calc
            sliceA u 0 + sliceB v 0 + (sliceC v 0 + sliceC v 1)
                = sliceA u 0 + sliceB v 0 + (sliceB v 0 + sliceB v 1) := by rw [← hv_ac, hv_ab]
            _ = (sliceB v 0 + sliceB v 0) + (sliceA u 0 + sliceB v 1) := by ring
            _ = sliceA u 0 + sliceB v 1 := by rw [F2.add_self, zero_add]
        · change p 5 + bit 1 * p 1 + bit 1 * p 4 = sliceA u 1 + sliceB v 1
          simp only [p, hbit1, one_mul, Matrix.cons_val]
          calc
            sliceA u 0 + sliceB v 0 + (sliceC u 0 + sliceC u 1) + (sliceC v 0 + sliceC v 1)
                = sliceA u 0 + sliceB v 0 + (sliceA u 0 + sliceA u 1) +
                    (sliceB v 0 + sliceB v 1) := by rw [← hu, ← hv_ac, hv_ab]
            _ = (sliceA u 0 + sliceA u 0) + (sliceB v 0 + sliceB v 0) +
                    (sliceA u 1 + sliceB v 1) := by ring
            _ = sliceA u 1 + sliceB v 1 := by rw [F2.add_self, F2.add_self, zero_add, zero_add]
  rw [← hΨ_range, LinearMap.finrank_range_of_inj hΨ_inj, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- **Refutation of `k = 3 · dim(ker A ∩ ker B ∩ ker C)` outside the principal-ideal regime**:
over `G = ℤ₂³` with `a = (1 + g₁)(1 + g₂)`, `b = (1 + g₂)(1 + g₃)`, `c = (1 + g₁)(1 + g₃)`,
the tricycle code has `dim(ker A ∩ ker B ∩ ker C) = 4` yet `k = 14 ≠ 12 = 3 · 4` (not even
divisible by `3`). -/
theorem nonprincipal_numLogical_ne_three_mul_commonKer :
    (groupCode aV8 bV8 cV8).toStabCode.numLogical = 14 ∧
    Module.finrank F2 (commonKer aV8 bV8 cV8) = 4 ∧
    (groupCode aV8 bV8 cV8).toStabCode.numLogical ≠
      3 * Module.finrank F2 (commonKer aV8 bV8 cV8) := by
  have hk_add := (groupCode aV8 bV8 cV8).numLogical_toStabCode_add
  have hcard : Fintype.card (Fin 3 × V8) = 24 := by decide
  rw [hcard, finrank_C_X_V8, finrank_C_Z_V8] at hk_add
  have hck := finrank_commonKer_V8
  exact ⟨by omega, hck, by omega⟩

end Counterexample

end Tricycle
