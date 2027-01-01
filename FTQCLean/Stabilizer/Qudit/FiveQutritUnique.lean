/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Qudit.FiveRegisterNormal

/-!
# The five-qutrit stabilizer code is unique

Gottesman (Section 8.2.2, p. 134-135) states that the five-qubit code is unique up to a tensor
product of single-qubit unitary operations, whereas there are several inequivalent five-qudit
codes for every qudit dimension `p ≥ 3`. For `p = 5` and `p > 5` two inequivalent
`[[5, 1, 3]]_p` stabilizer codes are exhibited in
`FieldStabCode.not_locallyEquivalent_hatF_polynomialFive_fiveRegister` and
`FieldStabCode.exists_polynomial_five_one_three_not_locallyEquivalent`.

**Book erratum:** for `p = 3` the statement fails among stabilizer codes. Every stabilizer of a
`[[5, 1, 3]]_3` code is the image of the stabilizer of Table 8.1 under a permutation of the
qutrits and symplectic maps of determinant one on the single qutrits, that is, under a
permutation of the qutrits and one-qutrit Clifford operations
(`QuditStabCode.exists_localMap_hat_eq_of_five_one_three`).

The proof brings a stabilizer to the normal form of `FiveRegister.exists_localMap_eq_normalSubspace`
and compares the finitely many normal forms over `GF(3)` with Table 8.1. This gives an
equivalence by invertible maps on the registers; the determinants are then all equal, because
the forms of the registers enter the isotropy of Table 8.1 with equal weights only, and a
common determinant `-1` is removed by the map `(x | z) ↦ (z | x - z)` on every register, which
preserves Table 8.1 over `GF(3)`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 8.2.2, p. 134-135.
-/

open Module

namespace FiveRegister

/-- **The forms of the registers enter the isotropy of Table 8.1 with equal weights only**: if
a weighted sum `∑ j, c j * ω_j` of the symplectic forms of the registers vanishes on the
subspace of Table 8.1, over any field, then the weights are equal. -/
theorem eq_of_sum_mul_localForm_eq_zero {K : Type*} [Field K] {c : Fin 5 → K}
    (h : ∀ u ∈ subspace K, ∀ w ∈ subspace K, ∑ j, c j * Symp.localForm j u w = 0) (j : Fin 5) :
    c j = c 0 := by
  have hg : ∀ k, gen4 K k ∈ subspace K := fun k => Submodule.subset_span ⟨k, rfl⟩
  have e : ∀ a b, ∑ j, c j * Symp.localForm j (gen4 K a) (gen4 K b) = 0 :=
    fun a b => h _ (hg a) _ (hg b)
  simp only [Fin.sum_univ_five, Symp.localForm, gen4, genSymp] at e
  have h01 : c 1 + -c 3 = 0 := by simpa using e 0 1
  have h02 : -c 2 + c 3 = 0 := by simpa using e 0 2
  have h03 : c 0 + -c 1 = 0 := by simpa using e 0 3
  have h12 : c 2 + -c 4 = 0 := by simpa using e 1 2
  have e1 : c 1 = c 0 := by linear_combination -h03
  have e2 : c 2 = c 0 := by linear_combination -h03 - h01 - h02
  have e3 : c 3 = c 0 := by linear_combination -h03 - h01
  have e4 : c 4 = c 0 := by linear_combination -h03 - h01 - h02 - h12
  fin_cases j
  exacts [rfl, e1, e2, e3, e4]

/-- Over `GF(3)` the map `(x | z) ↦ (z | x - z)` on every register, of determinant `-1`,
preserves the subspace of Table 8.1. -/
theorem map_localMap_neg_subspace :
    (subspace (ZMod 3)).map (Symp.localMap (Equiv.refl _) fun _ => !![0, 1; 1, -1]) =
      subspace (ZMod 3) := by
  have hdet : ∀ j : Fin 5,
      ((fun _ => !![0, 1; 1, -1]) j : Matrix (Fin 2) (Fin 2) (ZMod 3)).det ≠ 0 := fun _ => by
    rw [Matrix.det_fin_two_of]; decide
  refine Submodule.eq_of_le_of_finrank_eq ?_ (Symp.finrank_map_localMap hdet _)
  have hg : ∀ k, gen4 (ZMod 3) k ∈ subspace (ZMod 3) := fun k => Submodule.subset_span ⟨k, rfl⟩
  have e : ∀ k, Symp.localMap (Equiv.refl _) (fun _ => !![0, 1; 1, -1]) (gen4 (ZMod 3) k) =
      ![2 • gen4 _ 0 + 2 • gen4 _ 2 + 2 • gen4 _ 3, gen4 _ 0 + gen4 _ 2, gen4 _ 1 + gen4 _ 3,
        2 • gen4 _ 0 + 2 • gen4 _ 1 + 2 • gen4 _ 3] k := by
    intro k
    fin_cases k <;> apply Symp.ext_xz <;> funext i <;> fin_cases i <;> decide
  rw [subspace, Submodule.map_span, Submodule.span_le, ← subspace]
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  rw [e]
  fin_cases k
  · exact add_mem (add_mem (nsmul_mem (hg 0) _) (nsmul_mem (hg 2) _)) (nsmul_mem (hg 3) _)
  · exact add_mem (hg 0) (hg 2)
  · exact add_mem (hg 1) (hg 3)
  · exact add_mem (add_mem (nsmul_mem (hg 0) _) (nsmul_mem (hg 1) _)) (nsmul_mem (hg 3) _)

section NormalForm

variable {K : Type*} [Field K]

/-- The parametrization of a normal form is injective: the components at registers `0` and `1`
are the parameters. -/
theorem normalMap_injective (C D : Matrix (Fin 2) (Fin 2) K) :
    Function.Injective (normalMap C D) := by
  intro u w h
  have hx j : Symp.x (normalMap C D u) j = Symp.x (normalMap C D w) j := by rw [h]
  have hz j : Symp.z (normalMap C D u) j = Symp.z (normalMap C D w) j := by rw [h]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i
  exacts [hx 0, hz 0, hx 1, hz 1]

/-- Every normal form `N(C, D)` has dimension four. -/
theorem finrank_normalSubspace (C D : Matrix (Fin 2) (Fin 2) K) :
    finrank K (normalSubspace C D) = 4 := by
  rw [normalSubspace, LinearMap.finrank_range_of_inj (normalMap_injective C D)]
  simp

/-- A local map with invertible blocks that sends the four generators of Table 8.1 into a
normal form `N(C, D)` maps the subspace of Table 8.1 onto `N(C, D)`. -/
theorem locallyEquivalent_normalSubspace_of_gen4 {C D : Matrix (Fin 2) (Fin 2) K}
    {π : Fin 5 ≃ Fin 5} {M : Fin 5 → Matrix (Fin 2) (Fin 2) K} (hM : ∀ j, (M j).det ≠ 0)
    (ab : Fin 4 → (Fin 2 → K) × (Fin 2 → K))
    (h : ∀ k, normalMap C D (ab k) = Symp.localMap π M (gen4 K k)) :
    Symp.LocallyEquivalent (subspace K) (normalSubspace C D) := by
  refine ⟨π, M, hM, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [subspace, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨ab k, h k⟩
  · rw [Symp.finrank_map_localMap hM, finrank_subspace, finrank_normalSubspace]

/-- **Conjugating a normal form.** If `P` is invertible with `C P = P C'` and `D P = P D'`, the
map `P` on every register sends `N(C', D')` onto `N(C, D)`: it sends the vector with parameters
`(a, b)` to the vector with parameters `(P a, P b)`. -/
theorem map_localMap_normalSubspace_of_mul_eq {P C D C' D' : Matrix (Fin 2) (Fin 2) K}
    (hP : P.det ≠ 0) (hC : C * P = P * C') (hD : D * P = P * D') :
    (normalSubspace C' D').map (Symp.localMap (Equiv.refl _) fun _ => P) =
      normalSubspace C D := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
    refine ⟨(P.mulVec a, P.mulVec b), ?_⟩
    have key : ∀ j, normalComponent C D j (P.mulVec a, P.mulVec b) =
        P.mulVec (normalComponent C' D' j (a, b)) := by
      intro j
      fin_cases j <;> simp [normalComponent, Matrix.mulVec_add, Matrix.mulVec_mulVec, hC, hD]
    apply Symp.ext_xz <;> funext j <;>
      simp only [x_normalMap, z_normalMap, Symp.x_localMap, Symp.z_localMap, Equiv.refl_apply,
        key] <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [Symp.finrank_map_localMap (fun _ => hP), finrank_normalSubspace, finrank_normalSubspace]

/-- **Companion form of a non-scalar `2 × 2` matrix**: an invertible `P` with
`C P = P (0, -det C; 1, tr C)`; its columns are `e` and `C e` for a vector `e` that is not an
eigenvector of `C`. -/
theorem exists_det_ne_zero_mul_eq_companion (C : Matrix (Fin 2) (Fin 2) K)
    (h : C 0 1 ≠ 0 ∨ C 1 0 ≠ 0 ∨ C 0 0 ≠ C 1 1) :
    ∃ P : Matrix (Fin 2) (Fin 2) K, P.det ≠ 0 ∧ C * P = P * !![0, -C.det; 1, C.trace] := by
  have key : ∀ e₀ e₁ : K, C * !![e₀, C 0 0 * e₀ + C 0 1 * e₁; e₁, C 1 0 * e₀ + C 1 1 * e₁] =
      !![e₀, C 0 0 * e₀ + C 0 1 * e₁; e₁, C 1 0 * e₀ + C 1 1 * e₁] *
        !![0, -C.det; 1, C.trace] := by
    intro e₀ e₁
    rw [Matrix.det_fin_two, Matrix.trace_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  by_cases h10 : C 1 0 = 0
  · by_cases h01 : C 0 1 = 0
    · refine ⟨_, ?_, key 1 1⟩
      have h00 : C 1 1 - C 0 0 ≠ 0 := sub_ne_zero.2 (by tauto)
      rw [Matrix.det_fin_two_of, h10, h01]
      convert h00 using 1
      ring
    · refine ⟨_, ?_, key 0 1⟩
      rw [Matrix.det_fin_two_of]
      simpa using h01
  · refine ⟨_, ?_, key 1 0⟩
    rw [Matrix.det_fin_two_of]
    simpa using h10

/-- **Reduction of a normal form to companion form.** If `C` is not a scalar matrix and
`D = α + β C`, then `N(C, D)` is the image of `N(C', D')` under an invertible map on every
register, where `C'` is the companion matrix of `C` and `D' = α + β C'`. -/
theorem locallyEquivalent_normalSubspace_of_companion {C D C' D' : Matrix (Fin 2) (Fin 2) K}
    {α β : K} (h : C 0 1 ≠ 0 ∨ C 1 0 ≠ 0 ∨ C 0 0 ≠ C 1 1) (hD : D = α • 1 + β • C)
    (hC' : C' = !![0, -C.det; 1, C.trace]) (hD' : D' = α • 1 + β • C') :
    Symp.LocallyEquivalent (normalSubspace C' D') (normalSubspace C D) := by
  obtain ⟨P, hP, hCP⟩ := exists_det_ne_zero_mul_eq_companion C h
  rw [← hC'] at hCP
  refine ⟨Equiv.refl _, fun _ => P, fun _ => hP, map_localMap_normalSubspace_of_mul_eq hP hCP ?_⟩
  rw [hD, hD', add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, hCP, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

/-- The determinant of `x + y C` for a `2 × 2` matrix `C`. -/
theorem det_smul_one_add_smul (x y : K) (C : Matrix (Fin 2) (Fin 2) K) :
    (x • (1 : Matrix (Fin 2) (Fin 2) K) + y • C).det =
      x * x + x * y * C.trace + y * y * C.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

/-- **The isotropy relations of a normal form**: if `N(C, D)` is isotropic for the weighted sum
`∑ j, c j * ω_j` of the forms of the registers, then `c 0 + c 2 + c 3 + c 4 = 0`,
`c 2 + c 3 C + c 4 D = 0` and `c 1 + c 2 + c 3 det C + c 4 det D = 0`. -/
theorem isotropy_relations_normalSubspace {C D : Matrix (Fin 2) (Fin 2) K} {c : Fin 5 → K}
    (hiso : ∀ u ∈ normalSubspace C D, ∀ w ∈ normalSubspace C D,
      ∑ j, c j * Symp.localForm j u w = 0) :
    c 0 + c 2 + c 3 + c 4 = 0 ∧ c 2 • (1 : Matrix (Fin 2) (Fin 2) K) + c 3 • C + c 4 • D = 0 ∧
      c 1 + c 2 + c 3 * C.det + c 4 * D.det = 0 := by
  have e : ∀ a b a' b', ∑ j, c j * Symp.localForm j (normalMap C D (a, b))
      (normalMap C D (a', b')) = 0 := fun a b a' b' => hiso _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
  simp only [Fin.sum_univ_five, Symp.localForm, x_normalMap, z_normalMap, normalComponent,
    Matrix.cons_val, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecLin_apply, Pi.add_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e
  have e1 : -c 0 + -c 2 + -c 3 + -c 4 = 0 := by simpa using e ![1, 0] 0 ![0, 1] 0
  have e2 : -c 1 + -c 2 + c 3 * (C 1 0 * C 0 1 - C 0 0 * C 1 1) +
      c 4 * (D 1 0 * D 0 1 - D 0 0 * D 1 1) = 0 := by simpa using e 0 ![1, 0] 0 ![0, 1]
  have f00 : c 2 + c 3 * C 0 0 + c 4 * D 0 0 = 0 := by simpa using e ![0, 1] 0 0 ![1, 0]
  have f01 : c 3 * C 0 1 + c 4 * D 0 1 = 0 := by simpa using e ![0, 1] 0 0 ![0, 1]
  have f10 : -(c 3 * C 1 0) + -(c 4 * D 1 0) = 0 := by simpa using e ![1, 0] 0 0 ![1, 0]
  have f11 : -c 2 + -(c 3 * C 1 1) + -(c 4 * D 1 1) = 0 := by
    simpa using e ![1, 0] 0 0 ![0, 1]
  refine ⟨by linear_combination -e1, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j
    · simpa using f00
    · simpa using f01
    · simpa using (by linear_combination -f10 : c 3 * C 1 0 + c 4 * D 1 0 = 0)
    · simpa using (by linear_combination -f11 : c 2 + c 3 * C 1 1 + c 4 * D 1 1 = 0)
  · rw [Matrix.det_fin_two, Matrix.det_fin_two]
    linear_combination -e2

end NormalForm

/-- The parameters `(det C, tr C, α, β)` of the normal forms `N(C, α + β C)` over `GF(3)` that
can occur for a `[[5, 1, 3]]_3` stabilizer. -/
def normalParamsThree : List (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :=
  [(1, 0, 2, 1), (1, 0, 1, 2), (2, 1, 2, 1), (2, 1, 1, 1), (2, 2, 1, 2), (2, 2, 1, 1)]

/-- **The admissible parameters over `GF(3)`**: the determinant `d` and trace `t` of `C` and the
coefficients of `D = α + β C`, subject to the conditions that `C`, `C - 1`, `D`, `D - 1`,
`C - D` are invertible, `α, β ≠ 0`, and the weights `c 0`, `c 1` of the isotropy relations are
nonzero, take one of six values. -/
theorem mem_normalParamsThree (d t α β : ZMod 3)
    (h : d * (d - t + 1) * α * β * (α * α + α * β * t + β * β * d) *
      ((α - 1) * (α - 1) + (α - 1) * β * t + β * β * d) *
      (-α * -α + -α * (1 - β) * t + (1 - β) * (1 - β) * d) * (α + β - 1) *
      (α + β * d - (α * α + α * β * t + β * β * d)) ≠ 0) :
    (d, t, α, β) ∈ normalParamsThree := by
  revert d t α β
  decide

/-- The admissible parameters over `GF(3)` never come from a scalar matrix `C = p`. -/
theorem not_mem_normalParamsThree_scalar (p α β : ZMod 3) :
    (p * p, p + p, α, β) ∉ normalParamsThree := by
  revert p α β
  decide

/-- **The six companion normal forms over `GF(3)` are locally equivalent to Table 8.1**: for
admissible parameters, `N(C, α + β C)` with `C` the companion matrix `(0, -d; 1, t)` is the image
of the subspace of Table 8.1 under a permutation of the registers and invertible maps on the
registers. -/
theorem locallyEquivalent_companion_three {d t α β : ZMod 3}
    (h : (d, t, α, β) ∈ normalParamsThree) :
    Symp.LocallyEquivalent (subspace (ZMod 3))
      (normalSubspace !![0, -d; 1, t] (α • 1 + β • !![0, -d; 1, t])) := by
  simp only [normalParamsThree, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact locallyEquivalent_normalSubspace_of_gen4 (π := Equiv.swap 1 3)
      (M := ![!![0, 1; 2, 2], !![1, 2; 2, 0], !![2, 1; 1, 0], !![0, 2; 1, 1], !![1, 2; 2, 0]])
      (fun j => by rw [Matrix.det_fin_two]; revert j; decide)
      ![(![0, 2], ![2, 1]), (![0, 0], ![1, 0]), (![0, 1], ![2, 0]), (![2, 1], ![1, 2])]
      (by decide)
  · exact locallyEquivalent_normalSubspace_of_gen4 (π := Equiv.swap 3 4)
      (M := ![!![0, 1; 2, 2], !![2, 1; 1, 0], !![0, 2; 1, 1], !![1, 0; 1, 2], !![2, 0; 2, 1]])
      (fun j => by rw [Matrix.det_fin_two]; revert j; decide)
      ![(![0, 2], ![1, 0]), (![0, 0], ![2, 1]), (![0, 1], ![0, 0]), (![2, 1], ![1, 2])]
      (by decide)
  · exact locallyEquivalent_normalSubspace_of_gen4 (π := Equiv.swap 2 3)
      (M := ![!![1, 0; 0, 2], !![1, 0; 0, 2], !![2, 2; 1, 0], !![2, 0; 0, 1], !![1, 1; 2, 0]])
      (fun j => by rw [Matrix.det_fin_two]; revert j; decide)
      ![(![1, 0], ![0, 2]), (![0, 0], ![1, 0]), (![2, 0], ![0, 0]), (![0, 1], ![2, 0])]
      (by decide)
  · exact locallyEquivalent_normalSubspace_of_gen4 (π := Equiv.swap 2 4)
      (M := ![!![0, 1; 2, 1], !![2, 0; 0, 1], !![1, 0; 0, 2], !![2, 0; 0, 1], !![0, 2; 1, 2]])
      (fun j => by rw [Matrix.det_fin_two]; revert j; decide)
      ![(![0, 2], ![0, 1]), (![0, 0], ![2, 0]), (![0, 1], ![0, 0]), (![2, 2], ![1, 0])]
      (by decide)
  · exact locallyEquivalent_normalSubspace_of_gen4 (π := Equiv.refl _)
      (M := ![!![0, 1; 2, 0], !![2, 1; 0, 1], !![0, 2; 1, 0], !![2, 0; 1, 1], !![1, 0; 2, 2]])
      (fun j => by rw [Matrix.det_fin_two]; revert j; decide)
      ![(![0, 2], ![1, 1]), (![0, 0], ![2, 0]), (![0, 1], ![0, 0]), (![2, 0], ![1, 0])]
      (by decide)
  · exact locallyEquivalent_normalSubspace_of_gen4 (π := Equiv.swap 1 2)
      (M := ![!![1, 0; 0, 1], !![1, 0; 0, 1], !![0, 1; 1, 2], !![0, 2; 2, 1], !![2, 0; 0, 2]])
      (fun j => by rw [Matrix.det_fin_two]; revert j; decide)
      ![(![1, 0], ![0, 2]), (![0, 0], ![0, 1]), (![2, 0], ![1, 0]), (![0, 2], ![0, 0])]
      (by decide)

/-- **Every normal form over `GF(3)` is locally equivalent to Table 8.1**: a normal form
`N(C, D)` over `GF(3)` with `C`, `C - 1`, `D`, `D - 1`, `C - D` invertible that is isotropic for
a weighted sum of the forms of the registers with nonzero weights is the image of the subspace
of Table 8.1 under a permutation of the registers and invertible maps on the registers. -/
theorem locallyEquivalent_normalSubspace_three (C D : Matrix (Fin 2) (Fin 2) (ZMod 3))
    (c : Fin 5 → ZMod 3) (hc : ∀ j, c j ≠ 0)
    (hiso : ∀ u ∈ normalSubspace C D, ∀ w ∈ normalSubspace C D,
      ∑ j, c j * Symp.localForm j u w = 0)
    (hC : C.det ≠ 0) (hC1 : (C - 1).det ≠ 0) (hD : D.det ≠ 0) (hD1 : (D - 1).det ≠ 0)
    (hCD : (C - D).det ≠ 0) :
    Symp.LocallyEquivalent (subspace (ZMod 3)) (normalSubspace C D) := by
  obtain ⟨h0, h2, h1⟩ := isotropy_relations_normalSubspace hiso
  obtain ⟨α, β, hα, hβ⟩ : ∃ α β : ZMod 3, c 2 = -(α * c 4) ∧ c 3 = -(β * c 4) :=
    ⟨-(c 2 / c 4), -(c 3 / c 4), by rw [neg_mul, neg_neg, div_mul_cancel₀ _ (hc 4)],
      by rw [neg_mul, neg_neg, div_mul_cancel₀ _ (hc 4)]⟩
  have hDC : D = α • 1 + β • C := by
    have h' : c 4 • (D - (α • 1 + β • C)) = 0 := by
      rw [← h2, hα, hβ]
      module
    exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_left (hc 4))
  have e1 : (C - 1).det = C.det - C.trace + 1 := by
    rw [show C - 1 = (-1 : ZMod 3) • 1 + (1 : ZMod 3) • C by module, det_smul_one_add_smul]
    ring
  have e2 : D.det = α * α + α * β * C.trace + β * β * C.det := by
    rw [hDC, det_smul_one_add_smul]
  have e3 : (D - 1).det = (α - 1) * (α - 1) + (α - 1) * β * C.trace + β * β * C.det := by
    rw [show D - 1 = (α - 1) • 1 + β • C by rw [hDC]; module, det_smul_one_add_smul]
  have e4 : (C - D).det = -α * -α + -α * (1 - β) * C.trace + (1 - β) * (1 - β) * C.det := by
    rw [show C - D = (-α) • 1 + (1 - β) • C by rw [hDC]; module, det_smul_one_add_smul]
  rw [e1] at hC1
  rw [e2] at hD
  rw [e3] at hD1
  rw [e4] at hCD
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact hc 2 (by rw [hα, zero_mul, neg_zero])
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact hc 3 (by rw [hβ, zero_mul, neg_zero])
  have h6 : α + β - 1 ≠ 0 := fun h => hc 0 (by linear_combination h0 - hα - hβ + c 4 * h)
  have h7 : α + β * C.det - (α * α + α * β * C.trace + β * β * C.det) ≠ 0 := fun h =>
    hc 1 (by linear_combination h1 - hα - C.det * hβ + c 4 * h - c 4 * e2)
  have hmem := mem_normalParamsThree C.det C.trace α β <| mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hC hC1) hα0)
      hβ0) hD) hD1) hCD) h6) h7
  have hnc : C 0 1 ≠ 0 ∨ C 1 0 ≠ 0 ∨ C 0 0 ≠ C 1 1 := by
    by_contra! hs
    obtain ⟨h01, h10, h00⟩ := hs
    have hdC : C.det = C 1 1 * C 1 1 := by rw [Matrix.det_fin_two, h01, h10, h00]; ring
    have htC : C.trace = C 1 1 + C 1 1 := by rw [Matrix.trace_fin_two, h00]
    rw [hdC, htC] at hmem
    exact not_mem_normalParamsThree_scalar _ _ _ hmem
  exact (locallyEquivalent_companion_three hmem).trans
    (locallyEquivalent_normalSubspace_of_companion hnc hDC rfl rfl)

/-- **Every `[[5, 1, 3]]_3` stabilizer is locally equivalent to Table 8.1**, for invertible maps
on the registers: the form of the statement in which the determinants are not controlled. -/
theorem locallyEquivalent_subspace_of_three {V : Submodule (ZMod 3) (Symp (Fin 5) (ZMod 3))}
    (hV : Symp.IsIsotropic V) (hr : finrank (ZMod 3) V = 4)
    (hd : ∀ v ∈ Symp.dual V, Symp.weight v < 3 → v ∈ V) :
    Symp.LocallyEquivalent (subspace (ZMod 3)) V := by
  obtain ⟨M, C, D, c, hM, hmap, hc, hiso, h1, h2, h3, h4, h5⟩ :=
    exists_localMap_eq_normalSubspace hV hr hd
  exact (locallyEquivalent_normalSubspace_three C D c hc hiso h1 h2 h3 h4 h5).trans
    (Symp.LocallyEquivalent.symm ⟨Equiv.refl _, M, hM, hmap⟩)

/-- **The five-qutrit stabilizer code is unique** (Gottesman, Section 8.2.2, p. 134-135): an
isotropic subspace of rank four of the symplectic space of five qutrits whose dual has no vector
of weight below three outside it is the image of the subspace of Table 8.1 under a permutation
of the qutrits and maps of determinant one on the single qutrits.

**Book erratum:** the book states that there are several inequivalent five-qudit codes for
every qudit dimension `p ≥ 3`; among stabilizer codes this fails for `p = 3`. -/
theorem exists_localMap_det_one_eq_of_three {V : Submodule (ZMod 3) (Symp (Fin 5) (ZMod 3))}
    (hV : Symp.IsIsotropic V) (hr : finrank (ZMod 3) V = 4)
    (hd : ∀ v ∈ Symp.dual V, Symp.weight v < 3 → v ∈ V) :
    ∃ (π : Fin 5 ≃ Fin 5) (M : Fin 5 → Matrix (Fin 2) (Fin 2) (ZMod 3)),
      (∀ j, (M j).det = 1) ∧ (subspace (ZMod 3)).map (Symp.localMap π M) = V := by
  obtain ⟨π, M, hM, rfl⟩ := locallyEquivalent_subspace_of_three hV hr hd
  have hconst : ∀ j, (M (π.symm j)).det = (M (π.symm 0)).det :=
    eq_of_sum_mul_localForm_eq_zero (c := fun j => (M (π.symm j)).det) fun u hu w hw => by
      have h := Symp.isIsotropic_iff.1 hV _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
      rw [Symp.form_eq_sum_localForm] at h
      simp only [Symp.localForm_localMap] at h
      rw [← h, ← Equiv.sum_comp π]
      simp
  have hall : ∀ j, (M j).det = (M (π.symm 0)).det := fun j => by simpa using hconst (π j)
  have hcases : ∀ d : ZMod 3, d ≠ 0 → d = 1 ∨ d = -1 := by decide
  rcases hcases _ (hM (π.symm 0)) with h1 | h1
  · exact ⟨π, M, fun j => (hall j).trans h1, rfl⟩
  · refine ⟨(Equiv.refl _).trans π, fun j => M j * !![0, 1; 1, -1], fun j => ?_, ?_⟩
    · rw [Matrix.det_mul, hall j, h1, Matrix.det_fin_two_of]
      decide
    · have h := Symp.localMap_comp π (Equiv.refl _) M
        (fun _ => (!![0, 1; 1, -1] : Matrix (Fin 2) (Fin 2) (ZMod 3)))
      rw [show (Equiv.refl (Fin 5)).trans π = π.trans (Equiv.refl _) from rfl, ← h,
        Submodule.map_comp, map_localMap_neg_subspace]

end FiveRegister

namespace QuditStabCode

open Qutrit312 in
/-- **The five-qutrit stabilizer code is unique up to a permutation of the qutrits and
one-qutrit Clifford operations** (Gottesman, Section 8.2.2, p. 134-135): the symplectic subspace
of a stabilizer on five qutrits with one logical qutrit and distance at least three is the image
of the subspace of Table 8.1 under a permutation of the qutrits and symplectic maps of
determinant one on the single qutrits.

**Book erratum:** the book states that there are several inequivalent five-qudit codes for
every qudit dimension `p ≥ 3`; among stabilizer codes this fails for `p = 3`. -/
theorem exists_localMap_hat_eq_of_five_one_three (S : QuditStabCode 3 (Fin 5))
    (hk : S.numLogical = 1) (hd : S.DistGE 3) :
    ∃ (π : Fin 5 ≃ Fin 5) (M : Fin 5 → Matrix (Fin 2) (Fin 2) (ZMod 3)),
      (∀ j, (M j).det = 1) ∧
        (FiveRegister.subspace (ZMod 3)).map (Symp.localMap π M) = S.hat := by
  refine FiveRegister.exists_localMap_det_one_eq_of_three S.isIsotropic_hat ?_
    (distGE_iff_symp.1 hd)
  have h := S.rank_add_numLogical
  rw [hk, Fintype.card_fin] at h
  exact Nat.succ_injective h

end QuditStabCode
