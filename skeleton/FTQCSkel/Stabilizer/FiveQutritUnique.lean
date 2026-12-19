/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Stabilizer.FiveRegisterNormal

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

-- SKEL unit=g8.fu_qutrit size=L route=conjugate `C` to a companion matrix; six explicit cases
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
  sorry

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
