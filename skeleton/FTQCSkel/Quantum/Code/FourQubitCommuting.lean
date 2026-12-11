/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Code.SmallPureCodes

/-!
# The projector of a `((4, 4, 2))` code along a cut into two pairs of qubits

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 8.2.2, p. 134, states that the five-qubit code is unique up to single-qubit unitaries.
The proof for general codes goes through the classification of the `((4, 4, 2))` codes
(E. M. Rains, *Quantum codes of minimum distance two*, IEEE Trans. Inform. Theory 45 (1999)).
This file contains its algebraic core.

Let `Π` be the projector of a `((4, 4, 2))` code `C`. By the linear program
(`QCode.weightCoeff_eq_of_hasParams_four_four_two`) the Pauli expansion of `Π` has the identity
and terms of weight four only, and `C` is pure. For a Pauli operator `σ` on one qubit `q`, the
operator `G = 2 (Π + σ Π σ) - 1` keeps the terms of `4 Π - 1` that commute with `σ`; it fixes
`C` because `Π σ Π = 0`, and `N = σ G` acts trivially on `q`. So `σ ψ = N ψ` on the code: a
Pauli operator on one qubit is pushed to the other three. An operator that acts trivially on
`q` and vanishes on `C` is zero, because `∑ σ' Π σ' = 1` over the four Pauli operators on `q`;
hence the relations of the Pauli matrices hold for the operators `N`. Writing `Π = ¼ ∑_u σ_u ⊗
T_u` along the cut `{0, 1} | {2, 3}`, these relations for the qubits `0` and `1` say that the
`T_u` commute pairwise.

## Main definitions

* `Code442.pushOp C v`: the operator `2 (Π + σ_v Π σ_v) - 1`.

## Main statements

* `Code442.pushOp_mulVec`, `Code442.commute_sigma_mul_pushOp`: pushing a one-qubit Pauli
  operator to the other three qubits.
* `Code442.eq_zero_of_mulVec_eq_zero`: an operator acting trivially on one qubit that vanishes
  on the code is zero.
* `Code442.exists_commuting_decomposition`: `Π = ¼ ∑_u σ_u ⊗ T_u` with `T_0 = 1` and `T_u`
  Hermitian and pairwise commuting.
-/

open Matrix Module

namespace Code442

open Pauli

/-- The Pauli coefficient `2⁻⁴ tr (σ_u Π)` of the projector `Π` of a code on four qubits. -/
private noncomputable def coeff (C : QCode (Fin 4 → F2)) (u : Symp (Fin 4) F2) : ℂ :=
  (16 : ℂ)⁻¹ * (Pauli.sigma u * C.projMatrix).trace

/-- The Pauli expansion of the projector of a code on four qubits. -/
private theorem projMatrix_eq_sum (C : QCode (Fin 4 → F2)) :
    C.projMatrix = ∑ u, coeff C u • Pauli.sigma u := by
  conv_lhs => rw [eq_sum_trace_smul_sigma C.projMatrix]
  rw [Fintype.card_fin, show ((2 : ℂ) ^ 4)⁻¹ = 16⁻¹ by norm_num]
  rfl

/-- Conjugating the projector by `σ_v` multiplies its Pauli coefficients by commutation signs. -/
private theorem sigma_mul_projMatrix_mul_sigma (C : QCode (Fin 4 → F2)) (v : Symp (Fin 4) F2) :
    Pauli.sigma v * C.projMatrix * Pauli.sigma v =
      ∑ u, (coeff C u * (f2Sign (Symp.form v u) : ℂ)) • Pauli.sigma u := by
  rw [sigma_mul_mul_sigma, Fintype.card_fin, show ((2 : ℂ) ^ 4)⁻¹ = 16⁻¹ by norm_num]
  rfl

/-- The identity coefficient of the projector of a `((4, 4, 2))` code is `1 / 4`. -/
private theorem coeff_zero (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) : coeff C 0 = 4⁻¹ := by
  rw [coeff, sigma_zero, Matrix.one_mul, QCode.trace_projMatrix_eq, h.finrank_eq]
  norm_num

/-- The Pauli coefficients of the projector of a `((4, 4, 2))` code vanish at the nonzero labels
that miss a qubit (the linear program). -/
private theorem coeff_eq_zero (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) {u : Symp (Fin 4) F2} (hu : u ≠ 0)
    {i : Fin 4} (hi : i ∉ Symp.support u) : coeff C u = 0 := by
  have hlt : Symp.weight u < 4 := by
    simpa [Symp.weight] using Finset.card_lt_univ_of_notMem hi
  have h0 : Symp.weight u ≠ 0 := by rwa [Ne, Symp.weight_eq_zero]
  obtain ⟨h1, h2, h3, -⟩ :=
    QCode.weightCoeff_eq_of_hasParams_four_four_two (ι := Fin 4) C (Fintype.card_fin 4) h
  have hA : C.weightCoeff (Symp.weight u) = 0 := by
    obtain hw | hw | hw : Symp.weight u = 1 ∨ Symp.weight u = 2 ∨ Symp.weight u = 3 := by omega
    · rw [hw]; exact h1
    · rw [hw]; exact h2
    · rw [hw]; exact h3
  rw [coeff, C.trace_sigma_mul_projMatrix_eq_zero_of_weightCoeff hA, mul_zero]

/-- A sum over `F2` has two terms. -/
private theorem sum_F2 {M : Type*} [AddCommMonoid M] (f : F2 → M) : ∑ a, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- The symplectic form against a label supported on one qubit only involves that qubit. -/
private theorem form_eq_of_support_subset {q : Fin 4} {w : Symp (Fin 4) F2}
    (hw : Symp.support w ⊆ {q}) (u : Symp (Fin 4) F2) :
    Symp.form w u = w (Sum.inr q) * u (Sum.inl q) - w (Sum.inl q) * u (Sum.inr q) := by
  rw [Symp.form_apply, dotProduct, dotProduct, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single q]
  · rfl
  · intro b _ hb
    have hb' : b ∉ Symp.support w := fun hm => hb (Finset.mem_singleton.1 (hw hm))
    rw [Symp.notMem_support] at hb'
    simp [hb'.1, hb'.2]
  · simp

/-- **The push operator** of a code at a Pauli label `v`: `2 (Π + σ_v Π σ_v) - 1`, where `Π`
is the projector of the code. For a `((4, 4, 2))` code it is the sum of the terms of the Pauli
expansion of `4 Π - 1` that commute with `σ_v`. -/
noncomputable def pushOp (C : QCode (Fin 4 → F2)) (v : Symp (Fin 4) F2) :
    Matrix (Fin 4 → F2) (Fin 4 → F2) ℂ :=
  (2 : ℂ) • (C.projMatrix + Pauli.sigma v * C.projMatrix * Pauli.sigma v) - 1

/-- The push operator of a `((4, 4, 2))` code at a Pauli label of weight one fixes the code:
the code is pure, so `Π σ_v ψ = 0` for every code word `ψ`. -/
theorem pushOp_mulVec (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) {v : Symp (Fin 4) F2}
    (hv : Symp.weight v = 1) {ψ : (Fin 4 → F2) → ℂ} (hψ : ψ ∈ C) : pushOp C v *ᵥ ψ = ψ := by
  have hp := C.isPure_of_hasParams_four_four_two (by simp) h
  have h0 := hp.projMatrix_mulVec_sigma_mulVec (v := v) (by omega) (by omega) hψ
  rw [pushOp, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    C.projMatrix_mulVec_of_mem hψ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h0,
    Matrix.mulVec_zero, add_zero, Matrix.one_mulVec, two_smul, add_sub_cancel_right]

/-- **Pushing a one-qubit Pauli operator to the other qubits.** For a `((4, 4, 2))` code and a
Pauli label `v` of weight one, the operator `σ_v G`, with `G` the push operator at `v`, acts
trivially on the qubit of `v`: it commutes with every Pauli operator on that qubit. Since `G`
fixes the code, `σ_v ψ = (σ_v G) ψ` for every code word `ψ`. -/
theorem commute_sigma_mul_pushOp (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) {v w : Symp (Fin 4) F2}
    (hv : Symp.weight v = 1) (hw : Symp.support w ⊆ Symp.support v) :
    Commute (Pauli.sigma v * pushOp C v) (Pauli.sigma w) := by
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hv
  have hvq : Symp.support v ⊆ {q} := hq.le
  rw [hq] at hw
  have hG : pushOp C v = ∑ u, (2 * (coeff C u + coeff C u * (f2Sign (Symp.form v u) : ℂ)) -
      if u = 0 then 1 else 0) • Pauli.sigma u := by
    have h1 : (1 : Matrix (Fin 4 → F2) (Fin 4 → F2) ℂ) =
        ∑ u, (if u = 0 then (1 : ℂ) else 0) • Pauli.sigma u := by
      simp [ite_smul]
    rw [pushOp, sigma_mul_projMatrix_mul_sigma, projMatrix_eq_sum, h1, ← Finset.sum_add_distrib,
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← add_smul, smul_smul, ← sub_smul]
  have hg : ∀ u, (2 * (coeff C u + coeff C u * (f2Sign (Symp.form v u) : ℂ)) -
      if u = 0 then 1 else 0) * (f2Sign (Symp.form w u) : ℂ) =
      (f2Sign (Symp.form w v) : ℂ) * (2 * (coeff C u + coeff C u *
        (f2Sign (Symp.form v u) : ℂ)) - if u = 0 then 1 else 0) := by
    intro u
    by_cases hgu : (2 * (coeff C u + coeff C u * (f2Sign (Symp.form v u) : ℂ)) -
        if u = 0 then (1 : ℂ) else 0) = 0
    · rw [hgu, zero_mul, mul_zero]
    have hu0 : u ≠ 0 := by
      rintro rfl
      apply hgu
      rw [coeff_zero C h, map_zero, f2Sign_zero]
      norm_num
    have hcu : coeff C u ≠ 0 := by
      intro hc
      apply hgu
      simp [hc, hu0]
    have hqu : q ∈ Symp.support u := by
      by_contra hi
      exact hcu (coeff_eq_zero C h hu0 hi)
    have hs : Symp.form v u = 0 := by
      by_contra hs
      apply hgu
      rw [F2.eq_one_of_ne_zero hs]
      simp [hu0]
    have hqv : q ∈ Symp.support v := by simp [hq]
    have key : Symp.form w u = Symp.form w v := by
      rw [form_eq_of_support_subset hw, form_eq_of_support_subset hw]
      rw [form_eq_of_support_subset hvq] at hs
      rw [Symp.mem_support] at hqu hqv
      generalize v (Sum.inl q) = a at *
      generalize v (Sum.inr q) = b at *
      generalize u (Sum.inl q) = c at *
      generalize u (Sum.inr q) = d at *
      generalize w (Sum.inl q) = e
      generalize w (Sum.inr q) = f
      revert a b c d e f
      decide
    rw [key, mul_comm]
  have hconj : Pauli.sigma w * pushOp C v * Pauli.sigma w =
      (f2Sign (Symp.form w v) : ℂ) • pushOp C v := by
    rw [hG, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, sigma_mul_sigma_mul_sigma, smul_smul, smul_smul, hg]
  have hwG : Pauli.sigma w * pushOp C v =
      (f2Sign (Symp.form w v) : ℂ) • (pushOp C v * Pauli.sigma w) := by
    calc Pauli.sigma w * pushOp C v =
        Pauli.sigma w * pushOp C v * Pauli.sigma w * Pauli.sigma w := by
          rw [Matrix.mul_assoc _ (Pauli.sigma w), sigma_mul_self, Matrix.mul_one]
      _ = _ := by rw [hconj, Matrix.smul_mul]
  change Pauli.sigma v * pushOp C v * Pauli.sigma w =
    Pauli.sigma w * (Pauli.sigma v * pushOp C v)
  rw [← Matrix.mul_assoc (Pauli.sigma w), sigma_mul_comm w v, Matrix.smul_mul,
    Matrix.mul_assoc (Pauli.sigma v) (Pauli.sigma w), hwG, Matrix.mul_smul, smul_smul,
    ← Int.cast_mul, f2Sign_mul_self, Int.cast_one, one_smul, Matrix.mul_assoc]

/-- **An operator that acts trivially on one qubit and vanishes on a `((4, 4, 2))` code is
zero.** The code and its images under the three Pauli operators on that qubit span the space
of four qubits. The qubit is given as the support of a Pauli label `v` of weight one. -/
theorem eq_zero_of_mulVec_eq_zero (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) {v : Symp (Fin 4) F2}
    (hv : Symp.weight v = 1) (A : Matrix (Fin 4 → F2) (Fin 4 → F2) ℂ)
    (hA : ∀ w : Symp (Fin 4) F2, Symp.support w ⊆ Symp.support v → Commute A (Pauli.sigma w))
    (h0 : ∀ ψ ∈ C, A *ᵥ ψ = 0) : A = 0 := by
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hv
  set W : F2 × F2 → Symp (Fin 4) F2 := fun p => Symp.mk (Pi.single q p.1) (Pi.single q p.2)
  have hWq : ∀ p, Symp.support (W p) ⊆ {q} := by
    intro p i hi
    by_contra hiq
    rw [Finset.mem_singleton] at hiq
    simp [W, Symp.mem_support, hiq] at hi
  have hAP : A * C.projMatrix = 0 := by
    ext x y
    have hy := congrFun (h0 _ (C.projMatrix_mulVec_mem (Pi.single y 1))) x
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hy
  have hsum : ∀ a b : F2, (a ≠ 0 ∨ b ≠ 0) →
      ∑ p : F2 × F2, (f2Sign (p.2 * a - p.1 * b) : ℂ) = 0 := by
    intro a b hab
    rw [Fintype.sum_prod_type]
    simp only [sum_F2]
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · simp at hab
    all_goals simp [f2Sign_apply]
  have htw : ∑ p, Pauli.sigma (W p) * C.projMatrix * Pauli.sigma (W p) = 1 := by
    rw [Finset.sum_congr rfl fun p _ => sigma_mul_projMatrix_mul_sigma C (W p), Finset.sum_comm]
    calc ∑ u, ∑ p : F2 × F2, (coeff C u * (f2Sign (Symp.form (W p) u) : ℂ)) • Pauli.sigma u
        = ∑ u, (if u = 0 then (1 : ℂ) else 0) • Pauli.sigma u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_smul, ← Finset.mul_sum]
          refine congrArg (· • Pauli.sigma u) ?_
          by_cases hu : u = 0
          · subst hu
            simp [coeff_zero C h]
          simp only [hu, ite_false]
          by_cases hqu : q ∈ Symp.support u
          · rw [Symp.mem_support] at hqu
            simp_rw [form_eq_of_support_subset (hWq _)]
            simp only [W, Symp.mk_inl, Symp.mk_inr, Pi.single_eq_same]
            rw [hsum _ _ hqu, mul_zero]
          · rw [coeff_eq_zero C h hu hqu, zero_mul]
      _ = 1 := by simp [ite_smul]
  calc A = A * ∑ p, Pauli.sigma (W p) * C.projMatrix * Pauli.sigma (W p) := by
        rw [htw, Matrix.mul_one]
    _ = ∑ p, Pauli.sigma (W p) * (A * C.projMatrix) * Pauli.sigma (W p) := by
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hA _ ((hWq p).trans hq.ge)).eq,
          Matrix.mul_assoc (Pauli.sigma (W p)) A]
    _ = 0 := by simp [hAP]

-- SKEL unit=g08.code442_commuting size=L route=Pauli relations of the pushed operators at 0, 1
/-- **The projector of a `((4, 4, 2))` code along the cut `{0, 1} | {2, 3}`** (Rains 1999, in
the form used for Gottesman, Section 8.2.2): `Π = ¼ ∑_u σ_u ⊗ T_u`, the sum over the two-qubit
Pauli labels `u`, where `T_0 = 1` and the `T_u` are Hermitian and commute pairwise. -/
theorem exists_commuting_decomposition (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) :
    ∃ T : Symp (Fin 2) F2 → Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ,
      T 0 = 1 ∧ (∀ u, (T u).IsHermitian) ∧ (∀ u u', Commute (T u) (T u')) ∧
      ∀ x y : Fin 4 → F2, C.projMatrix x y =
        (4⁻¹ : ℂ) * ∑ u : Symp (Fin 2) F2,
          Pauli.sigma u ![x 0, x 1] ![y 0, y 1] * T u ![x 2, x 3] ![y 2, y 3] := by
  sorry

end Code442
